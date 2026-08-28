/* file kbtrace.c
 *
 * Proof tracing for kbprog - see kbtrace.h for what the trace contains and
 * how equations are named in it.
 *
 * The interesting part of this file is the derivation arithmetic.  A
 * derivation is a list of rewriting steps, each of them "apply equation p at
 * position i, left to right or right to left".  Knuth-Bendix produces a new
 * equation by rewriting one word two ways and then handing the two results
 * to insert(), which cancels common prefixes and suffixes, possibly swaps
 * the two sides, and moves trailing generators from one side to the other.
 * Each of those is a step that a rewriting proof cannot take directly, so
 * this file re-expresses them in terms of the g*inv(g) = 1 equations:
 * cancelling a common prefix P, for instance, becomes "insert inv(P)*P in
 * front, rewrite as before, then cancel inv(P)*P again".
 */

#include "defs.h"
#include "fsa.h"
#include "rws.h"
#include "externals.h"
#include "kbtrace.h"

boolean kbtrace_on = FALSE;
boolean kbtrace_recording = FALSE;

static char kbtrace_name[1024];
static FILE *kbtrace_file = 0;
static int kbtrace_next_pid = 1;
static int *kbtrace_invpid = 0; /* invpid[g] is the pid of  g*inv(g) = 1  */
static int kbtrace_num_gens = 0;
static int kbtrace_gaps = 0; /* cancellations we could not justify */

/* ------------------------------------------------------------------ */
/* Derivations                                                        */
/* ------------------------------------------------------------------ */

typedef struct {
  int pid;
  int pos;
  int dir; /* 1 = lhs to rhs, -1 = rhs to lhs */
} kbt_step;

typedef struct {
  kbt_step *step;
  int len;
  int cap;
} kbt_chain;

static kbt_chain kbt_pend; /* the derivation being built */
static kbt_chain kbt_tmp;  /* scratch, for rebuilding kbt_pend */
static kbt_chain kbt_red[2];
static kbt_chain *kbt_rec = 0; /* slot the reduction routines write to */

static void kbt_reserve(kbt_chain *c, int n)
{
  if (c->len + n <= c->cap)
    return;
  if (c->cap == 0)
    c->cap = 64;
  while (c->cap < c->len + n)
    c->cap *= 2;
  c->step = (kbt_step *)realloc(c->step, sizeof(kbt_step) * c->cap);
  if (c->step == 0) {
    fprintf(stderr, "Malloc failed while extending a proof trace.\n");
    exit(2);
  }
}

static void kbt_push(kbt_chain *c, int pid, int pos, int dir)
{
  kbt_reserve(c, 1);
  c->step[c->len].pid = pid;
  c->step[c->len].pos = pos;
  c->step[c->len].dir = dir;
  c->len++;
  if (pid == 0)
    kbtrace_gaps++;
}

/* Append src to dst, adding off to every position, reversing the order and
 * the direction of each step if rev is true.
 */
static void kbt_append(kbt_chain *dst, kbt_chain *src, int off, boolean rev)
{
  int i;
  kbt_reserve(dst, src->len);
  if (rev)
    for (i = src->len - 1; i >= 0; i--)
      kbt_push(dst, src->step[i].pid, src->step[i].pos + off,
               -src->step[i].dir);
  else
    for (i = 0; i < src->len; i++)
      kbt_push(dst, src->step[i].pid, src->step[i].pos + off, src->step[i].dir);
}

static void kbt_chain_clear(kbt_chain *c)
{
  free(c->step);
  c->step = 0;
  c->len = c->cap = 0;
}

static void kbt_swapchains(kbt_chain *a, kbt_chain *b)
{
  kbt_chain t = *a;
  *a = *b;
  *b = t;
}

/* ------------------------------------------------------------------ */
/* What insert() did                                                  */
/* ------------------------------------------------------------------ */

/* A list of generators, one per cancellation insert() made.  The words
 * involved can be as long as maxreducelen, so these grow rather than being
 * given a fixed maximum.
 */
typedef struct {
  int *g;
  int len;
  int cap;
} kbt_gens;

static void kbt_gens_push(kbt_gens *v, int g)
{
  if (v->len == v->cap) {
    v->cap = v->cap ? 2 * v->cap : 64;
    v->g = (int *)realloc(v->g, sizeof(int) * v->cap);
    if (v->g == 0) {
      fprintf(stderr, "Malloc failed while extending a proof trace.\n");
      exit(2);
    }
  }
  v->g[v->len++] = g;
}

static void kbt_gens_clear(kbt_gens *v)
{
  free(v->g);
  v->g = 0;
  v->len = v->cap = 0;
}

static struct {
  kbt_gens pre;   /* common prefix, first generator first */
  kbt_gens suf;   /* common suffix, first generator first */
  int len1, len2; /* lengths of the two words once stripped */
  boolean swapped;
  kbt_gens xfer;    /* generators moved from the lhs to the rhs */
  kbt_gens xferlen; /* length of the lhs after each of those moves */
} kbt_ins;

void kbtrace_insert_begin(void)
{
  kbt_ins.pre.len = kbt_ins.suf.len = 0;
  kbt_ins.xfer.len = kbt_ins.xferlen.len = 0;
  kbt_ins.len1 = kbt_ins.len2 = 0;
  kbt_ins.swapped = FALSE;
}

void kbtrace_insert_prefix(int g)
{
  kbt_gens_push(&kbt_ins.pre, g);
}

/* insert() strips the common suffix back to front, so these arrive in the
 * order last generator first; kbtrace_insert_stripped puts them straight.
 */
void kbtrace_insert_suffix(int g)
{
  kbt_gens_push(&kbt_ins.suf, g);
}

void kbtrace_insert_stripped(int len1, int len2)
{
  int i, j, t;
  for (i = 0, j = kbt_ins.suf.len - 1; i < j; i++, j--) {
    t = kbt_ins.suf.g[i];
    kbt_ins.suf.g[i] = kbt_ins.suf.g[j];
    kbt_ins.suf.g[j] = t;
  }
  kbt_ins.len1 = len1;
  kbt_ins.len2 = len2;
}

void kbtrace_insert_swap(void)
{
  kbt_ins.swapped = TRUE;
}

void kbtrace_insert_transfer(int g, int newlen1)
{
  kbt_gens_push(&kbt_ins.xfer, g);
  kbt_gens_push(&kbt_ins.xferlen, newlen1);
}

/* The pid of the equation  g*inv(g) = 1, which is what a cancellation of g
 * against inv(g) has to cite.  0 if there is no such equation, which leaves
 * a hole in the proof; kbt_push counts those.
 */
static int kbt_inveqn(int g)
{
  if (kbtrace_invpid == 0 || g <= 0 || g > kbtrace_num_gens)
    return 0;
  return kbtrace_invpid[g];
}

/* Turn the derivation of  w1 = w2  into a derivation of  lhs = rhs, where
 * insert() produced lhs and rhs from w1 and w2.
 */
static void kbt_apply_insert(rewriting_system *rwsptr)
{
  int i, g, k, p = kbt_ins.pre.len, s = kbt_ins.suf.len;
  int *inv = rwsptr->inv_of;

  /* A common prefix P = g(1)...g(p) was cancelled, turning  P*u = P*v  into
   * u = v.  Put it back: insert inv(g(p))...inv(g(1))*P in front of u, one
   * inv(g(i))*g(i) at a time from the outside in, rewrite u to v underneath
   * it, then cancel the same pairs again.
   */
  if (p > 0) {
    kbt_tmp.len = 0;
    for (i = 0; i < p; i++) {
      g = kbt_ins.pre.g[p - 1 - i];
      k = inv[g];
      kbt_push(&kbt_tmp, kbt_inveqn(k), i, -1);
    }
    kbt_append(&kbt_tmp, &kbt_pend, p, FALSE);
    for (i = 0; i < p; i++) {
      g = kbt_ins.pre.g[i];
      k = inv[g];
      kbt_push(&kbt_tmp, kbt_inveqn(k), p - 1 - i, 1);
    }
    kbt_swapchains(&kbt_pend, &kbt_tmp);
  }

  /* Same again for a cancelled common suffix S = s(1)...s(s), this time
   * appending S*inv(S) at the end.
   */
  if (s > 0) {
    kbt_tmp.len = 0;
    for (i = 0; i < s; i++)
      kbt_push(&kbt_tmp, kbt_inveqn(kbt_ins.suf.g[i]), kbt_ins.len1 + i, -1);
    kbt_append(&kbt_tmp, &kbt_pend, 0, FALSE);
    for (i = s - 1; i >= 0; i--)
      kbt_push(&kbt_tmp, kbt_inveqn(kbt_ins.suf.g[i]), kbt_ins.len2 + i, 1);
    kbt_swapchains(&kbt_pend, &kbt_tmp);
  }

  /* insert() puts the larger word on the left, so the derivation may need
   * to run the other way.
   */
  if (kbt_ins.swapped) {
    kbt_tmp.len = 0;
    kbt_append(&kbt_tmp, &kbt_pend, 0, TRUE);
    kbt_swapchains(&kbt_pend, &kbt_tmp);
  }

  /* Under shortlex a trailing generator g of the lhs is moved to the rhs as
   * inv(g).  A derivation of  t*g = u  becomes one of  t = u*inv(g)  by
   * appending g*inv(g) to t first.
   */
  for (i = 0; i < kbt_ins.xfer.len; i++) {
    kbt_tmp.len = 0;
    kbt_push(&kbt_tmp, kbt_inveqn(kbt_ins.xfer.g[i]), kbt_ins.xferlen.g[i], -1);
    kbt_append(&kbt_tmp, &kbt_pend, 0, FALSE);
    kbt_swapchains(&kbt_pend, &kbt_tmp);
  }
}

/* ------------------------------------------------------------------ */
/* Writing the trace                                                  */
/* ------------------------------------------------------------------ */

static void kbt_putword(gen *w)
{
  if (w == 0 || *w == 0) {
    fputc('.', kbtrace_file);
    return;
  }
  fprintf(kbtrace_file, "%d", (int)*w);
  while (*(++w))
    fprintf(kbtrace_file, ",%d", (int)*w);
}

static int kbt_emit(const char *origin, gen *lhs, gen *rhs, kbt_chain *ch)
{
  int i, pid = kbtrace_next_pid++;
  fprintf(kbtrace_file, "E %d ", pid);
  kbt_putword(lhs);
  fputc(' ', kbtrace_file);
  kbt_putword(rhs);
  fprintf(kbtrace_file, " %s :", origin);
  if (ch)
    for (i = 0; i < ch->len; i++)
      fprintf(kbtrace_file, " %d@%d%c", ch->step[i].pid, ch->step[i].pos,
              ch->step[i].dir > 0 ? '>' : '<');
  fputc('\n', kbtrace_file);
  return pid;
}

/* ------------------------------------------------------------------ */
/* Entry points                                                       */
/* ------------------------------------------------------------------ */

void kbtrace_setfile(const char *filename)
{
  if (filename == 0) {
    kbtrace_name[0] = '\0';
    return;
  }
  if (strlen(filename) >= sizeof(kbtrace_name)) {
    fprintf(stderr, "Trace file name is too long.\n");
    exit(1);
  }
  strcpy(kbtrace_name, filename);
}

static boolean kbtrace_wanted(void)
{
  return kbtrace_name[0] != '\0';
}

void kbtrace_start(rewriting_system *rwsptr)
{
  int i;

  if (!kbtrace_wanted() || kbtrace_file)
    return;
  if (rwsptr->cosets) {
    fprintf(stderr, "Proof tracing is not supported for coset systems.\n");
    exit(1);
  }
  if ((kbtrace_file = fopen(kbtrace_name, "w")) == 0) {
    fprintf(stderr, "Error: cannot open trace file %s\n", kbtrace_name);
    exit(1);
  }
  kbtrace_on = TRUE;
  kbtrace_num_gens = rwsptr->num_gens;
  tmalloc(kbtrace_invpid, int, rwsptr->num_gens + 1);
  for (i = 0; i <= rwsptr->num_gens; i++)
    kbtrace_invpid[i] = 0;

  fprintf(kbtrace_file, "#KBTRACE 1\n");
  fprintf(kbtrace_file, "#ordering %d\n", (int)rwsptr->ordering);
  /* On a resumed run the equations read in are the previous run's output,
   * not the presentation's, so the trace can only take them as given.
   */
  fprintf(kbtrace_file, "#resumed %d\n", rwsptr->resume ? 1 : 0);
  fprintf(kbtrace_file, "#gens %d", rwsptr->num_gens);
  for (i = 1; i <= rwsptr->num_gens; i++)
    fprintf(kbtrace_file, " %s", rwsptr->gen_name[i]);
  fputc('\n', kbtrace_file);
  fprintf(kbtrace_file, "#inverses %d", rwsptr->num_gens);
  for (i = 1; i <= rwsptr->num_gens; i++)
    fprintf(kbtrace_file, " %d", rwsptr->inv_of ? rwsptr->inv_of[i] : 0);
  fputc('\n', kbtrace_file);

  /* The g*inv(g) = 1 equations initialise_eqns has just made are axioms. */
  for (i = 1; i <= rwsptr->num_eqns; i++) {
    rwsptr->eqns[i].pid =
        kbt_emit("axiom", rwsptr->eqns[i].lhs, rwsptr->eqns[i].rhs, 0);
    if (genstrlen(rwsptr->eqns[i].lhs) == 2 && *rwsptr->eqns[i].rhs == 0)
      kbtrace_invpid[(int)rwsptr->eqns[i].lhs[0]] = rwsptr->eqns[i].pid;
  }
}

void kbtrace_close(rewriting_system *rwsptr)
{
  int i;
  if (!kbtrace_on)
    return;
  fprintf(kbtrace_file, "#confluent %d\n", rwsptr->confluent ? 1 : 0);
  fprintf(kbtrace_file, "#lostinfo %d\n", rwsptr->lostinfo ? 1 : 0);
  fprintf(kbtrace_file, "F %d", rwsptr->num_eqns);
  for (i = 1; i <= rwsptr->num_eqns; i++)
    fprintf(kbtrace_file, " %d", rwsptr->eqns[i].pid);
  fputc('\n', kbtrace_file);
  fclose(kbtrace_file);
  kbtrace_file = 0;
  kbtrace_on = FALSE;
  kbtrace_recording = FALSE;
  kbt_rec = 0;
  tfree(kbtrace_invpid);
  kbt_chain_clear(&kbt_pend);
  kbt_chain_clear(&kbt_tmp);
  kbt_chain_clear(kbt_red);
  kbt_chain_clear(kbt_red + 1);
  kbt_gens_clear(&kbt_ins.pre);
  kbt_gens_clear(&kbt_ins.suf);
  kbt_gens_clear(&kbt_ins.xfer);
  kbt_gens_clear(&kbt_ins.xferlen);
  if (kbtrace_gaps > 0)
    fprintf(stderr,
            "#Warning: %d step(s) of the trace could not be "
            "justified; the proof will be incomplete.\n",
            kbtrace_gaps);
}

int kbtrace_axiom(gen *lhs, gen *rhs)
{
  return kbt_emit("axiom", lhs, rhs, 0);
}

void kbtrace_red_begin(int slot)
{
  kbt_rec = kbt_red + slot;
  kbt_rec->len = 0;
  kbtrace_recording = TRUE;
}

void kbtrace_red_end(void)
{
  kbt_rec = 0;
  kbtrace_recording = FALSE;
}

void kbtrace_rewrite(int pid, int pos)
{
  if (kbt_rec)
    kbt_push(kbt_rec, pid, pos, 1);
}

void kbtrace_begin(void)
{
  kbt_pend.len = 0;
}

void kbtrace_step(rewriting_system *rwsptr, int relno, int pos, int dir)
{
  kbt_push(&kbt_pend, rwsptr->eqns[relno].pid, pos, dir);
}

void kbtrace_step_pid(int pid, int pos, int dir)
{
  kbt_push(&kbt_pend, pid, pos, dir);
}

void kbtrace_add_red(int slot, boolean rev)
{
  kbt_append(&kbt_pend, kbt_red + slot, 0, rev);
}

int kbtrace_new_eqn(rewriting_system *rwsptr, const char *origin, gen *lhs,
                    gen *rhs)
{
  kbt_apply_insert(rwsptr);
  return kbt_emit(origin, lhs, rhs, &kbt_pend);
}
