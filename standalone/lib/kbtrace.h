/* file kbtrace.h
 *
 * Proof tracing for kbprog.  When switched on (kbprog's "-trace file"
 * option) every equation the Knuth-Bendix run ever installs is written to
 * the trace file together with a derivation: a list of rewriting steps that
 * turns its left hand side into its right hand side, each step citing an
 * equation that was written out earlier.  The equations still present when
 * the run stops are listed at the end, so a proof of any of them can be
 * reconstructed by following the citations back to the axioms.
 *
 * Equations are identified in the trace by a persistent id, held in the
 * "pid" field of reduction_equation.  Unlike the index into rws.eqns, which
 * tidying up reuses, a pid names one particular pair of words for the whole
 * run.  Rewriting an equation during tidying therefore produces a new pid,
 * derived from the old one.
 *
 * The file is line based:
 *
 *   #KBTRACE 1                   the version of this format
 *   #ordering <n>                the word ordering, as in rws.ordering
 *   #resumed <0|1>               whether the run resumed an earlier one
 *   #gens <n> <name> ...         the generators, in order
 *   #inverses <n> <g> ...        inv_of for each generator, 0 for none
 *   E <pid> <lhs> <rhs> <origin> : <step> ...
 *   #confluent <0|1>
 *   #lostinfo <0|1>
 *   F <n> <pid> ...              the equations left at the end
 *
 * A word is a comma separated list of generator numbers, or "." for the
 * empty word.  A step is "<pid>@<pos><dir>": rewrite the subword at the
 * 0-based position <pos> using equation <pid>, from its left hand side to
 * its right hand side if <dir> is ">" and the other way round if it is "<".
 * Applying an E line's steps to its <lhs> in turn gives its <rhs>, and a
 * step always cites an equation written out earlier.  <origin> records where
 * the equation came from ("axiom", "ovl(p,q)" for a critical pair of p and
 * q, and so on) and is provenance only.
 *
 * Apart from kbtrace_setfile and kbtrace_start, which are what switch
 * tracing on, the entry points below are only called when kbtrace_on is
 * true.
 */

#ifndef KBMAG_KBTRACE_H
#define KBMAG_KBTRACE_H

#include "rws.h"

extern boolean kbtrace_on;
/* True only while a reduction is being recorded.  The word-reduction
 * routines test this before calling kbtrace_rewrite, so that tracing costs
 * one predictable branch per rewrite when it is switched off.
 */
extern boolean kbtrace_recording;

/* Set the trace file name - called during command-line parsing, before the
 * rewriting system exists.  Passing 0 switches tracing off again.
 */
void kbtrace_setfile(const char *filename);

/* Open the trace file and write its header.  Called once the generators,
 * the inverses and the initial g*inv(g) = 1 equations are in place.
 */
void kbtrace_start(rewriting_system *rwsptr);

/* Write the list of surviving equations and close the file. */
void kbtrace_close(rewriting_system *rwsptr);

/* Record an equation that is assumed rather than derived.  Returns its pid. */
int kbtrace_axiom(gen *lhs, gen *rhs);

/* Recording of the rewriting steps performed by a word reduction.  Slot is
 * 0 or 1, so that the two sides of a critical pair can be recorded
 * separately.  kbtrace_rewrite is called by the reduction routines.
 */
void kbtrace_red_begin(int slot);
void kbtrace_red_end(void);
void kbtrace_rewrite(int pid, int pos);

/* Building the derivation of the next equation.  kbtrace_begin starts an
 * empty derivation; kbtrace_step appends one rewriting step using equation
 * number relno of the rewriting system at position pos (dir is 1 to rewrite
 * lhs to rhs, -1 for the other way round); kbtrace_add_red appends the
 * steps recorded in a reduction slot, reversed if rev is true.
 */
void kbtrace_begin(void);
void kbtrace_step(rewriting_system *rwsptr, int relno, int pos, int dir);
void kbtrace_step_pid(int pid, int pos, int dir);
void kbtrace_add_red(int slot, boolean rev);

/* Write out the equation just built by insert() - lhs and rhs are the words
 * insert() produced, origin is a short tag naming where the equation came
 * from.  The derivation is the one accumulated by kbtrace_begin/step/add_red,
 * wrapped in whatever cancelling insert() did.  Returns the new pid.
 */
int kbtrace_new_eqn(rewriting_system *rwsptr, const char *origin, gen *lhs,
                    gen *rhs);

/* Called by insert(), to record the transformations it applies. */
void kbtrace_insert_begin(void);
void kbtrace_insert_prefix(int g);
void kbtrace_insert_suffix(int g);
void kbtrace_insert_stripped(int len1, int len2);
void kbtrace_insert_swap(void);
void kbtrace_insert_transfer(int g, int newlen1);

#endif
