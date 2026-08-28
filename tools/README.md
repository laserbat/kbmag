# Proofs from a Knuth-Bendix run

`kbprog` normally tells you only *what* rewriting system it ended up with, not
*why* each rule holds.  With `-trace` it also writes down its reasoning, and
`extract_proof.py` turns that into a self-contained proof that `check_proof.py`
(or anything else) can check without knowing anything about Knuth-Bendix.

```
                 -trace                     extract_proof.py
   presentation --------> trace file  ---------------------->  proof
                kbprog                (prune, merge, renumber)
```

What the proof establishes is that each rule of the rewriting system the run
ended with follows from the axioms of the presentation.  That is all: it is
not a proof that the system is confluent, nor that the run had to terminate.

## Doing it

Paths below are from the root of the package; `<arch>` is whatever `configure`
called your architecture.

```sh
$ cd standalone/kb_data
$ ../../bin/<arch>/kbprog -trace /tmp/a4monoid.trace a4monoid
#System is confluent.
#Halting with 6 equations.

$ python3 ../../tools/extract_proof.py /tmp/a4monoid.trace -o /tmp/a4monoid.proof
6 equations written to /tmp/a4monoid.proof

$ python3 ../../tools/check_proof.py /tmp/a4monoid.proof
6 equations checked, all steps valid
assumed axioms:
    1 bb B axiom
    2 BaB aba axiom
last line: [6] Bababa = ababaB
```

Without `-o` the proof goes to standard output.  A run that did not finish
leaves no list of surviving equations in its trace, and there is then nothing
to prove; `extract_proof.py` says so and stops.

## The proof format

One equation per line, exactly what `check_proof.py` reads:

```
<id> <lhs> <rhs> <origin> : <step> <step> ...
```

Ids increase down the file and every step cites a smaller id, so a proof can be
checked in one pass.  A step `k@p>` requires the current word to have `lhs(k)`
at position `p` and replaces it by `rhs(k)`; `k@p<` goes the other way.  Start
each line at its `<lhs>`, apply its steps left to right, and you must arrive at
its `<rhs>`.  `.` is the empty word.  Lines whose origin is `axiom` are the
assumptions: they have no steps and are what everything else rests on.

`<origin>` is provenance only — nothing needs it to check the proof:

| origin | meaning |
| --- | --- |
| `axiom` | assumed: a relation of the presentation, or `g*inv(g) = 1` |
| `norm(p)` | `[p]` with its two sides put in the right order |
| `ovl(p,q)` | Knuth-Bendix critical pair of `[p]` and `[q]` |
| `cnf(p,q)` | critical pair found by the fast confluence test |
| `simp(p)` | `[p]` with both sides reduced during a tidy-up |
| `same(p)` | `[p]` again, restated to complete the closing block |

The file ends with a comment and then the closing block: the rules of the
final rewriting system, one line each and nothing else.  Everything above the
comment is what those lines are proved from.  A rule that some lemma above
needed has to be proved before that lemma, so its line in the closing block is
a `same(p)` restating it; the rest are proved where they stand.

Generators get one character each.  Where a generator's own name is a single
usable character it keeps it, so the proof reads in the presentation's own
letters; otherwise one is assigned and the header says which.

## What the trace holds

`standalone/lib/kbtrace.h` has the details.  The short version: every equation
the run ever installs gets a persistent id and a line of its own, with the
rewriting steps that derive it from equations written earlier.  The interesting
part is that Knuth-Bendix does things a rewriting proof cannot do directly —
`insert()` cancels common prefixes and suffixes, swaps the two sides, and moves
trailing generators across as inverses — so `kbtrace.c` re-expresses each of
those in terms of the `g*inv(g) = 1` equations.  Cancelling a common prefix `P`,
for instance, becomes "insert `inv(P)*P` in front, rewrite as before, cancel
`inv(P)*P` again".  That is why a proof for a group presentation cites the
inverse axioms so often.

`extract_proof.py` prunes that to what the final system actually needs.  A
trace repeats itself — normalising an axiom, or tidying an equation that then
turns out not to change, is recorded as a new equation, and different critical
pairs regularly arrive at the same one — so equations that say the same thing,
up to the two sides being the other way round, share a line in the proof.

## Limitations

* Coset systems (`kbprogcos`) are not traced; `kbprog -trace` refuses one.
* On a resumed run (`-r`, `-ro`) the equations read in are recorded as
  assumptions, since the run that produced them is not part of this trace.  The
  extracted proof says so in its header.
* Traces are large: they hold every equation the run passed through, not just
  the ones that survived, and `extract_proof.py` reads the whole trace into
  memory.
