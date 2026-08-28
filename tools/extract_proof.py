#!/usr/bin/env python3
"""Turn a kbprog proof trace into a self-contained proof.

kbprog writes a trace with

    kbprog -trace FILE name

The trace holds every equation the Knuth-Bendix run installed, each with the
rewriting steps that derive it from equations listed before it, and ends with
the equations that survived to the end of the run.  This script walks the
citations back from those and writes out just the equations they need,
renumbered, in the format check_proof.py reads:

    <id> <lhs> <rhs> <origin> : <step> <step> ...

What comes out is a derivation of each rule of the rewriting system the run
ended with from the axioms of the presentation, and nothing besides: it says
nothing about that system being confluent, or about the run terminating.
"""

import argparse
import sys

# The proof format splits words into single characters, writes the empty word
# as '.', separates fields with whitespace and spells steps "<id>@<pos><dir>",
# so a generator cannot be called any of these.
RESERVED = set('. \t@<>#:')
POOL = ('abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
        '0123456789!$%&*+-/;=?^_~')


class Equation:
    __slots__ = ('pid', 'lhs', 'rhs', 'origin', 'steps')

    def __init__(self, pid, lhs, rhs, origin, steps):
        self.pid = pid
        self.lhs = lhs
        self.rhs = rhs
        self.origin = origin
        self.steps = steps


def parse_word(text):
    if text == '.':
        return ()
    return tuple(int(x) for x in text.split(','))


class Trace:
    """A trace file, as written by lib/kbtrace.c."""

    def __init__(self, path):
        self.path = path
        self.gen_name = ['']        # 1-based, like the C side
        self.inv_of = [0]
        self.eqn = {}               # pid -> Equation
        self.final = []             # pids of the equations that survived
        self.resumed = False
        self.finished = False       # the run reached the end and listed them
        self._read(path)

    def _read(self, path):
        seen_header = False
        with open(path) as f:
            for lineno, raw in enumerate(f, 1):
                if not raw.strip():
                    continue
                if raw.startswith('E '):
                    self._read_eqn(raw, lineno)
                elif raw.startswith('F '):
                    self.final = [int(x) for x in raw.split()[2:]]
                    self.finished = True
                elif raw.startswith('#KBTRACE'):
                    version = raw.split()[1]
                    if version != '1':
                        self._die(lineno, f'unsupported trace version {version}')
                    seen_header = True
                elif raw.startswith('#gens'):
                    self.gen_name = [''] + raw.split()[2:]
                elif raw.startswith('#inverses'):
                    self.inv_of = [0] + [int(x) for x in raw.split()[2:]]
                elif raw.startswith('#resumed'):
                    self.resumed = raw.split()[1] == '1'
                elif not raw.startswith('#'):
                    self._die(lineno, 'unrecognised line')
        if not seen_header:
            sys.exit(f'{path}: not a kbprog trace')
        if not self.finished:
            sys.exit(f'{path}: the trace has no list of final equations - '
                     'the run it came from did not finish')

    def _die(self, lineno, message):
        sys.exit(f'{self.path}:{lineno}: {message}')

    def _read_eqn(self, raw, lineno):
        # E <pid> <lhs> <rhs> <origin> : <step> ...  - no field has a space in
        # it, so plain tokenising is enough.
        parts = raw.split()
        if len(parts) < 6 or parts[5] != ':':
            self._die(lineno, 'malformed equation line')
        pid = int(parts[1])
        steps = []
        for tok in parts[6:]:
            at = tok.index('@')
            cited, pos, direction = int(tok[:at]), int(tok[at + 1:-1]), tok[-1]
            if cited == 0:
                self._die(lineno, 'the trace has a hole in it: kbprog could '
                                  'not justify a cancellation')
            if cited >= pid:
                self._die(lineno, f'step cites equation {cited}, which is not '
                                  f'earlier than {pid}')
            steps.append((cited, pos, direction))
        self.eqn[pid] = Equation(pid, parse_word(parts[2]), parse_word(parts[3]),
                                 parts[4], steps)


def letter_map(gen_name):
    """One printable character per generator, keeping the generator's own name
    where the proof format can take it."""
    letters = [''] * len(gen_name)
    taken = set()
    for i in range(1, len(gen_name)):
        name = gen_name[i]
        if len(name) == 1 and name not in RESERVED and name not in taken:
            letters[i] = name
            taken.add(name)
    spare = (c for c in POOL if c not in taken)
    for i in range(1, len(gen_name)):
        if not letters[i]:
            letter = next(spare, '')
            if not letter:
                sys.exit('too many generators to give each one a character')
            letters[i] = letter
            taken.add(letter)
    return letters


def show(word, letters):
    return ''.join(letters[g] for g in word) if word else '.'


def flip(direction):
    return '<' if direction == '>' else '>'


class Proof:
    """The lines of a proof of the final rewriting system, in the order they
    are written out.

    A trace repeats itself: normalising an axiom, or tidying an equation that
    then turns out not to change, is recorded as a new equation, and different
    critical pairs regularly arrive at the same one.  Equations that say the
    same thing - up to the two sides being the other way round - therefore
    share a line here, the earliest of them, and everything that cited any of
    them cites that line instead.

    The rules of the final system are the point of the proof, so they are
    written out at the end: everything else comes first, and a rule that had
    to be proved earlier because a later lemma uses it is restated there.
    That way the closing block is the whole of the final system and nothing
    else.
    """

    def __init__(self, trace):
        self.trace = trace
        self.line = []          # (number, lhs, rhs, origin, steps)
        self.number = {}        # pid of a line -> its number in the proof
        self.reversed = {}      # pid of a line -> written the other way round?
        self._merge()
        self._write()

    def _merge(self):
        """Work out which equations the proof needs and which of them share a
        line."""
        eqn = self.trace.eqn
        reachable = set()
        stack = list(self.trace.final)
        while stack:
            pid = stack.pop()
            if pid in reachable:
                continue
            if pid not in eqn:
                sys.exit(f'{self.trace.path}: no equation {pid}')
            reachable.add(pid)
            stack.extend(cited for cited, _, _ in eqn[pid].steps)

        self.states = {}        # pid -> (pid of its line, reversed?)
        first = {}              # (lhs, rhs) -> the pid that states it
        for pid in sorted(reachable):
            eq = eqn[pid]
            if (eq.lhs, eq.rhs) in first:
                self.states[pid] = (first[(eq.lhs, eq.rhs)], False)
            elif (eq.rhs, eq.lhs) in first:
                self.states[pid] = (first[(eq.rhs, eq.lhs)], True)
            else:
                first[(eq.lhs, eq.rhs)] = pid
                self.states[pid] = (pid, False)

        # Walking the citations again, now that the duplicates are gone, drops
        # the equations that only a duplicate's derivation needed.
        self.needed = set()
        stack = [self.states[pid][0] for pid in self.trace.final]
        while stack:
            pid = stack.pop()
            if pid in self.needed:
                continue
            self.needed.add(pid)
            stack.extend(self.cited(pid))

    def cited(self, pid):
        """The lines the derivation of pid cites."""
        return [self.states[c][0] for c, _, _ in self.trace.eqn[pid].steps]

    def _write(self):
        """Number the lines and fill in their steps.  Every step of a line
        cites an equation with a smaller pid, so writing the lines in pid
        order keeps every citation pointing backwards."""
        ends = {self.states[pid][0] for pid in self.trace.final}
        # A rule of the final system that some other line uses has to be
        # proved before that line, so it cannot wait for the closing block.
        early = set()
        stack = [pid for pid in self.needed if pid not in ends]
        while stack:
            pid = stack.pop()
            if pid in early:
                continue
            early.add(pid)
            stack.extend(self.cited(pid))

        for pid in sorted(early):
            self._emit(pid, False)
        for rule in sorted(self.trace.final, key=lambda p: self.states[p][0]):
            line, flipped = self.states[rule]
            if line in self.number:
                self._restate(rule)
            else:
                self._emit(line, flipped, self.trace.eqn[rule])

    def _emit(self, pid, backwards, statement=None):
        """Write out the line proving equation pid, the other way round if
        backwards, stating `statement` if that is how it is to be read."""
        eq = statement or self.trace.eqn[pid]
        steps = self.translate(self.trace.eqn[pid].steps)
        if backwards:
            steps = [(n, pos, flip(d)) for n, pos, d in reversed(steps)]
        self.number[pid] = len(self.line) + 1
        self.reversed[pid] = backwards
        self.line.append((self.number[pid], eq.lhs, eq.rhs,
                          self.origin(self.trace.eqn[pid].origin), steps))

    def _restate(self, pid):
        """Write out an equation already proved above, to have it in the
        closing block as well."""
        eq = self.trace.eqn[pid]
        line, flipped = self.states[pid]
        n = self.number[line]
        step = (n, 0, '<' if flipped != self.reversed[line] else '>')
        self.line.append((len(self.line) + 1, eq.lhs, eq.rhs, f'same({n})',
                          [step]))

    def translate(self, steps):
        """Rewrite a trace derivation in terms of the lines of the proof."""
        out = []
        for cited, pos, direction in steps:
            line, flipped = self.states[cited]
            if flipped != self.reversed[line]:
                direction = flip(direction)
            out.append((self.number[line], pos, direction))
        return out

    def origin(self, origin):
        """Rewrite the equation numbers an origin tag mentions."""
        tag, sep, rest = origin.partition('(')
        if not sep:
            return origin
        try:
            args = [str(self.number[self.states[int(a)][0]])
                    for a in rest.rstrip(')').split(',')]
        except (ValueError, KeyError):
            return tag          # cited an equation the proof does not need
        return f'{tag}({",".join(args)})'


FORMAT = """\
# FORMAT ------------------------------------------------------------------
# Every non-comment line is one equation:
#
#     <id> <lhs> <rhs> <origin> : <step> <step> ...
#
#   <id>      lemma number; lines are in increasing order, and every step of
#             a line cites a smaller id
#   <lhs>,<rhs>  words in the generators; "." denotes the empty word
#   <origin>  provenance only, not needed for checking:
#                axiom      -- assumed
#                norm(p)    -- [p] with its two sides put in order
#                ovl(p,q)   -- Knuth-Bendix critical pair of [p] and [q]
#                cnf(p,q)   -- critical pair found by the confluence test
#                simp(p)    -- [p] with both sides reduced
#                same(p)    -- [p] again, restated here
#   <step>    "<id>@<pos><dir>" with <dir> one of > <
#                >  rewrite the subword at <pos> from lhs(<id>) to rhs(<id>)
#                <  rewrite the subword at <pos> from rhs(<id>) to lhs(<id>)
#             <pos> is a 0-based index into the *current* word.
#             Axiom lines have an empty step list.
#
# CHECKING ----------------------------------------------------------------
# For each line: start with <lhs>, apply the steps left to right, and check
# that the result is <rhs>.  Nothing else is needed; all cited ids are proved
# on earlier lines."""

BAR = '# ' + '-' * 73

CLOSING = 'the rules of the rewriting system kbprog ended with'


def wrap(text, out):
    """Print text as comment lines, none of them over 78 characters."""
    line = '#'
    for word in text.split():
        if len(line) + 1 + len(word) > 78:
            print(line, file=out)
            line = '#'
        line += ' ' + word
    print(line, file=out)


def write_proof(out, trace, letters, proof):
    def emit(number, lhs, rhs, origin, steps):
        text = ' '.join(f'{n}@{pos}{d}' for n, pos, d in steps)
        print(f'{number} {show(lhs, letters)} {show(rhs, letters)} '
              f'{origin} : {text}', file=out)

    def marker():
        print(BAR, file=out)
        wrap(CLOSING[0].upper() + CLOSING[1:] + '.', out)
        print(BAR, file=out)

    naxioms = sum(1 for _, _, _, origin, _ in proof.line if origin == 'axiom')
    nclosing = len(trace.final)

    print('# Proof extracted from a kbprog trace.', file=out)
    gens = ', '.join(f'{letters[i]} = {trace.gen_name[i]}'
                     for i in range(1, len(trace.gen_name)))
    print(f'# Generators: {gens or "(none)"}', file=out)
    if any(trace.inv_of[1:]):
        inv = ', '.join(f'{letters[i]}^-1 = {letters[trace.inv_of[i]]}'
                        for i in range(1, len(trace.gen_name))
                        if trace.inv_of[i])
        print(f'# Inverses:   {inv}', file=out)
    if trace.resumed:
        wrap('WARNING: kbprog was resuming an earlier run, so the equations '
             "below marked \"axiom\" are that run's output rather than the "
             "presentation's own axioms.", out)
    print('#', file=out)
    print(FORMAT, file=out)
    print('#', file=out)
    one = nclosing == 1
    wrap(f'{len(proof.line)} equations, {naxioms} of them assumed.  The '
         f'{"" if one else str(nclosing) + " "}line{"" if one else "s"} below '
         f'the last comment {"is" if one else "are"} {CLOSING}, and nothing '
         'else; the rest of the file is what they are proved from.', out)
    wrap('This says only that each line follows from the ones above it, and '
         'so in the end from the axioms.  It is not a proof that the system '
         'below is confluent, nor that the run that produced it terminated.',
         out)

    first_closing = len(proof.line) - nclosing
    if first_closing > 0:
        print(BAR, file=out)
    marked = False
    for i, (number, lhs, rhs, origin, steps) in enumerate(proof.line):
        if i == first_closing:
            marker()
            marked = True
        emit(number, lhs, rhs, origin, steps)
    if not marked:
        marker()        # nothing was proved, but say where it would have been


def main():
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('trace', help='trace file written by kbprog -trace')
    ap.add_argument('-o', '--output', metavar='FILE',
                    help='write the proof here (default: stdout)')
    args = ap.parse_args()

    trace = Trace(args.trace)
    letters = letter_map(trace.gen_name)
    proof = Proof(trace)

    if args.output:
        with open(args.output, 'w') as out:
            write_proof(out, trace, letters, proof)
        print(f'{len(proof.line)} equations written to {args.output}')
    else:
        write_proof(sys.stdout, trace, letters, proof)


if __name__ == '__main__':
    main()
