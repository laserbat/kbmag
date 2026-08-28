#!/usr/bin/env python3
"""Standalone checker for a proof from extract_proof.py.  Reads nothing else."""
import sys, re

path = sys.argv[1]
STEP = re.compile(r'^(\d+)@(\d+)([<>])$')
eq   = {}                       # id -> (lhs, rhs)
lines = 0
last = None

for ln, raw in enumerate(open(path), 1):
    if raw.startswith('#') or not raw.strip():
        continue
    head, _, tail = raw.partition(' : ')
    ident, lhs, rhs, origin = head.split()
    ident = int(ident)
    lhs = '' if lhs == '.' else lhs
    rhs = '' if rhs == '.' else rhs
    assert ident not in eq, f'line {ln}: duplicate id {ident}'
    steps = tail.split()

    if origin == 'axiom':
        assert not steps, f'line {ln}: axiom with steps'
    else:
        w = lhs
        for s in steps:
            m = STEP.match(s);  assert m, f'line {ln}: bad step {s}'
            k, pos, d = int(m.group(1)), int(m.group(2)), m.group(3)
            assert k in eq, f'line {ln}: cites unproved [{k}]'
            src, dst = eq[k] if d == '>' else eq[k][::-1]
            assert w[pos:pos+len(src)] == src, \
                f'line {ln}: step {s}: {src!r} not at {pos} in {w!r}'
            w = w[:pos] + dst + w[pos+len(src):]
        assert w == rhs, f'line {ln}: derived {w!r}, claimed {rhs!r}'

    eq[ident] = (lhs, rhs)
    lines += 1
    last = (ident, lhs, rhs, origin)

axioms = [l for l in open(path) if ' axiom : ' in l]
print(f'{lines} equations checked, all steps valid')
print('assumed axioms:')
for a in axioms: print('   ', a.split(' : ')[0])
if last: print(f'last line: [{last[0]}] {last[1] or "1"} = {last[2] or "1"}')
