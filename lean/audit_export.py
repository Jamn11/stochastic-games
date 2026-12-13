"""Inspect a lean4export NDJSON stream without loading the expression DAG.

By default this prints which targets and axioms were actually exported.
With --negative-control the only output on stdout is a deliberately
ill-typed copy of the export for testing an external checker.
The input file and the Lean proofs are never changed.
"""
from pathlib import Path
from sys import stdin, stdout, stderr, argv
import hashlib
import json

if argv[1:] not in ([], ['--negative-control']):
    raise SystemExit('Usage: python3 audit_export.py [--negative-control] < export.ndjson')
negative = len(argv) == 2
log = stderr if negative else stdout
target_file = Path(__file__).with_name('targets.txt')
need = set(target_file.read_text().splitlines())
axioms = set()
seen = set()
names = {0: ''}
digest = hashlib.sha256()
changed = 0
for raw in stdin.buffer:
    digest.update(raw)
    if b'"in":' in raw:
        record = json.loads(raw)
        if 'in' in record:
            x = record.get('str', record.get('num'))
            part = str(x.get('str', x.get('i')))
            parent = names[x['pre']]
            names[record['in']] = parent + '.' + part if parent else part
    elif raw.startswith(b'{"thm":'):
        record = json.loads(raw)
        thm = record['thm']
        n = names[thm['name']]
        if n in need:
            if n in seen:
                raise SystemExit(f'Duplicate theorem {n}')
            seen.add(n)
            print(f'{n}   type {thm["type"]}   proof {thm["value"]}', file=log)
            if negative and n == 'PublicGame.existence':
                # Replace the proof by its proposition, which has type Prop.
                thm['value'] = thm['type']
                raw = (json.dumps(record, separators=(',', ':'))+'\n').encode()
                changed += 1
    elif raw.startswith(b'{"axiom":'):
        axioms.add(names[json.loads(raw)['axiom']['name']])
    elif raw.startswith(b'{"meta":'):
        print(raw.decode().strip(), file=log)
    if negative:
        stdout.buffer.write(raw)
if seen != need:
    raise SystemExit(f'Missing theorems {sorted(need - seen)}')
if axioms != {'propext', 'Classical.choice', 'Quot.sound'}:
    raise SystemExit(f'Unexpected axioms {sorted(axioms)}')
if negative and changed != 1:
    raise SystemExit(f'Changed {changed} theorems in negative control')
print(f'The input contains all {len(need)} requested theorems.', file=log)
print('Axioms', *sorted(axioms), file=log)
print('Input SHA-256', digest.hexdigest(), file=log)
if negative:
    print('Negative control replaces only the proof of PublicGame.existence by its type.', file=log)
