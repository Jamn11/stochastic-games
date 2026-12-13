"""Reproduce the two stand-alone Lean source files from the modular library.

Run python3 standalone.py --verify to compare. No Lean installation is needed
for this source comparison. Use standalone/check.sh to check the actual proofs.
"""
from pathlib import Path
import argparse
import re

root = Path(__file__).resolve().parent
here = root / 'lean'
dest = root / 'standalone'
imports = re.compile(r'^import[ \t]+([\w.]+)[ \t]*$', re.MULTILINE)
proofs = {
    'General': (
        ['GameTheory.Specification.General'],
        ['SG.Game.uniform', 'SG.Game.uniform_explicit', 'PublicGame.same_payoff',
         'PublicGame.uniform']),
    'Quitting': (
        ['GameTheory.Specification.Quitting', 'GameTheory.Specification.OneLive'],
        ['SG.Absorbing.uniform_single_safe', 'SG.Quitting.uniform', 'PublicGame.same_payoff',
         'PublicGame.OneLive.uniform', 'PublicGame.Quitting.uniform',
         'PublicGame.Quitting.immediate'])
}


def assemble(name, roots, theorems):
    visited = set()
    modules = {}
    mathlib = {}

    def visit(m):
        if m in visited:
            return
        visited.add(m)
        if m.startswith('Mathlib.'):
            mathlib[m] = True
            return
        if not m.startswith(('GameTheory.', 'FixedPointTheorems.')):
            raise ValueError(m)
        src = here / (m.replace('.', '/') + '.lean')
        content = src.read_text(encoding='utf8')
        for imported in imports.findall(content):
            visit(imported)
        body = imports.sub('', content).strip('\n')
        if not body.strip():
            return
        # Each project file leaves its noncomputable section open at EOF.
        # The vendored files close all their sections. An extra outer
        # section makes open directives local to the corresponding file.
        end = 'end\n' if re.search(r'^noncomputable section$', body, re.M) else ''
        modules[m] = f'/-! ## {m} -/\nsection\n' + body + '\n' + end + 'end\n'

    for r in roots:
        visit(r)
    if ('GameTheory.Quitting' in visited) != (name == 'Quitting'):
        raise ValueError('Wrong import tree')
    if ('GameTheory.Uniform' in visited) != (name == 'General'):
        raise ValueError('Wrong import tree')
    text = f'''/-
Uniform equilibrium payoffs in finite stochastic games.
{name} proof. Lean 4.19.0, mathlib v4.19.0.
Only mathlib is imported. For the target statements search for
GameTheory.Specification.Model and GameTheory.Specification.{name}.

The three FixedPointTheorems sections are adapted from
https://github.com/harfe/fixed-point-theorems-lean4
commit 11a9f041246d28374edae384241757f9a0cbd5e4.

'''
    text += (here / 'FixedPointTheorems/LICENSE').read_text(encoding='utf8') + '\n-/\n'
    text += '\n'.join('import ' + m for m in mathlib) + '\n\n'
    text += '\n'.join(modules.values()) + '\n/-! ## Results -/\n\n'
    text += ''.join('#check ' + n + '\n#print axioms ' + n + '\n' for n in theorems)
    print(name, len(modules), 'sections,', len(mathlib), 'mathlib imports,', len(text.splitlines()), 'lines')
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true', help='compare instead of writing')
    args = parser.parse_args()
    dest.mkdir(exist_ok=True)
    for name, (roots, theorems) in proofs.items():
        output = dest / (name + '.lean')
        source = assemble(name, roots, theorems)
        if args.verify:
            if source != output.read_text(encoding='utf8'):
                raise ValueError(f'Mismatch in {output.name}')
            print('Verified', output.name)
        else:
            output.write_text(source, encoding='utf8')


if __name__ == '__main__':
    main()
