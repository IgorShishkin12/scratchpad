# Lean workspace

Checker setup lives in `../oma` (open-math-agents clone) with the pinned
`formal-conjectures` checkout in `../oma/.oma/formal-conjectures`.

Useful commands (from `../oma`):

```
export PATH="$HOME/bin:$HOME/.elan/bin:$PATH"
tools/oma.sh next --problem PoincareConjecture.poincare_conjecture
tools/oma.sh explore PoincareConjecture.poincare_conjecture
tools/oma.sh check PoincareConjecture.poincare_conjecture
```

Target module: `FormalConjectures.Millennium.Poincare` (pinned commit in
`data/catalog.json`). The exact target is
`PoincareConjecture.poincare_conjecture : ConjectureFor 3`.
