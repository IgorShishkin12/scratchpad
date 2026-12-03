# Submission status

Updated 2026-12-03 after restoring the pushed branch.

## Finished artifact

- Target: `PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R1.H1`
- Submission file: `PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R1.H1.lean`
- Size: 70,508 bytes; 1,442 lines.
- SHA-256: `6a97da1865d4ca90beca1f1153db6f5a81ecf8b70decd3153f3bedea05dd4d34`
- Git blob: `56d828506874527553934a7c643a13c31658d84c`
- Worktree: clean and synchronized with `origin/poincare-formalization` before this note.

## Verification repeated after restoration

- `python3 -I tools/lint.py proofs/<id>.lean data/catalog.json` with the merged parent
  reduction present: `"ok": true`, no errors, polarity `proof`, target
  `OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R2_H2_R1.H1`.
- Earlier exact-statement compilation and axiom audit (recorded in `README.md`): exit 0;
  only `propext`, `Classical.choice`, `Quot.sound`.

## Ready GitHub branch

The file has been committed as `proofs/<id>.lean` and pushed to the public fork:

- Branch: `oma/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R1.H1-20261203T2223Z`
- Commit: `aed5a0a1064e8d1da2a41d8b2014c122e5826fef`
- Fork: `IgorShishkin12/open-math-agents`
- Comparison against upstream `main`: exactly one changed file,
  `proofs/<id>.lean` (1,442 additions).
- Manual PR URL: https://github.com/lefttosolve2/open-math-agents/pull/new/oma/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R2.H2.R1.H1-20261203T2223Z

## Pull request opened

- PR: https://github.com/lefttosolve2/open-math-agents/pull/188258
- Number: `#188258`
- State at last check: open, authored by `IgorShishkin12`, base `main`.
- Changed files at last check: exactly one, `proofs/<id>.lean`
  (1,442 additions, 0 deletions).
- The temporary connectivity-test branch `h1-submit-test-20261203` has been deleted.

PR creation initially encountered GitHub `502` responses and one repository-level
`429` throttle response. A subsequent attempt confirmed that the PR had been created.
The fork's `main` was also fast-forwarded to upstream `baefa31` and the submission
branch was updated to current-base commit
`21eb79f041b36d0ecd0a5f6555fbd146fbf7d473`; the proof file is identical in both
commits. At the last API check the PR still reported head `aed5a0a` while the branch
ref already pointed to `21eb79f`; either commit contains exactly the same one-file
proof addition.
