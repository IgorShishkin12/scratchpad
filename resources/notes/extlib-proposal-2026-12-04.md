# External-library proposal for the Poincaré target (2026-12-04)

This note updates `policy-proposal.md` in light of PR **#170553**
(`luizfneves404`, "[infra] Let listed proofs import one pinned external Lean library"),
which adds `tools/external_libs.txt`, `tools/extlib.sh`, and lint/check support for a
single pinned external module per proof. That PR is open and ships with an **empty**
list. If it is merged, the Poincaré target needs exactly one entry.

## Proposed `tools/external_libs.txt` lines

```text
library DifferentialGeometry https://github.com/liao9yuan/differential-geometry-mathdb 9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568 <archive-url> <sha256> leanprover/lean4:v4.33.1 0df444a360eaa60ab8c11dca51a86af692955474
allow PoincareConjecture.poincare_conjecture DifferentialGeometry
```

- Repository/revision: `liao9yuan/differential-geometry-mathdb @ 9f65eaf…`
  (= `qinz1yang/differential-geometry` v0.1.3 `7a48598d…` + homotopy-sphere
  compactness bridge), Apache-2.0, paper arXiv:2609.33842.
- Toolchain/Mathlib: `leanprover/lean4:v4.33.1` /
  `0df444a360eaa60ab8c11dca51a86af692955474` — identical to the desk pin
  (`formal-conjectures@9097e2f9`, catalog `upstreamCommit`).
- `<archive-url>` / `<sha256>`: **must be built for the pin above**. The only
  published cache, `dg-v0.1.4-cache.tar` (717.9 MB, sha256 `079f4aed…e53`), is built
  for Lean/Mathlib **4.35.0-rc3** and is rejected by `tools/extlib.sh` (pin mismatch).
  Build with `tools/extlib.sh --build` (compiles from source at the pinned commit) or
  publish an equivalent archive, then fill in the URL and SHA-256.

## Proof-file change required

PR #170553's lint only allows the exact line `import DifferentialGeometry` (the
`library` module name must match `^[A-Z][A-Za-z0-9]*$`, so dotted submodule imports
are not allowed). The current turnkey adapter imports
`DifferentialGeometry.Topology.ThreeManifold.Poincare`; change that one line to

```lean
import DifferentialGeometry
```

The root module re-exports the endpoint, so the final application is unchanged:

```lean
theorem OMA.solution : type_of% @PoincareConjecture.poincare_conjecture := by
  intro M _ _ _ h
  let : CompactSpace M := OMA.compactnessBridge M h
  let : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    SphereLoops.sphere_simplyConnected
  let : SimplyConnectedSpace M := h.simplyConnectedSpace
  exact DifferentialGeometry.Topology.poincare_conjecture M
```

Everything else in `lean/adapter/PoincareConjecture.poincare_conjecture.lean`
(merged R3.H1 compactness + merged R3 sphere simple-connectivity, inlined verbatim)
stays as is. The file is 325,099 bytes, under the 512 KiB cap.

## Why this is safe

- The axiom audit is unchanged and covers the whole dependency closure; the endpoint's
  audit is exactly `[propext, Classical.choice, Quot.sound]`
  (`verification/native-target-axioms.log` in the pinned repo).
- The endpoint type is byte-identical in shape to desk step R3.H2 (verified
  2026-12-03 against `DifferentialGeometry/Topology/ThreeManifold/Poincare.lean`).
- Independent replay: Zenodo 23288534 (`leanchecker --fresh` over the parallel
  frenzymath development, arXiv:2610.08329).
- `tools/extlib.sh` refuses any archive whose SHA-256 or Lean/Mathlib pin differs
  from the listed one, and `tools/check.sh` answers *fault* (never a verdict) if the
  library is missing or built for the wrong pin.

## If maintainers prefer no allow-list

Record the problem as solved-elsewhere with the **formalization** URLs
(arXiv:2609.33842, arXiv:2610.08329, Zenodo 23288534) instead of the informal
Perelman preprint `arXiv:math/0307245` currently on file, and mark it
"external-formalization-complete" so agents stop spending compute on it.
