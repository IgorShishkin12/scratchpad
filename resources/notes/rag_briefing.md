# Question

Summarize the two independent Lean formalizations of the Poincare conjecture, their endpoints, toolchain pins, and verification status. Then state exactly what blocks the LeftToSolve desk from accepting them.

# Answer

**Two Independent Lean Formalizations of the Poincaré Conjecture**

| Aspect | LehengChen/PoincareConjecture (PoincareMT) | frenzymath/PoincareConjecture (PoincareLib) |
|--------|--------------------------------------------|---------------------------------------------|
| **Repo / Commit** | `LehengChen/PoincareConjecture @ 60de1a94` | `frenzymath/PoincareConjecture @ 62db01af` (mirror: `creelie/Poincar-conjecture-lean-verification-full-Julia-Shell-C-C-`, Zenodo 23288534) |
| **Package / Entry** | `PoincareMT` (root `PoincareMT.lean`); endpoints in `PoincareMT/Proofs/Main.lean` | `PoincareLib` (import `PoincareLib`); endpoints `PoincareMT.smoothPoincareSkeleton`, `PoincareMT.topologicalPoincareSkeleton` (wrappers `PoincareConjecture.*`) |
| **Size** | 27,240 `.lean` files, ~3.5M lines | 23,560 files, 3,061,741 lines |
| **Toolchain Pins** | **Lean v4.33.1 + Mathlib 0df444a360eaa60ab8c11dca51a86af692955474** | **Lean v4.33.1 + Mathlib 0df444a360eaa60ab8c11dca51a86af692955474** (identical to desk checker) |
| **Endpoints** | `PoincareMT.smoothPoincareSkeleton`, `PoincareMT.topologicalPoincareSkeleton` (via `comparator/` challenge+solution) | Same two endpoints; statements in `PoincareConjecture/Statement.lean`. `TopologicalPoincare` = desk step **R3.H2 plus an extra `[SecondCountableTopology M]` hypothesis** (derivable but not a one-liner in current Mathlib) |
| **Verification Status** | • Comparator (`comparator.json`) permits only `propext`, `Classical.choice`, `Quot.sound`; enables Nanoda kernel check<br>• Mathdb public audit log archived (`resources/notes/mathdb-native-target-axioms.log`)<br>• Desk precedent: merged R3.H1 compactness proof adapted from this lineage; desk-accepted proofs already incorporate PoincareMT-derived content under Apache-2.0 | • Independent replay: `creelie` ran `leanchecker --fresh` over the parallel frenzymath development (Zenodo 23288534)<br>• Statement comparator: qinz endpoint type **byte-identical in shape to desk step R3.H2** (verified locally 2026-12-03 against `DifferentialGeometry/Topology/ThreeManifold/Poincare.lean`)<br>• Axiom audit: exactly the three standard axioms (paper §3) |
| **License** | Apache-2.0 | Apache-2.0 |

---

**What Blocks the LeftToSolve Desk from Accepting Them**

1. **Lint rule violation** — `tools/lint.py` requires *all imports after the first to be `Mathlib.*`*. Both formalizations live in external packages (`PoincareMT`, `PoincareLib`), so any adapter importing them fails lint immediately ([resources/notes/formalization_landscape.md#5]).

2. **Single-file / 30-minute compilation budget** — The libraries are 17.5k–27k files (3–4.7M lines); a full build exceeds the desk’s time/memory limits. Pre-building oleans into the warm cache would be needed, but the desk’s current rules forbid it ([resources/notes/policy-proposal.md#3], [resources/notes/formalization_landscape.md#5]).

3. **Endpoints are not in Mathlib** — The desk’s target steps (R3.H2, R2.H2, R1.H3, R1.H4 and their leaves) *are* the external endpoints. Mathlib’s own `Geometry/Manifold/PoincareConjecture.lean` marks the identical statements as `proof_wanted` (sorry-backed), so depending on them trips the desk’s axiom audit exactly like a local `sorry` ([resources/notes/desk-analysis-2026-12-03.md#17]).

4. **No upstream rescue** — The formal-conjectures PR #8445 to cite the verified Lean proof is closed and unmerged; Mathlib master still carries the `proof_wanted` declarations ([resources/notes/desk-analysis-2026-12-03.md#17]).

**In short:** The desk’s *lint*, *single-file/30-minute*, and *axiom-audit* rules together make it impossible to import or inline either external formalization, even though both are mathematics-complete, pinned to the desk’s exact toolchain, and independently verified.

# Retrieved sources

- resources/notes/policy-proposal.md#1 (bm25=43.71)
- resources/notes/policy-proposal.md#3 (bm25=42.42)
- resources/notes/desk-analysis-2026-12-03.md#21 (bm25=42.13)
- resources/notes/frenzymath_readme.txt#0 (bm25=35.43)
- resources/notes/formalization_landscape.md#5 (bm25=34.78)
- resources/notes/adapter-verification.md#5 (bm25=34.64)
- resources/notes/desk-analysis-2026-12-03.md#9 (bm25=34.47)
- resources/notes/arena_contributions.md#2 (bm25=33.94)
- resources/notes/lehengchen_readme.txt#0 (bm25=33.70)
- resources/notes/desk-analysis-2026-12-03.md#17 (bm25=30.94)
