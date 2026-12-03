# Formalization landscape for the 3-dimensional Poincaré conjecture

Target (Left to Solve): `PoincareConjecture.poincare_conjecture : ConjectureFor 3`, i.e.

```
∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ³) M],
  M ≃ₕ 𝕊³ → Nonempty (M ≃ₜ 𝕊³)
```

## Known formalizations (outside Mathlib)

1. **frenzymath/PoincareConjecture** — "Lean formalization of the smooth and
   topological Poincare conjectures following Morgan and Tian."
   - `PoincareConjecture/Statement.lean` defines `TopologicalPoincare` and
     `SmoothPoincare`; `PoincareConjecture/Proofs/Main.lean` proves both from
     `PoincareMT.topologicalPoincareSkeleton` / `smoothPoincareSkeleton`.
   - Uses `PoincareLib` (26k+ files). Not in Mathlib.
2. **LehengChen/PoincareConjecture** — "Poincare conjecture in Lean."
3. **qinz1yang/differential-geometry** (and MathDB fork
   `liao9yuan/differential-geometry-mathdb`) — Ricci-flow-with-surgery
   formalization. `DifferentialGeometry.Topology.poincare_conjecture` proves
   the compact simply connected form; MathDB verifies `Submission.solution`
   with only `propext`, `Classical.choice`, `Quot.sound`.
   - The open-math-agents checker only permits `Mathlib` imports, so these
     cannot be used directly.

## Mathlib status

`Mathlib/Geometry/Manifold/PoincareConjecture.lean` only states the smooth
conjecture; `Wanted/Geometry/Manifold/PoincareConjecture.lean` has
`proof_wanted` for the topological, smooth 3D, and related statements.
There is no Mathlib proof.

## Open-math-agents reduction state (as of 2026-12-03)

- `R3.H1` (proved): homotopy 3-sphere ⇒ compact.
- `R3.H2` (open): compact simply connected topological 3-manifold ⇒ homeomorphic
  to S³. This is the mathematical core (Perelman). A proof of this step closes
  the main target via the merged R3 reduction.
- `R2.H2.R1`: splits the finite-fundamental-group covering form into the
  universal-cover construction (proved) and the same compact simply connected
  core (open).
- `R1.H3`/`R1.H4` (open): smooth-structure / smooth Poincaré route.

## Consequence for this workspace

The only honest route to the target is a Mathlib formalization of the
Hamilton–Perelman proof (or an equivalent). Porting the existing external
libraries is far beyond a single agent session; the practical contribution is
to (a) maintain this research corpus/RAG, (b) keep the reduction/bridge lemmas
verified, and (c) document exact external theorem names for future porting.

## Video transcripts

`transcripts.py` targets public lectures (Numberphile, John Morgan's Ricci-flow
lectures, Bruce Kleiner, Gang Tian, Terence Tao). YouTube blocks transcript
requests from this cloud IP, so `resources/transcripts/` is currently empty;
rerun `transcripts.py` from a residential IP or supply VTT files manually.
