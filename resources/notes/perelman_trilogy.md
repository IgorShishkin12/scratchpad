# Perelman's Ricci-flow proof: reading map

The corpus in `resources/papers` contains the primary sources:

- `perelman_entropy` — *The entropy formula for the Ricci flow and its
  geometric applications* (arXiv:math/0211159). Introduces the W-functional,
  reduced volume, noncollapsing, and the canonical neighborhood picture.
- `perelman_surgery` — *Ricci flow with surgery on three-manifolds*
  (arXiv:math/0303109). Defines Ricci flow with surgery, the a-priori estimates,
  and proves geometrization for the simply connected case.
- `perelman_extinction` — *Finite extinction time for the solutions to the
  Ricci flow on certain three-manifolds* (arXiv:math/0307245). Uses
  min-max/width arguments to show finite extinction, completing Poincaré.
- `kleiner_lott_notes` — Kleiner–Lott, *Notes on Perelman's papers*
  (arXiv:math/0605667), a detailed verification/exposition.
- `milnor_clay_problem` — Milnor's Clay problem description.
- `hatcher_3manifolds` — Hatcher, *Notes on Basic 3-Manifold Topology*
  (background: prime decomposition, sphere theorem, Haken manifolds).

Proof skeleton (Morgan–Tian / Kleiner–Lott):

1. Start with a closed simply connected 3-manifold, choose a normalized
   Riemannian metric.
2. Run Ricci flow; before the first singular time, either the manifold is
   covered by a neck or becomes extinct / has bounded curvature.
3. At a singular time, perform surgery on ε-horns (cut and cap), controlling
   the number of surgeries and the canonical-neighborhood parameters.
4. Iterate. Finite extinction (Perelman's third paper) rules out infinite
   surgery times accumulating.
5. If the original manifold were a homotopy sphere, the flow with surgery
   becomes extinct in finite time; a backward-in-time argument shows the
   original manifold is homeomorphic to S³.
