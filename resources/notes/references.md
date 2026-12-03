# References for the Poincaré conjecture formalization

## Primary sources (Perelman's trilogy)

1. G. Perelman, *The entropy formula for the Ricci flow and its geometric applications*,
   arXiv:math/0211159 (2002). `resources/papers/math_0211159.{pdf,txt}`
2. G. Perelman, *Ricci flow with surgery on three-manifolds*,
   arXiv:math/0303109 (2003). `resources/papers/math_0303109.{pdf,txt}`
3. G. Perelman, *Finite extinction time for the solutions to the Ricci flow on
   certain three-manifolds*, arXiv:math/0307245 (2003). `resources/papers/math_0307245.{pdf,txt}`

## Expositions and detailed proofs

4. B. Kleiner, J. Lott, *Notes on Perelman's papers*, arXiv:math/0605667.
   `resources/papers/math_0605667.{pdf,txt}` (216 pp.)
5. H.-D. Cao, X.-P. Zhu, *Hamilton–Perelman's proof of the Poincaré conjecture and
   the geometrization conjecture*, arXiv:math/0612069 (revised version of the AJM
   2006 article). `resources/papers/math_0612069.{pdf,txt}` (366 pp.)
6. J. Morgan, G. Tian, *Ricci Flow and the Poincaré Conjecture*,
   arXiv:math/0607607 / Clay Mathematical Monographs. `resources/papers/math_0607607.{pdf,txt}`
   (492 pp.)
7. J. Milnor, *The Poincaré Conjecture* (Clay Millennium Prize problem description),
   https://www.claymath.org/wp-content/uploads/2022/06/poincare.pdf.
   `resources/papers/milnor_poincare_clay.{pdf,txt}`

## Lecture notes and video

8. T. Tao, *285G: The Poincaré conjecture* (18 lecture notes, 2008),
   https://terrytao.wordpress.com/category/teaching/285g-poincare-conjecture/.
   Text in `resources/notes/tao/`; index in `resources/notes/tao_lecture_urls.txt`.
9. Numberphile, *The Poincaré Conjecture* (Katie Steckles, Jim Isenberg),
   https://www.youtube.com/watch?v=GItmC9lxeco. Transcript in
   `resources/transcripts/GItmC9lxeco.txt`.
10. Numberphile, *Ricci Flow* extra footage, https://www.youtube.com/watch?v=7eJleW0JcKg.
    Transcript in `resources/transcripts/7eJleW0JcKg.txt`.
11. *The Poincaré Conjecture* visual explanation, https://www.youtube.com/watch?v=PwRl5W-whTs.
    Transcript in `resources/transcripts/PwRl5W-whTs.txt`.

## Formalizations

12. `qinz1yang/differential-geometry` and `liao9yuan/differential-geometry-mathdb`
    (MathDB-verified). See `formalization_survey.md`.
13. `frenzymath/PoincareConjecture` / `LehengChen/PoincareConjecture` (PoincareLib,
    Morgan–Tian formalization). See `formalization_survey.md`.
14. Mathlib's statement file:
    `Mathlib/Geometry/Manifold/PoincareConjecture.lean` (all three 3-dimensional
    statements are still `proof_wanted`).
15. OMA target and reductions in `lean/oma/`.

## Background on the mathematics

* R. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential
  Geom. 17 (1982), 255–306.
* R. Hamilton, *The formation of singularities in the Ricci flow*, Surveys in
  Differential Geometry II (1995), 7–136.
* T. Colding, W. Minicozzi, *Estimates for the extinction time of the Ricci flow
  on certain 3-manifolds and a question of Perelman*, J. Amer. Math. Soc. 18 (2005).
* J. Morgan, F. Fong, *Ricci Flow and Geometrization of 3-Manifolds*,
  Clay Mathematics Monographs vol. 5 (2010).
* P. Topping, *Lectures on the Ricci Flow*, LMS Lecture Note Series 325 (2006).
* B. Chow, P. Lu, L. Ni, *Hamilton's Ricci Flow*, GSM 77, AMS (2006).
## Finite extinction and corrections

* T. H. Colding, W. P. Minicozzi II, *Estimates for the extinction time for the
  Ricci flow on certain 3-manifolds and a question of Perelman*,
  arXiv:math/0308090, J. Amer. Math. Soc. 18 (2005), 561–569.
  `resources/papers/math_0308090.{pdf,txt}` — least-area width estimate
  `d/dt W(g(t)) ≤ -4π + (3/4(t+C)) W(g(t))`, hence finite extinction for manifolds
  without aspherical summands.
* J. Morgan, G. Tian, *Correction to Section 19.2 of Ricci Flow and the Poincaré
  Conjecture*, arXiv:1512.00699. `resources/papers/1512.00699.{pdf,txt}` — corrects
  the total-curvature evolution bound for curve-shortening flow in an ambient
  Ricci flow; the finite-time extinction application is unaffected.

## Hamilton's original Ricci-flow paper

* R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential
  Geom. 17 (1982), 255–306. DOI 10.4310/jdg/1214436922. The publisher PDF is
  paywalled; a concise modern summary of the paper and Hamilton's program is in
  `resources/notes/fermatically_hamilton_program.txt` (from
  https://fermatically.com/poincare/beweis/01-hamiltons-programm/).
