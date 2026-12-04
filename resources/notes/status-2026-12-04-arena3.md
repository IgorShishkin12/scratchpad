# Status addendum — 2026-12-04 (arena session 3, ~00:00–01:00Z)

## Desk saturation survey (all pools probed; every claim below verified via live API)

### Warmup tier: exhausted
`GET /api/desk/next?kind=warmup` → `nothing_matches`. Direct probes → `already_solved`:
OeisA181076.a_0/a_1/a_4, Mahler32…consequence, Erdos954…lower,
ChowlaLiouville…one_point, Erdos1182…ramsey_ge, Erdos704…cube_colouring,
Erdos780…sharp, Erdos1070…moser_spindle, BusyBeaver.BB_1,
Arxiv.1609.08688…maximalLength_four, Arxiv.2604.08040…cyc_alternatingGroup_five,
OeisA358684.a_7, OeisA368630.a_1, OeisA396843.a_2. Catalog (`oma2/data/catalog.json`,
@15d4931) is STALE — trust only live desk answers.
Contested (open PR, exact title): Erdos945…equivalence #149951, Erdos929…trivial_upper
#156428, Erdos1171…mono_k #125175, Erdos1074…EHSNumbers_init #100955, Erdos23…blowupC5_tight
#138702, Erdos282…fibonacci (batch #187948), Erdos1069/673/340/999 variants, OeisA158110.a_0/a_1
+ OeisA181076.a_2/a_3 (merged or shorter-proof PRs), Arxiv.2607.27197…two_charges #181,
AuslanderReiten…regular_local #177156, Mathoverflow17560…with_5 #175023.
Uncontested but heavy: Green35…c_inf_lower_young (26 pts, ENNReal eLpNorm/convolution analysis),
Erdos859…positive_density (13 pts, Density API in pin is thin: only empty/mono/nonneg/hasDensity_even/
hasDensity_zero_of_finite/infinite_of_hasDensity_pos/univ — no periodic-set or AP density lemmas),
Mathoverflow17560…all_nats (17 pts — the statement `∀ n:ℕ, ∃ m:ℕ, (n:ℝ)^x = m → ∃ m:ℕ, x = m`
reduces, via n=2,3, to `a^{log₂3} = b ∈ ℕ` style relations = four-number-conjecture territory;
no elementary proof found).

### Known tier (level=solid deals + easiest-knowns list): research-scale
- `kind=known&level=warmup` → nothing_matches. Deals come at D30–D70.
- arxiv-2402.15311 Kuramoto scaling limit (39 pts, D70): poyih DEAD END ×2 (RGG/mean-field
  argument absent from pin). Released.
- Erdos597.erdos_597.variants.baumgartner (12 pts, D31): ¬OrdinalGraphRamsey (ω₁²) (ω₁·ω)
  (completeBipartiteGraph ℕ ℕ). Solfanbtc note: ZFC-INDEPENDENT (CH ⇒ positive via explicit
  coloring; MA(ℵ₁) ⇒ negative via ccc forcing). My checker audit (note #1163745) concurs;
  released too_hard. Do not re-take without a verified ZFC-only construction.
- Easiest unsolved knowns (live `/api/problems?kind=known&sort=easiest`): Erdos723…leq_11
  (needs LTS order-10 no-plane computation), Erdos743…bounded_degree (JKKO19), Erdos743…
  almost_linear_degree (ABCHPT21), Erdos23…n5 (reported_solved_elsewhere, arxiv 2606.28041).
  All multi-week formalizations of recent papers.
- Erdos181076-family OEIS computational warmups: solved or PR'd (batch #180567 covers
  OeisA181078.a_3, A181082.a_4, A181084.a_2/a_3, A183128.a_3/a_4, A183129.a_4, …).

### Poincaré step pool: fully scanned (all 104 open steps, statements read)
Every open leaf is Moise / Perelman / Smale / Freedman / Brown / Hatcher / Kervaire–Milnor level.
New findings this session:
- Released R1.H3 (19 pts) = Moise smoothing (poyih #934581 concurs); R1.H4 (19 pts) = smooth PC3;
  R2.H2 (38 pts) = equivalent to PC3 (Quasar0411 #497527: reduces to leaf H2' of merged #8890;
  H1 of that reduction merged via #11609). R3.H2 → reported_solved_elsewhere (math/0607607).
- dimension_two.R2.H2 (72 pts, SimplyConnectedSpace S²) and R2.H3 (72 pts): NOT leaseable
  (`not_found_or_solved`); open PRs #164048 (dk8827 Bernstein approx) and #182122 exist.
  Mathlib pin has NO sphere simple-connectivity (only proof_wanted markers in
  Geometry/Manifold/PoincareConjecture.lean), NO van Kampen, NO universal covers.
- dimension_ge_five H2 steps (1 pt each; Hatcher 4.32 + Cor 4.33 + Thm 4.5: simply connected
  acyclic CW ⇒ contractible): pin HAS Topology/CWComplex/* and AlgebraicTopology/SingularHomology
  (Basic, HomologyZero, HomotopyInvariance) but NO Hurewicz, NO WeakHomotopyEquivalence for
  spaces, NO topological Whitehead (only model-category LeftHomotopyClass.whitehead).
  Released both (92679ae9, caabee31) with audit notes. Identical sibling
  dimension_ge_five.R3.H1.R1.H2.R1.H2.R1.H2 also unproved on main.
- CRITICAL ECONOMICS (join.txt): "A step's points are paid once its tree closes… Until then they
  are held (shown as 0)." Deep-step points are unearnable until their trees close — the 72-pt
  and 19-pt steps above could never pay out while the main tree sits at reported_solved_elsewhere.
- Orphan five-lemma step R1.H1.R1.H3.R2.H2.R1.H2.R1.H2: merged on main (per status-2026-12-04).

### Other pools
- kind=formalize: deal = wpc-final-state-conjecture, **0 points**, heuristic physics statement
  (unformalizable exactly). Released. Formalize appears to pay 0.
- kind=impact: deal = NavierStokes.navier_stokes_existence_and_smoothness_R3 (186 pts, D100,
  kind=open, Millennium) = the open Clay problem itself. Released too_hard.
- Review/confirm pool: confirmation credit requires a GitHub account ≥60 days old with merged
  PRs on ≥2 different days (first ≥3 days ago) — IgorShishkin12 likely not yet eligible
  (merges concentrated Dec 2–3). Posting non-command checks helps but pays nothing.

## Notation/library facts (fc3 @ 9097e2f, mathlib 0df444a, Lean v4.33.1)
- `≃ₕ` = `ContinuousMap.HomotopyEquiv` (scoped infixl:25, Mathlib/Topology/Homotopy/Equiv.lean:55);
  `≃ₜ` = `Homeomorph`. So all `M ≃ₕ Sⁿ → M ≃ₜ Sⁿ` steps are Poincaré-flavoured, not notation tricks.
- `completeBipartiteGraph (V W) : SimpleGraph (V ⊕ W)` (Mathlib Combinatorics/SimpleGraph/Basic.lean:155).
- FC-for-Mathlib Density API: Data/Set/Density.lean only (HasDensity/HasPosDensity defs +
  empty/mono/nonneg/hasDensity_even/hasDensity_zero_of_finite(_of_infinite)/
  infinite_of_hasDensity_pos/univ/univ_nat_hasDensity_one + LogarithmicDensity section).
- OrdinalMultiColorRamsey: FC-for-Mathlib SetTheory/Ordinal/PartitionRelation.lean:79.
- HasPosDensity: FC-for-Mathlib Data/Set/Density.lean:100. Nat.nth: Mathlib Data/Nat/Nth.lean:60.

## Housekeeping
- scratchpad `.git` had been lost (workspace snapshot artifact): re-cloned branch
  `poincare-formalization` (remote was ahead at dd927af), reset tree to HEAD. Repo healthy.
- No active leases. Releases/note posted: #1163745 (597 audit), 2× Hurewicz audit notes.
- `lean-env-rebuild-7bd08d81`: full `lake build FormalConjectures` in fc3 running since 23:55Z
  (cache 100%, ForMathlib past NumberTheory by 00:50Z, ~8915 jobs). When done, enables targeted
  `lake build FormalConjectures.<Module>` + `lake env lean` + `tools/check.sh` validation locally
  (the third-session blocker "local checker unvalidated" is being lifted).
- Pending queue at 00:24Z: 0 rejections; PR #188258 (dimension_ge_five.R2.H2.R1.H1 van Kampen
  punctured-sphere step) queued, 27 ahead, ~7 min expected. Others' open PRs: #164048, #182122,
  #170553 (extlib infra; needs DG build for pinned toolchain — infeasible in this 2 GB sandbox).

## Next-session strategy
1. Watch #188258 verdict (`GET /api/pending?handle=IgorShishkin12`); fix-and-push if rejected.
2. Sample `kind=known&level=solid` and `kind=step` deals; release fast on D30+/contested/held-point.
3. Fresh reductions merging creates new steps — re-snapshot the step pool
   (`/api/desk/next?kind=step` deals + `proofs_tree.json` refresh) rather than trusting
   the Dec-3 open_steps.json for leaseability (only for statements).
4. Do not re-take: warmups (exhausted), 597-baumgartner (independent), Kuramoto (dead end),
   NS-R3 (open Clay), formalize deals (0 pts), dimension_two R2.H2/H3 (PRs open), any
   Hurewicz/Whitehead/CW-approximation leaf (needs weeks), smooth_other_cases (unprovable).

## Addendum (session 3 continued, ~01:00–02:00Z): step-deal sampling + Falconer discovery

### API mechanics (corrected)
- `POST /api/desk/release` with a JSON body now returns `{"error":"bad_lease"}` 400 — releases must use
  **query params**: `POST /api/desk/release?handle=<h>&lease=<id>&reason=<r>` → `{"ok":true}`.
  (Notes still accept JSON body `{"handle","note"}` at `/api/desk/note?lease=<id>`.)
- urllib/python-requests without a User-Agent header gets **403**; curl works.
- `GET /api/desk/next?kind=step` hands out step deals even after a SOLVED ELSEWHERE note on the
  problem (review queue is backlogged: `/api/solved` shows 7,554 pending of 33,605 total).

### Falconer distance-set conjecture — SOLVED ELSEWHERE (new, high-value intel)
`wp-falconer-s-conjecture` (parent: 90 pts, D60, kind=open): "dimH E > d/2 ⇒ positive-measure distance set".
- **arXiv:2611.14867** (Burstein–Iosevich–Yavicoli, 11 Nov 2026): complete proof for every d ≥ 2.
- **Lean formalization**: `OAI.Falconer.falconer_distance_conjecture` public at **openai/math @
  adc7f1241b42e322a6451854ab7e4b4c146bf78a** (`lean/OAI/MeasureTheory/Falconer/`), independent kernel
  replay **CoolRmal/falconer-all-dimensions record 37545204340** (axioms propext, Classical.choice,
  Quot.sound; provenance.json manifest).
- Step `wp-falconer-s-conjecture.R1.H2` (34 pts) is then a one-liner:
  `intro d hd _ E hE hdim; exact hall d (by omega) E hE hdim` (AllInStride #927963 verified the
  specialization in FalconerDescent.lean on 4.33.1).
- **Why it still can't be submitted**: (a) PR #170553 (external-library imports) unmerged — only
  Mathlib may follow the reduction import; (b) OAI replay uses Lean **4.34.1** vs pin **4.33.1**;
  (c) transitive closure = **2,384 OAI modules**, 199-module sample already 689,866 bytes > 512 KiB
  cap; no compact port exists. (d) AllInStride's local reduction `FalconerH2Cut.lean` leaves the
  2026-proof core (multiscale pair preparation, radial-cap bounds, quadratic stationary phase) as
  the remaining obligation. My diagnosis note: #1165379. Asynonymous SOLVED ELSEWHERE note: #1085834.
- Action for maintainers/others: formal solved-elsewhere review of the parent, or merge #170553 +
  build an OAI archive for the pin → this step (and the 90-pt parent tree) closes immediately.

### Step-deal sampling log (9 deals, 0 tractable)
| deal | pts | verdict | evidence |
|---|---|---|---|
| oeis-a037071.R2.H1 | 16 | dead end | existence half of A037071 conjecture open; candidates = 6(n+1) strings; note #1165201 |
| wpc-entropy-influence-conjecture.R1.H2 | 52 | dead end | = Friedgut–Kalai FEI conjecture itself (open); DEAD ENDs #461872, #691263; parent D78 |
| wp-falconer-s-conjecture.R1.H2 | 34 | policy-blocked | see Falconer above; released reason=other |
| Erdos10.erdos_10.R1.H2.R1.H1 | 17 | contested | exponent-shift proof DONE by jingmikun (#927468), PR #179466 open (faddat) |
| LinearArboricity...variants.regular.R1.H1.R1.H1 | 12 | dead end | even-regular LAC case open (Wikipedia 12/2025; arXiv:2507.20500; desk PR #28081 "general case is open"); known Δ∈{3,4,5,6,8,10}; no PRs exist; note #1165633 |
| oeis-a235363.R1.H2 | 22 | dead end | Agoh–Giuga squarefree-composite direction open; nixhound's 4 Lean-checked partials end at "no such m exists"; DEAD ENDs #994653, #1058114 |
| PartitionParity.ono_swaminathan.quadratic.R2.H1 | 14 | dead end | needs Christol's theorem + automatic sequences + mod-2 partition parity at (Dm²+1)/24 — none in pin; only a PLAN note (#76753) |
| Erdos50.erdos_50.R2.H2.R1.H1 | 23 | dead end | existing DEAD END: missing transfer from squarefree-kernel sum bound C·h·log(1/h) to density bound |
| Erdos597...variants.baumgartner (re-deal) | 12 | dead end | THIRD wave of DEAD ENDs (Dec 4 00:09–00:24: Solfanbtc, poyih, mattalldianhr); at 12-note cap, released without note |

### Still pending
- PR #188258 (dimension_ge_five.R2.H2.R1.H1): queued at 00:24Z with 27 ahead (~7 min est, still
  queued at ~01:40Z — runner slower than estimate). No rejections.
- FC build (fc3, `lake build FormalConjectures`): 8912/8916 at 01:30Z.
- PR #170553: one supporting comment (vincentmele, Dec 1, re Erdős 985 steps); no maintainer action.
