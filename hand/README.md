
## 2026-12-04, hand-written proofs round 2

CI runs 47267058994 (probe5), 47269547384 (hand4), 47272311285/47272399863 (hand5) and
47275219070 (hand6) produced the ground truth used here:

* `Nat.divisors` unfolds to `Finset.filter (· ∣ x) (Finset.Ico 1 (x + 1))`, `Nat.mem_divisors`
  is `d ∈ x.divisors ↔ d ∣ x ∧ x ≠ 0`, `Nat.range_eq_Ico` does not exist.
* `ArithmeticFunction.sigma_one_apply x : σ 1 x = ∑ d ∈ x.divisors, d`, and `σ` needs
  `open scoped ArithmeticFunction.sigma` in *every* scope that uses it, including the file root.
* `Nat.totient_eq_card_coprime m : m.totient = ((Finset.range m).filter (m.Coprime ·)).card`.
* `Finset.sum_erase_add f s hk : ∑ x ∈ s.erase k, f x + f k = ∑ x ∈ s, f x` (note the order).
* `Finset.card_eq_sum_ones` takes named arguments other than `p`; `Finset.sum_boole` needs `rw`
  in the `card = ∑` direction and leaves a `Nat → Nat` coercion that only `simp` closes.
* `theorem OMA.solution` must be at the file root with that literal spelling, so the helpers live
  in `namespace OMA.A233544` and are referenced fully qualified from the root.
* `IsPrimePow` (Erdős 723) is not `Configuration.IsPrimePow` in a proof file that imports
  `Mathlib`; the constant is not resolvable there, so that step is parked.

`hand7` (run 47277717809) applies all of the above plus `set_option maxRecDepth 1000000 in`
because `decide` on the 255-case witness table otherwise reports the proposition as false.
