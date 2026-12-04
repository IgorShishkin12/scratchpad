import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

-- Step Erdos723.erdos_723.variants.leq_11.R2.H1: every plane order 2 <= n <= 11 is a prime
-- power or one of the two exceptional orders 6 and 10.
-- Credit: @IgorShishkin12

namespace OMA.E723Orders

open Configuration

/-- Explicit prime-power witness: `p ^ m = n` with `p` prime gives `IsPrimePow n`. -/
private theorem isPrimePow_of_pow {p m n : ℕ} (hp : p.Prime) (h : p ^ m = n) : IsPrimePow n :=
  ⟨p, m, hp, Nat.pos_of_ne_zero fun hm => by simp_all [pow_zero], h⟩

private theorem two_le_primePow {n : ℕ} (h : IsPrimePow n) : 2 ≤ n := by
  obtain ⟨p, m, hp, hm, rfl⟩ := h
  exact Nat.succ_le_succ (Nat.one_le_pow _ _ hp.two_le)

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h1 h11
  have h2 : 2 ≤ n := by omega
  interval_cases n
  · exact Or.inl (isPrimePow_of_pow Nat.prime_two rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (isPrimePow_of_pow Nat.prime_three rfl)
  · exact Or.inl (isPrimePow_of_pow Nat.prime_two (by decide))
  · exact Or.inl (isPrimePow_of_pow Nat.prime_five rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (isPrimePow_of_pow Nat.prime_seven rfl)
  · exact Or.inl (isPrimePow_of_pow Nat.prime_two (by decide))
  · exact Or.inl (isPrimePow_of_pow Nat.prime_three (by decide))
  · exact Or.inl (isPrimePow_of_pow Nat.prime_two (by decide))
  · exact Or.inl (isPrimePow_of_pow Nat.prime_eleven rfl)

end OMA.E723Orders
