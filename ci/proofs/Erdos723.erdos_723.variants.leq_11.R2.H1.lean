import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

/-!
Step `Erdos723.erdos_723.variants.leq_11.R2.H1`: every projective plane order `n` with
`1 < n ≤ 11` is a prime power, or one of the two exceptional orders `6` and `10`.

The whole finite case analysis is certified by `decide` through a Bool mirror of
`Configuration.IsPrimePow`, so no individual numeric subgoal has to be written out.
-/

namespace OMA.E723Orders

/-- Bool mirror of `Nat.Prime` used by the certified case analysis. -/
private def bprime (p : Nat) : Bool :=
  Nat.beq p 2 || (Nat.blt 2 p && Nat.blt 0 (p % 2) &&
    List.all (List.range' 3 (p - 2)) (fun d => Nat.blt 0 (p % (d + 1))))

private theorem bprime_true {p : Nat} (h : bprime p = true) : Nat.Prime p := by
  simp only [bprime, Bool.or_eq_true, Nat.beq_eq_true, Bool.and_eq_true, Nat.blt_eq,
    List.all_eq_true, Nat.succ_sub_succ_eq_sub, tsub_zero, List.mem_range',
    zero_lt_succ_iff, forall_exists_index] at h
  rcases h with rfl | ⟨h2, ⟨h3, h4⟩⟩
  · exact Nat.prime_two
  · refine Nat.prime_def_lt'.mpr ⟨by omega, fun m hm hmn => ?_⟩
    by_cases h5 : Nat.beq m 1 = true
    · exact Or.inl (Nat.beq_eq_true.mp h5)
    · by_cases h6 : Nat.beq m p = true
      · exact Or.inr (Nat.beq_eq_true.mp h6)
      · have h7 : 2 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hm'
          · simp_all
          · have := Nat.beq_eq_false_of_ne h5
            omega
        have h8 : m < p := by
          have := Nat.beq_eq_false_of_ne h6
          omega
        have h9 : 3 ≤ m + 1 := by omega
        have h10 : m + 1 ≤ p - 2 + 1 := by omega
        have h11 : List.all (List.range' 3 (p - 2)) (fun d => Nat.blt 0 (p % (d + 1))) = true := h4
        rw [List.all_eq_true] at h11
        have h12 : m ∈ List.range' 3 (p - 2) := by
          simp only [List.mem_range', Nat.succ_sub_succ_eq_sub, tsub_zero]
          omega
        have h13 := h11 m h12
        simp only [Nat.blt_eq] at h13
        have h14 : p % m = 0 := by
          have h15 : p % (m - 1 + 1) = 0 := h13
          omega
        exact (hmn h14).elim

private theorem bprime_of_prime {p : Nat} (h : Nat.Prime p) : bprime p = true := by
  have h2 : p = 2 ∨ (2 < p ∧ p % 2 = 1) := by
    rcases Nat.eq_two_or_odd_of_prime h with e | o
    · exact Or.inl e
    · exact Or.inr ⟨Nat.Prime.two_le h, by
        have := Nat.Prime.eq_two_or_odd h
        omega⟩
  rcases h2 with rfl | ⟨hlt, hodd⟩
  · decide
  · simp only [bprime, Bool.or_eq_true, Nat.beq_eq_true, Bool.and_eq_true, Nat.blt_eq,
      List.all_eq_true, List.mem_range', Nat.succ_sub_succ_eq_sub, tsub_zero]
    refine Or.inr ⟨by omega, ⟨by omega, fun d hd => ?_⟩⟩
    have h3 : 2 ≤ d + 1 := by omega
    have h4 : d + 1 < p := by omega
    intro h5
    have h6 := Nat.Prime.ne_zero h
    have h7 : ¬ (d + 1) ∣ p := by
      exact fun hc => absurd (Nat.Prime.eq_one_or_self_of_dvd h _ hc) (by omega)
    exact h7 (Nat.dvd_of_mod_eq_zero h5)

/-- Bool mirror of `Configuration.IsPrimePow`. -/
private def bpp (n : Nat) : Bool :=
  List.any (List.range' 0 (n + 1)) (fun p =>
    bprime p && List.any (List.range' 1 (n + 1)) (fun m => Nat.beq (p ^ m) n))

private theorem bpp_true {n : Nat} (h : bpp n = true) : Configuration.IsPrimePow n := by
  simp only [bpp, List.any_eq_true, List.mem_range', Nat.succ_sub_succ_eq_sub, tsub_zero,
    Bool.and_eq_true, Nat.beq_eq_true, forall_exists_index] at h
  obtain ⟨p, hp, m, hm, he⟩ := h
  have hpm : 1 ≤ m := by omega
  refine ⟨p, m, bprime_true hp, hpm, he⟩

private theorem order_cases (n : Nat) (h1 : 1 < n) (h11 : n ≤ 11) :
    bpp n = true ∨ n = 6 ∨ n = 10 := by
  have h2 : 2 ≤ n := by omega
  have h3 : n ∈ Finset.Icc 2 11 := Finset.mem_Icc.mpr ⟨h2, h11⟩
  have h4 : ∀ m ∈ Finset.Icc 2 11, bpp m = true ∨ m = 6 ∨ m = 10 := by decide
  exact h4 n h3

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h1 h11
  rcases order_cases n h1 h11 with hp | h6 | h10
  · exact Or.inl (bpp_true hp)
  · exact Or.inr (Or.inl h6)
  · exact Or.inr (Or.inr h10)

end OMA.E723Orders
