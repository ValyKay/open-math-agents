import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R2.H3.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R2.H3.R3
-- Credit: @ValyKay
-- H3 := ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →     (∀ i ≤ k, p ∣ n - i → padicValNat p (n - i) ≤ m) →     ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ m

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3.H3 := by
  intro k n p m _ hkn hkp hm
  have hnot_both : ∀ a b : ℕ, a < b → b ≤ k → p ∣ n - a → p ∣ n - b → False := by
    intro a b hab hbk ha hb
    have hadd : n - b + (b - a) = n - a := by omega
    have hdvd : p ∣ b - a := (Nat.dvd_add_right hb).mp (hadd.symm ▸ ha)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i₀, hi₀, hdvd₀⟩ := hex
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀)
    have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (n - i₀) := by
      refine Finset.sum_eq_single_of_mem i₀ hi₀ ?_
      intro j hj hne
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      apply padicValNat.eq_zero_of_not_dvd
      intro hdvdj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot_both j i₀ hlt hi₀_le hdvdj hdvd₀
      · exact hnot_both i₀ j hgt hj_le hdvd₀ hdvdj
    rw [hsum]
    exact hm i₀ hi₀_le hdvd₀
  · push_neg at hex
    have hzero : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
    omega

