module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miranda Christ, Mihalis Yannakakis, "The
   Smoothed Complexity of Policy Iteration for Markov Decision Processes", arXiv:2212.00083,
   https://arxiv.org/abs/2212.00083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00083.ReachabilityMDP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2b: Exponential Lower Bound for Greedy PI under Reachability (`arXiv:2212.00083`)

Formalizes `reachEffParams`, `reachEffParams_isReachRange`, `reachEffParams_matches`, and
`theorem_reachability_greedy` (`thm:fullconstruction2`, `reachability.tex:167-169`).
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-- Every trajectory policy satisfies the 6 DAG conditions (with biconditional `b` characterization)
for some bit vector `B'`. -/
private theorem isFullTrajectoryPolicy_dag {n : ℕ}
    {πF : AbsorbingMDP.Policy (FullState n) (FullAction n)}
    (hT : IsFullTrajectoryPolicy πF) :
    ∃ B' : Fin n → Bool,
      (∀ i : Fin n, ∀ ℓ, fullWAct πF i = some ℓ → B' ℓ.1 = true) ∧
      (∀ i : Fin n, fullCAct πF i = true → B' i = true) ∧
      (∀ h0 : 0 < n, B' ⟨0, h0⟩ = true → fullB0Act h0 πF = true) ∧
      (∀ (i : Fin n) (hi : 0 < i.val), B' i = true → fullBAct πF i hi = none) ∧
      (∀ h0 : 0 < n, fullB0Act h0 πF = true → B' ⟨0, h0⟩ = true) ∧
      (∀ (i : Fin n) (hi : 0 < i.val), fullBAct πF i hi = none → B' i = true) := by
  rcases hT with ⟨B, hW⟩ | ⟨B, i, hP2⟩ | ⟨B, i, hP3⟩
  · refine ⟨B, fun k ℓ hact ↦ ?_, fun k hact ↦ by rw [← hact, (hW.1 k).1],
      fun h0 hB0 ↦ by rw [hW.2.2.1 h0, hB0],
      fun k hk hBk ↦ by have := hW.2.2.2 k hk; simpa [hBk] using this,
      fun h0 hact ↦ by rw [hW.2.2.1 h0] at hact; exact hact,
      fun k hk hact ↦ ?_⟩
    · have := hW.2.1 k; rw [hact] at this; exact this.1
    · by_contra hBf; have hBf' : B k = false := by cases h : B k <;> simp_all
      have := hW.2.2.2 k hk; simp only [hBf', Bool.false_eq_true, ↓reduceIte] at this
      obtain ⟨_, hsome⟩ := this; simp [hact] at hsome
  · have hadd0 : ∀ h0 : 0 < n, fullAddBit B i ⟨0, h0⟩ = true := fun h0 ↦ by
      by_cases h : (⟨0, h0⟩ : Fin n) = i
      · rw [h, fullAddBit_self]
      · rw [fullAddBit_of_ne _ h]
        exact hP2.1 ⟨0, h0⟩ (by change 0 < i.val; exact Nat.pos_of_ne_zero (fun hi0 ↦
          h (Fin.ext hi0.symm)))
    refine ⟨fullAddBit B i, fun k ℓ hact ↦ ?_, fun k hact ↦ ?_,
      fun h0 _ ↦ hP2.2.2.2.2.1 h0,
      fun k hk hBk ↦ by have := hP2.2.2.2.2.2 k hk; simpa [hBk] using this,
      fun h0 _ ↦ hadd0 h0,
      fun k hk hact ↦ ?_⟩
    · have := hP2.2.2.2.1 k; rw [hact] at this; dsimp only at this
      by_cases hℓi : ℓ.1 = i
      · rw [hℓi, fullAddBit_self]
      · rw [fullAddBit_of_ne _ hℓi, this.1]
    · rw [(hP2.2.2.1 k).1] at hact
      by_cases hki : k = i
      · rw [hki, fullAddBit_self]
      · rw [fullAddBit_of_ne _ hki, hact]
    · by_contra hBf; have hBf' : fullAddBit B i k = false := by
        cases h : fullAddBit B i k <;> simp_all
      have := hP2.2.2.2.2.2 k hk; simp only [hBf', Bool.false_eq_true, ↓reduceIte] at this
      obtain ⟨_, hsome⟩ := this; simp [hact] at hsome
  · have hadd0 : ∀ h0 : 0 < n, fullAddBit B i ⟨0, h0⟩ = true := fun h0 ↦ by
      by_cases h : (⟨0, h0⟩ : Fin n) = i
      · rw [h, fullAddBit_self]
      · rw [fullAddBit_of_ne _ h]
        exact hP3.1 ⟨0, h0⟩ (by change 0 < i.val; exact Nat.pos_of_ne_zero (fun hi0 ↦
          h (Fin.ext hi0.symm)))
    refine ⟨fullAddBit B i, fun k ℓ hact ↦ ?_, fun k hact ↦ by rw [← hact, (hP3.2.2.1 k).1],
      fun h0 _ ↦ hP3.2.2.2.2.1 h0,
      fun k hk hBk ↦ by have := hP3.2.2.2.2.2 k hk; simpa [hBk] using this,
      fun h0 _ ↦ hadd0 h0,
      fun k hk hact ↦ ?_⟩
    · have hs := hP3.2.2.2.1 k
      by_cases hki : k.val ≤ i.val
      · simp only [hki, ↓reduceDIte] at hs; rw [hact] at hs
        have hℓi : ℓ.1 = i := congr_arg Subtype.val (Option.some.inj hs)
        rw [hℓi, fullAddBit_self]
      · simp only [hki, ↓reduceDIte] at hs; rw [hact] at hs; dsimp only at hs
        by_cases hℓi : ℓ.1 = i
        · rw [hℓi, fullAddBit_self]
        · rw [fullAddBit_of_ne _ hℓi, hs.1]
    · by_contra hBf; have hBf' : fullAddBit B i k = false := by
        cases h : fullAddBit B i k <;> simp_all
      have := hP3.2.2.2.2.2 k hk; simp only [hBf', Bool.false_eq_true, ↓reduceIte] at this
      obtain ⟨_, hsome⟩ := this; simp [hact] at hsome

/-- Policy-dependent effective `FullParams n` induced by `reachMDP n hn` at policy `π`. -/
@[expose] noncomputable def reachEffParams (n : ℕ) (hn : 8 ≤ n)
    (π : AbsorbingMDP.Policy (ReachState n) (ReachAction n)) : FullParams n where
  r i := reachPRew n i * (1 - (reachMDP n hn).val π (.inl (.d i.succ)))
  c i := if 0 < i.val then reachPCost n i * (reachMDP n hn).val π (.inl (.b i)) else 0
  εMax := (2 : ℝ)⁻¹ ^ (100 * n)
  εc i := reachPEps n * (reachMDP n hn).val π (.inl (fullBitEntry i))
  εd i := reachPEps n * (reachMDP n hn).val π (.inl (.c i.castSucc))
  εcTop := reachPEps n * (reachMDP n hn).val π (.inl .sink)
  εdTop := reachPEps n * (reachMDP n hn).val π (.inl (.c (Fin.last n)))
  δMax := (2 : ℝ)⁻¹ ^ (100 * n)
  δ _ j :=
    if j.val = 0 then 0
    else reachPDelta n j.val * (1 - (reachMDP n hn).val π (.inl (.b ⟨0, by omega⟩)))
  p _ j := reachPJump j.val
  α _ := reachPAlpha n

/-- Every policy whose `reachMDP` values lie in `[1/4, 1/2]` induces effective parameters in
`IsReachRange`. -/
theorem reachEffParams_isReachRange {n : ℕ} (hn : 8 ≤ n)
    {π : AbsorbingMDP.Policy (ReachState n) (ReachAction n)}
    (hIcc : ∀ s : FullState n,
      (1 / 4 : ℝ) ≤ (reachMDP n hn).val π (.inl s) ∧
      (reachMDP n hn).val π (.inl s) ≤ 1 / 2) :
    IsReachRange (reachEffParams n hn π) := by
  have hpow_split : ∀ z : ℤ, (2 : ℝ) ^ (z + 1) = 2 * (2 : ℝ) ^ z := fun z ↦ by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
  refine ⟨fun i ↦ ?_, fun _ ↦ by simp [reachEffParams], fun i hi ↦ ?_, rfl, fun i ↦ ?_,
    fun i ↦ ?_, ?_, ?_, rfl, fun _ ↦ by simp [reachEffParams], fun i j hj ↦ ?_,
    fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  · have ⟨hlo, hhi⟩ := hIcc (.d i.succ)
    have hpr : 0 ≤ reachPRew n i := by rw [reachPRew_eq]; exact (zpow_pos (by norm_num) _).le
    dsimp only [reachEffParams]
    have heq : (2 : ℝ) ^ ((4 * (i.val + 1) + 3 : ℤ) - 5 * (n : ℤ)) =
        2 * (2 : ℝ) ^ ((4 * (i.val + 1) + 2 : ℤ) - 5 * (n : ℤ)) := by
      rw [show (4 * (i.val + 1) + 3 : ℤ) - 5 * (n : ℤ) =
        ((4 * (i.val + 1) + 2 : ℤ) - 5 * (n : ℤ)) + 1 by omega, hpow_split]
    rw [reachPRew_eq] at hpr ⊢; rw [heq]; constructor <;> nlinarith
  · have ⟨hlo, hhi⟩ := hIcc (.b i)
    have hpc : 0 ≤ reachPCost n i := by rw [reachPCost_eq]; exact (zpow_pos (by norm_num) _).le
    dsimp only [reachEffParams]; simp only [hi, ↓reduceIte]
    have heq1 : (2 : ℝ) ^ ((4 * (i.val + 1) + 2 : ℤ) - 5 * (n : ℤ)) =
        4 * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) := by
      rw [show (4 * (i.val + 1) + 2 : ℤ) - 5 * (n : ℤ) =
        ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) + 2 by omega, zpow_add₀ (by norm_num)]
      norm_num; ring
    have heq2 : (2 : ℝ) ^ ((4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ)) =
        2 * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) := by
      rw [show (4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ) =
        ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) + 1 by omega, hpow_split]
    rw [reachPCost_eq] at hpc ⊢; rw [heq1, heq2]; constructor <;> nlinarith
  · have ⟨hlo, hhi⟩ := hIcc (fullBitEntry i)
    dsimp only [reachEffParams]; rw [reachPEps_eq]
    rw [pow_succ, show (2 : ℝ)⁻¹ ^ (100 * n) * (2 : ℝ)⁻¹ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) by
      ring]
    have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (100 * n) := by positivity
    constructor <;> nlinarith
  · have ⟨hlo, hhi⟩ := hIcc (.c i.castSucc)
    dsimp only [reachEffParams]; rw [reachPEps_eq]
    rw [pow_succ, show (2 : ℝ)⁻¹ ^ (100 * n) * (2 : ℝ)⁻¹ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) by
      ring]
    have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (100 * n) := by positivity
    constructor <;> nlinarith
  · have ⟨hlo, hhi⟩ := hIcc .sink
    dsimp only [reachEffParams]; rw [reachPEps_eq]
    rw [pow_succ, show (2 : ℝ)⁻¹ ^ (100 * n) * (2 : ℝ)⁻¹ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) by
      ring]
    have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (100 * n) := by positivity
    constructor <;> nlinarith
  · have ⟨hlo, hhi⟩ := hIcc (.c (Fin.last n))
    dsimp only [reachEffParams]; rw [reachPEps_eq]
    rw [pow_succ, show (2 : ℝ)⁻¹ ^ (100 * n) * (2 : ℝ)⁻¹ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) by
      ring]
    have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (100 * n) := by positivity
    constructor <;> nlinarith
  · have ⟨hlo, hhi⟩ := hIcc (.b ⟨0, by omega⟩)
    have hpd : 0 ≤ reachPDelta n j.val := by
      rw [reachPDelta_eq]; exact (zpow_pos (by norm_num) _).le
    dsimp only [reachEffParams]; simp only [show j.val ≠ 0 by omega, ↓reduceIte]
    have heq : (2 : ℝ) ^ ((2 * j.val + 1 : ℤ) - 200 * (n : ℤ)) =
        2 * (2 : ℝ) ^ ((2 * j.val : ℤ) - 200 * (n : ℤ)) := by
      rw [show (2 * j.val + 1 : ℤ) - 200 * (n : ℤ) =
        ((2 * j.val : ℤ) - 200 * (n : ℤ)) + 1 by omega, hpow_split]
    rw [reachPDelta_eq] at hpd ⊢; rw [heq]; constructor <;> nlinarith

/-- Helper: appeal identity for `reachEffParams_matches`, factored out to keep Bellman and appeal
proofs in separate modules/heartbeats. -/
private theorem reachEffParams_appeal_eq {n : ℕ} (hn : 8 ≤ n)
    (π : AbsorbingMDP.Policy (ReachState n) (ReachAction n))
    (hπ : (reachMDP n hn).IsProper π)
    (hP : FullGoodParams (reachEffParams n hn π))
    (hval_eq : ∀ s : FullState n,
      (reachMDP n hn).val π (.inl s) - 3 / 8 =
        (fullMDP (reachEffParams n hn π) hP).val
          (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) s)
    (s : FullState n) (a : FullAction n s) :
    (reachMDP n hn).appeal π (.inl s) a =
      (fullMDP (reachEffParams n hn π) hP).appeal
        (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π) s a + 3 / 8 := by
  let P := reachEffParams n hn π
  let πF := projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π
  have hfb := fullMDP_bellman_step hP ((fullMDP P hP).val πF)
  have hval : ∀ t, (fullMDP P hP).val πF t = (reachMDP n hn).val π (.inl t) - 3 / 8 :=
    fun t ↦ (hval_eq t).symm
  have hv0 : (reachMDP n hn).val π (.inr false) = 0 := hπ.val_sink (by simp)
  have hv1 : (reachMDP n hn).val π (.inr true) = 0 := hπ.val_sink (by simp)
  rw [AbsorbingMDP.appeal_eq, AbsorbingMDP.appeal_eq]
  cases s with
  | sink =>
    have h1 : a = () := rfl; rw [h1, reachMDP_reward_sink, hfb.1]
    simp only [reachMDP_prob_sink, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, hv1, mul_zero, add_zero, zero_add]
  | bMinus i =>
    have h1 : a = () := rfl; rw [h1, reachMDP_reward_bMinus, zero_add, hfb.2.2.2.2.1 i]
    simp only [reachMDP_prob_bMinus, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, mul_zero, zero_add, hval]
    dsimp only [P, reachEffParams]; simp only [i.2, ↓reduceIte]; ring
  | bPlus i =>
    have h1 : a = () := rfl; rw [h1, reachMDP_reward_bPlus, hfb.2.2.2.2.2.1 i]
    simp only [reachMDP_prob_bPlus, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv1, mul_zero, zero_add, hval]
    dsimp only [P, reachEffParams]; ring
  | w i =>
    by_cases hi : i.val < n
    · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, hi⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
      obtain ⟨x, rfl⟩ := exists_eq_mkFullWAct ii a
      cases x with
      | none =>
        rw [reachMDP_reward_w, zero_add, hfb.2.2.1 ii]
        simp only [reachMDP_prob_w_none, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hval]; ring
      | some ℓ =>
        rw [reachMDP_reward_w, zero_add, hfb.2.1 ii ℓ]
        simp only [reachMDP_prob_w_some, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hval]; ring
    · rw [reachMDP_reward_w, zero_add, hfb.2.2.2.1 hi a]
      simp only [reachMDP_prob_w_last hn hi, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hval]; ring
  | c i =>
    by_cases hi : i.val < n
    · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, hi⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
      obtain ⟨x, rfl⟩ := exists_eq_mkFullCAct ii a
      cases x with
      | false =>
        rw [reachMDP_reward_c, zero_add, hfb.2.2.2.2.2.2.2.2.2.2.2.1 ii]
        simp only [reachMDP_prob_c_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hval]; ring
      | true =>
        rw [reachMDP_reward_c, zero_add, hfb.2.2.2.2.2.2.2.2.2.2.2.2.1 ii]
        simp only [reachMDP_prob_c_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, mul_zero, zero_add, hval]
        dsimp only [P, reachEffParams]; ring
    · rw [reachMDP_reward_c, zero_add, hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hi a]
      simp only [reachMDP_prob_c_last hn hi, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, mul_zero, zero_add, hval]
      dsimp only [P, reachEffParams]; ring
  | d i =>
    by_cases hi : i.val < n
    · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, hi⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
      obtain ⟨x, rfl⟩ := exists_eq_mkFullDAct ii a
      cases x with
      | false =>
        rw [reachMDP_reward_d, zero_add, hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ii]
        simp only [reachMDP_prob_d_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hval]; ring
      | true =>
        rw [reachMDP_reward_d, zero_add, hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ii]
        simp only [reachMDP_prob_d_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, mul_zero, zero_add, hval]
        dsimp only [P, reachEffParams]; ring
    · have hilast : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; have := i.isLt; omega)
      rw [reachMDP_reward_d, zero_add, hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hi a]
      simp only [reachMDP_prob_d_last hn hi, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, mul_zero, zero_add, hval]
      dsimp only [P, reachEffParams]; rw [← hilast]; ring
  | b i =>
    by_cases hi : 0 < i.val
    · obtain ⟨x, rfl⟩ := exists_eq_mkFullBAct i hi a
      cases x with
      | none =>
        rw [reachMDP_reward_b_none, zero_add, hfb.2.2.2.2.2.2.1 i hi]
        simp only [reachMDP_prob_b_none, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hval]
        dsimp only [P, reachEffParams]; ring
      | some j =>
        by_cases hj0 : j.val = 0
        · have hjz : j = 0 := Fin.ext hj0; subst hjz
          rw [reachMDP_reward_b_zero, zero_add, hfb.2.2.2.2.2.2.2.1 i hi]
          simp only [reachMDP_prob_b_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hval]; ring
        · rw [reachMDP_reward_b_pos hn i hi hj0,
            hfb.2.2.2.2.2.2.2.2.1 i hi j (Nat.pos_of_ne_zero hj0)]
          simp only [reachMDP_prob_b_pos hn i hi hj0, add_mul, Finset.sum_add_distrib, ite_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv1, mul_zero, add_zero,
            hval]
          dsimp only [P, reachEffParams]; simp only [hj0, ↓reduceIte]; ring
    · have hn0 : 0 < n := by omega
      have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega); subst hi_eq
      obtain ⟨x, hx⟩ := exists_eq_mkFullB0Act hn0 a
      rw [hx]
      cases x with
      | false =>
        rw [reachMDP_reward_b0_false, zero_add, hfb.2.2.2.2.2.2.2.2.2.1 hn0]
        simp only [reachMDP_prob_b0_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hval]; ring
      | true =>
        rw [reachMDP_reward_b0_true, hfb.2.2.2.2.2.2.2.2.2.2.1 hn0]
        simp only [reachMDP_prob_b0_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv1, mul_zero, zero_add, hval]
        dsimp only [P, reachEffParams]
        have hs1 : (⟨0, hn0⟩ : Fin n).succ = ⟨1, by omega⟩ := Fin.ext rfl
        rw [hs1]; ring

/-- Every trajectory policy on `reachMDP n hn` matches `fullMDP (reachEffParams n hn π) hP` up to
the constant reachability shift `3 / 8`. -/
theorem reachEffParams_matches {n : ℕ} (hn : 8 ≤ n)
    (π : AbsorbingMDP.Policy (ReachState n) (ReachAction n))
    (hT : IsFullTrajectoryPolicy (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π)) :
    ∃ (P : FullParams n) (hP : FullGoodParams P),
      MatchesFullEmbedded (reachMDP n hn) Sum.inl (fun _ ↦ Equiv.refl _) π P hP (3 / 8) := by
  let πF := projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) π
  obtain ⟨B', hw, hc, hb0, hb, hb0_c, hb_c⟩ := isFullTrajectoryPolicy_dag hT
  have hπ : (reachMDP n hn).IsProper π := reachMDP_isProper_of_dag hn π B' hw hc hb0 hb
  have hIcc := reachMDP_val_mem_Icc_of_dag hn π B' hw hc hb0 hb hb0_c hb_c
  let P := reachEffParams n hn π
  have hP : FullGoodParams P := reachRange_good (by omega) (reachEffParams_isReachRange hn hIcc)
  have hπF : (fullMDP P hP).IsProper πF :=
    fullMDP_isProper_of_dag hP πF B' hw hc hb0 hb
  have hfb := fullMDP_bellman_step hP (fun s' ↦ (reachMDP n hn).val π (.inl s') - 3 / 8)
  have hval_eq : ∀ s : FullState n,
      (reachMDP n hn).val π (.inl s) - 3 / 8 = (fullMDP P hP).val πF s := fun s ↦
    congr_fun (hπF.val_eq_of_bellman (v := fun s ↦ (reachMDP n hn).val π (.inl s) - 3 / 8)
      fun s ↦ by
      have hbell := hπ.val_eq_bellman (.inl s)
      cases s with
      | sink =>
        have hpi : π (.inl .sink) = () := rfl
        have hv0 : (reachMDP n hn).val π (.inr false) = 0 := hπ.val_sink (by simp)
        have hv1 : (reachMDP n hn).val π (.inr true) = 0 := hπ.val_sink (by simp)
        rw [hpi, reachMDP_reward_sink] at hbell
        simp only [reachMDP_prob_sink, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, hv1, mul_zero, add_zero] at hbell
        have hpiF : πF .sink = () := rfl
        rw [hpiF, hfb.1]; linarith
      | bMinus i =>
        have hpi : π (.inl (.bMinus i)) = () := rfl
        have hv0 : (reachMDP n hn).val π (.inr false) = 0 := hπ.val_sink (by simp)
        rw [hpi, reachMDP_reward_bMinus, zero_add] at hbell
        simp only [reachMDP_prob_bMinus, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, mul_zero, zero_add] at hbell
        have hpiF : πF (.bMinus i) = () := rfl
        rw [hpiF, hfb.2.2.2.2.1 i]; dsimp only [P, reachEffParams]; simp only [i.2, ↓reduceIte]
        linarith
      | bPlus i =>
        have hpi : π (.inl (.bPlus i)) = () := rfl
        have hv1 : (reachMDP n hn).val π (.inr true) = 0 := hπ.val_sink (by simp)
        rw [hpi, reachMDP_reward_bPlus] at hbell
        simp only [reachMDP_prob_bPlus, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv1, mul_zero, zero_add] at hbell
        have hpiF : πF (.bPlus i) = () := rfl
        rw [hpiF, hfb.2.2.2.2.2.1 i]; dsimp only [P, reachEffParams]; linarith
      | w i =>
        by_cases hi : i.val < n
        · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, hi⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
          cases hact : fullWAct πF ii with
          | none =>
            have h1 : π (.inl (.w ii.castSucc)) = mkFullWAct ii none := by
              rw [← hact]; exact (fullWAct_mk πF ii).symm
            have h2 : πF (.w ii.castSucc) = mkFullWAct ii none := h1
            rw [h1, reachMDP_reward_w, zero_add] at hbell
            simp only [reachMDP_prob_w_none, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte] at hbell
            rw [h2, hfb.2.2.1 ii]; linarith
          | some ℓ =>
            have h1 : π (.inl (.w ii.castSucc)) = mkFullWAct ii (some ℓ) := by
              rw [← hact]; exact (fullWAct_mk πF ii).symm
            have h2 : πF (.w ii.castSucc) = mkFullWAct ii (some ℓ) := h1
            rw [h1, reachMDP_reward_w, zero_add] at hbell
            simp only [reachMDP_prob_w_some, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte] at hbell
            rw [h2, hfb.2.1 ii ℓ]; linarith
        · rw [reachMDP_reward_w, zero_add] at hbell
          simp only [reachMDP_prob_w_last hn hi, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte] at hbell
          rw [hfb.2.2.2.1 hi (πF (.w i))]; linarith
      | c i =>
        have hv0 : (reachMDP n hn).val π (.inr false) = 0 := hπ.val_sink (by simp)
        by_cases hi : i.val < n
        · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, hi⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
          cases hact : fullCAct πF ii with
          | false =>
            have h1 : π (.inl (.c ii.castSucc)) = mkFullCAct ii false := by
              rw [← hact]; exact (fullCAct_mk πF ii).symm
            have h2 : πF (.c ii.castSucc) = mkFullCAct ii false := h1
            rw [h1, reachMDP_reward_c, zero_add] at hbell
            simp only [reachMDP_prob_c_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte] at hbell
            rw [h2, hfb.2.2.2.2.2.2.2.2.2.2.2.1 ii]; linarith
          | true =>
            have h1 : π (.inl (.c ii.castSucc)) = mkFullCAct ii true := by
              rw [← hact]; exact (fullCAct_mk πF ii).symm
            have h2 : πF (.c ii.castSucc) = mkFullCAct ii true := h1
            rw [h1, reachMDP_reward_c, zero_add] at hbell
            simp only [reachMDP_prob_c_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, mul_zero, zero_add] at hbell
            rw [h2, hfb.2.2.2.2.2.2.2.2.2.2.2.2.1 ii]; dsimp only [P, reachEffParams]; linarith
        · rw [reachMDP_reward_c, zero_add] at hbell
          simp only [reachMDP_prob_c_last hn hi, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, mul_zero, zero_add] at hbell
          rw [hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hi (πF (.c i))]; dsimp only [P, reachEffParams]
          linarith
      | d i =>
        have hv0 : (reachMDP n hn).val π (.inr false) = 0 := hπ.val_sink (by simp)
        by_cases hi : i.val < n
        · rcases (show ∃ ii : Fin n, i = ii.castSucc from ⟨⟨i.val, hi⟩, Fin.ext rfl⟩) with ⟨ii, rfl⟩
          cases hact : fullDAct πF ii with
          | false =>
            have h1 : π (.inl (.d ii.castSucc)) = mkFullDAct ii false := by
              rw [← hact]; exact (fullDAct_mk πF ii).symm
            have h2 : πF (.d ii.castSucc) = mkFullDAct ii false := h1
            rw [h1, reachMDP_reward_d, zero_add] at hbell
            simp only [reachMDP_prob_d_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte] at hbell
            rw [h2, hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ii]; linarith
          | true =>
            have h1 : π (.inl (.d ii.castSucc)) = mkFullDAct ii true := by
              rw [← hact]; exact (fullDAct_mk πF ii).symm
            have h2 : πF (.d ii.castSucc) = mkFullDAct ii true := h1
            rw [h1, reachMDP_reward_d, zero_add] at hbell
            simp only [reachMDP_prob_d_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, mul_zero, zero_add] at hbell
            rw [h2, hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ii]; dsimp only [P,
              reachEffParams]; linarith
        · rw [reachMDP_reward_d, zero_add] at hbell
          simp only [reachMDP_prob_d_last hn hi, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv0, mul_zero, zero_add] at hbell
          have hilast : i = Fin.last n :=
            Fin.ext (by simp [Fin.val_last]; have := i.isLt; omega)
          rw [hfb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hi (πF (.d i))]
          dsimp only [P, reachEffParams]; rw [← hilast]; linarith
      | b i =>
        have hv1 : (reachMDP n hn).val π (.inr true) = 0 := hπ.val_sink (by simp)
        by_cases hi : 0 < i.val
        · cases hact : fullBAct πF i hi with
          | none =>
            have h1 : π (.inl (.b i)) = mkFullBAct i hi none := by
              rw [← hact]; exact (fullBAct_mk πF i hi).symm
            have h2 : πF (.b i) = mkFullBAct i hi none := h1
            rw [h1, reachMDP_reward_b_none, zero_add] at hbell
            simp only [reachMDP_prob_b_none, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hbell
            rw [h2, hfb.2.2.2.2.2.2.1 i hi]; dsimp only [P, reachEffParams]; linarith
          | some j =>
            have h1 : π (.inl (.b i)) = mkFullBAct i hi (some j) := by
              rw [← hact]; exact (fullBAct_mk πF i hi).symm
            have h2 : πF (.b i) = mkFullBAct i hi (some j) := h1
            rw [h1] at hbell; rw [h2]
            by_cases hj0 : j.val = 0
            · have hjz : j = 0 := Fin.ext hj0; subst hjz
              rw [reachMDP_reward_b_zero, zero_add] at hbell
              simp only [reachMDP_prob_b_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte] at hbell
              rw [hfb.2.2.2.2.2.2.2.1 i hi]; linarith
            · rw [reachMDP_reward_b_pos hn i hi hj0] at hbell
              simp only [reachMDP_prob_b_pos hn i hi hj0, add_mul, Finset.sum_add_distrib, ite_mul,
                zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv1, mul_zero,
                add_zero] at hbell
              rw [hfb.2.2.2.2.2.2.2.2.1 i hi j (Nat.pos_of_ne_zero hj0)]
              dsimp only [P, reachEffParams]; simp only [hj0, ↓reduceIte]; linarith
        · have hn0 : 0 < n := by omega
          have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
          subst hi_eq
          cases hact : fullB0Act hn0 πF with
          | false =>
            have h1 : π (.inl (.b ⟨0, hn0⟩)) = mkFullB0Act hn0 false := by
              rw [← hact]; exact (fullB0Act_mk hn0 πF).symm
            have h2 : πF (.b ⟨0, hn0⟩) = mkFullB0Act hn0 false := h1
            rw [h1, reachMDP_reward_b0_false, zero_add] at hbell; rw [h2]
            simp only [reachMDP_prob_b0_false, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte] at hbell
            rw [hfb.2.2.2.2.2.2.2.2.2.1 hn0]; linarith
          | true =>
            have h1 : π (.inl (.b ⟨0, hn0⟩)) = mkFullB0Act hn0 true := by
              rw [← hact]; exact (fullB0Act_mk hn0 πF).symm
            have h2 : πF (.b ⟨0, hn0⟩) = mkFullB0Act hn0 true := h1
            rw [h1, reachMDP_reward_b0_true] at hbell; rw [h2]
            simp only [reachMDP_prob_b0_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv1, mul_zero, zero_add] at hbell
            rw [hfb.2.2.2.2.2.2.2.2.2.2.1 hn0]; dsimp only [P, reachEffParams]
            have hs1 : (⟨0, hn0⟩ : Fin n).succ = ⟨1, by omega⟩ := Fin.ext rfl
            rw [hs1]; linarith) s
  refine ⟨P, hP, ?_, ?_, ?_, fun s ↦ by linarith [hval_eq s], ?_⟩
  · intro s _; simp
  · intro s hs
    have hse : s = .sink := by simpa using hs
    subst hse
    rw [AbsorbingMDP.switchable_iff]; rintro ⟨_, a, ha⟩
    have h1 : π (.inl .sink) = a := rfl
    rw [← h1, hπ.appeal_self] at ha; exact lt_irrefl _ ha
  · intro u hu
    cases u with
    | inl fs => exact absurd rfl (hu fs)
    | inr b =>
      rw [AbsorbingMDP.switchable_iff]; rintro ⟨hns, _⟩
      cases b <;> exact hns (by simp)
  · exact reachEffParams_appeal_eq hn π hπ hP hval_eq

/-- **Theorem (`thm:fullconstruction2`, `reachability.tex:167-169`)**:
for any `n ≥ 8`, `reachMDP n hn` is an `N = 6 * n + 4`-state reachability-criterion MDP on which
Greedy PI starting from `reachAllZeroPolicy n` visits all `2 ^ n` binary configurations before
reaching the optimal policy, taking at least `2 ^ n - 1` switches (`2 ^ n` iterations, i.e.,
`2^{Ω(N)}`). -/
theorem theorem_reachability_greedy {n : ℕ} (hn : 8 ≤ n)
    (πs : ℕ → AbsorbingMDP.Policy (ReachState n) (ReachAction n))
    (h0 : πs 0 = reachAllZeroPolicy n)
    (hstep : ∀ t, (reachMDP n hn).IsGreedyStep (πs t) (πs (t + 1))) :
    Fintype.card (ReachState n) = 6 * n + 4 ∧
    ∃ (T : ℕ) (ts : Fin (2 ^ n) → ℕ),
      StrictMono ts ∧
      ts ⟨0, by positivity⟩ = 0 ∧
      ts ⟨2 ^ n - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ = T ∧
      2 ^ n - 1 ≤ T ∧
      (∀ m : Fin (2 ^ n), ∃ B : Fin n → Bool,
        FullStrongInvariant B (projFullPolicy Sum.inl (fun _ ↦ Equiv.refl _) (πs (ts m))) ∧
        bitVal B = m.val) ∧
      (∀ t < T, ∃ u, (reachMDP n hn).Switchable (πs t) u) ∧
      (reachMDP n hn).IsLocallyOptimal (πs T) :=
  ⟨card_reachState (by omega),
   theorem_full_embedded (reachMDP n hn) Sum.inl (fun _ ↦ Equiv.refl _) (3 / 8)
     (reachEffParams_matches hn) πs (by funext s; simp [h0]) hstep⟩

end Papers.arxiv_2212_00083
