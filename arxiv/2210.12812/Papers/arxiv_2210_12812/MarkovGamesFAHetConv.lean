module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812v2, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12812.MarkovGamesFAHetAlgo

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# State-Varying Function-Approximation Convergence for Algorithm 7

Formalization of the active-state convergence theorem (`thm:Markov_game_convergence_func`,
`Appendix.tex` lines 1562–1576) and unregularized `ε`-in-class Nash equilibrium corollary
(`cor:MG_relation_unreg` FA generalization, `Appendix.tex` lines 1536–1716) for Algorithm 7
(`faHetMGONPGIter`) from Pattathil, Zhang, and Ozdaglar, *Symmetric (Optimistic) Natural Policy
Gradient for Multi-agent Learning with Parameter Convergence* (`arXiv:2210.12812v2`).

## Main declarations

* `thm_Markov_game_convergence_func`: last-iterate `Q`-value, global active-state `ℓ²` parameter,
  and per-state `l2Dist` convergence with explicit logarithmic `T_in`, `T_out` scaling with the
  active-state count `D = faHetActiveCount S D₁ D₂`, repaired `1 / τ²` sensitivity, and feature
  left-inverse Frobenius constant `F`.
* `cor_MG_relation_unreg_func`: unregularized `ε`-in-class NE guarantee for Algorithm 7.
-/

public section

open Filter Set Topology MeasureTheory InformationTheory GameTheory
open ProbabilityTheory (IsProbDist isProbDist_iff l2Dist l2Dist_nonneg)
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### 1. Shared private helpers -/

section PrivateHelpers

private lemma isUnit_det_of_imp_loc {D : Type*} [Fintype D] [DecidableEq D]
    (M : Matrix D D ℝ) (hM : Nonempty D → IsUnit M.det) : IsUnit M.det := by
  by_cases h : Nonempty D
  · exact hM h
  · have : IsEmpty D := not_nonempty_iff.mp h
    rw [Matrix.det_isEmpty]
    exact isUnit_one

private lemma l2Dist_le_of_sum_l2NormSq_le_dep {S : Type*} {D : S → Type*} [Fintype S]
    [∀ s, Fintype (D s)] {f g : ∀ s, D s → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hsum : ∑ s : S, l2NormSq (f s - g s) ≤ ε ^ 2) (s : S) :
    l2Dist (f s) (g s) ≤ ε := by
  have h1 : l2Dist (f s) (g s) ^ 2 ≤ ε ^ 2 := by
    rw [← l2NormSq_sub_eq_l2Dist_sq]
    exact (Finset.single_le_sum (f := fun s' ↦ l2NormSq (f s' - g s'))
      (fun s' _ ↦ l2NormSq_nonneg _) (Finset.mem_univ s)).trans hsum
  have hs := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (l2Dist_nonneg _ _), Real.sqrt_sq hε] at hs

private lemma hetMG_half_and_box_norm {A B D₁' D₂' : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [Fintype D₁'] [Fintype D₂']
    {γ τ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ0 : 0 < τ)
    {n_card : ℕ} (hA_le : Fintype.card A ≤ n_card) (hB_le : Fintype.card B ≤ n_card) :
    let n : ℝ := (n_card : ℝ)
    let U_opt := (1 + τ * Real.log n) / (1 - γ)
    let U := U_opt + τ / 2
    let M_half := 1 / (2 * (1 - γ)) + (γ / 2) * (τ * Real.log n / (1 - γ)) + τ / 2
    let shiftAB := τ * (Real.log (Fintype.card B) - Real.log (Fintype.card A))
    let a0 := min 0 (shiftAB / (1 - γ))
    let b0 := max 0 (shiftAB / (1 - γ))
    0 ≤ M_half ∧ M_half ≤ U ∧
      (1 / (1 - γ) + γ * b0 + τ / 2 - (γ * a0 - τ / 2)) / 2 ≤ M_half ∧
      ∀ Qs : Matrix D₁' D₂' ℝ,
        (∀ a b, γ * a0 - τ / 2 ≤ Qs a b ∧ Qs a b ≤ 1 / (1 - γ) + γ * b0 + τ / 2) →
        ‖Qs‖ ≤ U := by
  intro n U_opt U M_half shiftAB a0 b0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hn_card1 : 1 ≤ n_card := (Nat.succ_le_of_lt (Fintype.card_pos (α := A))).trans hA_le
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_card1
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hM_nn : 0 ≤ M_half := by dsimp only [M_half]; positivity
  have hM_le_U : M_half ≤ U := by
    have h1 : 1 / (2 * (1 - γ)) ≤ 1 / (1 - γ) :=
      (div_le_div_iff₀ (by positivity) h1γ).mpr (by linarith only [h1γ])
    have h2 : (γ / 2) * (τ * Real.log n / (1 - γ)) ≤ τ * Real.log n / (1 - γ) :=
      mul_le_of_le_one_left (by positivity) (by linarith only [hγ1])
    have heq : 1 / (1 - γ) + τ * Real.log n / (1 - γ) + τ / 2 = U := by
      dsimp only [U, U_opt]; ring
    dsimp only [M_half]; linarith only [h1, h2, heq]
  obtain ⟨ha0, hb0, ha_lo, hb_hi, _, _, hba_diff⟩ :=
    mgHetShift_bounds (A := A) (B := B) hγ1 hτ0.le n_card hA_le hB_le
  have hhalf_le : (1 / (1 - γ) + γ * b0 + τ / 2 - (γ * a0 - τ / 2)) / 2 ≤ M_half := by
    have hmul : (γ / 2) * (b0 - a0) ≤ (γ / 2) * (τ * Real.log n / (1 - γ)) :=
      mul_le_mul_of_nonneg_left hba_diff (div_nonneg hγ0 zero_le_two)
    have heq : (1 / (1 - γ) + γ * b0 + τ / 2 - (γ * a0 - τ / 2)) / 2 =
        1 / (2 * (1 - γ)) + (γ / 2) * (b0 - a0) + τ / 2 := by
      field_simp [h1γ.ne']; ring
    dsimp only [M_half]
    linarith only [heq, hmul]
  refine ⟨hM_nn, hM_le_U, hhalf_le, fun Qs hQ ↦
    norm_matrix_le_of_Icc (hM_nn.trans hM_le_U) fun a b ↦ ?_⟩
  have hga : -(τ * Real.log n / (1 - γ)) ≤ γ * a0 := by
    have : a0 ≤ γ * a0 := by nlinarith only [ha0, hγ1]
    linarith only [ha_lo, this]
  have hgb : γ * b0 ≤ τ * Real.log n / (1 - γ) := by
    have : γ * b0 ≤ b0 := by nlinarith only [hb0, hγ1]
    linarith only [hb_hi, this]
  have h1nn : 0 ≤ 1 / (1 - γ) := div_nonneg zero_le_one h1γ.le
  have heq : 1 / (1 - γ) + τ * Real.log n / (1 - γ) + τ / 2 = U := by
    dsimp only [U, U_opt]; ring
  exact ⟨by linarith only [(hQ a b).1, hga, h1nn, heq],
    by linarith only [(hQ a b).2, hgb, heq]⟩

private lemma hetMG_inner_val_bound {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    {M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ} {M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ}
    (hM₁ : ∀ s, Nonempty (D₁ s) → IsUnit (M₁ s).det)
    (hM₂ : ∀ s, Nonempty (D₂ s) → IsUnit (M₂ s).det)
    (G : ZeroSumMarkovGame S A B) {τ η ε_v : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {n_card : ℕ} (hA_le : Fintype.card A ≤ n_card) (hB_le : Fintype.card B ≤ n_card)
    (hη_eq : η = mgONPGStepsize G.γ τ n_card) (hεv_pos : 0 < ε_v)
    {t_in : ℕ} (ht_in1 : 1 ≤ t_in)
    (hdec_val : (1 - η * τ / 2) ^ (t_in - 1) *
        (((1 + τ * Real.log (n_card : ℝ)) / (1 - G.γ) + τ / 2) *
          (4 + 17 * (Real.log (Fintype.card A) + Real.log (Fintype.card B)))) ^ 2 ≤ ε_v ^ 2) :
    let shiftAB := τ * (Real.log (Fintype.card B) - Real.log (Fintype.card A))
    let a0 := min 0 (shiftAB / (1 - G.γ))
    let b0 := max 0 (shiftAB / (1 - G.γ))
    ∀ (s : S), Nonempty (D₁ s) ∨ Nonempty (D₂ s) →
      ∀ (Q : Matrix A B ℝ),
      (∀ a b, G.γ * a0 - τ / 2 ≤ Q a b ∧ Q a b ≤ 1 / (1 - G.γ) + G.γ * b0 + τ / 2) →
      let Qs := splitMat (e₁ s) (e₂ s) Q
      let sT := onpgFAIter (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) (M₂ s) Qs η τ 0 0 t_in
      |entrRegMatrixPayoff Q τ (unsplitVec (e₁ s) (logLinearPolicy (R := R₁ s) (M₁ s) sT.θ))
          (unsplitVec (e₂ s) (logLinearPolicy (R := R₂ s) (M₂ s) sT.ν)) -
        entrRegMatrixValue (hetFAProjQ (e₁ s) (e₂ s) Q) τ| ≤ ε_v := by
  intro shiftAB a0 b0 s _ Q hQ Qs sT
  have : Nonempty (D₁ s ⊕ R₁ s) := ⟨e₁ s (Classical.arbitrary A)⟩
  have : Nonempty (D₂ s ⊕ R₂ s) := ⟨e₂ s (Classical.arbitrary B)⟩
  have hn_card1 : 1 ≤ n_card := (Nat.succ_le_of_lt (Fintype.card_pos (α := A))).trans hA_le
  obtain ⟨hη0, hstep1, hstep2⟩ := hη_eq ▸
    mgONPGStepsize_valid_shift G.hγ_nonneg G.hγ_lt_one hτ0 hτ1 hn_card1 (half_pos hτ0).le le_rfl
  obtain ⟨hM_nn, hM_le_U, hhalf_le, hbox_norm⟩ := hetMG_half_and_box_norm
    (D₁' := D₁ s ⊕ R₁ s) (D₂' := D₂ s ⊕ R₂ s) G.hγ_nonneg G.hγ_lt_one hτ0 hA_le hB_le
  have hητ_le : η * τ / 2 ≤ 1 := by nlinarith only [hstep1, hM_nn, hη0]
  have hL_nn : 0 ≤ Real.log (Fintype.card A) + Real.log (Fintype.card B) := add_nonneg
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A)))
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := B)))
  have hlogn_nn : 0 ≤ Real.log (n_card : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn_card1)
  have h1γ := G.one_sub_gamma_pos
  have hBv_nn : 0 ≤ ((1 + τ * Real.log (n_card : ℝ)) / (1 - G.γ) + τ / 2) *
      (4 + 17 * (Real.log (Fintype.card A) + Real.log (Fintype.card B))) := by positivity
  let F_s := max (matrixFrobSq (leftInvBlock (R := R₁ s) (M₁ s) * pTildeMatrix (D₁ s) (R₁ s)))
    (matrixFrobSq (leftInvBlock (R := R₂ s) (M₂ s) * pTildeMatrix (D₂ s) (R₂ s)))
  have hFs_nn : 0 ≤ F_s := le_trans (matrixFrobSq_nonneg _) (le_max_left _ _)
  have hQs_box : ∀ a b,
      G.γ * a0 - τ / 2 ≤ Qs a b ∧ Qs a b ≤ 1 / (1 - G.γ) + G.γ * b0 + τ / 2 :=
    fun a b ↦ hQ ((e₁ s).symm a) ((e₂ s).symm b)
  have hu := (fa_inner_value_and_param_uniform_bound_gen (isUnit_det_of_imp_loc (M₁ s) (hM₁ s))
    (isUnit_det_of_imp_loc (M₂ s) (hM₂ s)) Qs hτ0 hη0 hM_nn hM_le_U hFs_nn hQs_box hhalf_le
    (hbox_norm Qs hQs_box) (le_max_left _ _) (le_max_right _ _) hstep1 hstep2 (t_in - 1)).1
  rw [Nat.sub_add_cancel ht_in1, ← Fintype.card_congr (e₁ s), ← Fintype.card_congr (e₂ s)] at hu
  have hpay : entrRegMatrixPayoff Q τ
        (unsplitVec (e₁ s) (logLinearPolicy (R := R₁ s) (M₁ s) sT.θ))
        (unsplitVec (e₂ s) (logLinearPolicy (R := R₂ s) (M₂ s) sT.ν)) =
      entrRegMatrixPayoff Qs τ (logLinearPolicy (R := R₁ s) (M₁ s) sT.θ)
        (logLinearPolicy (R := R₂ s) (M₂ s) sT.ν) := by
    simpa only [Qs, unsplitMat_splitMat] using
      entrRegMatrixPayoff_unsplitMat (e₁ s) (e₂ s) Qs τ
        (logLinearPolicy (R := R₁ s) (M₁ s) sT.θ)
        (logLinearPolicy (R := R₂ s) (M₂ s) sT.ν)
  rw [hpay, entrRegMatrixValue_hetFAProjQ_eq (e₁ s) (e₂ s) Q hτ0.le]
  exact hu.trans (mgSqrt_mul_le_of_sq (pow_nonneg (by linarith only [hητ_le]) _) hBv_nn
    hεv_pos.le hdec_val)

end PrivateHelpers

/-! ### 2. `thm:Markov_game_convergence_func` and `cor:MG_relation_unreg` -/

section StateVaryingFAConvergence

/-- **Theorem `thm:Markov_game_convergence_func` (`Appendix.tex` lines 1562–1576), full
state-varying active-action form**: under state-varying active/redundant action splits
`e₁ s : A ≃ D₁ s ⊕ R₁ s`, `e₂ s : B ≃ D₂ s ⊕ R₂ s` with invertible active feature blocks `M₁ s`,
`M₂ s` and left-inverse Frobenius bound `F ≥ 1`, `0 < τ ≤ 1`, `ε > 0`, and stepsize
`η = mgONPGStepsize G.γ τ n`, Algorithm 7 (`faHetMGONPGIter`) achieves `‖Q_{t_out} s - Q*_τ s‖ ≤ ε`
for all `s`, global `ℓ²` parameter error `≤ ε²` (summing strictly over active states with `T_outer`
and `T_inner` scaling logarithmically with the active-state count `D = faHetActiveCount S D₁ D₂`),
and per-state `l2Dist ≤ ε` within explicit logarithmic thresholds `T_in`, `T_out`. -/
theorem thm_Markov_game_convergence_func {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    {M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ} {M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ}
    (hM₁ : ∀ s, Nonempty (D₁ s) → IsUnit (M₁ s).det)
    (hM₂ : ∀ s, Nonempty (D₂ s) → IsUnit (M₂ s).det)
    (G : ZeroSumMarkovGame S A B) {τ F ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hF1 : 1 ≤ F) (hε : 0 < ε)
    (hF₁ : ∀ s, matrixFrobSq (leftInvBlock (R := R₁ s) (M₁ s) * pTildeMatrix (D₁ s) (R₁ s)) ≤ F)
    (hF₂ : ∀ s, matrixFrobSq (leftInvBlock (R := R₂ s) (M₂ s) * pTildeMatrix (D₂ s) (R₂ s)) ≤ F) :
    let n_card := max (Fintype.card A) (Fintype.card B)
    let n : ℝ := (n_card : ℝ)
    let D_card : ℝ := (faHetActiveCount S D₁ D₂ : ℝ)
    let η := mgONPGStepsize G.γ τ n_card
    let U_opt := (1 + τ * Real.log n) / (1 - G.γ)
    let U := U_opt + τ / 2
    let L := Real.log (Fintype.card A) + Real.log (Fintype.card B)
    let B_val := U * (4 + 17 * L)
    let B_param := F * (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * ((2 + 16 * L) * U ^ 2 / τ ^ 2)
    let M_sens := 3 * D_card * n * F / τ * (1 + 2 * n * U_opt / τ)
    let ε_Q := ε / M_sens
    let ε_v := min ((1 - G.γ) * (τ / 2)) ((1 - G.γ) * ε_Q / 2)
    let R_in := max (B_val ^ 2 / ε_v ^ 2) (4 * D_card * B_param / ε ^ 2)
    let R_out := 2 * U_opt / ε_Q
    ∃ T_in T_out : ℕ,
      (T_in : ℝ) ≤ (2 / (η * τ)) * Real.log (max 1 R_in) + 2 ∧
      (T_out : ℝ) ≤ (1 / (1 - G.γ)) * Real.log (max 1 R_out) + 2 ∧
      ∀ t_in ≥ T_in, ∀ t_out ≥ T_out,
        (∀ s, ‖(faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η t_in t_out).Q s -
            mgFAHetOptQ e₁ e₂ G τ s‖ ≤ ε) ∧
        (∑ s, l2NormSq (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out s -
            mgFAHetOptTheta e₁ e₂ M₁ G τ s) ≤ ε ^ 2) ∧
        (∑ s, l2NormSq (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out s -
            mgFAHetOptNu e₁ e₂ M₂ G τ s) ≤ ε ^ 2) ∧
        (∀ s, max
            (l2Dist (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out s)
              (mgFAHetOptTheta e₁ e₂ M₁ G τ s))
            (l2Dist (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out s)
              (mgFAHetOptNu e₁ e₂ M₂ G τ s)) ≤ ε) := by
  classical
  intro n_card n D_card η U_opt U L B_val B_param M_sens ε_Q ε_v R_in R_out
  have h1γ := G.one_sub_gamma_pos
  have hA_le : Fintype.card A ≤ n_card := le_max_left _ _
  have hB_le : Fintype.card B ≤ n_card := le_max_right _ _
  have hn_card1 : 1 ≤ n_card := (Nat.succ_le_of_lt (Fintype.card_pos (α := A))).trans hA_le
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_card1
  have hD1 : (1 : ℝ) ≤ D_card := Nat.one_le_cast.mpr (one_le_faHetActiveCount S D₁ D₂)
  have hD_pos : 0 < D_card := lt_of_lt_of_le zero_lt_one hD1
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hUopt_nn : 0 ≤ U_opt := by dsimp only [U_opt]; positivity
  have hL_nn : 0 ≤ L := add_nonneg
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A)))
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := B)))
  have hF0 : 0 ≤ F := zero_le_one.trans hF1
  have hBp_nn : 0 ≤ B_param := by dsimp only [B_param, U]; positivity
  obtain ⟨hMs_ge1, hsens_raw⟩ := mgSens_term_le_fa hD1 hn1 hUopt_nn hτ0 hτ1 hF1 hε
  have hεQ_pos : 0 < ε_Q := div_pos hε (lt_of_lt_of_le zero_lt_one hMs_ge1)
  have hεv_pos : 0 < ε_v := lt_min (by positivity) (by positivity)
  let M_half := 1 / (2 * (1 - G.γ)) + (G.γ / 2) * (τ * Real.log n / (1 - G.γ)) + τ / 2
  obtain ⟨hη0, hstep1, hstep2⟩ : 0 < η ∧ 2 * η * (τ + M_half) ≤ 1 ∧ 4 * η * M_half ≤ 1 :=
    mgONPGStepsize_valid_shift G.hγ_nonneg G.hγ_lt_one hτ0 hτ1 hn_card1 (half_pos hτ0).le le_rfl
  have hM_nn : 0 ≤ M_half := by dsimp only [M_half]; have := G.hγ_nonneg; positivity
  have hητ_pos : 0 < η * τ := mul_pos hη0 hτ0
  have hητ_le : η * τ / 2 ≤ 1 := by nlinarith only [hstep1, hM_nn, hη0]
  let x_in : ℝ := (2 / (η * τ)) * Real.log (max 1 R_in)
  let x_out : ℝ := (1 / (1 - G.γ)) * Real.log (max 1 R_out)
  refine ⟨Nat.ceil x_in + 1, Nat.ceil x_out + 1,
    mgNatCeil_add_one_le (mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))),
    mgNatCeil_add_one_le (mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))),
    fun t_in ht_in t_out ht_out ↦ ?_⟩
  obtain ⟨ht_in1, hge_in⟩ := mgGe_of_ge_nat_ceil_add_one ht_in
  obtain ⟨_, hge_out'⟩ := mgGe_of_ge_nat_ceil_add_one ht_out
  have hge_out : x_out ≤ (t_out : ℝ) := hge_out'.trans (by exact_mod_cast Nat.sub_le t_out 1)
  have ht_in_eq : (t_in - 1) + 1 = t_in := Nat.sub_add_cancel ht_in1
  have hdec_val := mgDecay_of_ge_max_log_left hητ_pos hητ_le (sq_nonneg B_val)
    (sq_pos_of_pos hεv_pos) hge_in
  have hdec_param := mgDecay_of_ge_max_log_right hητ_pos hητ_le (by positivity)
    (sq_pos_of_pos hε) hge_in
  have hinner_val := hetMG_inner_val_bound e₁ e₂ hM₁ hM₂ G hτ0 hτ1 hA_le hB_le rfl hεv_pos
    ht_in1 hdec_val
  have hQ_all := fun s ↦ faHetMGONPG_Q_bound_and_err e₁ e₂ M₁ M₂ G hτ0 (half_pos hτ0).le
    hεv_pos.le (min_le_left _ _) n_card hA_le hB_le t_in hinner_val t_out s
  have hQ_err_εQ : ∀ s,
      ‖(faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η t_in t_out).Q s - mgFAHetOptQ e₁ e₂ G τ s‖ ≤ ε_Q :=
    fun s ↦ mgQErr_le_of_iter_bound G.hγ_nonneg G.hγ_lt_one hUopt_nn hεQ_pos hεv_pos
      (min_le_right _ _) hge_out (hQ_all s).2
  have hsens_state : ∀ s,
      (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s)) *
        matrixFrobSq ((faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η t_in t_out).Q s -
          mgFAHetOptQ e₁ e₂ G τ s) ≤ ε ^ 2 / (2 * D_card) := fun s ↦ by
    have hQopt_norm := (mgFAHetOptQ_mem_Icc e₁ e₂ G hτ0.le n_card hA_le hB_le s).2
    have hA_real : (Fintype.card A : ℝ) ≤ n := by
      simpa only [n] using (Nat.cast_le (α := ℝ)).mpr hA_le
    have hB_real : (Fintype.card B : ℝ) ≤ n := by
      simpa only [n] using (Nat.cast_le (α := ℝ)).mpr hB_le
    have hcard_mul : (Fintype.card A : ℝ) * (Fintype.card B : ℝ) ≤ n ^ 2 := by
      have := mul_le_mul hA_real hB_real (Nat.cast_nonneg _) (le_trans zero_le_one hn1)
      linarith only [this, show n * n = n ^ 2 by ring]
    have hFopt : matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s) ≤ n ^ 2 * U_opt ^ 2 :=
      (matrixFrobSq_le_card_mul_norm_sq _).trans (mul_le_mul hcard_mul
        (pow_le_pow_left₀ (norm_nonneg _) hQopt_norm 2) (sq_nonneg _) (sq_nonneg n))
    have hFdiff : matrixFrobSq ((faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η t_in t_out).Q s -
          mgFAHetOptQ e₁ e₂ G τ s) ≤ n ^ 2 * ε_Q ^ 2 :=
      (matrixFrobSq_le_card_mul_norm_sq _).trans (mul_le_mul hcard_mul
        (pow_le_pow_left₀ (norm_nonneg _) (hQ_err_εQ s) 2) (sq_nonneg _) (sq_nonneg n))
    have hfac : (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * matrixFrobSq (mgFAHetOptQ e₁ e₂ G τ s)) ≤
        (4 / τ ^ 2) * (F + (4 / τ ^ 2) * F * (n ^ 2 * U_opt ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFopt (by positivity))) (by positivity)
    exact (mul_le_mul hfac hFdiff (matrixFrobSq_nonneg _) (by positivity)).trans hsens_raw
  have hinner_state : ∀ s, Nonempty (D₁ s) ∨ Nonempty (D₂ s) →
      let Qs := splitMat (e₁ s) (e₂ s) ((faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η t_in t_out).Q s)
      let zS := entrRegMatrixSaddle (mgFAProjQ Qs) τ
      l2NormSq (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out s -
          onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) Qs τ zS.2) ≤ ε ^ 2 / (4 * D_card) ∧
      l2NormSq (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out s -
          onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s) Qs τ zS.1) ≤ ε ^ 2 / (4 * D_card) :=
    fun s hs ↦ by
      dsimp only
      set Qs := splitMat (e₁ s) (e₂ s) ((faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η t_in t_out).Q s)
      set zS := entrRegMatrixSaddle (mgFAProjQ Qs) τ
      have : Nonempty (D₁ s ⊕ R₁ s) := ⟨e₁ s (Classical.arbitrary A)⟩
      have : Nonempty (D₂ s ⊕ R₂ s) := ⟨e₂ s (Classical.arbitrary B)⟩
      obtain ⟨hM_nn', hM_le_U', hhalf_le', hbox_norm'⟩ := hetMG_half_and_box_norm
        (D₁' := D₁ s ⊕ R₁ s) (D₂' := D₂ s ⊕ R₂ s) G.hγ_nonneg G.hγ_lt_one hτ0 hA_le hB_le
      have hQs_box : ∀ a b,
          G.γ * min 0 (τ * (Real.log (Fintype.card B) - Real.log (Fintype.card A)) / (1 - G.γ)) -
            τ / 2 ≤ Qs a b ∧
          Qs a b ≤ 1 / (1 - G.γ) + G.γ * max 0 (τ * (Real.log (Fintype.card B) -
            Real.log (Fintype.card A)) / (1 - G.γ)) + τ / 2 :=
        fun a b ↦ (hQ_all s).1 ((e₁ s).symm a) ((e₂ s).symm b)
      have hu := (fa_inner_value_and_param_uniform_bound_gen
        (isUnit_det_of_imp_loc (M₁ s) (hM₁ s)) (isUnit_det_of_imp_loc (M₂ s) (hM₂ s)) Qs
        hτ0 hη0 hM_nn' hM_le_U' hF0 hQs_box hhalf_le' (hbox_norm' Qs hQs_box) (hF₁ s) (hF₂ s)
        hstep1 hstep2 (t_in - 1)).2.2
      rw [ht_in_eq, ← Fintype.card_congr (e₁ s), ← Fintype.card_congr (e₂ s)] at hu
      have hbd : (1 - η * τ / 2) ^ (t_in - 1) * B_param ≤ ε ^ 2 / (4 * D_card) :=
        (le_div_iff₀ (by positivity : 0 < 4 * D_card)).mpr (by linarith only [hdec_param])
      rw [faHetMGONPGTheta_apply_active e₁ e₂ M₁ M₂ G τ η t_in t_out hs,
        faHetMGONPGNu_apply_active e₁ e₂ M₁ M₂ G τ η t_in t_out hs]
      exact ⟨by linarith only [hu, hbd, l2NormSq_nonneg ((onpgFAIter (R₁ := R₁ s) (R₂ := R₂ s)
          (M₁ s) (M₂ s) Qs η τ 0 0 t_in).ν -
          onpgFALimitNu (R₁ := R₁ s) (R₂ := R₂ s) (M₂ s) Qs τ zS.1)],
        by linarith only [hu, hbd, l2NormSq_nonneg ((onpgFAIter (R₁ := R₁ s) (R₂ := R₂ s)
          (M₁ s) (M₂ s) Qs η τ 0 0 t_in).θ -
          onpgFALimitTheta (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) Qs τ zS.2)]⟩
  let S_act := Finset.univ.filter (fun s : S ↦ Nonempty (D₁ s) ∨ Nonempty (D₂ s))
  have hSact_le : (S_act.card : ℝ) ≤ D_card :=
    Nat.cast_le.mpr (card_filter_active_le_faHetActiveCount D₁ D₂)
  have hsum_θ : ∑ s : S, l2NormSq (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out s -
      mgFAHetOptTheta e₁ e₂ M₁ G τ s) ≤ ε ^ 2 := by
    have hsplit : ∑ s : S, l2NormSq (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out s -
          mgFAHetOptTheta e₁ e₂ M₁ G τ s) =
        ∑ s ∈ S_act, l2NormSq (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out s -
          mgFAHetOptTheta e₁ e₂ M₁ G τ s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun s : S ↦ Nonempty (D₁ s) ∨ Nonempty (D₂ s))]
      suffices hzero : ∑ s ∈ Finset.univ.filter (fun s : S ↦ ¬(Nonempty (D₁ s) ∨ Nonempty (D₂ s))),
          l2NormSq (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out s -
            mgFAHetOptTheta e₁ e₂ M₁ G τ s) = 0 by
        rw [hzero, add_zero]
      exact Finset.sum_eq_zero fun s hs ↦ by
        have hD₁ : IsEmpty (D₁ s) :=
          not_nonempty_iff.mp fun h ↦ (Finset.mem_filter.mp hs).2 (Or.inl h)
        simp [l2NormSq_apply]
    rw [hsplit]
    calc ∑ s ∈ S_act, l2NormSq (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out s -
            mgFAHetOptTheta e₁ e₂ M₁ G τ s)
        ≤ ∑ _s ∈ S_act, (ε ^ 2 / D_card) := Finset.sum_le_sum fun s hs ↦ by
          have hact : Nonempty (D₁ s) ∨ Nonempty (D₂ s) := (Finset.mem_filter.mp hs).2
          have hdec := (faHetMGONPG_param_decomp e₁ e₂ M₁ M₂ G hτ0 hF₁ hF₂
            (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η t_in t_out).Q
            (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out)
            (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out) s).1
          have heq : 2 * (ε ^ 2 / (4 * D_card)) + ε ^ 2 / (2 * D_card) = ε ^ 2 / D_card := by
            field_simp [hD_pos.ne']; ring
          linarith only [hdec, (hinner_state s hact).1, hsens_state s, heq]
      _ = (S_act.card : ℝ) * (ε ^ 2 / D_card) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D_card * (ε ^ 2 / D_card) := mul_le_mul_of_nonneg_right hSact_le (by positivity)
      _ = ε ^ 2 := by field_simp [hD_pos.ne']
  have hsum_ν : ∑ s : S, l2NormSq (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out s -
      mgFAHetOptNu e₁ e₂ M₂ G τ s) ≤ ε ^ 2 := by
    have hsplit : ∑ s : S, l2NormSq (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out s -
          mgFAHetOptNu e₁ e₂ M₂ G τ s) =
        ∑ s ∈ S_act, l2NormSq (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out s -
          mgFAHetOptNu e₁ e₂ M₂ G τ s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun s : S ↦ Nonempty (D₁ s) ∨ Nonempty (D₂ s))]
      suffices hzero : ∑ s ∈ Finset.univ.filter (fun s : S ↦ ¬(Nonempty (D₁ s) ∨ Nonempty (D₂ s))),
          l2NormSq (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out s -
            mgFAHetOptNu e₁ e₂ M₂ G τ s) = 0 by
        rw [hzero, add_zero]
      exact Finset.sum_eq_zero fun s hs ↦ by
        have hD₂ : IsEmpty (D₂ s) :=
          not_nonempty_iff.mp fun h ↦ (Finset.mem_filter.mp hs).2 (Or.inr h)
        simp [l2NormSq_apply]
    rw [hsplit]
    calc ∑ s ∈ S_act, l2NormSq (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out s -
            mgFAHetOptNu e₁ e₂ M₂ G τ s)
        ≤ ∑ _s ∈ S_act, (ε ^ 2 / D_card) := Finset.sum_le_sum fun s hs ↦ by
          have hact : Nonempty (D₁ s) ∨ Nonempty (D₂ s) := (Finset.mem_filter.mp hs).2
          have hdec := (faHetMGONPG_param_decomp e₁ e₂ M₁ M₂ G hτ0 hF₁ hF₂
            (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η t_in t_out).Q
            (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out)
            (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out) s).2
          have heq : 2 * (ε ^ 2 / (4 * D_card)) + ε ^ 2 / (2 * D_card) = ε ^ 2 / D_card := by
            field_simp [hD_pos.ne']; ring
          linarith only [hdec, (hinner_state s hact).2, hsens_state s, heq]
      _ = (S_act.card : ℝ) * (ε ^ 2 / D_card) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D_card * (ε ^ 2 / D_card) := mul_le_mul_of_nonneg_right hSact_le (by positivity)
      _ = ε ^ 2 := by field_simp [hD_pos.ne']
  exact ⟨fun s ↦ (hQ_err_εQ s).trans (div_le_self hε.le hMs_ge1), hsum_θ, hsum_ν,
    fun s ↦ max_le (l2Dist_le_of_sum_l2NormSq_le_dep hε.le hsum_θ s)
      (l2Dist_le_of_sum_l2NormSq_le_dep hε.le hsum_ν s)⟩

/-- **Unregularized `ε`-in-class NE corollary for Algorithm 7 (`cor:MG_relation_unreg`,
state-varying FA form)**: setting `τ = min 1 ((1 - γ) * ε / (4 * log n))` and
`η = mgONPGStepsize G.γ τ n` (`n = max |A| |B| ≥ 2`), explicit logarithmic iteration thresholds
yield an unregularized `ε`-in-class NE (`IsFAHetInClassEpsNashMG e₁ e₂ M₁ M₂ G 0 ε`). -/
theorem cor_MG_relation_unreg_func {S A B : Type*} {D₁ R₁ D₂ R₂ : S → Type*}
    [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [∀ s, Fintype (D₁ s)] [∀ s, Fintype (R₁ s)] [∀ s, DecidableEq (D₁ s)]
    [∀ s, Fintype (D₂ s)] [∀ s, Fintype (R₂ s)] [∀ s, DecidableEq (D₂ s)]
    (e₁ : ∀ s, A ≃ D₁ s ⊕ R₁ s) (e₂ : ∀ s, B ≃ D₂ s ⊕ R₂ s)
    {M₁ : ∀ s, Matrix (D₁ s) (D₁ s) ℝ} {M₂ : ∀ s, Matrix (D₂ s) (D₂ s) ℝ}
    (hM₁ : ∀ s, Nonempty (D₁ s) → IsUnit (M₁ s).det)
    (hM₂ : ∀ s, Nonempty (D₂ s) → IsUnit (M₂ s).det)
    (G : ZeroSumMarkovGame S A B) (hcard : 2 ≤ max (Fintype.card A) (Fintype.card B))
    {ε : ℝ} (hε : 0 < ε) :
    let n_card := max (Fintype.card A) (Fintype.card B)
    let n : ℝ := (n_card : ℝ)
    let τ := min 1 ((1 - G.γ) * ε / (4 * Real.log n))
    let η := mgONPGStepsize G.γ τ n_card
    let U_opt := (1 + τ * Real.log n) / (1 - G.γ)
    let U := U_opt + τ / 2
    let L := Real.log (Fintype.card A) + Real.log (Fintype.card B)
    let ε_Q := τ * (1 - G.γ) ^ 2 * ε / 24
    let ε_v := min ((1 - G.γ) * (τ / 2)) ((1 - G.γ) * ε_Q / 2)
    let B_val := U * (4 + 17 * L)
    let R_in := max (B_val ^ 2 / ε_v ^ 2) (2 * L / ((1 - G.γ) ^ 2 * ε / 12) ^ 2)
    let R_out := 2 * U_opt / ε_Q
    ∃ T_in T_out : ℕ,
      (T_in : ℝ) ≤ (4 / (1 - G.γ)) * (max 1 (4 * Real.log n / ((1 - G.γ) * ε)) +
        Real.log n + 1) * Real.log (max 1 R_in) + 2 ∧
      (T_out : ℝ) ≤ (1 / (1 - G.γ)) * Real.log (max 1 R_out) + 2 ∧
      ∀ t_in ≥ T_in, ∀ t_out ≥ T_out,
        IsFAHetInClassEpsNashMG e₁ e₂ M₁ M₂ G 0 ε
          (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out)
          (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out) := by
  intro n_card n τ η U_opt U L ε_Q ε_v B_val R_in R_out
  have h1γ := G.one_sub_gamma_pos
  have hA_le : Fintype.card A ≤ n_card := le_max_left _ _
  have hB_le : Fintype.card B ≤ n_card := le_max_right _ _
  have hn_gt1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr (lt_of_lt_of_le (by norm_num) hcard)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn_gt1
  have hτ0 : 0 < τ := lt_min zero_lt_one (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hUopt_nn : 0 ≤ U_opt := by dsimp only [U_opt]; positivity
  have hL_nn : 0 ≤ L := add_nonneg
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A)))
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := B)))
  have hεQ_pos : 0 < ε_Q := by dsimp only [ε_Q]; positivity
  have hεv_pos : 0 < ε_v := lt_min (by positivity) (by positivity)
  let M_half := 1 / (2 * (1 - G.γ)) + (G.γ / 2) * (τ * Real.log n / (1 - G.γ)) + τ / 2
  obtain ⟨hη0, hstep1, hstep2⟩ : 0 < η ∧ 2 * η * (τ + M_half) ≤ 1 ∧ 4 * η * M_half ≤ 1 :=
    mgONPGStepsize_valid_shift G.hγ_nonneg G.hγ_lt_one hτ0 hτ1
      ((Nat.succ_le_of_lt (Fintype.card_pos (α := A))).trans hA_le) (half_pos hτ0).le le_rfl
  have hM_nn : 0 ≤ M_half := by dsimp only [M_half]; have := G.hγ_nonneg; positivity
  have hητ_pos : 0 < η * τ := mul_pos hη0 hτ0
  have hητ_le : η * τ / 2 ≤ 1 := by nlinarith only [hstep1, hM_nn, hη0]
  have h2_div := two_div_mgONPGStepsize_mul_tau_le G.hγ_nonneg G.hγ_lt_one hε hcard
  let x_in : ℝ := (2 / (η * τ)) * Real.log (max 1 R_in)
  let x_out : ℝ := (1 / (1 - G.γ)) * Real.log (max 1 R_out)
  refine ⟨Nat.ceil x_in + 1, Nat.ceil x_out + 1, ?_,
    mgNatCeil_add_one_le (mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))),
    fun t_in ht_in t_out ht_out ↦ ?_⟩
  · have h1 := mgNatCeil_add_one_le (mul_nonneg (by positivity)
      (Real.log_nonneg (le_max_left (1 : ℝ) R_in)) : 0 ≤ x_in)
    have h2 := mul_le_mul_of_nonneg_right h2_div (Real.log_nonneg (le_max_left (1 : ℝ) R_in))
    linarith only [h1, h2]
  obtain ⟨ht_in1, hge_in⟩ := mgGe_of_ge_nat_ceil_add_one ht_in
  obtain ⟨_, hge_out'⟩ := mgGe_of_ge_nat_ceil_add_one ht_out
  have hge_out : x_out ≤ (t_out : ℝ) := hge_out'.trans (by exact_mod_cast Nat.sub_le t_out 1)
  have ht_in_eq : (t_in - 1) + 1 = t_in := Nat.sub_add_cancel ht_in1
  have hdec_val := mgDecay_of_ge_max_log_left hητ_pos hητ_le (by positivity)
    (sq_pos_of_pos hεv_pos) hge_in
  have hdec_kl := mgDecay_of_ge_max_log_right hητ_pos hητ_le (by positivity) (by positivity) hge_in
  have hinner_val := hetMG_inner_val_bound e₁ e₂ hM₁ hM₂ G hτ0 hτ1 hA_le hB_le rfl hεv_pos
    ht_in1 hdec_val
  have hQ_all := fun s ↦ faHetMGONPG_Q_bound_and_err e₁ e₂ M₁ M₂ G hτ0 (half_pos hτ0).le
    hεv_pos.le (min_le_left _ _) n_card hA_le hB_le t_in hinner_val t_out s
  have hQ_err : ∀ s,
      ‖(faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η t_in t_out).Q s - mgFAHetOptQ e₁ e₂ G τ s‖ ≤ ε_Q :=
    fun s ↦ mgQErr_le_of_iter_bound G.hγ_nonneg G.hγ_lt_one hUopt_nn hεQ_pos hεv_pos
      (min_le_right _ _) hge_out (hQ_all s).2
  have hl1_both : ∀ s,
      l1NormVec (hetPolicyG e₁ M₁ (faHetMGONPGTheta e₁ e₂ M₁ M₂ G τ η t_in t_out) s -
          mgFAHetOptPolicyG e₁ e₂ G τ s) ≤ (1 - G.γ) ^ 2 * ε / 6 ∧
      l1NormVec (hetPolicyH e₂ M₂ (faHetMGONPGNu e₁ e₂ M₁ M₂ G τ η t_in t_out) s -
          mgFAHetOptPolicyH e₁ e₂ G τ s) ≤ (1 - G.γ) ^ 2 * ε / 6 := fun s ↦ by
    by_cases hs : Nonempty (D₁ s) ∨ Nonempty (D₂ s)
    · have : Nonempty (D₁ s ⊕ R₁ s) := ⟨e₁ s (Classical.arbitrary A)⟩
      have : Nonempty (D₂ s ⊕ R₂ s) := ⟨e₂ s (Classical.arbitrary B)⟩
      set Q := (faHetMGONPGIter e₁ e₂ M₁ M₂ G τ η t_in t_out).Q s
      set Qs := splitMat (e₁ s) (e₂ s) Q
      set Qopt := splitMat (e₁ s) (e₂ s) (mgFAHetOptQ e₁ e₂ G τ s)
      set zS := entrRegMatrixSaddle (mgFAProjQ Qs) τ
      obtain ⟨hgS, hhS, _⟩ := entrRegMatrixSaddle_spec (mgFAProjQ Qs) hτ0.le
      obtain ⟨hM_nn', hM_le_U', hhalf_le', hbox_norm'⟩ := hetMG_half_and_box_norm
        (D₁' := D₁ s ⊕ R₁ s) (D₂' := D₂ s ⊕ R₂ s) G.hγ_nonneg G.hγ_lt_one hτ0 hA_le hB_le
      let F_s := max (matrixFrobSq (leftInvBlock (R := R₁ s) (M₁ s) * pTildeMatrix (D₁ s) (R₁ s)))
        (matrixFrobSq (leftInvBlock (R := R₂ s) (M₂ s) * pTildeMatrix (D₂ s) (R₂ s)))
      have hFs_nn : 0 ≤ F_s := le_trans (matrixFrobSq_nonneg _) (le_max_left _ _)
      have hQs_box : ∀ a b,
          G.γ * min 0 (τ * (Real.log (Fintype.card B) - Real.log (Fintype.card A)) / (1 - G.γ)) -
            τ / 2 ≤ Qs a b ∧
          Qs a b ≤ 1 / (1 - G.γ) + G.γ * max 0 (τ * (Real.log (Fintype.card B) -
            Real.log (Fintype.card A)) / (1 - G.γ)) + τ / 2 :=
        fun a b ↦ (hQ_all s).1 ((e₁ s).symm a) ((e₂ s).symm b)
      have hkl := (fa_inner_value_and_param_uniform_bound_gen
        (isUnit_det_of_imp_loc (M₁ s) (hM₁ s)) (isUnit_det_of_imp_loc (M₂ s) (hM₂ s)) Qs
        hτ0 hη0 hM_nn' hM_le_U' hFs_nn hQs_box hhalf_le' (hbox_norm' Qs hQs_box)
        (le_max_left _ _) (le_max_right _ _) hstep1 hstep2 (t_in - 1)).2.1
      rw [ht_in_eq, ← Fintype.card_congr (e₁ s), ← Fintype.card_congr (e₂ s)] at hkl
      set sT := onpgFAIter (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) (M₂ s) Qs η τ 0 0 t_in
      have h2kl : 2 * pairKL zS (onpgFAPolicy (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) (M₂ s) sT) ≤
          ((1 - G.γ) ^ 2 * ε / 12) ^ 2 := by
        have h1 : 2 * pairKL zS (onpgFAPolicy (R₁ := R₁ s) (R₂ := R₂ s) (M₁ s) (M₂ s) sT) ≤
            (1 - η * τ / 2) ^ (t_in - 1) * (2 * L) := by linarith only [hkl]
        exact h1.trans hdec_kl
      obtain ⟨hi1, hi2⟩ := l1_pair_le_of_pairKL (by positivity) hgS hhS
        (logLinearPolicy_mem_tildeDeltaPos_gen (M₁ s) sT.θ).1.1
        (logLinearPolicy_mem_tildeDeltaPos_gen (M₂ s) sT.ν).1.1
        (logLinearPolicy_mem_tildeDeltaPos_gen (M₁ s) sT.θ).2
        (logLinearPolicy_mem_tildeDeltaPos_gen (M₂ s) sT.ν).2 h2kl
      have hsm := (lemma_smooth_wrtQ_FA_gen Qs Qopt hτ0).1
      have hQdiff : ‖Qs - Qopt‖ ≤ ε_Q := by
        rw [show Qs - Qopt = splitMat (e₁ s) (e₂ s) (Q - mgFAHetOptQ e₁ e₂ G τ s) from
            (splitMat_sub (e₁ s) (e₂ s) Q (mgFAHetOptQ e₁ e₂ G τ s)).symm,
          norm_splitMat]
        exact hQ_err s
      have hsm_le : (2 / τ) * ‖Qs - Qopt‖ ≤ (1 - G.γ) ^ 2 * ε / 12 :=
        (mul_le_mul_of_nonneg_left hQdiff (by positivity)).trans_eq
          (by dsimp only [ε_Q]; field_simp [hτ0.ne']; ring)
      have hs1 : l1NormVec (zS.1 - splitVec (e₁ s) (mgFAHetOptPolicyG e₁ e₂ G τ s)) ≤
          (1 - G.γ) ^ 2 * ε / 12 := by
        rw [(mgFAHetOptPolicy_eq_saddle e₁ e₂ G hτ0 s).1]
        linarith only [hsm, hsm_le,
          l1NormVec_nonneg (zS.2 - (entrRegMatrixSaddle (mgFAProjQ Qopt) τ).2)]
      have hs2 : l1NormVec (zS.2 - splitVec (e₂ s) (mgFAHetOptPolicyH e₁ e₂ G τ s)) ≤
          (1 - G.γ) ^ 2 * ε / 12 := by
        rw [(mgFAHetOptPolicy_eq_saddle e₁ e₂ G hτ0 s).2.1]
        linarith only [hsm, hsm_le,
          l1NormVec_nonneg (zS.1 - (entrRegMatrixSaddle (mgFAProjQ Qopt) τ).1)]
      rw [← l1NormVec_splitVec (e₁ s), splitVec_sub, splitVec_hetPolicyG,
        faHetMGONPGTheta_apply_active e₁ e₂ M₁ M₂ G τ η t_in t_out hs,
        ← l1NormVec_splitVec (e₂ s), splitVec_sub, splitVec_hetPolicyH,
        faHetMGONPGNu_apply_active e₁ e₂ M₁ M₂ G τ η t_in t_out hs]
      exact ⟨(l1_tri_le_twice hi1 hs1).trans_eq (by ring),
        (l1_tri_le_twice hi2 hs2).trans_eq (by ring)⟩
    · have hD₁ : IsEmpty (D₁ s) := not_nonempty_iff.mp fun h ↦ hs (Or.inl h)
      have hD₂ : IsEmpty (D₂ s) := not_nonempty_iff.mp fun h ↦ hs (Or.inr h)
      rw [hetPolicyG_empty e₁ M₁ _ hD₁, hetPolicyH_empty e₂ M₂ _ hD₂,
        eq_uniform_of_mem_tildeDeltaHet_empty (e₁ s)
          ((isFAHetMGPolicy_mgFAHetOptPolicy e₁ e₂ G hτ0.le).1 s),
        eq_uniform_of_mem_tildeDeltaHet_empty (e₂ s)
          ((isFAHetMGPolicy_mgFAHetOptPolicy e₁ e₂ G hτ0.le).2 s)]
      simp only [sub_self, l1NormVec_zero]
      exact ⟨by positivity, by positivity⟩
  obtain ⟨hb1, hb2⟩ := mgUnregEps_budget_le (τ := τ) (ε := ε) h1γ hlog_pos (min_le_right 1 _)
  have hlog_le : τ * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) / (1 - G.γ) ≤
      τ * (Real.log n + Real.log n) / (1 - G.γ) := by
    have hlogA : Real.log (Fintype.card A) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast Fintype.card_pos (α := A)) (Nat.cast_le.mpr hA_le)
    have hlogB : Real.log (Fintype.card B) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast Fintype.card_pos (α := B)) (Nat.cast_le.mpr hB_le)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hlogA hlogB) hτ0.le) h1γ.le
  exact isFAHetInClassEpsNashMG_zero_of_l1_close e₁ e₂ G hτ0.le (by positivity) (by positivity) _ _
    (fun s ↦ (hl1_both s).1) (fun s ↦ (hl1_both s).2)
    (by linarith only [hb1, hlog_le]) (by linarith only [hb2, hlog_le])

end StateVaryingFAConvergence

end Papers.arxiv_2210_12812
