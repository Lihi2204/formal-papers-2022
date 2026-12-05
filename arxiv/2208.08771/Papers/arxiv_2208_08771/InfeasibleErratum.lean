module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Francisco N. C. Sobral,
   "Polynomial worst-case iteration complexity of quasi-Newton primal-dual interior point
   algorithms for linear programming", arXiv:2208.08771, https://arxiv.org/abs/2208.08771.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08771.FeasibleN2
public import Papers.arxiv_2208_08771.FeasibleNs
public import Papers.arxiv_2208_08771.InfeasibleComplexity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Counterexamples to Literal Claims (`arXiv:2208.08771`)

Explicit constructive counterexamples under standard Lean axioms showing that two literal
formulas printed in Gondzio and Sobral (2022) fail under all stated hypotheses, complementing the
repaired statements in `FeasibleNs` and `InfeasibleComplexity`:

1. `refutes_literal_infeasible_upper_comp_bound`: refutes the literal upper complementarity bound
   in Theorem 3 (`gs2.tex:3253-3254`, `[x^k + ᾱ_k Δx^k]_i [z^k + ᾱ_k Δz^k]_i ≤ γ⁻¹ μ(ᾱ)`),
   which printed the pre-QN Newton iterate `x^{k+1}_i z^{k+1}_i` instead of the post-QN iterate
   `x^{k+2}_i z^{k+2}_i` proved at `gs2.tex:3462-3490`.
2. `refutes_literal_ns_contraction_without_sigma`: refutes the literal `𝒩_s(γ)` one-step
   contraction inequality (`gs2.tex:2504-2505`), which omitted the factor `(1 - σ_k)` from
   `(1 - ᾱ_k (1 - σ_k)) μ_k` at `ᾱ_k = (1 - γ) l / (2 n³)`.
-/

public section

namespace Papers.arxiv_2208_08771

open Optimization.InteriorPoint
open scoped Matrix

section ErrataDisproofs

/-- **Counterexample to the literal upper complementarity bound in Theorem 3
(`gs2.tex:3253-3254`)**:
The literal inequality `[x^k + α_k Δx^k]_i [z^k + α_k Δz^k]_i ≤ γ⁻¹ μ(ᾱ)` printed in Theorem 3 is
false even under all hypotheses of Theorems 3 and 4, because the intermediate Newton iterate
`x^{k+1}_i z^{k+1}_i` can lie arbitrarily close to `γ⁻¹ μ_{k+1}` while the QN step strictly reduces
`μ_{k+2} = μ(ᾱ)` below `μ_{k+1}`. The intended post-QN bound `x^{k+2}_i z^{k+2}_i ≤ γ⁻¹ μ_{k+2}` is
proved in `infeasible_qn_step_inequalities`. -/
theorem refutes_literal_infeasible_upper_comp_bound :
    ¬ (∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]
        {A : Matrix m n ℝ} {b : m → ℝ} {c x0 xStar xk dxk xk1 dxk1 xk2 : n → ℝ}
        {lam0 lamStar lamk dlamk lamk1 dlamk1 lamk2 : m → ℝ}
        {z0 zStar zk dzk zk1 dzk1 zk2 : n → ℝ}
        {γ β ξ ν σk αk σk1 αbar σMin σMax αDec : ℝ},
        A.HasFullRowRank →
        IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
          xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2 →
        0 < γ → γ < 1 → 1 ≤ β → 0 < ξ →
        0 < σMin → σMin ≤ σk → σk ≤ σMax → σMin ≤ σk1 → σk1 ≤ σMax → σMax < 1 →
        0 < αDec → αDec + σMax ≤ 1 - σMin →
        infeasibleGammaLowerBound β σMin ≤ γ →
        x0 = infeasibleStartX n ξ → z0 = infeasibleStartX n ξ →
        A *ᵥ xStar = b → Aᵀ *ᵥ lamStar + zStar = c →
        (∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ) →
        xStar ⬝ᵥ zStar = 0 →
        0 ≤ ν → ν ≤ 1 →
        combinedResidual A b c x0 lam0 z0 ≠ 0 →
        combinedResidual A b c xk lamk zk = ν • combinedResidual A b c x0 lam0 z0 →
        InInfeasibleNsNbhd A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
          (ξ ^ 2) xk lamk zk →
        InfSufficientDecrease A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
          (ξ ^ 2) αDec xk lamk zk dxk dlamk dzk αk →
        0 < αk →
        αk ≤ min 1 (min (((1 + infeasibleC3 γ β
          (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec) * infeasibleOmega γ β ^ 2)⁻¹)
          (infeasibleC5 γ (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec)
            σMin (infeasibleKappa (infeasibleOmega γ β) (infeasibleC6 γ β σMax
              (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec))) /
            (Fintype.card n : ℝ) ^ 5)) →
        (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec *
          infeasibleC5 γ (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec)
            σMin (infeasibleKappa (infeasibleOmega γ β) (infeasibleC6 γ β σMax
              (infeasibleC3 γ β (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec))))⁻¹ *
          (Fintype.card n : ℝ) ^ 5 * αk ^ 2 ≤ αbar →
        αbar ≤ (infeasibleC3 γ β
          (vecNorm (combinedResidual A b c x0 lam0 z0)) ξ αDec)⁻¹ * αk →
        ∀ i, (xk + αk • dxk) i * (zk + αk • dzk) i ≤ compMeasure xk2 zk2 / γ) := by
  intro h
  let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]
  let b : Fin 1 → ℝ := ![1]
  let c : Fin 3 → ℝ := ![0, 1, 1]
  let xStar : Fin 3 → ℝ := ![1, 0, 0]
  let lamStar : Fin 1 → ℝ := 0
  let zStar : Fin 3 → ℝ := ![0, 1, 1]
  let x0 : Fin 3 → ℝ := infeasibleStartX (Fin 3) 1
  let lam0 : Fin 1 → ℝ := 0
  let z0 : Fin 3 → ℝ := infeasibleStartX (Fin 3) 1
  let xk : Fin 3 → ℝ := ![1, 17 / 2, 17 / 2]
  let lamk : Fin 1 → ℝ := ![-19 / 2]
  let zk : Fin 3 → ℝ := ![10, 1, 1]
  let dxk : Fin 3 → ℝ := ![0, -841 / 100, -841 / 100]
  let dlamk : Fin 1 → ℝ := ![941 / 100]
  let dzk : Fin 3 → ℝ := ![-991 / 100, 0, 0]
  let γ : ℝ := 9 / 10
  let β : ℝ := 1
  let ξ : ℝ := 1
  let ν : ℝ := 1 / 2
  let σMin : ℝ := 1 / 100
  let σMax : ℝ := 1 / 100
  let σk : ℝ := 1 / 100
  let σk1 : ℝ := 1 / 100
  let αDec : ℝ := 1 / 2
  let r0Norm : ℝ := vecNorm (combinedResidual A b c x0 lam0 z0)
  let C3 : ℝ := infeasibleC3 γ β r0Norm ξ αDec
  let ω : ℝ := infeasibleOmega γ β
  let C6 : ℝ := infeasibleC6 γ β σMax C3
  let κ : ℝ := infeasibleKappa ω C6
  let C5 : ℝ := infeasibleC5 γ C3 σMin κ
  let αk : ℝ := C5 / (Fintype.card (Fin 3) : ℝ) ^ 5
  let αbar : ℝ := C3⁻¹ * αk
  let xk1 : Fin 3 → ℝ := xk + αk • dxk
  let lamk1 : Fin 1 → ℝ := lamk + αk • dlamk
  let zk1 : Fin 3 → ℝ := zk + αk • dzk
  let vqn : Fin 3 ⊕ Fin 1 ⊕ Fin 3 → ℝ :=
    broydenBadStep (kktJacobian A xk zk)⁻¹ (secantS αk dxk dlamk dzk)
      (secantY A b c xk lamk zk xk1 lamk1 zk1) *ᵥ
      newtonRhs A b c xk1 lamk1 zk1 σk1
  let dxk1 : Fin 3 → ℝ := vqn ∘ Sum.inl
  let dlamk1 : Fin 1 → ℝ := vqn ∘ Sum.inr ∘ Sum.inl
  let dzk1 : Fin 3 → ℝ := vqn ∘ Sum.inr ∘ Sum.inr
  let xk2 : Fin 3 → ℝ := xk1 + αbar • dxk1
  let lamk2 : Fin 1 → ℝ := lamk1 + αbar • dlamk1
  let zk2 : Fin 3 → ℝ := zk1 + αbar • dzk1
  have hA : A.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y; refine ⟨![y 0, 0, 0], ?_⟩
    ext i; rw [Fin.eq_zero i]; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hpStar : A *ᵥ xStar = b := by
    ext i; rw [Fin.eq_zero i]
    simp [A, xStar, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdStar : Aᵀ *ᵥ lamStar + zStar = c := by
    ext j; fin_cases j <;> simp [lamStar, zStar, c, Matrix.mulVec_zero]
  have hStar : ∀ j : Fin 3, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ := by
    intro j; fin_cases j <;> norm_num [xStar, zStar, ξ]
  have hcompStar : xStar ⬝ᵥ zStar = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, xStar, zStar]; norm_num
  have hr0_ne : combinedResidual A b c x0 lam0 z0 ≠ 0 := by
    intro h0
    have h0' := congrFun h0 (Sum.inr 0)
    simp [combinedResidual_inr, lam0, z0, c, Matrix.mulVec_zero] at h0'
  have hr0_eq : r0Norm = 1 := by
    have hsq : r0Norm ^ 2 = 1 := by
      dsimp only [r0Norm]
      rw [vecNorm_sq, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]
      simp only [Fin.sum_univ_one, Fin.isValue, combinedResidual_inl, combinedResidual_inr]
      simp [A, b, c, x0, lam0, z0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    nlinarith [vecNorm_nonneg (combinedResidual A b c x0 lam0 z0)]
  have hcomb : combinedResidual A b c xk lamk zk = ν • combinedResidual A b c x0 lam0 z0 := by
    ext (i | j)
    · rw [Fin.eq_zero i]
      simp only [Pi.smul_apply, smul_eq_mul, combinedResidual_inl]
      simp [A, b, xk, x0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ν]
    · fin_cases j <;>
        (simp only [Pi.smul_apply, smul_eq_mul, combinedResidual_inr]
         simp [A, c, lamk, zk, lam0, z0, Matrix.mulVec, dotProduct, ν])
      norm_num
  have hμk : compMeasure xk zk = 9 := by
    rw [compMeasure_eq_div, dotProduct, Fin.sum_univ_three]; norm_num [xk, zk]
  have hnbhd : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) xk lamk zk := by
    rw [inInfeasibleNsNbhd_iff, hμk]
    refine ⟨?_, fun j ↦ by fin_cases j <;> norm_num [xk],
      fun j ↦ by fin_cases j <;> norm_num [zk],
      fun j ↦ by fin_cases j <;> norm_num [xk, zk, γ]⟩
    rw [hcomb, vecNorm_smul, show |ν| = (1 / 2 : ℝ) by norm_num [ν],
      show vecNorm (combinedResidual A b c x0 lam0 z0) = r0Norm from rfl, hr0_eq]
    norm_num [β, ξ]
  have hN : IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk := by
    rw [isNewtonStep_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i; rw [Fin.eq_zero i]
      simp only [primalResidual_apply]
      simp [A, b, xk, dxk, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ext j
      fin_cases j <;>
        (simp only [dualResidual_apply, Matrix.zero_mulVec, Pi.zero_apply]
         simp [A, c, lamk, zk, dlamk, dzk, Matrix.mulVec, dotProduct])
      norm_num
    · ext j; rw [compResidual_apply, hμk]; fin_cases j <;> norm_num [xk, zk, dxk, dzk, σk]
  have hγ_low : infeasibleGammaLowerBound β σMin ≤ γ := by
    rw [infeasibleGammaLowerBound_def]
    have hsq : (92 / 9 : ℝ) ^ 2 ≤ (8 * β + 2) ^ 2 + 4 / (3 * σMin) := by norm_num [β, σMin]
    have hrt_le : (92 / 9 : ℝ) ≤ Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin)) :=
      Real.le_sqrt_of_sq_le hsq
    have hden_ge : (20 / 9 : ℝ) ≤
        -(8 * β) + Real.sqrt ((8 * β + 2) ^ 2 + 4 / (3 * σMin)) := by
      dsimp only [β] at hrt_le ⊢; linarith only [hrt_le]
    rw [div_le_iff₀ (by linarith only [hden_ge])]
    dsimp only [γ]; linarith only [hden_ge]
  obtain ⟨_, hC3_ge1, hC3_pos, _, _, hC5_pos, hdelta_le, hC5_inv_lt, hC5_le1⟩ :=
    infeasible_constants_valid (γ := γ) (β := β) (r0Norm := r0Norm) (ξ := ξ)
      (σMin := σMin) (σMax := σMax) (αDec := αDec)
      (by norm_num [γ]) (by norm_num [γ]) (by norm_num [β]) (by norm_num [σMin])
      (by norm_num [σMax]) (by norm_num [σMin, σMax]) (by norm_num [αDec])
      (by norm_num [αDec, σMax, σMin])
  have hαk0 : 0 < αk := by dsimp only [αk]; positivity
  have hαk_ub : αk ≤ min 1 (min (((1 + C3) * ω ^ 2)⁻¹)
      (C5 / (Fintype.card (Fin 3) : ℝ) ^ 5)) := by
    have hN5_ge1 : (1 : ℝ) ≤ (Fintype.card (Fin 3) : ℝ) ^ 5 := by norm_num
    have hle1 : αk ≤ 1 := (div_le_self hC5_pos.le hN5_ge1).trans hC5_le1
    have hle2 : αk ≤ ((1 + C3) * ω ^ 2)⁻¹ :=
      (div_le_self hC5_pos.le hN5_ge1).trans hC5_inv_lt.le
    rw [min_eq_right hle2, min_eq_right hle1]
  have hαk_delta : αk ≤ infeasibleNewtonDelta γ β σMin σMax αDec /
      (Fintype.card (Fin 3) : ℝ) ^ 2 := by
    have hN25 : (Fintype.card (Fin 3) : ℝ) ^ 2 ≤ (Fintype.card (Fin 3) : ℝ) ^ 5 := by norm_num
    exact (div_le_div_of_nonneg_left hC5_pos.le (by norm_num) hN25).trans
      (div_le_div_of_nonneg_right hdelta_le (sq_nonneg _))
  obtain ⟨hdx_bd, hdz_bd⟩ := infeasible_newton_scaled_dir_bound (by norm_num [γ])
    (by norm_num [γ]) (by norm_num [β]) (by norm_num [ξ]) (by norm_num [σk])
    (by norm_num [σk]) rfl rfl hpStar hdStar hStar hcompStar (by norm_num [ν]) (by norm_num [ν])
    hr0_ne hcomb hnbhd hN
  have hsuf : InfSufficientDecrease A b c γ β r0Norm (ξ ^ 2) αDec xk lamk zk
      dxk dlamk dzk αk :=
    (infeasible_newton_sufficient_decrease (by norm_num [γ]) (by norm_num [γ])
      (by norm_num [β]) (vecNorm_nonneg _) (by norm_num [ξ]) (by norm_num [σMin])
      (by norm_num [σMin, σk]) (by norm_num [σk, σMax]) (by norm_num [αDec])
      (by norm_num [αDec, σMax]) hnbhd hN hdx_bd hdz_bd ⟨hαk0.le, hαk_delta⟩).1
  have hnbhd1 : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) xk1 lamk1 zk1 :=
    (infSufficientDecrease_iff.mp hsuf).1
  have hqn : IsQNStep A b c (kktJacobian A xk zk)⁻¹ (secantS αk dxk dlamk dzk)
      (secantY A b c xk lamk zk xk1 lamk1 zk1) xk1 lamk1 zk1 σk1 dxk1 dlamk1 dzk1 := by
    rw [isQNStep_iff]; ext (i | p | q) <;>
      simp only [dxk1, dlamk1, dzk1, vqn, packKKT_inl, packKKT_inr_inl, packKKT_inr_inr,
        Function.comp_apply]
  have hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2 :=
    isNewtonQNPair_iff.mpr ⟨hnbhd.x_pos, hnbhd.z_pos, hnbhd1.x_pos, hnbhd1.z_pos, hN,
      rfl, rfl, rfl, hqn, rfl, rfl, rfl⟩
  have hαbar_lb : (C3 * C5)⁻¹ * (Fintype.card (Fin 3) : ℝ) ^ 5 * αk ^ 2 ≤ αbar := by
    dsimp only [αbar, αk]
    have hC3ne : C3 ≠ 0 := hC3_pos.ne'; have hC5ne : C5 ≠ 0 := hC5_pos.ne'
    have hNne : (Fintype.card (Fin 3) : ℝ) ^ 5 ≠ 0 := by norm_num
    field_simp; exact le_rfl
  have hαbar_ub : αbar ≤ C3⁻¹ * αk := le_rfl
  have he2 := (infeasible_qn_step_inequalities hA hp (by norm_num [γ]) (by norm_num [γ])
    (by norm_num [β]) (by norm_num [ξ]) (by norm_num [σMin]) (by norm_num [σMin, σk])
    (by norm_num [σk, σMax]) (by norm_num [σMin, σk1]) (by norm_num [σk1, σMax])
    (by norm_num [αDec]) (by norm_num [αDec, σMax, σMin]) rfl rfl hpStar hdStar hStar hcompStar
    (by norm_num [ν]) (by norm_num [ν]) hr0_ne hcomb hnbhd hsuf hαk0 hαk_ub hαbar_lb
    hαbar_ub).2.1
  have hlit := h hA hp (by norm_num [γ]) (by norm_num [γ]) (by norm_num [β]) (by norm_num [ξ])
    (by norm_num [σMin]) (by norm_num [σMin, σk]) (by norm_num [σk, σMax])
    (by norm_num [σMin, σk1]) (by norm_num [σk1, σMax]) (by norm_num [σMax])
    (by norm_num [αDec]) (by norm_num [αDec, σMax, σMin]) hγ_low rfl rfl hpStar hdStar hStar
    hcompStar (by norm_num [ν]) (by norm_num [ν]) hr0_ne hcomb hnbhd hsuf hαk0 hαk_ub hαbar_lb
    hαbar_ub 0
  have hdxz_zero : dxk 0 * dzk 0 = 0 := by norm_num [dxk, dzk]
  have hdot_zero : dxk ⬝ᵥ dzk = 0 := by
    simp only [dotProduct, Fin.sum_univ_three]; norm_num [dxk, dzk]
  have hx1z1_0 : xk1 0 * zk1 0 = 10 - (991 / 100) * αk := by
    have hprod := newtonStep_comp_prod hN (rfl : xk1 = xk + αk • dxk) (rfl : zk1 = zk + αk • dzk) 0
    rw [hμk, hdxz_zero] at hprod
    have h00 : xk 0 * zk 0 = 10 := by norm_num [xk, zk]
    rw [h00] at hprod; dsimp only [σk] at hprod; linarith
  have hμk1 : compMeasure xk1 zk1 = 9 - (891 / 100) * αk := by
    have heq := newtonStep_compMeasure_eq hN
      (rfl : xk1 = xk + αk • dxk) (rfl : zk1 = zk + αk • dzk)
    rw [hμk, hdot_zero, mul_zero, zero_div, add_zero] at heq; dsimp only [σk] at heq; linarith
  have hC3_lt : C3 < 20 / 3 := by
    dsimp only [C3]
    rw [infeasibleC3_def, hr0_eq]
    have hrt : Real.sqrt (((1 : ℝ) * β * γ / ξ ^ 2) ^ 2 + 1) < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      apply Real.sqrt_lt_sqrt (by positivity)
      norm_num [β, γ, ξ]
    have hfac : 2 / (γ * αDec) = 40 / 9 := by norm_num [γ, αDec]
    rw [hfac]; linarith only [hrt]
  have hαbar_gt : (3 / 20 : ℝ) * αk < αbar := by
    have hinv : (3 / 20 : ℝ) < C3⁻¹ := by
      rw [show (3 / 20 : ℝ) = (20 / 3 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ hC3_pos hC3_lt
    exact mul_lt_mul_of_pos_right hinv hαk0
  have hμk1_gt : 8 < compMeasure xk1 zk1 := by
    have hαk_le : αk ≤ 1 / 243 := by
      dsimp only [αk]
      have hcard : (Fintype.card (Fin 3) : ℝ) ^ 5 = 243 := by norm_num
      rw [hcard]
      exact div_le_div_of_nonneg_right hC5_le1 (by norm_num)
    linarith only [hμk1, hαk_le]
  have hμ2_le : compMeasure xk2 zk2 ≤ (1 - αDec * αbar) * compMeasure xk1 zk1 := by
    rw [compMeasure_eq_div, compMeasure_eq_div]
    exact (div_le_div_of_nonneg_right he2
      (by norm_num : (0 : ℝ) ≤ (Fintype.card (Fin 3) : ℝ))).trans_eq (by ring)
  have hdrop : (3 / 5 : ℝ) * αk < αDec * αbar * compMeasure xk1 zk1 := by
    have h1 : (3 / 40 : ℝ) * αk < αDec * αbar := by dsimp only [αDec]; linarith only [hαbar_gt]
    have h2 : (3 / 40 : ℝ) * αk * 8 < (αDec * αbar) * compMeasure xk1 zk1 := by nlinarith
    linarith only [h2]
  have hμ1_div : compMeasure xk1 zk1 / γ = 10 - (99 / 10) * αk := by
    rw [hμk1]; dsimp only [γ]; ring
  have hμ2_div : compMeasure xk2 zk2 / γ < 10 - (105 / 10) * αk := by
    have h1 : compMeasure xk2 zk2 / γ ≤ (1 - αDec * αbar) * compMeasure xk1 zk1 / γ :=
      div_le_div_of_nonneg_right hμ2_le (by norm_num [γ])
    have h2 : (1 - αDec * αbar) * compMeasure xk1 zk1 / γ =
        compMeasure xk1 zk1 / γ - (αDec * αbar * compMeasure xk1 zk1) / γ := by ring
    have h3 : (2 / 3 : ℝ) * αk < (αDec * αbar * compMeasure xk1 zk1) / γ := by
      dsimp only [γ]; linarith only [hdrop]
    linarith only [h1, h2, h3, hμ1_div, hαk0]
  change xk1 0 * zk1 0 ≤ compMeasure xk2 zk2 / γ at hlit
  linarith only [hx1z1_0, hμ2_div, hlit, hαk0]

/-- **Counterexample to the literal contraction inequality in Subsection 3.2
(`gs2.tex:2504-2505`)**:
The literal inequality `μ_{k+1} = (1 - ᾱ_k (1 - σ_k)) μ_k ≤ (1 - (1 - γ) l / (2 n³)) μ_k` printed
in Subsection 3.2 is false for `ᾱ_k = (1 - γ) l / (2 n³)` whenever `σ_k > 0`, since `(1 - σ_k)
< 1`.
The sharp repaired rate `(1 - (1 - σMax) (1 - γ) l / (2 n³))` is proved in
`feasibleNs_O_n3_complexity`. -/
theorem refutes_literal_ns_contraction_without_sigma :
    ¬ (∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]
        {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
        {x : ℕ → n → ℝ} {lam : ℕ → m → ℝ} {z : ℕ → n → ℝ}
        {dx : ℕ → n → ℝ} {dlam : ℕ → m → ℝ} {dz : ℕ → n → ℝ}
        {α σ : ℕ → ℝ} {γ σMin σMax : ℝ},
        A.HasFullRowRank → 0 < γ → γ < 1 → 0 < σMin → σMax < 1 → σMin / 4 ≤ γ →
        (∀ k, σMin ≤ σ k ∧ σ k ≤ σMax) →
        InNsNbhd A b c γ (x 0) (lam 0) (z 0) →
        IsAlgo1Trace A b c x lam z dx dlam dz α σ →
        (∀ j, α (2 * j) =
          (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3)) →
        (∀ j, α (2 * j + 1) = 2 * α (2 * j)) →
        ∀ j, compMeasure (x (2 * j + 1)) (z (2 * j + 1)) ≤
          (1 - (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3)) *
            compMeasure (x (2 * j)) (z (2 * j))) := by
  intro h
  obtain ⟨A, b, c, x, lam, z, dx, dlam, dz, α, σ, γ, σMin, σMax, hA, hγ0, hγ1, hσMin0, _,
    hσMax1, hγσ, hσ, h0, _, _, ht, hα_even, hα_odd, hα0_pos, _⟩ :=
    exists_feasibleNs_nonvacuity_fin_two
  have hle := h hA hγ0 hγ1 hσMin0 hσMax1 hγσ hσ h0 ht hα_even hα_odd 0
  have hk0 := isAlgo1Step_iff.mp ((isAlgo1Trace_iff.mp ht).2.2 0)
  have hN0 := hk0.1 ⟨0, rfl⟩
  have horth : dx 0 ⬝ᵥ dz 0 = 0 := hN0.dotProduct_eq_zero h0.inFeasibleSet
  have hμ1 := newtonStep_compMeasure_eq hN0 hk0.2.2.1 hk0.2.2.2.2.1
  rw [horth, mul_zero, zero_div, add_zero] at hμ1
  have hμ0_pos : 0 < compMeasure (x 0) (z 0) :=
    compMeasure_pos h0.inFeasibleSet.x_pos h0.inFeasibleSet.z_pos
  have hσ0_pos : 0 < σ 0 := hσMin0.trans_le (hσ 0).1
  have hgap : 0 < α 0 * σ 0 * compMeasure (x 0) (z 0) :=
    mul_pos (mul_pos hα0_pos hσ0_pos) hμ0_pos
  have hα0_eq := hα_even 0
  simp only [Nat.mul_zero, zero_add] at hle hα0_eq
  rw [← hα0_eq] at hle
  nlinarith only [hμ1, hle, hgap]

end ErrataDisproofs

end Papers.arxiv_2208_08771
