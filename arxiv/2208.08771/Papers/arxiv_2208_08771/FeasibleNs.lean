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

public import Papers.arxiv_2208_08771.Background

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feasible Symmetric-Neighborhood Complexity (`arXiv:2208.08771`)

Formalizes Subsection 3.2 (`ns`) of Gondzio and Sobral (2022), *"Polynomial worst-case
iteration complexity of quasi-Newton primal-dual interior point algorithms for linear
programming"* (`arXiv:2208.08771`), establishing `O(n³)` worst-case iteration complexity for
Algorithm 1 in the feasible symmetric neighborhood `𝒩_s(γ)`. All proofs use only standard Lean
axioms.

## Main declarations

- `nsStepL`, `nsStepL_def`, `nsStepL_pos`, `nsStepL_lt_one_eighth`: step-size constant `l`
  for `𝒩_s(γ)` (`t:nsconv`).
- `ns_comp_diff_eq`: exact complementarity-deviation identity after a quasi-Newton step (`ns:e1`).
- `ns_gamma1_le`: upper bound on `|γ₁|` in `𝒩_s(γ)` (`l:nsgbnd`).
- `ns_combined_comp_norm_le`: composite-direction complementarity norm bound (`l:ns:qnstepbnd`).
- `ns_qn_comp_ratio_bounds`, `ns_qn_nbhd_preservation`: complementarity ratio bounds and
  neighborhood preservation after a Newton–quasi-Newton pair (`t:nsconv`).
- `feasibleNs_O_n3_complexity`: `O(n³)` worst-case iteration complexity of Algorithm 1 in `𝒩_s(γ)`.
- `exists_feasibleNs_nonvacuity_fin_two`: concrete `Fin 2` linear-programming witness.

## Source correspondence & errata notes

- Corresponds to equations `ns:e1`, `l:nsgbnd`, `l:ns:qnstepbnd`, `t:nsconv`, and the `O(n³)`
  complexity argument in `gs2.tex` (`ns`).
- Explicit conditions `0 ≤ σ_{k+1} ≤ 1` in `ns_gamma1_le`, `0 ≤ α_k`, `0 ≤ αbar ≤ 1` in
  `ns_combined_comp_norm_le`, the exact `αbar ^ 2` factor in strict positivity for
  `ns_qn_nbhd_preservation`, and the `(1 - σMax)` contraction factor in
  `feasibleNs_O_n3_complexity` are preserved accurately under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_08771

open Optimization.InteriorPoint
open scoped Matrix

section StepConstant

/-- Step-size constant `l` governing feasible symmetric-neighborhood `𝒩_s(γ)` convergence. -/
noncomputable def nsStepL (γ σMin σMax : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * σMin) /
    ((3 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ)) * (2 + 1 / (γ * (1 - σMax))) ^ 2 *
      ((1 + γ) / γ) ^ 2)

/-- Unfolding lemma for `nsStepL`. -/
theorem nsStepL_def (γ σMin σMax : ℝ) :
    nsStepL γ σMin σMax =
      ((1 / 2 : ℝ) * σMin) /
        ((3 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ)) * (2 + 1 / (γ * (1 - σMax))) ^ 2 *
          ((1 + γ) / γ) ^ 2) := by rfl

private theorem rpow_three_halves_pos : (0 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 2) :=
  Real.rpow_pos_of_pos zero_lt_two _

private theorem rpow_three_halves_sq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two]; norm_num

private theorem two_lt_rpow_three_halves : (2 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 2) := by
  have hsq : (2 : ℝ) ^ 2 < ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by rw [rpow_three_halves_sq]; norm_num
  nlinarith only [hsq, rpow_three_halves_pos]

private theorem rpow_three_halves_lt_three : (2 : ℝ) ^ ((3 : ℝ) / 2) < 3 := by
  have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < (3 : ℝ) ^ 2 := by rw [rpow_three_halves_sq]; norm_num
  nlinarith only [hsq, rpow_three_halves_pos]

/-- Positivity of `nsStepL γ σMin σMax` for `0 < γ`, `0 < σMin`, and `σMax < 1`. -/
theorem nsStepL_pos {γ σMin σMax : ℝ} (hγ0 : 0 < γ) (hσMin0 : 0 < σMin) (hσMax1 : σMax < 1) :
    0 < nsStepL γ σMin σMax := by
  rw [nsStepL_def]
  have h232 := rpow_three_halves_pos; have h1σ : 0 < 1 - σMax := sub_pos.mpr hσMax1; positivity

/-- For `0 < γ < 1` and `0 < σMin ≤ σMax < 1`, the step-size constant satisfies
`nsStepL γ σMin σMax < 1 / 8`. -/
theorem nsStepL_lt_one_eighth {γ σMin σMax : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (_hσMin0 : 0 < σMin) (hσMinMax : σMin ≤ σMax) (hσMax1 : σMax < 1) :
    nsStepL γ σMin σMax < 1 / 8 := by
  rw [nsStepL_def]
  have h232 := rpow_three_halves_lt_three; have h232_pos := rpow_three_halves_pos
  have h1σ : 0 < 1 - σMax := sub_pos.mpr hσMax1
  have hfac1 : 1 < 3 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ) :=
    (one_lt_div (mul_pos h232_pos hγ0)).mpr (by nlinarith only [h232, h232_pos, hγ0, hγ1])
  have hfac2 : 4 < (2 + 1 / (γ * (1 - σMax))) ^ 2 := by
    have : 2 < 2 + 1 / (γ * (1 - σMax)) :=
      lt_add_of_pos_right 2 (div_pos one_pos (mul_pos hγ0 h1σ))
    nlinarith only [this]
  have hfac3 : 4 < ((1 + γ) / γ) ^ 2 := by
    have : 2 < (1 + γ) / γ := (lt_div_iff₀ hγ0).mpr (by linarith only [hγ1])
    nlinarith only [this]
  have h12 : 4 < (3 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ)) * (2 + 1 / (γ * (1 - σMax))) ^ 2 := by
    nlinarith only [hfac1, hfac2]
  have hden : 16 < (3 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ)) *
      (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 := by nlinarith only [h12, hfac3]
  have h1 := div_lt_div_of_pos_right (by linarith only [hσMinMax, hσMax1] :
    (1 / 2 : ℝ) * σMin < 1 / 2) (by positivity : 0 < (3 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ)) *
      (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2)
  have h2 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 16) hden
  linarith only [h1, h2]

end StepConstant

section LocalOrthogonalityAndMeasure

private theorem abs_apply_le_vecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ vecNorm v := by
  have hsq : v i ^ 2 ≤ vecNorm v ^ 2 := by
    rw [vecNorm_sq, dotProduct]; simp_rw [← sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs] using
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (vecNorm_nonneg v))

private theorem sum_comp_eq_card_mul {n : Type*} [Fintype n] [Nonempty n] (x z : n → ℝ) :
    ∑ j : n, x j * z j = (Fintype.card n : ℝ) * compMeasure x z := by
  rw [← dotProduct, compMeasure_eq_div]
  have hne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero; field_simp

private theorem sum_comp_sq_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {γ : ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ} (hns : InNsNbhd A b c γ x lam z) :
    ∑ j : n, (x j * z j) ^ 2 ≤ (Fintype.card n : ℝ) * (compMeasure x z / γ) ^ 2 := by
  have hf := hns.inFeasibleSet
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (mul_nonneg (hf.x_pos j).le (hf.z_pos j).le) (hns.comp_upper j) 2

private theorem dotProduct_eq_zero_of_mulVec_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {dx dz : n → ℝ} {dlam : m → ℝ}
    (h1 : A *ᵥ dx = 0) (h2 : Aᵀ *ᵥ dlam + dz = 0) : dx ⬝ᵥ dz = 0 := by
  rw [eq_neg_of_add_eq_zero_right h2, dotProduct_neg, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, h1, zero_dotProduct, neg_zero]

private theorem dual_step_eq {m n : Type*} [Fintype m] {A : Matrix m n ℝ}
    {c : n → ℝ} {lam dlam : m → ℝ} {z dz : n → ℝ} {α : ℝ}
    (hz : Aᵀ *ᵥ lam + z = c) (hdz : Aᵀ *ᵥ dlam + dz = 0) :
    Aᵀ *ᵥ (lam + α • dlam) + (z + α • dz) = c := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hsplit : Aᵀ *ᵥ lam + α • (Aᵀ *ᵥ dlam) + (z + α • dz) =
      (Aᵀ *ᵥ lam + z) + α • (Aᵀ *ᵥ dlam + dz) := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsplit, hz, hdz, smul_zero, add_zero]

private theorem primal_dual_eq_of_newton {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk xk1 dxk dzk zk zk1 : n → ℝ} {lamk lamk1 dlamk : m → ℝ} {σk αk : ℝ}
    (hf : InFeasibleSet A b c xk lamk zk)
    (hN : IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk)
    (hx1 : xk1 = xk + αk • dxk) (hlam1 : lamk1 = lamk + αk • dlamk)
    (hz1 : zk1 = zk + αk • dzk) :
    A *ᵥ xk1 = b ∧ Aᵀ *ᵥ lamk1 + zk1 = c ∧ A *ᵥ dxk = 0 ∧ Aᵀ *ᵥ dlamk + dzk = 0 := by
  have hdx : A *ᵥ dxk = 0 := by rw [hN.primal_eq, hf.primalResidual_eq_zero]
  have hdz : Aᵀ *ᵥ dlamk + dzk = 0 := by rw [hN.dual_eq, hf.dualResidual_eq_zero]
  refine ⟨?_, ?_, hdx, hdz⟩
  · rw [hx1, Matrix.mulVec_add, Matrix.mulVec_smul, hf.primal_eq, hdx, smul_zero, add_zero]
  · rw [hlam1, hz1]; exact dual_step_eq hf.dual_eq hdz

private theorem qnPair_inFeasibleSet_k1 {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk xk1 xk2 dxk dxk1 dzk dzk1 zk zk1 zk2 : n → ℝ}
    {lamk lamk1 lamk2 dlamk dlamk1 : m → ℝ} {σk αk σk1 αbar : ℝ}
    (hf : InFeasibleSet A b c xk lamk zk)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2) :
    InFeasibleSet A b c xk1 lamk1 zk1 := by
  rcases isNewtonQNPair_iff.mp hp with ⟨_, _, hx1p, hz1p, hN, hx1, hlam1, hz1, _⟩
  have hpd := primal_dual_eq_of_newton hf hN hx1 hlam1 hz1
  exact inFeasibleSet_iff.mpr ⟨hpd.1, hpd.2.1, hx1p, hz1p⟩

private theorem qnPair_directions_orth {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk xk1 xk2 dxk dxk1 dzk dzk1 zk zk1 zk2 : n → ℝ}
    {lamk lamk1 lamk2 dlamk dlamk1 : m → ℝ} {σk αk σk1 αbar : ℝ}
    (hA : A.HasFullRowRank) (hf : InFeasibleSet A b c xk lamk zk)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2) :
    A *ᵥ dxk = 0 ∧ Aᵀ *ᵥ dlamk + dzk = 0 ∧ A *ᵥ dxk1 = 0 ∧ Aᵀ *ᵥ dlamk1 + dzk1 = 0 ∧
      dxk ⬝ᵥ dzk = 0 ∧ (αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1) = 0 := by
  have hf1 := qnPair_inFeasibleSet_k1 hf hp
  rcases isNewtonQNPair_iff.mp hp with ⟨_, _, _, _, hN, hx1, hlam1, hz1, hqn, _⟩
  have hpd := primal_dual_eq_of_newton hf hN hx1 hlam1 hz1
  have hjac := hqn.kktJacobian_prev_mulVec hA hf.x_pos hf.z_pos hx1 hlam1 hz1
  have hdx1 : A *ᵥ dxk1 = 0 := by rw [hjac.2.1, hf1.primalResidual_eq_zero]
  have hdz1 : Aᵀ *ᵥ dlamk1 + dzk1 = 0 := by rw [hjac.1, hf1.dualResidual_eq_zero]
  have hcomb_p : A *ᵥ (αk • dxk + αbar • dxk1) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hpd.2.2.1, hdx1]
    simp only [smul_zero, add_zero]
  have hcomb_d : Aᵀ *ᵥ (αk • dlamk + αbar • dlamk1) + (αk • dzk + αbar • dzk1) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hsplit : (αk • (Aᵀ *ᵥ dlamk) + αbar • (Aᵀ *ᵥ dlamk1)) + (αk • dzk + αbar • dzk1) =
        αk • (Aᵀ *ᵥ dlamk + dzk) + αbar • (Aᵀ *ᵥ dlamk1 + dzk1) := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit, hpd.2.2.2, hdz1]; simp only [smul_zero, add_zero]
  exact ⟨hpd.2.2.1, hpd.2.2.2, hdx1, hdz1,
    dotProduct_eq_zero_of_mulVec_eq_zero hpd.2.2.1 hpd.2.2.2,
    dotProduct_eq_zero_of_mulVec_eq_zero hcomb_p hcomb_d⟩

private theorem newton_compMeasure_update {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk xk1 dxk dzk zk zk1 : n → ℝ} {lamk dlamk : m → ℝ} {σk αk : ℝ}
    (hf : InFeasibleSet A b c xk lamk zk)
    (hN : IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk)
    (hx1 : xk1 = xk + αk • dxk) (hz1 : zk1 = zk + αk • dzk) :
    compMeasure xk1 zk1 = (1 - αk * (1 - σk)) * compMeasure xk zk := by
  have hdx : A *ᵥ dxk = 0 := by rw [hN.primal_eq, hf.primalResidual_eq_zero]
  have hdz : Aᵀ *ᵥ dlamk + dzk = 0 := by rw [hN.dual_eq, hf.dualResidual_eq_zero]
  rw [newtonStep_compMeasure_eq hN hx1 hz1, dotProduct_eq_zero_of_mulVec_eq_zero hdx hdz,
    mul_zero, zero_div, add_zero]; ring

private theorem qnPair_compMeasure_k2 {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk xk1 xk2 dxk dxk1 dzk dzk1 zk zk1 zk2 : n → ℝ}
    {lamk lamk1 lamk2 dlamk dlamk1 : m → ℝ} {σk αk σk1 αbar : ℝ}
    (hA : A.HasFullRowRank) (hf : InFeasibleSet A b c xk lamk zk)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2) :
    compMeasure xk2 zk2 = (1 - αbar * (1 - σk1)) * compMeasure xk1 zk1 := by
  have horth := qnPair_directions_orth hA hf hp
  have hdot := qnStep_dotProduct_eq hA hp
  dsimp only at hdot; rw [horth.2.2.2.2.1, horth.2.2.2.2.2, add_zero, mul_zero, sub_zero] at hdot
  have hN0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [compMeasure_eq_div, hdot, compMeasure_eq_div]; field_simp

private theorem qnPair_combined_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk xk1 xk2 dxk dxk1 dzk dzk1 zk zk1 zk2 : n → ℝ}
    {lamk lamk1 lamk2 dlamk dlamk1 : m → ℝ} {σk αk σk1 αbar : ℝ}
    (hA : A.HasFullRowRank) (hf : InFeasibleSet A b c xk lamk zk)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2) (j : n) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    zk j * (αk * dxk j + αbar * dxk1 j) + xk j * (αk * dzk j + αbar * dzk1 j) =
      (αbar + αk * (1 - αbar)) * (compMeasure xk zk - xk j * zk j) +
        (compMeasure xk2 zk2 - compMeasure xk zk) -
        (1 + γ₁) * αbar * αk ^ 2 * (dxk j * dzk j) := by
  intro yk v γ₁
  have hμ2 := qnPair_compMeasure_k2 hA hf hp; have huse := qnStep_useful_result hA hp j
  rcases isNewtonQNPair_iff.mp hp with ⟨_, _, _, _, hN, hx1, _, hz1, _⟩
  have hμ1 := newton_compMeasure_update hf hN hx1 hz1
  dsimp only [yk, v, γ₁] at huse ⊢
  rw [hμ2, hμ1, show zk j * (αk * dxk j + αbar * dxk1 j) + xk j * (αk * dzk j + αbar * dzk1 j) =
    αk * (zk j * dxk j + xk j * dzk j) + αbar * (zk j * dxk1 j + xk j * dzk1 j) by ring,
    hN.comp_eq j, huse, newtonStep_comp_prod hN hx1 hz1 j, hμ1]; ring

end LocalOrthogonalityAndMeasure

section NsMainLemmas

/-- Exact complementarity-deviation identity after a Newton–quasi-Newton pair for an arbitrary
central-path ratio bound `ζ`. -/
theorem ns_comp_diff_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank) (hf : InFeasibleSet A b c xk lamk zk)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (ζ : ℝ) (i : n) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    xk2 i * zk2 i - ζ * compMeasure xk2 zk2 =
      (1 - αbar) * (xk1 i * zk1 i - ζ * compMeasure xk1 zk1) +
        (1 - ζ) * αbar * σk1 * compMeasure xk1 zk1 +
        (αk * dxk i + αbar * dxk1 i) * (αk * dzk i + αbar * dzk1 i) -
        (1 + γ₁ * αbar) * αk ^ 2 * (dxk i * dzk i) := by
  intro yk v γ₁
  have hμ2 := qnPair_compMeasure_k2 hA hf hp; have hsingle := qnStep_single_prod hA hp i
  dsimp only [yk, v, γ₁] at hsingle ⊢; rw [hsingle, hμ2]; ring

private theorem ns_vecNorm_comp_diff_le {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {γ : ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ}
    (hns : InNsNbhd A b c γ x lam z) (hγ0 : 0 < γ) :
    vecNorm (fun j ↦ compMeasure x z - x j * z j) ≤
      ((1 + γ) / γ) * Real.sqrt (Fintype.card n : ℝ) * compMeasure x z := by
  have hf := hns.inFeasibleSet; have hμ := compMeasure_pos hf.x_pos hf.z_pos
  have hsum := sum_comp_eq_card_mul x z
  have hsq : vecNorm (fun j ↦ compMeasure x z - x j * z j) ^ 2 ≤
      (((1 : ℝ) / γ) * Real.sqrt (Fintype.card n : ℝ) * compMeasure x z) ^ 2 := by
    rw [vecNorm_sq, dotProduct]; simp only [← sq]
    have hexp : ∑ j : n, (compMeasure x z - x j * z j) ^ 2 =
        ∑ j : n, (x j * z j) ^ 2 - (Fintype.card n : ℝ) * compMeasure x z ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsum]; ring
    have hγne := hγ0.ne'
    have hrhs : (((1 : ℝ) / γ) * Real.sqrt (Fintype.card n : ℝ) * compMeasure x z) ^ 2 =
        (Fintype.card n : ℝ) * (compMeasure x z / γ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; field_simp
    have hnn : 0 ≤ (Fintype.card n : ℝ) * compMeasure x z ^ 2 := by positivity
    rw [hexp, hrhs]; linarith only [sum_comp_sq_le hns, hnn]
  have hle : (1 : ℝ) / γ ≤ (1 + γ) / γ :=
    div_le_div_of_nonneg_right (by linarith only [hγ0]) hγ0.le
  exact (le_of_sq_le_sq hsq (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)) hμ.le)

/-- Upper bound on the Broyden scalar `|γ₁|` in the symmetric neighborhood `𝒩_s(γ)`. -/
theorem ns_gamma1_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ} {γ : ℝ}
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hns : InNsNbhd A b c γ xk lamk zk) (hns1 : InNsNbhd A b c γ xk1 lamk1 zk1)
    (hγ0 : 0 < γ) (_hγ1 : γ < 1) (hαk0 : 0 < αk) (hαk1 : αk ≤ 1)
    (hσk0 : 0 ≤ σk) (hσk1 : σk < 1) (hσk1_0 : 0 ≤ σk1) (hσk1_1 : σk1 ≤ 1) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    |γ₁| ≤ 2 * Real.sqrt (Fintype.card n : ℝ) / ((1 - σk) * αk * γ) := by
  intro yk v γ₁
  have hf := hns.inFeasibleSet; have hf1 := hns1.inFeasibleSet
  have hμk := compMeasure_pos hf.x_pos hf.z_pos; have hμ1 := compMeasure_pos hf1.x_pos hf1.z_pos
  have hv_norm : vecNorm v ≤ Real.sqrt (Fintype.card n : ℝ) * compMeasure xk1 zk1 / γ := by
    have hv_eq : v = packKKT 0 0 (compResidual xk1 zk1 σk1 (compMeasure xk1 zk1)) := by
      dsimp only [v]; rw [newtonRhs_def, hf1.primalResidual_eq_zero, hf1.dualResidual_eq_zero]
    have hv_sq : vecNorm v ^ 2 =
        vecNorm (compResidual xk1 zk1 σk1 (compMeasure xk1 zk1)) ^ 2 := by
      rw [hv_eq, vecNorm_packKKT_sq, vecNorm_zero, vecNorm_zero]; ring
    have hsum1 := sum_comp_eq_card_mul xk1 zk1
    have hsq_le : vecNorm v ^ 2 ≤
        (Real.sqrt (Fintype.card n : ℝ) * compMeasure xk1 zk1 / γ) ^ 2 := by
      rw [hv_sq, vecNorm_sq, dotProduct]; simp only [compResidual_apply, ← sq]
      have hexp : ∑ i : n, (σk1 * compMeasure xk1 zk1 - xk1 i * zk1 i) ^ 2 =
          (Fintype.card n : ℝ) * σk1 ^ 2 * compMeasure xk1 zk1 ^ 2 -
            2 * σk1 * (Fintype.card n : ℝ) * compMeasure xk1 zk1 ^ 2 +
            ∑ i : n, (xk1 i * zk1 i) ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsum1]; ring
      have hrhs : (Real.sqrt (Fintype.card n : ℝ) * compMeasure xk1 zk1 / γ) ^ 2 =
          (Fintype.card n : ℝ) * (compMeasure xk1 zk1 / γ) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      have hnonneg : 0 ≤ (2 - σk1) * σk1 * (Fintype.card n : ℝ) * compMeasure xk1 zk1 ^ 2 := by
        have : 0 ≤ 2 - σk1 := by linarith only [hσk1_1]
        positivity
      rw [hexp, hrhs]; linarith only [sum_comp_sq_le hns1, hnonneg]
    exact le_of_sq_le_sq hsq_le (by positivity)
  rcases isNewtonQNPair_iff.mp hp with ⟨_, _, _, _, hN, hx1, _, hz1, _⟩
  have hμ1_eq := newton_compMeasure_update hf hN hx1 hz1
  have hy_ge : ((1 - σk) / 2) * αk * compMeasure xk zk ≤ vecNorm yk := by
    refine secantY_vecNorm_ge A b c xk lamk zk xk1 lamk1 zk1
      (sub_nonneg.mpr hσk1.le) hαk0.le hμk.le ?_
    rw [hμ1_eq, mul_comm (1 - σk) αk]
  have h1σ_pos : 0 < 1 - σk := sub_pos.mpr hσk1
  have hy_pos : 0 < ((1 - σk) / 2) * αk * compMeasure xk zk := by positivity
  have h1ασ : 0 ≤ 1 - αk * (1 - σk) := by
    nlinarith only [hαk0, hαk1, h1σ_pos, (by linarith only [hσk0] : 1 - σk ≤ 1)]
  have hratio : vecNorm v / vecNorm yk ≤
      (Real.sqrt (Fintype.card n : ℝ) * ((1 - αk * (1 - σk)) * compMeasure xk zk) / γ) /
        (((1 - σk) / 2) * αk * compMeasure xk zk) :=
    div_le_div₀ (by positivity) (hμ1_eq ▸ hv_norm) hy_pos hy_ge
  have hsimp :
      (Real.sqrt (Fintype.card n : ℝ) * ((1 - αk * (1 - σk)) * compMeasure xk zk) / γ) /
        (((1 - σk) / 2) * αk * compMeasure xk zk) =
      (1 - αk * (1 - σk)) * (2 * Real.sqrt (Fintype.card n : ℝ) / ((1 - σk) * αk * γ)) := by
    have h1σ := h1σ_pos.ne'; have hαne := hαk0.ne'; have hγne := hγ0.ne'
    have hμne := hμk.ne'; field_simp
  have hstep1 : 1 - αk * (1 - σk) ≤ 1 := by linarith only [mul_nonneg hαk0.le h1σ_pos.le]
  exact (abs_broydenGamma_one_le yk v).trans ((hratio.trans_eq hsimp).trans
    ((mul_le_mul_of_nonneg_right hstep1 (by positivity)).trans_eq (one_mul _)))

/-- Composite-direction complementarity norm bound in `𝒩_s(γ)`. -/
theorem ns_combined_comp_norm_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ} {γ : ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hns : InNsNbhd A b c γ xk lamk zk)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσk0 : 0 ≤ σk) (hσk1 : σk ≤ 1)
    (hαk0 : 0 ≤ αk) (hαbar0 : 0 ≤ αbar) (hαbar1 : αbar ≤ 1) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    vecNorm (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) ≤
      ((Fintype.card n : ℝ) * compMeasure xk zk) / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ) *
        ((αbar + αk * (1 - αbar) +
            |1 + γ₁| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 *
          ((1 + γ) / γ) ^ 2 * (Fintype.card n : ℝ) +
          (1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk))) ^ 2) := by
  intro yk v γ₁
  have hf := hns.inFeasibleSet; have hμk := compMeasure_pos hf.x_pos hf.z_pos
  have horth := qnPair_directions_orth hA hf hp
  set dxComb : n → ℝ := fun j ↦ αk * dxk j + αbar * dxk1 j
  set dzComb : n → ℝ := fun j ↦ αk * dzk j + αbar * dzk1 j
  set u : n → ℝ := fun j ↦ Real.sqrt (zk j / xk j) * dxComb j
  set vVec : n → ℝ := fun j ↦ Real.sqrt (xk j / zk j) * dzComb j
  have hsqrt_prod : ∀ j, Real.sqrt (zk j / xk j) * Real.sqrt (xk j / zk j) = 1 := fun j ↦ by
    rw [← Real.sqrt_mul (div_nonneg (hf.z_pos j).le (hf.x_pos j).le)]
    have hxne := (hf.x_pos j).ne'; have hzne := (hf.z_pos j).ne'
    rw [show (zk j / xk j) * (xk j / zk j) = 1 by field_simp, Real.sqrt_one]
  have huv_eq : ∀ j, u j * vVec j = dxComb j * dzComb j := fun j ↦ by
    dsimp only [u, vVec]; linear_combination (dxComb j * dzComb j) * hsqrt_prod j
  have horth_uv : u ⬝ᵥ vVec = 0 := by
    simpa only [dotProduct, huv_eq, dxComb, dzComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      using horth.2.2.2.2.2
  have h53 := vecNorm_mul_le_of_dotProduct_eq_zero horth_uv; simp_rw [huv_eq] at h53
  set w1 : n → ℝ := fun j ↦
    (αbar + αk * (1 - αbar)) * (compMeasure xk zk - xk j * zk j) -
      (1 + γ₁) * αbar * αk ^ 2 * (dxk j * dzk j)
  set w2 : n → ℝ := fun _ ↦ compMeasure xk2 zk2 - compMeasure xk zk
  have huv_sq : ∀ j, (u j + vVec j) ^ 2 = (w1 j + w2 j) ^ 2 / (xk j * zk j) := fun j ↦ by
    have hxj := hf.x_pos j; have hzj := hf.z_pos j
    have hxne := hxj.ne'; have hzne := hzj.ne'
    have hcomb := qnPair_combined_eq hA hf hp j; dsimp only [yk, v, γ₁] at hcomb
    calc (u j + vVec j) ^ 2
        = Real.sqrt (zk j / xk j) ^ 2 * dxComb j ^ 2 +
            2 * (Real.sqrt (zk j / xk j) * Real.sqrt (xk j / zk j)) * (dxComb j * dzComb j) +
            Real.sqrt (xk j / zk j) ^ 2 * dzComb j ^ 2 := by simp only [u, vVec]; ring
      _ = (zk j * dxComb j + xk j * dzComb j) ^ 2 / (xk j * zk j) := by
        rw [Real.sq_sqrt (div_nonneg hzj.le hxj.le),
          Real.sq_sqrt (div_nonneg hxj.le hzj.le), hsqrt_prod j]; field_simp; ring
      _ = (w1 j + w2 j) ^ 2 / (xk j * zk j) := by
        simp only [w1, w2, dxComb, dzComb]; rw [hcomb]; ring
  have hw1_sum : ∑ j : n, w1 j = 0 := by
    have hsum_comp : ∑ j : n, (compMeasure xk zk - xk j * zk j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        sum_comp_eq_card_mul, sub_self]
    simp only [w1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_comp]
    rw [← dotProduct, horth.2.2.2.2.1, mul_zero, mul_zero, sub_self]
  have hw_orth : vecNorm (w1 + w2) ^ 2 = vecNorm w1 ^ 2 + vecNorm w2 ^ 2 := by
    rw [vecNorm_sq, vecNorm_sq, vecNorm_sq, dotProduct, dotProduct, dotProduct]
    have hcross : ∑ j : n, w1 j * w2 j = 0 := by
      simp only [w2, ← Finset.sum_mul, hw1_sum, zero_mul]
    simp_rw [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    have hsym : ∑ x : n, w2 x * w1 x = ∑ x : n, w1 x * w2 x :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsym, hcross]; ring
  have hnorm_uv : vecNorm (u + vVec) ^ 2 ≤
      (vecNorm w1 ^ 2 + vecNorm w2 ^ 2) / (γ * compMeasure xk zk) := by
    rw [vecNorm_sq, dotProduct]; simp only [Pi.add_apply, ← sq]; simp_rw [huv_sq]
    calc ∑ j : n, (w1 j + w2 j) ^ 2 / (xk j * zk j)
        ≤ ∑ j : n, (w1 j + w2 j) ^ 2 / (γ * compMeasure xk zk) :=
      Finset.sum_le_sum fun j _ ↦
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hγ0 hμk) (hns.comp_lower j)
      _ = (vecNorm w1 ^ 2 + vecNorm w2 ^ 2) / (γ * compMeasure xk zk) := by
        rw [← Finset.sum_div, ← hw_orth, vecNorm_sq, dotProduct]; simp_rw [Pi.add_apply, ← sq]
  have hw1_le : vecNorm w1 ≤
      (αbar + αk * (1 - αbar) + |1 + γ₁| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) *
        ((1 + γ) / γ) * (Fintype.card n : ℝ) * compMeasure xk zk := by
    have hw1_eq : w1 = (αbar + αk * (1 - αbar)) • (fun j ↦ compMeasure xk zk - xk j * zk j) +
        (-(1 + γ₁) * αbar * αk ^ 2) • (fun j ↦ dxk j * dzk j) := by
      ext j; simp only [w1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have htri := vecNorm_add_le
      ((αbar + αk * (1 - αbar)) • (fun j ↦ compMeasure xk zk - xk j * zk j))
      ((-(1 + γ₁) * αbar * αk ^ 2) • (fun j ↦ dxk j * dzk j))
    rw [← hw1_eq, vecNorm_smul, vecNorm_smul] at htri
    have hc1 : 0 ≤ αbar + αk * (1 - αbar) :=
      add_nonneg hαbar0 (mul_nonneg hαk0 (sub_nonneg.mpr hαbar1))
    have hc2 : |-(1 + γ₁) * αbar * αk ^ 2| = |1 + γ₁| * (αbar * αk ^ 2) := by
      rw [show -(1 + γ₁) * αbar * αk ^ 2 = -(1 + γ₁) * (αbar * αk ^ 2) by ring,
        abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hαbar0 (sq_nonneg αk))]
    rw [abs_of_nonneg hc1, hc2] at htri
    have hn_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
    have hsqrt_le : Real.sqrt (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; nlinarith only [hn_ge1])
        (Nat.cast_nonneg _)
    have hdiff_n := (ns_vecNorm_comp_diff_le hns hγ0).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hμk.le)
    have hnewt := newton_comp_norm_le_ns hγ0 hγ1 hσk0 hσk1 hns
      (isNewtonQNPair_iff.mp hp).2.2.2.2.1
    exact (htri.trans (add_le_add (mul_le_mul_of_nonneg_left hdiff_n hc1)
      (mul_le_mul_of_nonneg_left hnewt
        (mul_nonneg (abs_nonneg _) (mul_nonneg hαbar0 (sq_nonneg αk)))))).trans_eq (by ring)
  have hw1_sq : vecNorm w1 ^ 2 ≤
      (αbar + αk * (1 - αbar) + |1 + γ₁| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 *
        ((1 + γ) / γ) ^ 2 * (Fintype.card n : ℝ) ^ 2 * compMeasure xk zk ^ 2 :=
    (pow_le_pow_left₀ (vecNorm_nonneg w1) hw1_le 2).trans_eq (by ring)
  have hw2_sq : vecNorm w2 ^ 2 =
      (Fintype.card n : ℝ) * (1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk))) ^ 2 *
        compMeasure xk zk ^ 2 := by
    have hμ2 := qnPair_compMeasure_k2 hA hf hp; have hp' := isNewtonQNPair_iff.mp hp
    have hμ1 := newton_compMeasure_update hf hp'.2.2.2.2.1 hp'.2.2.2.2.2.1 hp'.2.2.2.2.2.2.2.1
    rw [vecNorm_sq, dotProduct]; simp only [w2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hμ2, hμ1]; ring
  have hcomb_sq : (vecNorm w1 ^ 2 + vecNorm w2 ^ 2) / (γ * compMeasure xk zk) ≤
      ((Fintype.card n : ℝ) * compMeasure xk zk) / γ *
        ((αbar + αk * (1 - αbar) + |1 + γ₁| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 *
          ((1 + γ) / γ) ^ 2 * (Fintype.card n : ℝ) +
          (1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk))) ^ 2) := by
    have hnum_le : vecNorm w1 ^ 2 + vecNorm w2 ^ 2 ≤ (Fintype.card n : ℝ) * compMeasure xk zk ^ 2 *
        ((αbar + αk * (1 - αbar) + |1 + γ₁| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 *
          ((1 + γ) / γ) ^ 2 * (Fintype.card n : ℝ) +
          (1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk))) ^ 2) := by
      linarith only [hw1_sq, hw2_sq]
    refine (div_le_div_of_nonneg_right hnum_le (mul_pos hγ0 hμk).le).trans_eq ?_
    have hμne := hμk.ne'; have hγne := hγ0.ne'; field_simp
  refine (h53.trans (mul_le_mul_of_nonneg_left (hnorm_uv.trans hcomb_sq)
    (Real.rpow_nonneg zero_le_two _))).trans_eq ?_
  rw [show (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / (2 : ℝ) ^ ((3 : ℝ) / 2) by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg zero_le_two, one_div]]
  have h232 := rpow_three_halves_pos.ne'; have hγne := hγ0.ne'; field_simp

end NsMainLemmas

section NeighborhoodPreservation

private theorem ns_coeff_ge_six {γ σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) : 6 ≤ (2 + 1 / (γ * (1 - σ))) * ((1 + γ) / γ) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have h1σ_le1 : 1 - σ ≤ 1 := by linarith only [hσ0]
  have hlt1 : 1 < 1 / (γ * (1 - σ)) :=
    (one_lt_div (mul_pos hγ0 h1σ)).mpr (by nlinarith only [hγ0, hγ1, h1σ_le1])
  have hfac2 : 2 < (1 + γ) / γ := (lt_div_iff₀ hγ0).mpr (by linarith only [hγ1])
  nlinarith only [(by linarith only [hlt1] : 3 < 2 + 1 / (γ * (1 - σ))), hfac2]

private theorem ns_step_bounds {nR γ σMin σMax αk αbar : ℝ}
    (hn : 1 ≤ nR) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hσMin0 : 0 < σMin) (hσMinMax : σMin ≤ σMax) (hσMax1 : σMax < 1)
    (hαk_pos : 0 < αk) (_hαk_ub : αk ≤ (1 - γ) * nsStepL γ σMin σMax / (2 * nR ^ 3))
    (hαbar_lb : 2 * αk ≤ αbar) (hαbar_ub : αbar ≤ (1 - γ) * nsStepL γ σMin σMax / nR ^ 3) :
    1 ≤ nR ^ 3 ∧ 0 < nsStepL γ σMin σMax ∧ nsStepL γ σMin σMax < 1 / 8 ∧
      0 < αbar ∧ αbar < 1 ∧ αk < 1 := by
  have hn3 : 1 ≤ nR ^ 3 := one_le_pow₀ hn
  have hl_pos := nsStepL_pos hγ0 hσMin0 hσMax1
  have hl_lt := nsStepL_lt_one_eighth hγ0 hγ1 hσMin0 hσMinMax hσMax1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hnum : (1 - γ) * nsStepL γ σMin σMax < 1 / 8 := by nlinarith only [hγ0, h1γ, hl_pos, hl_lt]
  have hdiv := div_le_self (mul_nonneg h1γ.le hl_pos.le) hn3
  have hαbar_lt1 : αbar < 1 := by linarith only [hαbar_ub, hdiv, hnum]
  exact ⟨hn3, hl_pos, hl_lt, by linarith only [hαk_pos, hαbar_lb],
    hαbar_lt1, by linarith only [hαbar_lb, hαbar_lt1]⟩

private theorem ns_qn_term2_le {nR γ σk σMax αk αbar gAbs : ℝ}
    (hn : 1 ≤ nR) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hσk0 : 0 ≤ σk) (hσk1 : σk < 1) (hσMax1 : σMax < 1) (hσk_ub : σk ≤ σMax)
    (hαk_pos : 0 < αk) (hαbar_pos : 0 < αbar) (hαbar_lb : 2 * αk ≤ αbar)
    (hg : gAbs ≤ 2 * Real.sqrt nR / ((1 - σk) * αk * γ)) :
    (1 + gAbs * αbar) * αk ^ 2 * ((1 + γ) / γ) * (nR / (2 : ℝ) ^ ((3 : ℝ) / 2)) ≤
      (1 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ)) *
        (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 * nR ^ 3 * αbar ^ 2 := by
  have h232_pos := rpow_three_halves_pos; have h1σk_pos : 0 < 1 - σk := sub_pos.mpr hσk1
  have h1σMax_pos : 0 < 1 - σMax := sub_pos.mpr hσMax1
  have hsqrt_ge1 : 1 ≤ Real.sqrt nR := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hsqrt_le : Real.sqrt nR ≤ nR :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by linarith only [hn])]; nlinarith only [hn])
      (by linarith only [hn])
  have hn_sqrt_le : nR * Real.sqrt nR ≤ nR ^ 3 :=
    (mul_le_mul_of_nonneg_left hsqrt_le (by linarith only [hn])).trans
      (by rw [← sq]; exact (le_mul_of_one_le_right (sq_nonneg nR) hn).trans_eq (by ring))
  have hα_quad : (1 + gAbs * αbar) * αk ^ 2 ≤
      (1 / 4 + Real.sqrt nR / (γ * (1 - σk))) * αbar ^ 2 := by
    have h1 : (1 + gAbs * αbar) * αk ^ 2 ≤
        αk ^ 2 + (2 * Real.sqrt nR / ((1 - σk) * αk * γ)) * αbar * αk ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hg hαbar_pos.le, sq_nonneg αk]
    have h2 : (2 * Real.sqrt nR / ((1 - σk) * αk * γ)) * αbar * αk ^ 2 =
        (2 * Real.sqrt nR / (γ * (1 - σk))) * (αbar * αk) := by
      have hαne := hαk_pos.ne'; have h1σne := h1σk_pos.ne'; have hγne := hγ0.ne'; field_simp
    have hm := add_le_add (by nlinarith only [hαk_pos, hαbar_lb] : αk ^ 2 ≤ αbar ^ 2 / 4)
      (mul_le_mul_of_nonneg_left (by nlinarith only [hαk_pos, hαbar_pos, hαbar_lb] :
        αbar * αk ≤ αbar ^ 2 / 2) (by positivity : 0 ≤ 2 * Real.sqrt nR / (γ * (1 - σk))))
    linarith only [h1, h2, hm, show αbar ^ 2 / 4 + (2 * Real.sqrt nR / (γ * (1 - σk))) *
      (αbar ^ 2 / 2) = (1 / 4 + Real.sqrt nR / (γ * (1 - σk))) * αbar ^ 2 by ring]
  have hcoeff_lift : 1 / 4 + Real.sqrt nR / (γ * (1 - σk)) ≤
      (2 + 1 / (γ * (1 - σk))) * (Real.sqrt nR / γ) := by
    have h1 : 1 ≤ Real.sqrt nR / γ := (one_le_div hγ0).mpr (by linarith only [hγ1, hsqrt_ge1])
    have hA2 : Real.sqrt nR / (γ * (1 - σk)) ≤ (1 / (γ * (1 - σk))) * (Real.sqrt nR / γ) :=
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((one_le_div hγ0).mpr hγ1.le) (by positivity))).trans_eq (by ring)
    linarith only [(by linarith only [h1] : (1 / 4 : ℝ) ≤ 2 * (Real.sqrt nR / γ)), hA2]
  have hC_ge1 : 1 ≤ (2 + 1 / (γ * (1 - σk))) * ((1 + γ) / γ) := by
    linarith only [ns_coeff_ge_six hγ0 hγ1 hσk0 hσk1]
  have hC_sq : (2 + 1 / (γ * (1 - σk))) * ((1 + γ) / γ) ≤
      (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 := by
    have h1σ_le : 1 / (γ * (1 - σk)) ≤ 1 / (γ * (1 - σMax)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos hγ0 h1σMax_pos)
        (mul_le_mul_of_nonneg_left (by linarith only [hσk_ub]) hγ0.le)
    have hC_mono : (2 + 1 / (γ * (1 - σk))) ^ 2 * ((1 + γ) / γ) ^ 2 ≤
        (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [h1σ_le]) 2) (by positivity)
    exact (by nlinarith only [hC_ge1] : (2 + 1 / (γ * (1 - σk))) * ((1 + γ) / γ) ≤
      ((2 + 1 / (γ * (1 - σk))) * ((1 + γ) / γ)) ^ 2).trans (by nlinarith only [hC_mono])
  have hleft := mul_le_mul hC_sq
    (div_le_div_of_nonneg_right hn_sqrt_le (mul_pos h232_pos hγ0).le)
    (by positivity) (by positivity)
  have hm := mul_le_mul_of_nonneg_right
    (hα_quad.trans (mul_le_mul_of_nonneg_right hcoeff_lift (sq_nonneg αbar)))
    (by positivity : 0 ≤ ((1 + γ) / γ) * (nR / (2 : ℝ) ^ ((3 : ℝ) / 2)))
  calc (1 + gAbs * αbar) * αk ^ 2 * ((1 + γ) / γ) * (nR / (2 : ℝ) ^ ((3 : ℝ) / 2))
      = (1 + gAbs * αbar) * αk ^ 2 * (((1 + γ) / γ) * (nR / (2 : ℝ) ^ ((3 : ℝ) / 2))) := by ring
    _ ≤ (2 + 1 / (γ * (1 - σk))) * (Real.sqrt nR / γ) * αbar ^ 2 *
          (((1 + γ) / γ) * (nR / (2 : ℝ) ^ ((3 : ℝ) / 2))) := hm
    _ = (2 + 1 / (γ * (1 - σk))) * ((1 + γ) / γ) *
          (nR * Real.sqrt nR / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ)) * αbar ^ 2 := by
      have hγne := hγ0.ne'; have h1σne := h1σk_pos.ne'; have h232ne := h232_pos.ne'; field_simp
    _ ≤ (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 *
          (nR ^ 3 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ)) * αbar ^ 2 :=
      mul_le_mul_of_nonneg_right hleft (sq_nonneg αbar)
    _ = (1 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ)) *
          (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 * nR ^ 3 * αbar ^ 2 := by
      have hγne := hγ0.ne'; have h1σne := h1σMax_pos.ne'; have h232ne := h232_pos.ne'; field_simp

private theorem ns_qn_comb_rhs_le {nR γ σk σk1 σMax αk αbar g1 : ℝ}
    (hn : 1 ≤ nR) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hσk0 : 0 ≤ σk) (hσk1 : σk < 1) (hσk_ub : σk ≤ σMax)
    (hσk1_0 : 0 ≤ σk1) (hσk1_1 : σk1 ≤ 1) (hσMax1 : σMax < 1)
    (hαk_pos : 0 < αk) (hαk_lt1 : αk < 1)
    (hαbar_pos : 0 < αbar) (hαbar_lt1 : αbar < 1) (hαbar_lb : 2 * αk ≤ αbar)
    (hg : |g1| ≤ 2 * Real.sqrt nR / ((1 - σk) * αk * γ)) :
    (αbar + αk * (1 - αbar) + |1 + g1| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 *
        ((1 + γ) / γ) ^ 2 * nR +
      (1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk))) ^ 2 ≤
      2 * ((2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 * nR ^ 2 * αbar ^ 2) := by
  have h232_pos := rpow_three_halves_pos; have h2_le_232 := two_lt_rpow_three_halves.le
  have h1σk_pos : 0 < 1 - σk := sub_pos.mpr hσk1
  have h1σMax_pos : 0 < 1 - σMax := sub_pos.mpr hσMax1
  have hsqrt_ge1 : 1 ≤ Real.sqrt nR := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have h1σ_le : 1 / (γ * (1 - σk)) ≤ 1 / (γ * (1 - σMax)) :=
    div_le_div_of_nonneg_left zero_le_one (mul_pos hγ0 h1σMax_pos)
      (mul_le_mul_of_nonneg_left (by linarith only [hσk_ub]) hγ0.le)
  have hC_mono : (2 + 1 / (γ * (1 - σk))) ^ 2 * ((1 + γ) / γ) ^ 2 ≤
      (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith only [h1σ_le]) 2) (by positivity)
  have hp1 : αbar + αk * (1 - αbar) ≤ (3 / 2 : ℝ) * αbar := by
    linarith only [hαbar_lb, mul_nonneg hαbar_pos.le hαk_pos.le]
  have hp2 : |1 + g1| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2) ≤
      ((1 / 2 : ℝ) + Real.sqrt nR / (γ * (1 - σk))) * αbar := by
    have h1g : |1 + g1| ≤ 1 + 2 * Real.sqrt nR / ((1 - σk) * αk * γ) :=
      (abs_add_le (1 : ℝ) g1).trans (by linarith only [hg])
    have h2 : |1 + g1| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2) ≤
        (1 + 2 * Real.sqrt nR / ((1 - σk) * αk * γ)) *
          αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
    have h3 : (1 + 2 * Real.sqrt nR / ((1 - σk) * αk * γ)) *
        αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2) =
        (αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) * αbar +
          ((2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) * αk) * (Real.sqrt nR / (γ * (1 - σk))) * αbar := by
      have hαne := hαk_pos.ne'; have h1σne := h1σk_pos.ne'
      have hγne := hγ0.ne'; have h232ne := h232_pos.ne'; field_simp
    have ha : αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right (by nlinarith only [hαk_pos, hαk_lt1]) h232_pos.le).trans
        (div_le_div_of_nonneg_left zero_le_one zero_lt_two h2_le_232)
    have hb : (2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) * αk ≤ 1 := by
      have hdiv1 := (div_le_one h232_pos).mpr h2_le_232; nlinarith only [hdiv1, hαk_pos, hαk_lt1]
    calc |1 + g1| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2)
        ≤ (αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) * αbar +
            ((2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) * αk) * (Real.sqrt nR / (γ * (1 - σk))) * αbar :=
          h2.trans_eq h3
      _ ≤ (1 / 2 : ℝ) * αbar + 1 * (Real.sqrt nR / (γ * (1 - σk))) * αbar := by gcongr
      _ = ((1 / 2 : ℝ) + Real.sqrt nR / (γ * (1 - σk))) * αbar := by ring
  have hinner1 : αbar + αk * (1 - αbar) + |1 + g1| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2) ≤
      (2 + 1 / (γ * (1 - σk))) * Real.sqrt nR * αbar := by
    have h2n : (2 : ℝ) * αbar ≤ 2 * Real.sqrt nR * αbar := by nlinarith only [hsqrt_ge1, hαbar_pos]
    linarith only [hp1, hp2, h2n, show (2 : ℝ) * Real.sqrt nR * αbar +
      (Real.sqrt nR / (γ * (1 - σk))) * αbar =
      (2 + 1 / (γ * (1 - σk))) * Real.sqrt nR * αbar by ring]
  have hinner1_nn : 0 ≤ αbar + αk * (1 - αbar) +
      |1 + g1| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    have := add_nonneg hαbar_pos.le (mul_nonneg hαk_pos.le (sub_nonneg.mpr hαbar_lt1.le))
    positivity
  have hsq1 : (αbar + αk * (1 - αbar) + |1 + g1| * αbar * αk ^ 2 / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 *
      ((1 + γ) / γ) ^ 2 * nR ≤
      (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 * nR ^ 2 * αbar ^ 2 := by
    have h1 := (pow_le_pow_left₀ hinner1_nn hinner1 2).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hn])])
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((1 + γ) / γ) ^ 2))
      (by linarith only [hn])
    exact (h2.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_mono (sq_nonneg _)) (sq_nonneg αbar))
  have hinner2 : 0 ≤ 1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk)) ∧
      1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk)) ≤ 2 * αbar := by
    rw [show 1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk)) =
      αk * (1 - σk) + αbar * (1 - σk1) * (1 - αk * (1 - σk)) by ring]
    have h1σk1_nn : 0 ≤ 1 - σk1 := sub_nonneg.mpr hσk1_1
    have h1σk1_le1 : 1 - σk1 ≤ 1 := by linarith only [hσk1_0]
    have h1σk_le1 : 1 - σk ≤ 1 := by linarith only [hσk0]
    have h1_α : 0 ≤ 1 - αk * (1 - σk) ∧ 1 - αk * (1 - σk) ≤ 1 :=
      ⟨by nlinarith only [hαk_pos, hαk_lt1, h1σk_pos, h1σk_le1],
       by nlinarith only [hαk_pos, h1σk_pos]⟩
    have h_b1 := mul_nonneg (mul_nonneg hαbar_pos.le h1σk1_nn) h1_α.1
    have h_b2 := (mul_le_of_le_one_right (mul_nonneg hαbar_pos.le h1σk1_nn) h1_α.2).trans
      (mul_le_of_le_one_right hαbar_pos.le h1σk1_le1)
    exact ⟨by linarith only [mul_nonneg hαk_pos.le h1σk_pos.le, h_b1],
      by linarith only [(by nlinarith only [hαk_pos, hαbar_lb, h1σk_le1] :
        αk * (1 - σk) ≤ αbar / 2), h_b2, hαbar_pos]⟩
  have hsq2 : (1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk))) ^ 2 ≤
      (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 * nR ^ 2 * αbar ^ 2 := by
    have hC6 := ns_coeff_ge_six hγ0 hγ1 (hσk0.trans hσk_ub) hσMax1
    have h4_le : (4 : ℝ) ≤ (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 := by
      nlinarith only [hC6]
    have h4_n : 4 ≤ (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 * nR ^ 2 := by
      have : 0 ≤ (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 := by positivity
      nlinarith only [h4_le, one_le_pow₀ hn (n := 2), this]
    exact (pow_le_pow_left₀ hinner2.1 hinner2.2 2).trans (by nlinarith only [h4_n, sq_nonneg αbar])
  linarith only [hsq1, hsq2]

private theorem ns_qn_quad_terms_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk xk1 xk2 dxk dxk1 dzk dzk1 zk zk1 zk2 : n → ℝ}
    {lamk lamk1 lamk2 dlamk dlamk1 : m → ℝ} {σk αk σk1 αbar γ σMin σMax : ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hσMin0 : 0 < σMin) (hσk_lb : σMin ≤ σk) (hσk_ub : σk ≤ σMax)
    (hσk1_lb : σMin ≤ σk1) (hσk1_ub : σk1 ≤ σMax) (hσMax1 : σMax < 1)
    (hns : InNsNbhd A b c γ xk lamk zk) (hns1 : InNsNbhd A b c γ xk1 lamk1 zk1)
    (hαk_pos : 0 < αk)
    (hαk_ub : αk ≤ (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3))
    (hαbar_lb : 2 * αk ≤ αbar)
    (hαbar_ub : αbar ≤ (1 - γ) * nsStepL γ σMin σMax / (Fintype.card n : ℝ) ^ 3) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    vecNorm (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) ≤
      σMin * (Fintype.card n : ℝ) ^ 3 * αbar ^ 2 * compMeasure xk zk /
        (2 * nsStepL γ σMin σMax) ∧
    (1 + |γ₁| * αbar) * αk ^ 2 * ((1 + γ) / γ) *
        ((Fintype.card n : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2)) * compMeasure xk zk +
      vecNorm (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) ≤
      σMin * (Fintype.card n : ℝ) ^ 3 * αbar ^ 2 * compMeasure xk zk /
        (2 * nsStepL γ σMin σMax) := by
  intro yk v γ₁
  have hf := hns.inFeasibleSet; have hμk := compMeasure_pos hf.x_pos hf.z_pos
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases ns_step_bounds hn_ge1 hγ0 hγ1 hσMin0 (hσk_lb.trans hσk_ub) hσMax1
    hαk_pos hαk_ub hαbar_lb hαbar_ub with ⟨_, _, _, hαbar_pos, hαbar_lt1, hαk_lt1⟩
  have hσk0 : 0 ≤ σk := hσMin0.le.trans hσk_lb; have hσk1 : σk < 1 := hσk_ub.trans_lt hσMax1
  have hσk1_0 : 0 ≤ σk1 := hσMin0.le.trans hσk1_lb; have hσk1_1 : σk1 ≤ 1 := hσk1_ub.trans hσMax1.le
  have hγ1_bnd := ns_gamma1_le hp hns hns1 hγ0 hγ1 hαk_pos hαk_lt1.le hσk0 hσk1 hσk1_0 hσk1_1
  have h232_pos := rpow_three_halves_pos; have h1σMax_pos : 0 < 1 - σMax := sub_pos.mpr hσMax1
  set KMax : ℝ := (1 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ)) *
    (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ) ^ 2 * (Fintype.card n : ℝ) ^ 3 * αbar ^ 2
  have hKMax_id : 3 * KMax =
      σMin * (Fintype.card n : ℝ) ^ 3 * αbar ^ 2 / (2 * nsStepL γ σMin σMax) := by
    dsimp only [KMax]; rw [nsStepL_def]
    have hγne := hγ0.ne'; have h232ne := h232_pos.ne'
    have h1σne := h1σMax_pos.ne'; have hσne := hσMin0.ne'
    have hne1 : 2 + 1 / (γ * (1 - σMax)) ≠ 0 := by positivity
    have hne2 : (1 + γ) / γ ≠ 0 := by positivity
    field_simp
  have hterm2 := ns_qn_term2_le hn_ge1 hγ0 hγ1 hσk0 hσk1 hσMax1 hσk_ub hαk_pos hαbar_pos
    hαbar_lb hγ1_bnd
  have hcomb_norm :
      vecNorm (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) ≤
        2 * KMax * compMeasure xk zk := by
    have hlem4 := ns_combined_comp_norm_le hA hp hns hγ0 hγ1 hσk0 hσk1.le
      hαk_pos.le hαbar_pos.le hαbar_lt1.le
    have hrhs := ns_qn_comb_rhs_le hn_ge1 hγ0 hγ1 hσk0 hσk1 hσk_ub hσk1_0 hσk1_1 hσMax1
      hαk_pos hαk_lt1 hαbar_pos hαbar_lt1 hαbar_lb hγ1_bnd
    dsimp only at hlem4
    have hm := mul_le_mul_of_nonneg_left hrhs (by positivity :
      0 ≤ ((Fintype.card n : ℝ) * compMeasure xk zk) / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ))
    exact hlem4.trans (hm.trans_eq (by dsimp only [KMax]; ring))
  have hKMax_nn : 0 ≤ KMax := by dsimp only [KMax]; positivity
  refine ⟨(hcomb_norm.trans (by nlinarith only [hKMax_nn, hμk] :
      2 * KMax * compMeasure xk zk ≤ 3 * KMax * compMeasure xk zk)).trans_eq
      (by rw [hKMax_id]; ring),
    (add_le_add (mul_le_mul_of_nonneg_right hterm2 hμk.le) hcomb_norm).trans_eq ?_⟩
  rw [show KMax * compMeasure xk zk + 2 * KMax * compMeasure xk zk =
    3 * KMax * compMeasure xk zk by ring, hKMax_id]; ring

private theorem ns_ratio_from_zeta_eq {γ α xkzk μ0 xkNextzkNext μNext d err : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα1 : α ≤ 1)
    (hlow0 : γ * μ0 ≤ xkzk) (hupp0 : xkzk ≤ μ0 / γ) (hd0 : 0 ≤ d) (herr : |err| ≤ (1 - γ) * d)
    (h_γ : xkNextzkNext - γ * μNext = (1 - α) * (xkzk - γ * μ0) + (1 - γ) * d + err)
    (h_inv : xkNextzkNext - (1 / γ) * μNext =
      (1 - α) * (xkzk - (1 / γ) * μ0) + (1 - 1 / γ) * d + err) :
    γ * μNext ≤ xkNextzkNext ∧ xkNextzkNext ≤ μNext / γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1; have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hlow : γ * μNext ≤ xkNextzkNext := by
    linarith only [h_γ, mul_nonneg h1α (sub_nonneg.mpr hlow0), (abs_le.mp herr).1]
  have hupp : xkNextzkNext ≤ μNext / γ := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos h1α
      (by linarith only [hupp0, show (1 / γ) * μ0 = μ0 / γ by ring] : xkzk - (1 / γ) * μ0 ≤ 0)
    have hγne := hγ0.ne'; have hid : 1 - 1 / γ = -((1 - γ) / γ) := by field_simp; ring
    have h2 := mul_le_mul_of_nonneg_right (le_div_self h1γ.le hγ0 hγ1.le) hd0
    have hle0 : xkNextzkNext - (1 / γ) * μNext ≤ 0 := by
      rw [hid] at h_inv; linarith only [h_inv, h1, h2, (abs_le.mp herr).2]
    linarith only [hle0, show (1 / γ) * μNext = μNext / γ by ring]
  exact ⟨hlow, hupp⟩

private theorem ns_pos_of_comp_prod_pos {n : Type*} [Fintype n]
    {xk zk xNext zNext dx dz : n → ℝ} {γ B : ℝ}
    (hγ0 : 0 < γ) (hxk : ∀ j, 0 < xk j) (hzk : ∀ j, 0 < zk j)
    (hμk : 0 < compMeasure xk zk) (hlow : ∀ i, γ * compMeasure xk zk ≤ xk i * zk i)
    (hμNext : 0 < compMeasure xNext zNext)
    (hratio : ∀ i, γ * compMeasure xNext zNext ≤ xNext i * zNext i)
    (hx_eq : ∀ i, xNext i = xk i + dx i) (hz_eq : ∀ i, zNext i = zk i + dz i)
    (hstep_ub : ∀ i, dx i * dz i ≤ B * compMeasure xk zk) (hB_le : B ≤ γ) :
    ∀ i, 0 < xNext i ∧ 0 < zNext i := by
  intro i
  have hprod_pos : 0 < xNext i * zNext i := lt_of_lt_of_le (mul_pos hγ0 hμNext) (hratio i)
  by_contra hneg
  have hboth_neg : xNext i < 0 ∧ zNext i < 0 := by
    rcases not_and_or.mp hneg with hxle | hzle
    · have hxn : xNext i < 0 := lt_of_le_of_ne (le_of_not_gt hxle) fun h0 ↦ by
        rw [h0, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
      exact ⟨hxn, neg_of_mul_pos_right hprod_pos hxn.le⟩
    · have hzn : zNext i < 0 := lt_of_le_of_ne (le_of_not_gt hzle) fun h0 ↦ by
        rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
      exact ⟨neg_of_mul_pos_left hprod_pos hzn.le, hzn⟩
  have hxz_lt : xk i * zk i < dx i * dz i := by
    have hm := mul_lt_mul'' (by linarith only [hx_eq i, hboth_neg.1] : xk i < -dx i)
      (by linarith only [hz_eq i, hboth_neg.2] : zk i < -dz i) (hxk i).le (hzk i).le
    linarith only [hm]
  have hlt := (mul_lt_mul_iff_left₀ hμk).mp
    (lt_of_le_of_lt (hlow i) (lt_of_lt_of_le hxz_lt (hstep_ub i)))
  linarith only [hlt, hB_le]

/-- Complementarity ratio preservation and strict positivity of the average complementarity measure
after a Newton–quasi-Newton pair, without requiring `γ ≥ σMin / 4`. -/
theorem ns_qn_comp_ratio_bounds {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ} {γ σMin σMax : ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hσMin0 : 0 < σMin) (hσk_lb : σMin ≤ σk) (hσk_ub : σk ≤ σMax)
    (hσk1_lb : σMin ≤ σk1) (hσk1_ub : σk1 ≤ σMax) (hσMax1 : σMax < 1)
    (hns : InNsNbhd A b c γ xk lamk zk) (hns1 : InNsNbhd A b c γ xk1 lamk1 zk1)
    (hαk_pos : 0 < αk)
    (hαk_ub : αk ≤ (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3))
    (hαbar_lb : 2 * αk ≤ αbar)
    (hαbar_ub : αbar ≤ (1 - γ) * nsStepL γ σMin σMax / (Fintype.card n : ℝ) ^ 3) :
    0 < compMeasure xk2 zk2 ∧
      ∀ i, γ * compMeasure xk2 zk2 ≤ xk2 i * zk2 i ∧
        xk2 i * zk2 i ≤ compMeasure xk2 zk2 / γ := by
  have hf := hns.inFeasibleSet; have hf1 := hns1.inFeasibleSet
  have hμk := compMeasure_pos hf.x_pos hf.z_pos; have hμ1 := compMeasure_pos hf1.x_pos hf1.z_pos
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases ns_step_bounds hn_ge1 hγ0 hγ1 hσMin0 (hσk_lb.trans hσk_ub) hσMax1
    hαk_pos hαk_ub hαbar_lb hαbar_ub with ⟨_, hl_pos, _, hαbar_pos, hαbar_lt1, _⟩
  have hσk0 : 0 ≤ σk := hσMin0.le.trans hσk_lb; have hσk1 : σk ≤ 1 := hσk_ub.trans hσMax1.le
  have h1σk1_pos : 0 < 1 - σk1 := sub_pos.mpr (hσk1_ub.trans_lt hσMax1)
  have hμ2_pos : 0 < compMeasure xk2 zk2 := by
    have h1σk1_lt1 : 1 - σk1 < 1 := by linarith only [hσMin0, hσk1_lb]
    rw [qnPair_compMeasure_k2 hA hf hp]
    exact mul_pos (by nlinarith only [hαbar_pos, hαbar_lt1, h1σk1_pos, h1σk1_lt1]) hμ1
  refine ⟨hμ2_pos, fun i ↦ ?_⟩
  have hquad := ns_qn_quad_terms_bound hA hp hγ0 hγ1 hσMin0 hσk_lb hσk_ub hσk1_lb hσk1_ub
    hσMax1 hns hns1 hαk_pos hαk_ub hαbar_lb hαbar_ub
  dsimp only at hquad
  rcases isNewtonQNPair_iff.mp hp with ⟨_, _, _, _, hN, hx1, _, hz1, _⟩
  have hμ1_eq := newton_compMeasure_update hf hN hx1 hz1
  have h1αkσk : 1 / 2 ≤ 1 - αk * (1 - σk) := by
    nlinarith only [hαk_pos, (by linarith only [hαbar_lb, hαbar_lt1] : αk ≤ 1 / 2),
      (by linarith only [hσk0] : 1 - σk ≤ 1)]
  have hdxz_i := (abs_apply_le_vecNorm (fun j ↦ dxk j * dzk j) i).trans
    (newton_comp_norm_le_ns hγ0 hγ1 hσk0 hσk1 hns hN)
  have hcomb_i := abs_apply_le_vecNorm
    (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) i
  set yk := secantY A b c xk lamk zk xk1 lamk1 zk1
  set v := newtonRhs A b c xk1 lamk1 zk1 σk1
  set γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
  have herr_i :
      |((αk * dxk i + αbar * dxk1 i) * (αk * dzk i + αbar * dzk1 i)) -
          (1 + γ₁ * αbar) * αk ^ 2 * (dxk i * dzk i)| ≤
        σMin * (Fintype.card n : ℝ) ^ 3 * αbar ^ 2 * compMeasure xk zk /
          (2 * nsStepL γ σMin σMax) := by
    have htri := abs_sub ((αk * dxk i + αbar * dxk1 i) * (αk * dzk i + αbar * dzk1 i))
      ((1 + γ₁ * αbar) * αk ^ 2 * (dxk i * dzk i))
    have hgam : |1 + γ₁ * αbar| ≤ 1 + |γ₁| * αbar := by
      have := abs_add_le (1 : ℝ) (γ₁ * αbar)
      rwa [abs_one, abs_mul, abs_of_nonneg hαbar_pos.le] at this
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul hgam hdxz_i (abs_nonneg _) (by positivity)) (sq_nonneg αk)
    have hprod_le : |(1 + γ₁ * αbar) * αk ^ 2 * (dxk i * dzk i)| ≤
        (1 + |γ₁| * αbar) * αk ^ 2 * ((1 + γ) / γ) *
          ((Fintype.card n : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2)) * compMeasure xk zk := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg αk)]
      linarith only [hmul,
        show |1 + γ₁ * αbar| * αk ^ 2 * |dxk i * dzk i| =
          αk ^ 2 * (|1 + γ₁ * αbar| * |dxk i * dzk i|) by ring,
        show αk ^ 2 * ((1 + |γ₁| * αbar) * (((1 + γ) / γ) *
            ((Fintype.card n : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2)) * compMeasure xk zk)) =
          (1 + |γ₁| * αbar) * αk ^ 2 * ((1 + γ) / γ) *
            ((Fintype.card n : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2)) * compMeasure xk zk by ring]
    linarith only [htri, hcomb_i, hprod_le, hquad.2]
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hstep_l : σMin * (Fintype.card n : ℝ) ^ 3 * αbar ^ 2 * compMeasure xk zk /
      (2 * nsStepL γ σMin σMax) ≤ (1 - γ) * (αbar * σk1 * compMeasure xk1 zk1) := by
    have hlne := hl_pos.ne'
    have hα_mul : (Fintype.card n : ℝ) ^ 3 * αbar ≤ (1 - γ) * nsStepL γ σMin σMax := by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < (Fintype.card n : ℝ) ^ 3)).mp hαbar_ub
    have h1 : σMin * (Fintype.card n : ℝ) ^ 3 * αbar ^ 2 * compMeasure xk zk /
        (2 * nsStepL γ σMin σMax) ≤ (1 / 2 : ℝ) * (1 - γ) * σMin * αbar * compMeasure xk zk :=
      (mul_le_mul_of_nonneg_left hα_mul (by positivity :
        0 ≤ σMin * αbar * compMeasure xk zk / (2 * nsStepL γ σMin σMax))).trans_eq'
        (by ring) |>.trans_eq (by field_simp)
    have hσ_prod : (1 / 2 : ℝ) * σMin ≤ σk1 * (1 - αk * (1 - σk)) := by
      nlinarith only [hσMin0, hσk1_lb, h1αkσk]
    have h2 : (1 / 2 : ℝ) * (1 - γ) * σMin * αbar * compMeasure xk zk ≤
        (1 - γ) * (αbar * σk1 * compMeasure xk1 zk1) := by
      rw [hμ1_eq]
      exact (mul_le_mul_of_nonneg_left hσ_prod (by positivity :
        0 ≤ (1 - γ) * αbar * compMeasure xk zk)).trans_eq' (by ring) |>.trans_eq (by ring)
    exact h1.trans h2
  have hdiff_γ := ns_comp_diff_eq hA hf hp γ i
  have hdiff_inv := ns_comp_diff_eq hA hf hp (1 / γ) i
  dsimp only [yk, v, γ₁] at hdiff_γ hdiff_inv herr_i
  exact ns_ratio_from_zeta_eq hγ0 hγ1 hαbar_lt1.le (hns1.comp_lower i) (hns1.comp_upper i)
    (by have := hσMin0.le.trans hσk1_lb; positivity) (herr_i.trans hstep_l)
    (hdiff_γ.trans (by ring)) (hdiff_inv.trans (by ring))

/-- Symmetric neighborhood preservation for `𝒩_s(γ)` after a Newton–quasi-Newton pair when
`σMin / 4 ≤ γ`. -/
theorem ns_qn_nbhd_preservation {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ} {γ σMin σMax : ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hσMin0 : 0 < σMin) (hσk_lb : σMin ≤ σk) (hσk_ub : σk ≤ σMax)
    (hσk1_lb : σMin ≤ σk1) (hσk1_ub : σk1 ≤ σMax) (hσMax1 : σMax < 1)
    (hγσ : σMin / 4 ≤ γ)
    (hns : InNsNbhd A b c γ xk lamk zk) (hns1 : InNsNbhd A b c γ xk1 lamk1 zk1)
    (hαk_pos : 0 < αk)
    (hαk_ub : αk ≤ (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3))
    (hαbar_lb : 2 * αk ≤ αbar)
    (hαbar_ub : αbar ≤ (1 - γ) * nsStepL γ σMin σMax / (Fintype.card n : ℝ) ^ 3) :
    InNsNbhd A b c γ xk2 lamk2 zk2 := by
  have hf := hns.inFeasibleSet; have hf1 := hns1.inFeasibleSet
  have hμk := compMeasure_pos hf.x_pos hf.z_pos
  have hratio := ns_qn_comp_ratio_bounds hA hp hγ0 hγ1 hσMin0 hσk_lb hσk_ub hσk1_lb hσk1_ub
    hσMax1 hns hns1 hαk_pos hαk_ub hαbar_lb hαbar_ub
  have hquad := ns_qn_quad_terms_bound hA hp hγ0 hγ1 hσMin0 hσk_lb hσk_ub hσk1_lb hσk1_ub
    hσMax1 hns hns1 hαk_pos hαk_ub hαbar_lb hαbar_ub
  have horth := qnPair_directions_orth hA hf hp
  rcases isNewtonQNPair_iff.mp hp with ⟨_, _, _, _, _, hx1, _, hz1, _, hx2, hlam2, hz2⟩
  have hpr2 : A *ᵥ xk2 = b := by
    rw [hx2, Matrix.mulVec_add, Matrix.mulVec_smul, hf1.primal_eq, horth.2.2.1, smul_zero,
      add_zero]
  have hdu2 : Aᵀ *ᵥ lamk2 + zk2 = c := by
    rw [hlam2, hz2]; exact dual_step_eq hf1.dual_eq horth.2.2.2.1
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases ns_step_bounds hn_ge1 hγ0 hγ1 hσMin0 (hσk_lb.trans hσk_ub) hσMax1
    hαk_pos hαk_ub hαbar_lb hαbar_ub with ⟨hn3, hl_pos, hl_lt, hαbar_pos, _⟩
  have hB_le : σMin * (Fintype.card n : ℝ) ^ 3 * αbar ^ 2 / (2 * nsStepL γ σMin σMax) ≤ γ := by
    have hchain : σMin * (Fintype.card n : ℝ) ^ 3 * αbar ^ 2 / (2 * nsStepL γ σMin σMax) ≤
        σMin * (1 - γ) ^ 2 * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3) := by
      have hlne := hl_pos.ne'; have hn3ne : (Fintype.card n : ℝ) ^ 3 ≠ 0 := by positivity
      have hαbar_sq := pow_le_pow_left₀ hαbar_pos.le hαbar_ub 2
      calc σMin * (Fintype.card n : ℝ) ^ 3 * αbar ^ 2 / (2 * nsStepL γ σMin σMax)
          ≤ σMin * (Fintype.card n : ℝ) ^ 3 *
              ((1 - γ) * nsStepL γ σMin σMax / (Fintype.card n : ℝ) ^ 3) ^ 2 /
              (2 * nsStepL γ σMin σMax) := by gcongr
        _ = σMin * (1 - γ) ^ 2 * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3) := by
          field_simp
    have hprod1 : σMin * (1 - γ) ^ 2 ≤ σMin := by
      nlinarith only [hσMin0, (by nlinarith only [hγ0, hγ1] : (1 - γ) ^ 2 ≤ 1)]
    have hnum : σMin * (1 - γ) ^ 2 * nsStepL γ σMin σMax < σMin * (1 / 8) :=
      (mul_le_mul_of_nonneg_right hprod1 hl_pos.le).trans_lt (mul_lt_mul_of_pos_left hl_lt hσMin0)
    have hdiv := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ σMin * (1 - γ) ^ 2 * nsStepL γ σMin σMax) zero_lt_two
      (by linarith only [hn3] : (2 : ℝ) ≤ 2 * (Fintype.card n : ℝ) ^ 3)
    linarith only [hγσ, hchain, hnum, hdiv, hσMin0]
  have hpos_pair := ns_pos_of_comp_prod_pos
    (dx := fun i ↦ αk * dxk i + αbar * dxk1 i) (dz := fun i ↦ αk * dzk i + αbar * dzk1 i)
    hγ0 hf.x_pos hf.z_pos hμk hns.comp_lower hratio.1 (fun i ↦ (hratio.2 i).1)
    (fun i ↦ by simp only [hx2, hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (fun i ↦ by simp only [hz2, hz1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (fun i ↦ ((le_abs_self _).trans ((abs_apply_le_vecNorm
      (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) i).trans
      hquad.1)).trans_eq (by ring))
    hB_le
  exact inNsNbhd_iff.mpr
    ⟨inFeasibleSet_iff.mpr ⟨hpr2, hdu2, fun i ↦ (hpos_pair i).1, fun i ↦ (hpos_pair i).2⟩,
     hratio.2⟩

private theorem newton_ns_nbhd_preservation {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk xk1 dxk dzk zk zk1 : n → ℝ} {lamk lamk1 dlamk : m → ℝ} {σk αk γ σMin σMax : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hσMin0 : 0 < σMin) (hσk_lb : σMin ≤ σk) (hσk_ub : σk ≤ σMax) (hσMax1 : σMax < 1)
    (hns : InNsNbhd A b c γ xk lamk zk)
    (hN : IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk)
    (hx1 : xk1 = xk + αk • dxk) (hlam1 : lamk1 = lamk + αk • dlamk) (hz1 : zk1 = zk + αk • dzk)
    (hαk_pos : 0 < αk)
    (hαk_ub : αk ≤ (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3)) :
    InNsNbhd A b c γ xk1 lamk1 zk1 := by
  have hf := hns.inFeasibleSet; have hμk := compMeasure_pos hf.x_pos hf.z_pos
  have hl_pos := nsStepL_pos hγ0 hσMin0 hσMax1
  have hl_lt := nsStepL_lt_one_eighth hγ0 hγ1 hσMin0 (hσk_lb.trans hσk_ub) hσMax1
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn3_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ 3 := one_le_pow₀ hn_ge1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hαk_lt1 : αk < 1 := by
    have hnum : (1 - γ) * nsStepL γ σMin σMax < 1 / 8 := by nlinarith only [hγ0, h1γ, hl_pos, hl_lt]
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (1 - γ) * nsStepL γ σMin σMax)
      zero_lt_two (by linarith only [hn3_ge1] : 2 ≤ 2 * (Fintype.card n : ℝ) ^ 3)
    linarith only [hαk_ub, hdiv, hnum]
  have hσk0 : 0 ≤ σk := hσMin0.le.trans hσk_lb; have hσk1 : σk ≤ 1 := hσk_ub.trans hσMax1.le
  have hμ1_eq := newton_compMeasure_update hf hN hx1 hz1
  have hμ1_pos : 0 < compMeasure xk1 zk1 := by
    have h1σ : 0 ≤ 1 - σk ∧ 1 - σk ≤ 1 := ⟨sub_nonneg.mpr hσk1, by linarith only [hσk0]⟩
    rw [hμ1_eq]; exact mul_pos (by nlinarith only [hαk_pos, hαk_lt1, h1σ.1, h1σ.2]) hμk
  have hnewt := newton_comp_norm_le_ns hγ0 hγ1 hσk0 hσk1 hns hN
  have hα_err_bnd : αk * ((1 + γ) / γ) * ((Fintype.card n : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2)) ≤
      (1 - γ) * σMin * γ / 96 := by
    have h232 := rpow_three_halves_pos; have h1σMax : 0 < 1 - σMax := sub_pos.mpr hσMax1
    have hfac1 : 2 ≤ 2 + 1 / (γ * (1 - σMax)) :=
      le_add_of_nonneg_right (div_pos one_pos (mul_pos hγ0 h1σMax)).le
    have hfac2 : 2 ≤ (1 + γ) / γ := (le_div_iff₀ hγ0).mpr (by linarith only [hγ1])
    have hn2 : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ 2 := one_le_pow₀ hn_ge1
    have hden_ge : 96 ≤ 4 * (Fintype.card n : ℝ) ^ 2 * 3 * (2 + 1 / (γ * (1 - σMax))) ^ 2 *
        ((1 + γ) / γ) := by
      have h48 : 48 ≤ 4 * (Fintype.card n : ℝ) ^ 2 * 3 * (2 + 1 / (γ * (1 - σMax))) ^ 2 := by
        nlinarith only [(by linarith only [hn2] : 12 ≤ 4 * (Fintype.card n : ℝ) ^ 2 * 3),
          (by nlinarith only [hfac1] : 4 ≤ (2 + 1 / (γ * (1 - σMax))) ^ 2)]
      nlinarith only [h48, hfac2]
    have hid : ((1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3)) *
        ((1 + γ) / γ) * ((Fintype.card n : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2)) =
        ((1 - γ) * σMin * γ) / (4 * (Fintype.card n : ℝ) ^ 2 * 3 *
          (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ)) := by
      rw [nsStepL_def]
      have hγne := hγ0.ne'; have h232ne := h232.ne'
      have hnne : (Fintype.card n : ℝ) ≠ 0 := by linarith only [hn_ge1]
      have hne1 : 2 + 1 / (γ * (1 - σMax)) ≠ 0 := by positivity
      have hne2 : (1 + γ) / γ ≠ 0 := by positivity
      field_simp; ring
    calc αk * ((1 + γ) / γ) * ((Fintype.card n : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2))
        ≤ ((1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3)) *
            ((1 + γ) / γ) * ((Fintype.card n : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2)) := by gcongr
      _ = ((1 - γ) * σMin * γ) / (4 * (Fintype.card n : ℝ) ^ 2 * 3 *
            (2 + 1 / (γ * (1 - σMax))) ^ 2 * ((1 + γ) / γ)) := hid
      _ ≤ (1 - γ) * σMin * γ / 96 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
  have h1γσ_pos : 0 < (1 - γ) * σMin := mul_pos h1γ hσMin0
  have hquad_i : ∀ i, |αk ^ 2 * (dxk i * dzk i)| ≤
      αk * ((1 - γ) * σMin * γ / 96) * compMeasure xk zk := fun i ↦ by
    have hdxz_i := (abs_apply_le_vecNorm (fun j ↦ dxk j * dzk j) i).trans hnewt
    rw [abs_mul, abs_of_nonneg (sq_nonneg αk)]
    calc αk ^ 2 * |dxk i * dzk i|
        ≤ αk ^ 2 * (((1 + γ) / γ) * ((Fintype.card n : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2)) *
            compMeasure xk zk) := mul_le_mul_of_nonneg_left hdxz_i (sq_nonneg αk)
      _ = αk * (αk * ((1 + γ) / γ) * ((Fintype.card n : ℝ) / (2 : ℝ) ^ ((3 : ℝ) / 2)) *
            compMeasure xk zk) := by ring
      _ ≤ αk * ((1 - γ) * σMin * γ / 96 * compMeasure xk zk) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα_err_bnd hμk.le) hαk_pos.le
      _ = αk * ((1 - γ) * σMin * γ / 96) * compMeasure xk zk := by ring
  have hγ96_σ : (1 - γ) * σMin * γ / 96 ≤ (1 - γ) * σk :=
    ((div_le_iff₀ (by norm_num)).mpr (by nlinarith only [h1γσ_pos, hγ1])).trans
      (mul_le_mul_of_nonneg_left hσk_lb h1γ.le)
  have hcomp_ratio : ∀ i, γ * compMeasure xk1 zk1 ≤ xk1 i * zk1 i ∧
      xk1 i * zk1 i ≤ compMeasure xk1 zk1 / γ := fun i ↦ by
    have hprod := newtonStep_comp_prod hN hx1 hz1 i
    have hsq_bnd : |αk ^ 2 * (dxk i * dzk i)| ≤ (1 - γ) * (αk * σk * compMeasure xk zk) :=
      (hquad_i i).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hγ96_σ hαk_pos.le) hμk.le).trans_eq (by ring))
    exact ns_ratio_from_zeta_eq hγ0 hγ1 hαk_lt1.le (hns.comp_lower i) (hns.comp_upper i)
      (by positivity) hsq_bnd (by rw [hprod, hμ1_eq]; ring)
      (by rw [hprod, hμ1_eq]; have hγne := hγ0.ne'; field_simp; ring)
  have hB_le : αk * ((1 - γ) * σMin * γ / 96) ≤ γ := by
    have hσMin_lt1 : σMin < 1 := (hσk_lb.trans hσk_ub).trans_lt hσMax1
    have h1σ_le1 : (1 - γ) * σMin ≤ 1 := by
      nlinarith only [h1γ, (by linarith only [hγ0] : 1 - γ < 1), hσMin0, hσMin_lt1]
    have h96 : (1 - γ) * σMin * γ / 96 ≤ γ :=
      (div_le_iff₀ (by norm_num)).mpr (by nlinarith only [h1σ_le1, hγ0])
    linarith only [mul_le_mul hαk_lt1.le h96 (by positivity) zero_le_one]
  have hpos1 := ns_pos_of_comp_prod_pos (dx := fun i ↦ αk * dxk i) (dz := fun i ↦ αk * dzk i)
    hγ0 hf.x_pos hf.z_pos hμk hns.comp_lower hμ1_pos (fun i ↦ (hcomp_ratio i).1)
    (fun i ↦ by simp only [hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    (fun i ↦ by simp only [hz1, Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    (fun i ↦ by
      rw [show (αk * dxk i) * (αk * dzk i) = αk ^ 2 * (dxk i * dzk i) by ring]
      exact (le_abs_self _).trans (hquad_i i))
    hB_le
  have hpd := primal_dual_eq_of_newton hf hN hx1 hlam1 hz1
  exact inNsNbhd_iff.mpr
    ⟨inFeasibleSet_iff.mpr ⟨hpd.1, hpd.2.1, fun i ↦ (hpos1 i).1, fun i ↦ (hpos1 i).2⟩,
     hcomp_ratio⟩

end NeighborhoodPreservation

section PolynomialComplexity

/-- Worst-case `O(n³)` iteration complexity of Algorithm 1 in the feasible symmetric neighborhood
`𝒩_s(γ)`: neighborhood preservation at every iterate, two-step complementarity contraction with
the explicit `(1 - σMax)` factor, and `O(n³)` geometric convergence via
`armijo_geometric_iter_bound`. -/
theorem feasibleNs_O_n3_complexity {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : ℕ → n → ℝ} {lam : ℕ → m → ℝ} {z : ℕ → n → ℝ}
    {dx : ℕ → n → ℝ} {dlam : ℕ → m → ℝ} {dz : ℕ → n → ℝ}
    {α σ : ℕ → ℝ} {γ σMin σMax : ℝ}
    (hA : A.HasFullRowRank) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hσMin0 : 0 < σMin) (hσMax1 : σMax < 1) (hγσ : σMin / 4 ≤ γ)
    (hσ : ∀ k, σMin ≤ σ k ∧ σ k ≤ σMax)
    (h0 : InNsNbhd A b c γ (x 0) (lam 0) (z 0))
    (ht : IsAlgo1Trace A b c x lam z dx dlam dz α σ)
    (hα_even : ∀ j, α (2 * j) =
      (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3))
    (hα_odd : ∀ j, α (2 * j + 1) = 2 * α (2 * j)) :
    (∀ k, InNsNbhd A b c γ (x k) (lam k) (z k)) ∧
    (∀ j, compMeasure (x (2 * (j + 1))) (z (2 * (j + 1))) ≤
      (1 - (1 - σMax) * (1 - γ) * nsStepL γ σMin σMax /
        (2 * (Fintype.card n : ℝ) ^ 3)) * compMeasure (x (2 * j)) (z (2 * j))) ∧
    (∀ {ν κ : ℝ}, 0 < ν → ν < 1 → compMeasure (x 0) (z 0) ≤ ν ^ (-κ) →
      ∀ {k : ℕ},
        2 * Nat.ceil ((2 * (κ + 1) * |Real.log ν| /
          ((1 - σMax) * (1 - γ) * nsStepL γ σMin σMax)) * (Fintype.card n : ℝ) ^ 3) ≤ k →
        compMeasure (x k) (z k) ≤ ν) := by
  have hσMinMax : σMin ≤ σMax := (hσ 0).1.trans (hσ 0).2
  have hl_pos := nsStepL_pos hγ0 hσMin0 hσMax1
  have hl_lt := nsStepL_lt_one_eighth hγ0 hγ1 hσMin0 hσMinMax hσMax1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn3_pos : (0 : ℝ) < (Fintype.card n : ℝ) ^ 3 := by positivity
  have hsteps := (isAlgo1Trace_iff.mp ht).2.2
  have hα_pos : ∀ j, 0 < α (2 * j) := fun j ↦ by rw [hα_even j]; positivity
  have hpair : ∀ j, InNsNbhd A b c γ (x (2 * j)) (lam (2 * j)) (z (2 * j)) ∧
      InNsNbhd A b c γ (x (2 * j + 1)) (lam (2 * j + 1)) (z (2 * j + 1)) := fun j ↦ by
    induction j with
    | zero =>
      rcases isAlgo1Step_iff.mp (hsteps 0) with ⟨hN0, _, hx1, hlam1, hz1, _⟩
      exact ⟨h0, newton_ns_nbhd_preservation hγ0 hγ1 hσMin0 (hσ 0).1 (hσ 0).2 hσMax1 h0
        (hN0 ⟨0, rfl⟩) hx1 hlam1 hz1 (hα_pos 0) (hα_even 0).le⟩
    | succ j ih =>
      have hqn := ht.newtonQNPair_at_two_mul j
      have hα_odd_le : α (2 * j + 1) ≤
          (1 - γ) * nsStepL γ σMin σMax / (Fintype.card n : ℝ) ^ 3 := by
        rw [hα_odd j, hα_even j]; ring_nf; exact le_rfl
      have h2j2 : InNsNbhd A b c γ (x (2 * (j + 1))) (lam (2 * (j + 1))) (z (2 * (j + 1))) := by
        simpa only [show 2 * (j + 1) = 2 * j + 2 by ring] using
          ns_qn_nbhd_preservation hA hqn hγ0 hγ1 hσMin0 (hσ (2 * j)).1 (hσ (2 * j)).2
            (hσ (2 * j + 1)).1 (hσ (2 * j + 1)).2 hσMax1 hγσ ih.1 ih.2
            (hα_pos j) (hα_even j).le (hα_odd j).ge hα_odd_le
      rcases isAlgo1Step_iff.mp (hsteps (2 * (j + 1))) with ⟨hN, _, hx1, hlam1, hz1, _⟩
      exact ⟨h2j2, newton_ns_nbhd_preservation hγ0 hγ1 hσMin0 (hσ (2 * (j + 1))).1
        (hσ (2 * (j + 1))).2 hσMax1 h2j2 (hN ⟨j + 1, by ring⟩) hx1 hlam1 hz1
        (hα_pos (j + 1)) (hα_even (j + 1)).le⟩
  have hnbhd_all : ∀ k, InNsNbhd A b c γ (x k) (lam k) (z k) := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩; exacts [(hpair j).1, (hpair j).2]
  have hdec_odd : ∀ j, compMeasure (x (2 * j + 1)) (z (2 * j + 1)) ≤
      compMeasure (x (2 * j)) (z (2 * j)) := fun j ↦ by
    rcases isAlgo1Step_iff.mp (hsteps (2 * j)) with ⟨hN, _, hx1, _, hz1, _⟩
    have hμ_pos := compMeasure_pos (hpair j).1.inFeasibleSet.x_pos (hpair j).1.inFeasibleSet.z_pos
    have h1σ : 0 ≤ 1 - σ (2 * j) := sub_nonneg.mpr ((hσ (2 * j)).2.trans hσMax1.le)
    rw [newton_compMeasure_update (hpair j).1.inFeasibleSet (hN ⟨j, by ring⟩) hx1 hz1]
    exact mul_le_of_le_one_left hμ_pos.le (by linarith only [mul_nonneg (hα_pos j).le h1σ])
  have hstep2 : ∀ j, compMeasure (x (2 * (j + 1))) (z (2 * (j + 1))) ≤
      (1 - (1 - σMax) * (1 - γ) * nsStepL γ σMin σMax /
        (2 * (Fintype.card n : ℝ) ^ 3)) * compMeasure (x (2 * j)) (z (2 * j)) := fun j ↦ by
    rcases isAlgo1Step_iff.mp (hsteps (2 * j)) with ⟨hN, _, hx1, _, hz1, _⟩
    have hμ1 := newton_compMeasure_update (hpair j).1.inFeasibleSet (hN ⟨j, by ring⟩) hx1 hz1
    have hμ2 : compMeasure (x (2 * (j + 1))) (z (2 * (j + 1))) =
        (1 - α (2 * j + 1) * (1 - σ (2 * j + 1))) *
          compMeasure (x (2 * j + 1)) (z (2 * j + 1)) := by
      simpa only [show 2 * (j + 1) = 2 * j + 2 by ring] using
        qnPair_compMeasure_k2 hA (hpair j).1.inFeasibleSet (ht.newtonQNPair_at_two_mul j)
    have hμ2j_pos := compMeasure_pos (hpair j).1.inFeasibleSet.x_pos (hpair j).1.inFeasibleSet.z_pos
    have hμ2j1_pos :=
      compMeasure_pos (hpair j).2.inFeasibleSet.x_pos (hpair j).2.inFeasibleSet.z_pos
    have hα_odd_pos : 0 < α (2 * j + 1) := by rw [hα_odd j]; linarith only [hα_pos j]
    have h1σ_odd : 0 ≤ 1 - σ (2 * j + 1) := sub_nonneg.mpr ((hσ (2 * j + 1)).2.trans hσMax1.le)
    have hle1 : compMeasure (x (2 * (j + 1))) (z (2 * (j + 1))) ≤
        compMeasure (x (2 * j + 1)) (z (2 * j + 1)) := by
      rw [hμ2]
      exact mul_le_of_le_one_left hμ2j1_pos.le (by linarith only [mul_nonneg hα_odd_pos.le h1σ_odd])
    have hm := mul_le_mul_of_nonneg_left
      (by linarith only [(hσ (2 * j)).2] : 1 - σMax ≤ 1 - σ (2 * j)) (hα_pos j).le
    rw [hα_even j] at hm
    have hle2 : compMeasure (x (2 * j + 1)) (z (2 * j + 1)) ≤
        (1 - (1 - σMax) * (1 - γ) * nsStepL γ σMin σMax /
          (2 * (Fintype.card n : ℝ) ^ 3)) * compMeasure (x (2 * j)) (z (2 * j)) := by
      rw [hμ1, hα_even j]; refine mul_le_mul_of_nonneg_right ?_ hμ2j_pos.le
      linarith only [hm, show (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3) *
        (1 - σMax) = (1 - σMax) * (1 - γ) * nsStepL γ σMin σMax /
          (2 * (Fintype.card n : ℝ) ^ 3) by ring]
    exact hle1.trans hle2
  refine ⟨hnbhd_all, hstep2, fun {ν κ} hν0 hν1 hμ0 {k} hk ↦ ?_⟩
  set r : ℝ := (1 - σMax) * (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3)
  have h1σMax : 0 < 1 - σMax := sub_pos.mpr hσMax1
  have hr1 : r < 1 := by
    have hp1 : (1 - σMax) * (1 - γ) < 1 := by
      nlinarith only [h1σMax, (by linarith only [hσMin0, hσMinMax] : 1 - σMax < 1),
        h1γ, (by linarith only [hγ0] : 1 - γ < 1)]
    have hdiv := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ (1 - σMax) * (1 - γ) * nsStepL γ σMin σMax) zero_lt_two
      (by linarith only [one_le_pow₀ hn_ge1 (n := 3)] : 2 ≤ 2 * (Fintype.card n : ℝ) ^ 3)
    linarith only [hdiv, (by nlinarith only [hp1, hl_pos, hl_lt] :
      (1 - σMax) * (1 - γ) * nsStepL γ σMin σMax < 1 / 8)]
  have hr_eq : ((κ + 1) * |Real.log ν|) / r =
      (2 * (κ + 1) * |Real.log ν| / ((1 - σMax) * (1 - γ) * nsStepL γ σMin σMax)) *
        (Fintype.card n : ℝ) ^ 3 := by
    dsimp only [r]; have h1σne := h1σMax.ne'; have h1γne := h1γ.ne'
    have hlne := hl_pos.ne'; have hn3ne := hn3_pos.ne'; field_simp
  have heven_le : compMeasure (x (2 * (k / 2))) (z (2 * (k / 2))) ≤ ν :=
    armijo_geometric_iter_bound (μ := fun j ↦ compMeasure (x (2 * j)) (z (2 * j)))
      hν0 hν1 (by dsimp only [r]; positivity) hr1 hμ0 (fun j ↦ hstep2 j) (by rw [hr_eq]; omega)
  rcases Nat.even_or_odd' k with ⟨j, hk_eq | hk_eq⟩
  · have hj_eq : k / 2 = j := by omega
    rw [hk_eq, ← hj_eq]; exact heven_le
  · have hj_eq : k / 2 = j := by omega
    rw [hk_eq]; exact (hdec_odd j).trans (hj_eq ▸ heven_le)

end PolynomialComplexity

section NonVacuity

private noncomputable def nsNewtonDir {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (hA : A.HasFullRowRank)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ) : (n → ℝ) × (m → ℝ) × (n → ℝ) :=
  @dite _ ((∀ j, 0 < x j) ∧ (∀ j, 0 < z j)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_isUnreducedNewtonStep Matrix.PosSemidef.zero hA
      (fun j ↦ ⟨h.1 j, h.2 j⟩) (primalResidual A b x) (dualResidual 0 A c x lam z)
      (compResidual x z σ (compMeasure x z))).exists)
    (fun _ ↦ (0, 0, 0))

private theorem nsNewtonDir_spec {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} (hA : A.HasFullRowRank)
    {x : n → ℝ} (lam : m → ℝ) {z : n → ℝ} {σ : ℝ} (hx : ∀ j, 0 < x j) (hz : ∀ j, 0 < z j) :
    let d := nsNewtonDir A b c hA x lam z σ
    IsNewtonStep A b c x lam z σ d.1 d.2.1 d.2.2 := by
  dsimp only [nsNewtonDir]; split_ifs with h
  · rw [isNewtonStep_def]
    exact Classical.choose_spec (existsUnique_isUnreducedNewtonStep Matrix.PosSemidef.zero hA
      (fun j ↦ ⟨hx j, hz j⟩) (primalResidual A b x) (dualResidual 0 A c x lam z)
      (compResidual x z σ (compMeasure x z))).exists
  · exact absurd ⟨hx, hz⟩ h

private noncomputable def nsQNDir {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (xk : n → ℝ) (lamk : m → ℝ) (zk : n → ℝ) (αk : ℝ)
    (dxk : n → ℝ) (dlamk : m → ℝ) (dzk : n → ℝ)
    (xk1 : n → ℝ) (lamk1 : m → ℝ) (zk1 : n → ℝ) (σk1 : ℝ) : (n → ℝ) × (m → ℝ) × (n → ℝ) :=
  let v := broydenBadStep (kktJacobian A xk zk)⁻¹ (secantS αk dxk dlamk dzk)
      (secantY A b c xk lamk zk xk1 lamk1 zk1) *ᵥ newtonRhs A b c xk1 lamk1 zk1 σk1
  (v ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr)

private theorem nsQNDir_spec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (xk : n → ℝ) (lamk : m → ℝ) (zk : n → ℝ) (αk : ℝ)
    (dxk : n → ℝ) (dlamk : m → ℝ) (dzk : n → ℝ)
    (xk1 : n → ℝ) (lamk1 : m → ℝ) (zk1 : n → ℝ) (σk1 : ℝ) :
    let d := nsQNDir A b c xk lamk zk αk dxk dlamk dzk xk1 lamk1 zk1 σk1
    IsQNStep A b c (kktJacobian A xk zk)⁻¹ (secantS αk dxk dlamk dzk)
      (secantY A b c xk lamk zk xk1 lamk1 zk1) xk1 lamk1 zk1 σk1 d.1 d.2.1 d.2.2 := by
  rw [isQNStep_iff]; ext (i | p | q) <;>
    simp only [nsQNDir, packKKT_inl, packKKT_inr_inl, packKKT_inr_inr, Function.comp_apply]

private noncomputable def nsPairState {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (hA : A.HasFullRowRank) (x0 : n → ℝ) (lam0 : m → ℝ) (z0 : n → ℝ)
    (σ : ℕ → ℝ) (αEven αOdd : ℝ) : ℕ → (n → ℝ) × (m → ℝ) × (n → ℝ)
  | 0 => (x0, lam0, z0)
  | j + 1 =>
    let s0 := nsPairState A b c hA x0 lam0 z0 σ αEven αOdd j
    let d0 := nsNewtonDir A b c hA s0.1 s0.2.1 s0.2.2 (σ (2 * j))
    let s1 := (s0.1 + αEven • d0.1, s0.2.1 + αEven • d0.2.1, s0.2.2 + αEven • d0.2.2)
    let d1 := nsQNDir A b c s0.1 s0.2.1 s0.2.2 αEven d0.1 d0.2.1 d0.2.2
      s1.1 s1.2.1 s1.2.2 (σ (2 * j + 1))
    (s1.1 + αOdd • d1.1, s1.2.1 + αOdd • d1.2.1, s1.2.2 + αOdd • d1.2.2)

private def evenOddSeq {α : Type*} (f g : ℕ → α) (k : ℕ) : α :=
  if k % 2 = 0 then f (k / 2) else g (k / 2)

private theorem evenOddSeq_even {α : Type*} (f g : ℕ → α) (j : ℕ) :
    evenOddSeq f g (2 * j) = f j := by
  dsimp only [evenOddSeq]; split_ifs with h
  · rw [Nat.mul_div_right _ two_pos]
  · omega

private theorem evenOddSeq_zero {α : Type*} (f g : ℕ → α) : evenOddSeq f g 0 = f 0 :=
  evenOddSeq_even f g 0

private theorem evenOddSeq_odd {α : Type*} (f g : ℕ → α) (j : ℕ) :
    evenOddSeq f g (2 * j + 1) = g j := by
  dsimp only [evenOddSeq]; split_ifs with h
  · omega
  · rw [show (2 * j + 1) / 2 = j by omega]

private theorem exists_algo1Trace_of_inNsNbhd {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x0 : n → ℝ} {lam0 : m → ℝ} {z0 : n → ℝ} {σ : ℕ → ℝ} {γ σMin σMax : ℝ}
    (hA : A.HasFullRowRank) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hσMin0 : 0 < σMin) (hσMax1 : σMax < 1) (hγσ : σMin / 4 ≤ γ)
    (hσ : ∀ k, σMin ≤ σ k ∧ σ k ≤ σMax) (h0 : InNsNbhd A b c γ x0 lam0 z0) :
    ∃ (x : ℕ → n → ℝ) (lam : ℕ → m → ℝ) (z : ℕ → n → ℝ)
      (dx : ℕ → n → ℝ) (dlam : ℕ → m → ℝ) (dz : ℕ → n → ℝ) (α : ℕ → ℝ),
      x 0 = x0 ∧ lam 0 = lam0 ∧ z 0 = z0 ∧ IsAlgo1Trace A b c x lam z dx dlam dz α σ ∧
      (∀ j, α (2 * j) = (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3)) ∧
      (∀ j, α (2 * j + 1) = 2 * α (2 * j)) := by
  set αEven : ℝ := (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card n : ℝ) ^ 3)
  set αOdd : ℝ := 2 * αEven
  let st := nsPairState A b c hA x0 lam0 z0 σ αEven αOdd
  let dir0 : ℕ → (n → ℝ) × (m → ℝ) × (n → ℝ) := fun j ↦
    nsNewtonDir A b c hA (st j).1 (st j).2.1 (st j).2.2 (σ (2 * j))
  let mid : ℕ → (n → ℝ) × (m → ℝ) × (n → ℝ) := fun j ↦
    ((st j).1 + αEven • (dir0 j).1, (st j).2.1 + αEven • (dir0 j).2.1,
      (st j).2.2 + αEven • (dir0 j).2.2)
  let dir1 : ℕ → (n → ℝ) × (m → ℝ) × (n → ℝ) := fun j ↦
    nsQNDir A b c (st j).1 (st j).2.1 (st j).2.2 αEven (dir0 j).1 (dir0 j).2.1 (dir0 j).2.2
      (mid j).1 (mid j).2.1 (mid j).2.2 (σ (2 * j + 1))
  let state := evenOddSeq st mid; let dir := evenOddSeq dir0 dir1
  let α := evenOddSeq (fun _ ↦ αEven) (fun _ ↦ αOdd)
  let x : ℕ → n → ℝ := fun k ↦ (state k).1; let lam : ℕ → m → ℝ := fun k ↦ (state k).2.1
  let z : ℕ → n → ℝ := fun k ↦ (state k).2.2; let dx : ℕ → n → ℝ := fun k ↦ (dir k).1
  let dlam : ℕ → m → ℝ := fun k ↦ (dir k).2.1; let dz : ℕ → n → ℝ := fun k ↦ (dir k).2.2
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hl_pos := nsStepL_pos hγ0 hσMin0 hσMax1
  have hαEven_pos : 0 < αEven := by dsimp only [αEven]; positivity
  have hαOdd_ub : αOdd ≤ (1 - γ) * nsStepL γ σMin σMax / (Fintype.card n : ℝ) ^ 3 := by
    dsimp only [αOdd, αEven]; ring_nf; exact le_rfl
  rcases ns_step_bounds hn_ge1 hγ0 hγ1 hσMin0 ((hσ 0).1.trans (hσ 0).2) hσMax1 hαEven_pos
    le_rfl le_rfl hαOdd_ub with ⟨_, _, _, hαOdd_pos, hαOdd_lt1, _⟩
  have hα_Icc : ∀ k, α k ∈ Set.Icc 0 1 := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [show α (2 * j) = αEven from evenOddSeq_even _ _ j]
      exact ⟨hαEven_pos.le, by linarith only [hαOdd_lt1, show αOdd = 2 * αEven by rfl]⟩
    · rw [show α (2 * j + 1) = αOdd from evenOddSeq_odd _ _ j]; exact ⟨hαOdd_pos.le, hαOdd_lt1.le⟩
  have hnbhd : ∀ j, InNsNbhd A b c γ (st j).1 (st j).2.1 (st j).2.2 ∧
      InNsNbhd A b c γ (mid j).1 (mid j).2.1 (mid j).2.2 := fun j ↦ by
    induction j with
    | zero =>
      have h0' : InNsNbhd A b c γ (st 0).1 (st 0).2.1 (st 0).2.2 := h0
      have hN0 := nsNewtonDir_spec hA (st 0).2.1
        h0'.inFeasibleSet.x_pos h0'.inFeasibleSet.z_pos (b := b) (c := c) (σ := σ (2 * 0))
      exact ⟨h0', newton_ns_nbhd_preservation hγ0 hγ1 hσMin0 (hσ 0).1 (hσ 0).2 hσMax1
        h0' hN0 rfl rfl rfl hαEven_pos le_rfl⟩
    | succ j ih =>
      have hN := nsNewtonDir_spec hA (st j).2.1
        ih.1.inFeasibleSet.x_pos ih.1.inFeasibleSet.z_pos (b := b) (c := c) (σ := σ (2 * j))
      have hQ := nsQNDir_spec A b c (st j).1 (st j).2.1 (st j).2.2 αEven
        (dir0 j).1 (dir0 j).2.1 (dir0 j).2.2 (mid j).1 (mid j).2.1 (mid j).2.2 (σ (2 * j + 1))
      have hpair : IsNewtonQNPair A b c (st j).1 (st j).2.1 (st j).2.2 (σ (2 * j)) αEven
          (dir0 j).1 (dir0 j).2.1 (dir0 j).2.2 (mid j).1 (mid j).2.1 (mid j).2.2
          (σ (2 * j + 1)) αOdd (dir1 j).1 (dir1 j).2.1 (dir1 j).2.2
          (st (j + 1)).1 (st (j + 1)).2.1 (st (j + 1)).2.2 := isNewtonQNPair_iff.mpr
        ⟨ih.1.inFeasibleSet.x_pos, ih.1.inFeasibleSet.z_pos,
         ih.2.inFeasibleSet.x_pos, ih.2.inFeasibleSet.z_pos, hN, rfl, rfl, rfl, hQ, rfl, rfl, rfl⟩
      have hst_next := ns_qn_nbhd_preservation hA hpair hγ0 hγ1 hσMin0 (hσ (2 * j)).1
        (hσ (2 * j)).2 (hσ (2 * j + 1)).1 (hσ (2 * j + 1)).2 hσMax1 hγσ ih.1 ih.2
        hαEven_pos le_rfl le_rfl hαOdd_ub
      have hN1 := nsNewtonDir_spec hA (st (j + 1)).2.1 hst_next.inFeasibleSet.x_pos
        hst_next.inFeasibleSet.z_pos (b := b) (c := c) (σ := σ (2 * (j + 1)))
      exact ⟨hst_next, newton_ns_nbhd_preservation hγ0 hγ1 hσMin0 (hσ (2 * (j + 1))).1
        (hσ (2 * (j + 1))).2 hσMax1 hst_next hN1 rfl rfl rfl hαEven_pos le_rfl⟩
  refine ⟨x, lam, z, dx, dlam, dz, α,
    by dsimp only [x, state]; rw [evenOddSeq_zero]; rfl,
    by dsimp only [lam, state]; rw [evenOddSeq_zero]; rfl,
    by dsimp only [z, state]; rw [evenOddSeq_zero]; rfl,
    ?_, fun j ↦ by dsimp only [α]; rw [evenOddSeq_even],
    fun j ↦ by dsimp only [α]; rw [evenOddSeq_odd, evenOddSeq_even]⟩
  rw [isAlgo1Trace_iff]
  refine ⟨by dsimp only [x, state]; rw [evenOddSeq_zero]; exact (hnbhd 0).1.inFeasibleSet.x_pos,
    by dsimp only [z, state]; rw [evenOddSeq_zero]; exact (hnbhd 0).1.inFeasibleSet.z_pos,
    fun k ↦ ?_⟩
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hN := nsNewtonDir_spec hA (st j).2.1 (hnbhd j).1.inFeasibleSet.x_pos
      (hnbhd j).1.inFeasibleSet.z_pos (b := b) (c := c) (σ := σ (2 * j))
    rw [isAlgo1Step_iff]
    refine ⟨fun _ ↦ ?_, fun hodd ↦ absurd (even_two_mul j) (Nat.not_even_iff_odd.mpr hodd),
      ?_, ?_, ?_, hα_Icc (2 * j), ?_, ?_⟩
    · simpa only [x, lam, z, dx, dlam, dz, state, dir, evenOddSeq_even] using hN
    · simp only [x, dx, state, dir, α, evenOddSeq_odd, evenOddSeq_even, mid]
    · simp only [lam, dlam, state, dir, α, evenOddSeq_odd, evenOddSeq_even, mid]
    · simp only [z, dz, state, dir, α, evenOddSeq_odd, evenOddSeq_even, mid]
    · simpa only [x, state, evenOddSeq_odd] using (hnbhd j).2.inFeasibleSet.x_pos
    · simpa only [z, state, evenOddSeq_odd] using (hnbhd j).2.inFeasibleSet.z_pos
  · have hQ := nsQNDir_spec A b c (st j).1 (st j).2.1 (st j).2.2 αEven
      (dir0 j).1 (dir0 j).2.1 (dir0 j).2.2 (mid j).1 (mid j).2.1 (mid j).2.2 (σ (2 * j + 1))
    have h2j2 : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
    rw [isAlgo1Step_iff]
    refine ⟨fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩), fun _ ↦ ?_,
      ?_, ?_, ?_, hα_Icc (2 * j + 1), ?_, ?_⟩
    · simpa only [Nat.add_sub_cancel, x, lam, z, dx, dlam, dz, state, dir, α,
        evenOddSeq_even, evenOddSeq_odd] using hQ
    · simp only [h2j2, x, dx, state, dir, α, evenOddSeq_even, evenOddSeq_odd]; rfl
    · simp only [h2j2, lam, dlam, state, dir, α, evenOddSeq_even, evenOddSeq_odd]; rfl
    · simp only [h2j2, z, dz, state, dir, α, evenOddSeq_even, evenOddSeq_odd]; rfl
    · rw [h2j2]; simpa only [x, state, evenOddSeq_even] using (hnbhd (j + 1)).1.inFeasibleSet.x_pos
    · rw [h2j2]; simpa only [z, state, evenOddSeq_even] using (hnbhd (j + 1)).1.inFeasibleSet.z_pos

/-- Concrete non-vacuity witness on a genuine non-degenerate two-dimensional linear program
(`min x₀ + 2 x₁` subject to `x₀ + x₁ = 2`, `x ≥ 0`), simultaneously satisfying all hypotheses of
`ns_qn_nbhd_preservation` and `feasibleNs_O_n3_complexity` under standard Lean axioms. -/
theorem exists_feasibleNs_nonvacuity_fin_two :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c : Fin 2 → ℝ)
      (x : ℕ → Fin 2 → ℝ) (lam : ℕ → Fin 1 → ℝ) (z : ℕ → Fin 2 → ℝ)
      (dx : ℕ → Fin 2 → ℝ) (dlam : ℕ → Fin 1 → ℝ) (dz : ℕ → Fin 2 → ℝ)
      (α σ : ℕ → ℝ) (γ σMin σMax : ℝ),
      A.HasFullRowRank ∧
      0 < γ ∧ γ < 1 ∧ 0 < σMin ∧ σMin ≤ σMax ∧ σMax < 1 ∧ σMin / 4 ≤ γ ∧
      (∀ k, σMin ≤ σ k ∧ σ k ≤ σMax) ∧
      InNsNbhd A b c γ (x 0) (lam 0) (z 0) ∧ InNsNbhd A b c γ (x 1) (lam 1) (z 1) ∧
      IsNewtonQNPair A b c (x 0) (lam 0) (z 0) (σ 0) (α 0) (dx 0) (dlam 0) (dz 0)
        (x 1) (lam 1) (z 1) (σ 1) (α 1) (dx 1) (dlam 1) (dz 1) (x 2) (lam 2) (z 2) ∧
      IsAlgo1Trace A b c x lam z dx dlam dz α σ ∧
      (∀ j, α (2 * j) =
        (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card (Fin 2) : ℝ) ^ 3)) ∧
      (∀ j, α (2 * j + 1) = 2 * α (2 * j)) ∧ 0 < α 0 ∧
      α 0 ≤ (1 - γ) * nsStepL γ σMin σMax / (2 * (Fintype.card (Fin 2) : ℝ) ^ 3) ∧
      2 * α 0 ≤ α 1 ∧
      α 1 ≤ (1 - γ) * nsStepL γ σMin σMax / (Fintype.card (Fin 2) : ℝ) ^ 3 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ 1)
  let b : Fin 1 → ℝ := fun _ ↦ 2; let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2
  let x0 : Fin 2 → ℝ := fun j ↦ if j = 0 then (4 / 3 : ℝ) else (2 / 3 : ℝ)
  let lam0 : Fin 1 → ℝ := 0; let z0 : Fin 2 → ℝ := c; let σ : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hA : A.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y; refine ⟨fun j ↦ if j = 0 then y 0 else 0, ?_⟩
    ext i; rw [Fin.eq_zero i]; simp [A, Matrix.mulVec, dotProduct]
  have h0 : InNsNbhd A b c (1 / 2 : ℝ) x0 lam0 z0 := by
    have hpr : A *ᵥ x0 = b := by
      ext i; rw [Fin.eq_zero i]
      simp only [A, x0, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]; norm_num
    have hdu : Aᵀ *ᵥ lam0 + z0 = c := by simp [lam0, z0, Matrix.mulVec_zero]
    have hμ0 : compMeasure x0 z0 = 4 / 3 := by
      rw [compMeasure_eq_div, dotProduct, Fin.sum_univ_two]; norm_num [x0, z0, c]
    rw [inNsNbhd_iff]
    refine ⟨inFeasibleSet_iff.mpr ⟨hpr, hdu, fun j ↦ by fin_cases j <;> norm_num [x0],
      fun j ↦ by fin_cases j <;> norm_num [z0, c]⟩, fun j ↦ ?_⟩
    rw [hμ0]; fin_cases j <;> norm_num [x0, z0, c]
  obtain ⟨x, lam, z, dx, dlam, dz, α, hx0, hlam0, hz0, ht, hα_even, hα_odd⟩ :=
    exists_algo1Trace_of_inNsNbhd (γ := (1 / 2 : ℝ)) (σMin := (1 / 2 : ℝ)) (σMax := (1 / 2 : ℝ))
      hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) h0
  have h0' : InNsNbhd A b c (1 / 2 : ℝ) (x 0) (lam 0) (z 0) := by
    simpa only [hx0, hlam0, hz0] using h0
  have hcomp := feasibleNs_O_n3_complexity hA (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩) h0' ht hα_even hα_odd
  have hl_pos := nsStepL_pos (γ := (1 / 2 : ℝ)) (σMin := (1 / 2 : ℝ)) (σMax := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨A, b, c, x, lam, z, dx, dlam, dz, α, σ, 1 / 2, 1 / 2, 1 / 2,
    hA, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, hcomp.1 0, hcomp.1 1, ht.newtonQNPair_at_two_mul 0, ht,
    hα_even, hα_odd, by rw [hα_even 0]; positivity, (hα_even 0).le, (hα_odd 0).ge,
    by rw [hα_odd 0, hα_even 0]; ring_nf; exact le_rfl⟩

end NonVacuity

end Papers.arxiv_2208_08771
