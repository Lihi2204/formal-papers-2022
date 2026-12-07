module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.ChannelMatrixDefs
public import Papers.arxiv_2206_07374.ShortRange

import PaperLib.Analysis.SpecialFunctions.CoulombWave.Asymptotics
import PaperLib.Analysis.SpecialFunctions.CoulombWave.Basic

/-!
# Stage-1 Asymptotic Equivalence and Zero-Charge Plane-Wave Limit

Formalization under standard Lean axioms of the $O(R^{-1})$ equivalence between the shifted
Stage-1 scattering matrix `stage1ShiftedScattering` and the exact Stage-1 wave
`stage1ExactScattering`, together with the zero-charge reduction to `shortRangePlaneWaveAsymp`,
from Section 3 of S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with
Coulomb interaction* (`arXiv:2206.07374`).

## Main declarations

* `stage1ShiftedScattering_equiv_exact`,
  `stage1ShiftedScattering_zero_charge_eq_shortRangePlaneWave`,
  `stage1ExactScattering_zero_charge_eq_shortRangePlaneWave`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 305–366):
  - Equivalence between `stage1ShiftedScattering` and `stage1ExactScattering` (`Eq. E0`):
    `stage1ShiftedScattering_equiv_exact`.
  - Zero-charge short-range plane-wave limit (`Eq. Psi-as-Q0`):
    `stage1ShiftedScattering_zero_charge_eq_shortRangePlaneWave`,
    `stage1ExactScattering_zero_charge_eq_shortRangePlaneWave`.
-/

public section

noncomputable section

open Asymptotics Filter
open scoped Matrix Matrix.Norms.Frobenius Real

namespace Papers.arxiv_2206_07374

private lemma mul_diag_mul_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (w : ι → ℂ) (i j : ι) :
    (A * Matrix.diagonal w * B) i j = ∑ K : ι, A i K * B K j * w K := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun K _ ↦ by ring

private lemma isBigO_finset_sum_complex {κ : Type*} (S : Finset κ) (f : κ → ℝ → ℂ)
    (g : ℝ → ℝ) (l : Filter ℝ) (hf : ∀ i ∈ S, f i =O[l] g) :
    (fun R ↦ ∑ i ∈ S, f i R) =O[l] g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma shifted_exp_diff_isBigO (sgn : ℂ) (hsgn : sgn = Complex.I ∨ sgn = -Complex.I)
    (η P θ : ℝ) (hP : 0 < P) :
    (fun R : ℝ ↦ Complex.exp (sgn * ((P * R - θ : ℂ) -
          (η : ℂ) * (Real.log (2 * (P * R - θ)) : ℂ))) -
        Complex.exp (sgn * ((P * R : ℂ) - (η : ℂ) * (Real.log (2 * P * R) : ℂ) - θ)))
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  have hev_log : ∀ᶠ R : ℝ in atTop,
      |Real.log (2 * (P * R - θ)) - Real.log (2 * P * R)| ≤ (2 * |θ / P|) * R⁻¹ := by
    filter_upwards [eventually_gt_atTop (max 1 (2 * |θ / P|))] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR.le)
    have hhalf : |θ / P| < R / 2 := by
      have := (le_max_right (1 : ℝ) (2 * |θ / P|)).trans_lt hR; linarith
    have hsh_pos : R / 2 < R - θ / P := by linarith [le_abs_self (θ / P), neg_abs_le (θ / P)]
    have hRpos' : 0 < R - θ / P := lt_trans (by positivity) hsh_pos
    have hnum_pos : 0 < 2 * (P * R - θ) := by
      calc 0 < 2 * P * (R - θ / P) := by positivity
        _ = 2 * (P * R - θ) := by field_simp
    let x : ℝ := (2 * (P * R - θ)) / (2 * P * R)
    have hx_pos : 0 < x := div_pos hnum_pos (by positivity)
    have h2 : 1 - x⁻¹ = -((θ / P) / (R - θ / P)) := by
      have hne1 : P * R - θ ≠ 0 := by linarith
      have hne2 : R - θ / P ≠ 0 := hRpos'.ne'
      have hneP : P ≠ 0 := hP.ne'
      dsimp [x]; rw [inv_div]; field_simp; ring
    have hlow := Real.one_sub_inv_le_log_of_pos hx_pos
    have hhigh := Real.log_le_sub_one_of_pos hx_pos
    rw [show x - 1 = -(θ / P) / R by dsimp [x]; field_simp; ring] at hhigh; rw [h2] at hlow
    have hlow' : -((2 * |θ / P|) / R) ≤ Real.log x := by
      have hdiv_le : |θ / P| / (R - θ / P) ≤ (2 * |θ / P|) / R :=
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsh_pos.le).trans_eq (by ring)
      have hneg_le : -(|θ / P| / (R - θ / P)) ≤ -((θ / P) / (R - θ / P)) :=
        neg_le_neg (div_le_div_of_nonneg_right (le_abs_self _) hRpos'.le)
      linarith
    have hhigh' : Real.log x ≤ (2 * |θ / P|) / R := by
      have h1 : -(θ / P) / R ≤ |θ / P| / R :=
        div_le_div_of_nonneg_right (neg_le.mpr (neg_abs_le _)) hR0.le
      have h2' : |θ / P| / R ≤ (2 * |θ / P|) / R :=
        div_le_div_of_nonneg_right (by linarith [abs_nonneg (θ / P)]) hR0.le
      linarith
    rw [abs_le, ← Real.log_div hnum_pos.ne' (by positivity),
      show (2 * |θ / P|) * R⁻¹ = (2 * |θ / P|) / R by ring]
    exact ⟨hlow', hhigh'⟩
  refine isBigO_iff.mpr ⟨2 * |η| * (2 * |θ / P|) + 1, ?_⟩
  filter_upwards [hev_log, eventually_ge_atTop (max 1 (|η| * (2 * |θ / P|)))] with R hlog hR
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  have hsgn_norm : ‖sgn‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  let δ : ℝ := -(η * (Real.log (2 * (P * R - θ)) - Real.log (2 * P * R)))
  let A : ℝ := P * R - η * Real.log (2 * P * R) - θ
  have hsplit : Complex.exp (sgn * ((P * R - θ : ℂ) -
        (η : ℂ) * (Real.log (2 * (P * R - θ)) : ℂ))) -
      Complex.exp (sgn * ((P * R : ℂ) - (η : ℂ) * (Real.log (2 * P * R) : ℂ) - θ)) =
      Complex.exp (sgn * (A : ℂ)) * (Complex.exp (sgn * (δ : ℂ)) - 1) := by
    rw [show sgn * ((P * R - θ : ℂ) - (η : ℂ) * (Real.log (2 * (P * R - θ)) : ℂ)) =
        sgn * (A : ℂ) + sgn * (δ : ℂ) by dsimp [A, δ]; push_cast; ring, Complex.exp_add,
      show sgn * ((P * R : ℂ) - (η : ℂ) * (Real.log (2 * P * R) : ℂ) - θ) = sgn * (A : ℂ) by
        dsimp [A]; push_cast; ring]
    ring
  have hnorm_A : ‖Complex.exp (sgn * (A : ℂ))‖ = 1 := by
    rcases hsgn with rfl | rfl
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · rw [show -Complex.I * (A : ℂ) = (((-A : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  have hnorm_δ : ‖sgn * (δ : ℂ)‖ ≤ |η| * ((2 * |θ / P|) * R⁻¹) := by
    rw [norm_mul, hsgn_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    dsimp [δ]; rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
  have hle1 : ‖sgn * (δ : ℂ)‖ ≤ 1 := hnorm_δ.trans <| by
    have h1 : |η| * (2 * |θ / P|) ≤ R := (le_max_right _ _).trans hR
    calc |η| * ((2 * |θ / P|) * R⁻¹) = (|η| * (2 * |θ / P|)) / R := by ring
      _ ≤ R / R := div_le_div_of_nonneg_right h1 hR0.le
      _ = 1 := div_self hR0.ne'
  rw [hsplit, norm_mul, hnorm_A, one_mul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le)]
  calc ‖Complex.exp (sgn * (δ : ℂ)) - 1‖ ≤ 2 * ‖sgn * (δ : ℂ)‖ := Complex.norm_exp_sub_one_le hle1
    _ ≤ 2 * |η| * (2 * |θ / P|) * R⁻¹ := by linarith
    _ ≤ (2 * |η| * (2 * |θ / P|) + 1) * R⁻¹ := by linarith [inv_nonneg.mpr hR0.le]

/-- The shifted-argument Stage-1 wave `stage1ShiftedScattering` agrees with the exact Stage-1
solution `stage1ExactScattering` to $O(R^{-1})$ as $R \to +\infty$. -/
theorem stage1ShiftedScattering_equiv_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (V : Matrix ι ι ℂ) (d : ι → ℝ) (S_hat : Matrix ι ι ℂ) {P : ℝ} (hP : 0 < P) :
    (fun R : ℝ ↦ stage1ShiftedScattering deg V d S_hat P R -
      stage1ExactScattering deg V d S_hat P R)
      =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
  rw [matrix_isBigO_iff_entry]; intro i j
  let θ : ι → ℝ := fun K ↦ hyperEll (deg K) * Real.pi / 2
  have hdiag_diff : ∀ K : ι,
      (fun R : ℝ ↦ stage1ShiftedWaveMinus deg d P R K K - stage1ExactWaveMinus deg d P R K K)
        =O[atTop] (fun R : ℝ ↦ R⁻¹) ∧
      (fun R : ℝ ↦ stage1ShiftedWavePlus deg d P R K K - stage1ExactWavePlus deg d P R K K)
        =O[atTop] (fun R : ℝ ↦ R⁻¹) := fun K ↦ by
    have ht : Tendsto (fun R : ℝ ↦ P * R - θ K) atTop atTop :=
      (tendsto_const_nhds.pos_mul_atTop hP tendsto_id).atTop_add tendsto_const_nhds
    have hinv_comp : (fun R : ℝ ↦ (P * R - θ K)⁻¹) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
      refine isBigO_iff.mpr ⟨2 / P, ?_⟩
      filter_upwards [eventually_gt_atTop (max 1 (2 * |θ K / P|))] with R hR
      have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR.le)
      have hhalf : |θ K / P| < R / 2 := by
        have := (le_max_right (1 : ℝ) (2 * |θ K / P|)).trans_lt hR; linarith
      have hsh : P * R / 2 < P * R - θ K := by
        have : R / 2 < R - θ K / P := by linarith [le_abs_self (θ K / P), neg_abs_le (θ K / P)]
        calc P * R / 2 = P * (R / 2) := by ring
          _ < P * (R - θ K / P) := mul_lt_mul_of_pos_left this hP
          _ = P * R - θ K := by field_simp
      have hpos : 0 < P * R - θ K := lt_trans (by positivity) hsh
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), inv_le_iff_one_le_mul₀' hpos]
      calc (1 : ℝ) = (P * R / 2) * (2 / P * R⁻¹) := by field_simp
        _ ≤ (P * R - θ K) * (2 / P * R⁻¹) := by gcongr
    have hm_sh := ((Complex.coulombWaveMinus_asymptotic le_rfl
      (sommerfeldParam (d K) P)).comp_tendsto ht).trans hinv_comp
    have hm_ex := Complex.coulombWaveMinus_rescaled_asymptotic le_rfl (sommerfeldParam (d K) P) hP
    have hm_exp := shifted_exp_diff_isBigO (-Complex.I) (Or.inr rfl)
      (sommerfeldParam (d K) P) P (θ K) hP
    have hp_sh := ((Complex.coulombWavePlus_asymptotic le_rfl
      (sommerfeldParam (d K) P)).comp_tendsto ht).trans hinv_comp
    have hp_ex := Complex.coulombWavePlus_rescaled_asymptotic le_rfl (sommerfeldParam (d K) P) hP
    have hp_exp := shifted_exp_diff_isBigO Complex.I (Or.inl rfl)
      (sommerfeldParam (d K) P) P (θ K) hP
    have hexp_pm : ∀ (s : ℂ) (R : ℝ),
        Complex.exp (-s * Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2) *
          Complex.exp (s * Complex.I * ((P * R : ℂ) -
            (sommerfeldParam (d K) P : ℂ) * (Real.log (2 * P * R) : ℂ))) =
        Complex.exp (s * Complex.I * ((P * R : ℂ) -
          (sommerfeldParam (d K) P : ℂ) * (Real.log (2 * P * R) : ℂ) - θ K)) := fun s R ↦ by
      rw [← Complex.exp_add]; congr 1; dsimp [θ]; push_cast; ring
    refine ⟨?_, ?_⟩
    · refine (((hm_sh.add hm_exp).sub (hm_ex.const_mul_left
          (Complex.exp (Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2)))).const_mul_left
          (partialWavePrefactor (deg K))).congr'
        (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
      dsimp only [Function.comp_def]
      rw [stage1ShiftedWaveMinus_def, stage1ExactWaveMinus_def]
      simp only [Matrix.diagonal_apply, ↓reduceIte, Complex.ofReal_zero, zero_mul, sub_zero,
        zero_div]
      have hexp := hexp_pm (-1) R
      simp only [neg_neg, one_mul, neg_one_mul] at hexp
      dsimp only [θ] at hexp ⊢
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        at hexp ⊢
      rw [mul_sub, mul_sub]; linear_combination partialWavePrefactor (deg K) * hexp
    · refine (((hp_sh.add hp_exp).sub (hp_ex.const_mul_left
          (Complex.exp (-Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2)))).const_mul_left
          (partialWavePrefactor (deg K))).congr'
        (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
      dsimp only [Function.comp_def]
      rw [stage1ShiftedWavePlus_def, stage1ExactWavePlus_def]
      simp only [Matrix.diagonal_apply, ↓reduceIte, Complex.ofReal_zero, zero_mul, sub_zero,
        zero_div]
      have hexp := hexp_pm 1 R
      simp only [one_mul, neg_one_mul] at hexp
      dsimp only [θ] at hexp ⊢
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        at hexp ⊢
      rw [mul_sub, mul_sub]; linear_combination partialWavePrefactor (deg K) * hexp
  have hs1 := isBigO_finset_sum_complex Finset.univ
    (fun K R ↦ V i K * Vᴴ K j *
      (stage1ShiftedWaveMinus deg d P R K K - stage1ExactWaveMinus deg d P R K K))
    _ _ fun K _ ↦ (hdiag_diff K).1.const_mul_left _
  have hs2 := isBigO_finset_sum_complex Finset.univ
    (fun K R ↦ V i K * (Vᴴ * (V * S_hat * Vᴴ)) K j *
      (stage1ShiftedWavePlus deg d P R K K - stage1ExactWavePlus deg d P R K K))
    _ _ fun K _ ↦ (hdiag_diff K).2.const_mul_left _
  refine (hs1.sub hs2).congr' (Eventually.of_forall fun R ↦ ?_) (EventuallyEq.refl _ _)
  dsimp only
  rw [stage1ShiftedScattering_def, stage1ExactScattering_def, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.sub_apply, Matrix.mul_assoc _ Vᴴ (V * S_hat * Vᴴ),
    Matrix.mul_assoc _ Vᴴ (V * S_hat * Vᴴ), stage1ShiftedWaveMinus_def, stage1ExactWaveMinus_def,
    stage1ShiftedWavePlus_def, stage1ExactWavePlus_def, mul_diag_mul_entry V Vᴴ _ i j,
    mul_diag_mul_entry V Vᴴ _ i j, mul_diag_mul_entry V (Vᴴ * (V * S_hat * Vᴴ)) _ i j,
    mul_diag_mul_entry V (Vᴴ * (V * S_hat * Vᴴ)) _ i j]
  simp only [← Finset.sum_sub_distrib, Matrix.diagonal_apply, ↓reduceIte]
  exact Finset.sum_congr rfl fun K _ ↦ by ring

/-- Zero-charge reduction of `stage1ShiftedScattering`: when $\mathbb{C} = 0$, $\mathbb{V} = I$,
and $P R - \ell_{k(K)} \pi / 2 > 0$, `stage1ShiftedScattering` reduces identically to the
short-range plane-wave asymptotic matrix `shortRangePlaneWaveAsymp` (`Eq. Psi-as-Q0`). -/
theorem stage1ShiftedScattering_zero_charge_eq_shortRangePlaneWave {n : ℕ}
    (deg : Fin n → ℕ) (S_hat : Matrix (Fin n) (Fin n) ℂ) {P R : ℝ}
    (hR : ∀ K : Fin n, 0 < P * R - hyperEll (deg K) * Real.pi / 2) (K N : Fin n) :
    stage1ShiftedScattering deg 1 0 S_hat P R K N =
      shortRangePlaneWaveAsymp (fun k ↦ if h : k < n then deg ⟨k, h⟩ else 0)
        (fun a b ↦ if ha : a < n then if hb : b < n then S_hat ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0)
        P R K.1 N.1 := by
  rw [stage1ShiftedScattering_def, stage1ShiftedWaveMinus_def, stage1ShiftedWavePlus_def,
    shortRangePlaneWaveAsymp_def]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Pi.zero_apply,
    sommerfeldParam_zero_left, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, ite_mul, zero_mul]
  have hK : K.1 < n := K.2
  have hN : N.1 < n := N.2
  simp only [dite_eq_left_iff.mpr fun h ↦ absurd hK h,
    dite_eq_left_iff.mpr fun h ↦ absurd hN h, Fin.eta]
  have hM := Complex.coulombWaveMinus_zero (hR K)
  have hP := Complex.coulombWavePlus_zero (hR K)
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat] at hM hP
  have hsum : ∑ j : Fin n, (if K = j then partialWavePrefactor (deg K) *
        Complex.coulombWavePlus 0 0 (P * R - hyperEll (deg K) * Real.pi / 2) * S_hat j N else 0) =
      partialWavePrefactor (deg K) *
        Complex.coulombWavePlus 0 0 (P * R - hyperEll (deg K) * Real.pi / 2) * S_hat K N := by
    rw [Finset.sum_ite_eq Finset.univ K]; simp
  rw [hsum, hM, hP, partialWavePrefactor_def,
    show (R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2 =
      (P * R : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2 by ring]
  by_cases heq : K.1 = N.1
  · have hKN : K = N := Fin.ext heq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hKN h, ite_eq_left_iff.mpr fun h ↦ absurd heq h]; ring
  · have hKN : K ≠ N := fun h ↦ heq (congrArg Fin.val h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hKN, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    ring

/-- Zero-charge reduction of `stage1ExactScattering`: when $\mathbb{C} = 0$ and $\mathbb{V} = I$,
`stage1ExactScattering` reduces identically to the short-range plane-wave asymptotic matrix
`shortRangePlaneWaveAsymp` (`Eq. Psi-as-Q0`) for all $P, R > 0$. -/
theorem stage1ExactScattering_zero_charge_eq_shortRangePlaneWave {n : ℕ}
    (deg : Fin n → ℕ) (S_hat : Matrix (Fin n) (Fin n) ℂ) {P R : ℝ}
    (hP : 0 < P) (hR : 0 < R) (K N : Fin n) :
    stage1ExactScattering deg 1 0 S_hat P R K N =
      shortRangePlaneWaveAsymp (fun k ↦ if h : k < n then deg ⟨k, h⟩ else 0)
        (fun a b ↦ if ha : a < n then if hb : b < n then S_hat ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0)
        P R K.1 N.1 := by
  rw [stage1ExactScattering_def, stage1ExactWaveMinus_def, stage1ExactWavePlus_def,
    shortRangePlaneWaveAsymp_def]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Pi.zero_apply,
    sommerfeldParam_zero_left, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, ite_mul, zero_mul]
  have hK : K.1 < n := K.2
  have hN : N.1 < n := N.2
  simp only [dite_eq_left_iff.mpr fun h ↦ absurd hK h,
    dite_eq_left_iff.mpr fun h ↦ absurd hN h, Fin.eta]
  have hPR : 0 < P * R := mul_pos hP hR
  have hM := Complex.coulombWaveMinus_zero hPR
  have hP0 := Complex.coulombWavePlus_zero hPR
  have hsum : ∑ j : Fin n, (if K = j then partialWavePrefactor (deg K) *
        Complex.exp (-Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2) *
        Complex.coulombWavePlus 0 0 (P * R) * S_hat j N else 0) =
      partialWavePrefactor (deg K) *
        Complex.exp (-Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2) *
        Complex.coulombWavePlus 0 0 (P * R) * S_hat K N := by
    rw [Finset.sum_ite_eq Finset.univ K]; simp
  rw [hsum, hM, hP0, partialWavePrefactor_def]
  have hexpM : Complex.exp (Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2) *
        Complex.exp (-Complex.I * ((P * R : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hexpP : Complex.exp (-Complex.I * (hyperEll (deg K) : ℂ) * Real.pi / 2) *
        Complex.exp (Complex.I * ((P * R : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((R * P : ℂ) - (hyperEll (deg K) : ℂ) * Real.pi / 2)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  by_cases heq : K.1 = N.1
  · have hKN : K = N := Fin.ext heq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hKN h, ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    rw [← hexpM, ← hexpP]; ring
  · have hKN : K ≠ N := fun h ↦ heq (congrArg Fin.val h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hKN, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    rw [← hexpP]; ring

end Papers.arxiv_2206_07374
