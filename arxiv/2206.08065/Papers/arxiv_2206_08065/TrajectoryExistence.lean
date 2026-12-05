module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v1), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08065.GradientFlow
public import Papers.arxiv_2206_08065.Initialization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Perturbation bounds, exit-time bootstrap, and global gradient-flow existence

Lemma `lem_stab3`, deterministic NTK perturbation bounds, exit-time bootstrap, and global
gradient-flow trajectory existence for orthonormal inputs from Section 3 and Appendix B.4
(`proofTh4`) of Favaro, Fortini, and Peluchetti (`arXiv:2206.08065v1`).

## Source correspondence

* Appendix B.4 (`proofTh4`, lines 1118–1469): `isLittleO_rpow_mul_log_rpow`, `lem_stab3`,
  `abs_rescaledNTKTwo_sub_apply_le`, `frobeniusNorm_rescaledNTKTwo_sub_le`,
  `half_lt_minEigenvalue_rescaledNTK_of_frobeniusNorm_lt`, `gradW_w0_sub_sq_le`,
  `norm_gradW_le_of_parts`, `norm_sub_lt_log_rpow_of_gradFlow`.
* Section 3 (`sec3`): `orthonormalInputs`, `exists_isGradientFlowTrajectory_orthonormal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open MeasureTheory Filter Set Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix NNReal

private lemma le_at_endpoint_of_Ico_lt {f : ℝ → ℝ} {t₀ R : ℝ} (ht₀ : 0 < t₀)
    (hcont : ContinuousOn f (Set.Icc 0 t₀)) (hlt : ∀ s ∈ Set.Ico 0 t₀, f s < R) :
    f t₀ ≤ R := by
  have : (𝓝[Set.Ico 0 t₀] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ico ht₀.ne]; exact ⟨ht₀.le, le_rfl⟩)
  exact le_of_tendsto ((hcont t₀ ⟨ht₀.le, le_rfl⟩).mono_left
    (nhdsWithin_mono _ Set.Ico_subset_Icc_self))
    (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s hs).le)

/-! ### Deterministic Perturbation Bounds and Lemma `lem_stab3` -/

/-- Asymptotic domination `(m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α) = o(m ^ (-2 * γ / α))`
for `α > 0` and `γ ∈ (0, 1)`. -/
theorem isLittleO_rpow_mul_log_rpow {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1) :
    (fun m : ℕ ↦ (m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α)) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-2 * γ / α)) := by
  have hs : 0 < 2 * (1 - γ) / α := div_pos (mul_pos two_pos (sub_pos.mpr hγ.2)) hα
  have hlog : (fun m : ℕ ↦ (Real.log m) ^ (4 / α)) =o[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (2 * (1 - γ) / α)) :=
    (isLittleO_log_rpow_rpow_atTop (4 / α) hs).comp_tendsto tendsto_natCast_atTop_atTop
  refine ((Asymptotics.isBigO_refl (fun m : ℕ ↦ (m : ℝ) ^ (-(2 / α))) atTop).mul_isLittleO
    hlog).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.succ_le_iff.mp hm
  rw [← Real.rpow_add hm_pos]; congr 1; field_simp [hα.ne']; ring

/-- **Lemma `lem_stab3`** (`FFP_ntk.tex`, lines 1118–1124): uniform `o(m ^ (-2 * γ / α))` bound
for `(log m) ^ (2 / α) * ‖gradW_w ... W - gradW_w ... W0‖ ^ 2` on the ball
`‖W - W0‖ ≤ (log m) ^ (2 / α)`. -/
theorem lem_stab3 {d k : ℕ} {α γ c : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hγ : γ ∈ Set.Ioo 0 1) (hc : 0 < c)
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in Filter.atTop, 1 - δ ≤ (P m).real
      {ω | ∀ W : NNWeights d m, ‖W - (init m).W0 ω‖ ≤ (Real.log m) ^ (2 / α) → ∀ j : Fin k,
        (Real.log m) ^ (2 / α) *
          ‖gradW_w α m (X j) W - gradW_w α m (X j) ((init m).W0 ω)‖ ^ 2 <
          c * (m : ℝ) ^ (-2 * γ / α)} := by
  let M_X : ℝ := 1 + ∑ j : Fin k, ‖X j‖ ^ 2
  have hMX_pos : 0 < M_X := by
    have h0 : 0 ≤ ∑ j : Fin k, ‖X j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hbound :=
    (isLittleO_rpow_mul_log_rpow hα.1 hγ).bound (div_pos hc (mul_pos two_pos hMX_pos))
  filter_upwards [eventually_ge_atTop 2, hbound] with m hm hle
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hrpow_pos : 0 < (m : ℝ) ^ (-2 * γ / α) := Real.rpow_pos_of_pos hm_pos _
  have huniv : {ω | ∀ W : NNWeights d m,
      ‖W - (init m).W0 ω‖ ≤ (Real.log m) ^ (2 / α) →
      ∀ j : Fin k, (Real.log m) ^ (2 / α) *
        ‖gradW_w α m (X j) W - gradW_w α m (X j) ((init m).W0 ω)‖ ^ 2 <
        c * (m : ℝ) ^ (-2 * γ / α)} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro W hW j
    have hdet := gradW_w_sub_sq_le α hm (X j) hW
    rw [show ((Real.log m) ^ (2 / α)) ^ 2 = (Real.log m) ^ (4 / α) by
      rw [sq, ← Real.rpow_add hlog_pos]; congr 1; ring] at hdet
    have hXj : ‖X j‖ ^ 2 ≤ M_X := by
      linarith [Finset.single_le_sum (fun j' _ ↦ sq_nonneg ‖X j'‖) (Finset.mem_univ j)]
    have hle' : (m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α) ≤
        c / (2 * M_X) * (m : ℝ) ^ (-2 * γ / α) := by
      have hl : 0 ≤ (m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α) :=
        mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hlog_pos.le _)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_pos hrpow_pos] using hle
    calc (Real.log m) ^ (2 / α) *
          ‖gradW_w α m (X j) W - gradW_w α m (X j) ((init m).W0 ω)‖ ^ 2
        ≤ ‖X j‖ ^ 2 * ((m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (4 / α)) := hdet.trans_eq (by ring)
      _ ≤ M_X * (c / (2 * M_X) * (m : ℝ) ^ (-2 * γ / α)) := mul_le_mul hXj hle'
            (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hlog_pos.le _))
            hMX_pos.le
      _ = (c / 2) * (m : ℝ) ^ (-2 * γ / α) := by field_simp [hMX_pos.ne']
      _ < c * (m : ℝ) ^ (-2 * γ / α) := by nlinarith
  have := (init m).isProbabilityMeasure
  rw [huniv]; simp only [measureReal_def, measure_univ, ENNReal.toReal_one]; linarith

/-- Entrywise perturbation bound for `rescaledNTKTwo` (`2 ≤ m`). -/
theorem abs_rescaledNTKTwo_sub_apply_le {d k : ℕ} (α : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W W0 : NNWeights d m) (j j' : Fin k) :
    |rescaledNTKTwo α m X W j j' - rescaledNTKTwo α m X W0 j j'| ≤
      (Real.log m) ^ (2 / α) *
        ((‖gradW_w α m (X j) W0‖ + ‖gradW_w α m (X j) W - gradW_w α m (X j) W0‖) *
          ‖gradW_w α m (X j') W - gradW_w α m (X j') W0‖ +
        ‖gradW_w α m (X j') W0‖ * ‖gradW_w α m (X j) W - gradW_w α m (X j) W0‖) := by
  rw [← rescaledNTKTwo_entry_eq_inner_gradW_w α hm X W j j',
    ← rescaledNTKTwo_entry_eq_inner_gradW_w α hm X W0 j j', ← mul_sub, abs_mul]
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hlog_pos.le _)
  set u := gradW_w α m (X j) W; set v := gradW_w α m (X j') W
  set u0 := gradW_w α m (X j) W0; set v0 := gradW_w α m (X j') W0
  rw [show ⟪u, v⟫_ℝ - ⟪u0, v0⟫_ℝ = ⟪u, v - v0⟫_ℝ + ⟪u - u0, v0⟫_ℝ by
    rw [inner_sub_right, inner_sub_left]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (abs_real_inner_le_norm (u - u0) v0 |>.trans_eq (mul_comm _ _)))
  refine (abs_real_inner_le_norm u (v - v0)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc ‖u‖ = ‖u0 + (u - u0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖u0‖ + ‖u - u0‖ := norm_add_le _ _

/-- Frobenius norm perturbation bound for `rescaledNTKTwo` from uniform gradient bounds. -/
theorem frobeniusNorm_rescaledNTKTwo_sub_le {d k : ℕ} (α : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) {W W0 : NNWeights d m} {M ε : ℝ}
    (hM0 : 0 ≤ M) (hε0 : 0 ≤ ε)
    (hW0 : ∀ j : Fin k, (Real.log m) ^ (1 / α) * ‖gradW_w α m (X j) W0‖ ≤ M)
    (hdiff : ∀ j : Fin k,
      (Real.log m) ^ (1 / α) * ‖gradW_w α m (X j) W - gradW_w α m (X j) W0‖ ≤ ε) :
    frobeniusNorm (rescaledNTKTwo α m X W - rescaledNTKTwo α m X W0) ≤
      (k : ℝ) * ((2 * M + ε) * ε) := by
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog2 : (Real.log m) ^ (2 / α) = (Real.log m) ^ (1 / α) * (Real.log m) ^ (1 / α) := by
    rw [← Real.rpow_add hlog_pos]; congr 1; ring
  have hentry : ∀ j j' : Fin k,
      |(rescaledNTKTwo α m X W - rescaledNTKTwo α m X W0) j j'| ≤ (2 * M + ε) * ε := fun j j' ↦ by
    rw [Matrix.sub_apply]; refine (abs_rescaledNTKTwo_sub_apply_le α hm X W W0 j j').trans ?_
    rw [hlog2, show (Real.log m) ^ (1 / α) * (Real.log m) ^ (1 / α) *
        ((‖gradW_w α m (X j) W0‖ + ‖gradW_w α m (X j) W - gradW_w α m (X j) W0‖) *
          ‖gradW_w α m (X j') W - gradW_w α m (X j') W0‖ +
        ‖gradW_w α m (X j') W0‖ * ‖gradW_w α m (X j) W - gradW_w α m (X j) W0‖) =
      ((Real.log m) ^ (1 / α) * ‖gradW_w α m (X j) W0‖ +
        (Real.log m) ^ (1 / α) * ‖gradW_w α m (X j) W - gradW_w α m (X j) W0‖) *
        ((Real.log m) ^ (1 / α) * ‖gradW_w α m (X j') W - gradW_w α m (X j') W0‖) +
      ((Real.log m) ^ (1 / α) * ‖gradW_w α m (X j') W0‖) *
        ((Real.log m) ^ (1 / α) * ‖gradW_w α m (X j) W - gradW_w α m (X j) W0‖) by ring]
    exact (add_le_add
      (mul_le_mul (add_le_add (hW0 j) (hdiff j)) (hdiff j')
        (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (norm_nonneg _)) (add_nonneg hM0 hε0))
      (mul_le_mul (hW0 j') (hdiff j)
        (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (norm_nonneg _)) hM0)).trans_eq (by ring)
  simpa only [Fintype.card_fin] using frobeniusNorm_le_card_mul_of_entry_le
    (rescaledNTKTwo α m X W - rescaledNTKTwo α m X W0) (by positivity) hentry

/-- Weyl deduction: if `lam < minEigenvalue (rescaledNTKTwo α m X W0)` and the Frobenius
perturbation of `rescaledNTKTwo` is `< lam / 2`, then
`lam / 2 < minEigenvalue (rescaledNTK α m X W)`. -/
theorem half_lt_minEigenvalue_rescaledNTK_of_frobeniusNorm_lt {d k : ℕ} [NeZero k]
    (α : ℝ) (m : ℕ) (X : Fin k → EuclideanSpace ℝ (Fin d)) {W W0 : NNWeights d m} {lam : ℝ}
    (h0 : lam < (posSemidef_rescaledNTKTwo α m X W0).isHermitian.minEigenvalue)
    (hF : frobeniusNorm (rescaledNTKTwo α m X W - rescaledNTKTwo α m X W0) < lam / 2) :
    lam / 2 < (posSemidef_rescaledNTK α m X W).isHermitian.minEigenvalue := by
  have h1 := (posSemidef_rescaledNTKOne α m X W).isHermitian
  have h2 := (posSemidef_rescaledNTKTwo α m X W).isHermitian
  have h20 := (posSemidef_rescaledNTKTwo α m X W0).isHermitian
  have hfull := (posSemidef_rescaledNTK α m X W).isHermitian
  have hweyl := abs_minEigenvalue_sub_le_frobeniusNorm h20 h2
  rw [frobeniusNorm_sub_comm] at hweyl
  have h1_nn : 0 ≤ h1.minEigenvalue :=
    h1.posSemidef_iff_minEigenvalue_nonneg.mp (posSemidef_rescaledNTKOne α m X W)
  have hadd := h1.le_minEigenvalue_add h2
  rw [(h1.add h2).minEigenvalue_congr (rescaledNTK_def α m ▸ rfl) hfull] at hadd
  linarith [(abs_le.mp (hweyl.trans hF.le)).2]

/-- Deterministic perturbation bound for the first-layer gradient `gradW_w0` (`2 ≤ m`). -/
theorem gradW_w0_sub_sq_le {d : ℕ} (α : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (x : EuclideanSpace ℝ (Fin d)) (W W0 : NNWeights d m) :
    (Real.log m) ^ (2 / α) * ‖gradW_w0 α m x W - gradW_w0 α m x W0‖ ^ 2 ≤
      ‖x‖ ^ 2 * (2 * (m : ℝ) ^ (-(2 / α)) * ‖W - W0‖ ^ 2 +
        2 * (m : ℝ) ^ (-(2 / α)) * ∑ i : Fin m, (W0.w i) ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hsplit : ∑ i : Fin m, ‖(gradW_w0 α m x W - gradW_w0 α m x W0) i‖ ^ 2 =
      (((m : ℝ) * Real.log m) ^ (-(1 / α))) ^ 2 * ‖x‖ ^ 2 *
        ∑ i : Fin m, (W.w i * (if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0) -
          W0.w i * (if 0 < ⟪W0.w0 i, x⟫_ℝ then (1 : ℝ) else 0)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, gradW_w0_apply, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    rw [show ((m : ℝ) * Real.log m) ^ (-(1 / α)) * W.w i *
          (if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0) -
        ((m : ℝ) * Real.log m) ^ (-(1 / α)) * W0.w i *
          (if 0 < ⟪W0.w0 i, x⟫_ℝ then (1 : ℝ) else 0) =
        ((m : ℝ) * Real.log m) ^ (-(1 / α)) *
          (W.w i * (if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0) -
            W0.w i * (if 0 < ⟪W0.w0 i, x⟫_ℝ then (1 : ℝ) else 0)) by ring, mul_pow]; ring
  have hsum : ∑ i : Fin m, (W.w i * (if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0) -
        W0.w i * (if 0 < ⟪W0.w0 i, x⟫_ℝ then (1 : ℝ) else 0)) ^ 2 ≤
      2 * ‖W - W0‖ ^ 2 + 2 * ∑ i : Fin m, (W0.w i) ^ 2 := by
    have hterm : ∀ i : Fin m, (W.w i * (if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0) -
          W0.w i * (if 0 < ⟪W0.w0 i, x⟫_ℝ then (1 : ℝ) else 0)) ^ 2 ≤
        2 * ((W - W0).w i) ^ 2 + 2 * (W0.w i) ^ 2 := fun i ↦ by
      set a := if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0
      set b := if 0 < ⟪W0.w0 i, x⟫_ℝ then (1 : ℝ) else 0
      have hsq : (W.w i * a - W0.w i * b) ^ 2 ≤
          2 * ((W.w i - W0.w i) * a) ^ 2 + 2 * (W0.w i * (a - b)) ^ 2 := by
        rw [show W.w i * a - W0.w i * b = (W.w i - W0.w i) * a + W0.w i * (a - b) by ring]
        nlinarith [sq_nonneg ((W.w i - W0.w i) * a - W0.w i * (a - b))]
      refine hsq.trans (add_le_add ?_ ?_)
      · rw [mul_pow, NNWeights.sub_w]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _)
          (by dsimp [a]; split_ifs <;> norm_num)) (by norm_num)
      · rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _)
          (by dsimp [a, b]; split_ifs <;> norm_num)) (by norm_num)
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (W - W0).w_norm_sq_le (by norm_num)) le_rfl
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))) _)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, rpow_cancel_log_sq hm]; ring

/-- Triangle decomposition of `‖gradW α m x W‖` via `W0` and the two layerwise perturbations. -/
theorem norm_gradW_le_of_parts {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (W W0 : NNWeights d m) :
    ‖gradW α m x W‖ ≤ ‖gradW α m x W0‖ +
      ‖gradW_w0 α m x W - gradW_w0 α m x W0‖ + ‖gradW_w α m x W - gradW_w α m x W0‖ := by
  have htri : ‖gradW α m x W‖ ≤ ‖gradW α m x W0‖ + ‖gradW α m x W - gradW α m x W0‖ :=
    (le_of_eq (congrArg norm (add_sub_cancel _ _).symm)).trans (norm_add_le _ _)
  have hpart : ‖gradW α m x W - gradW α m x W0‖ ≤
      ‖gradW_w0 α m x W - gradW_w0 α m x W0‖ + ‖gradW_w α m x W - gradW_w α m x W0‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      NNWeights.norm_sq_eq]
    have h0 : (∑ i : Fin m, ‖(gradW α m x W - gradW α m x W0).w0 i‖ ^ 2) +
        ∑ i : Fin m, ((gradW α m x W - gradW α m x W0).w i) ^ 2 =
        ‖gradW_w0 α m x W - gradW_w0 α m x W0‖ ^ 2 +
          ‖gradW_w α m x W - gradW_w α m x W0‖ ^ 2 := by
      congr 1
      · rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
      · rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [sq_abs]
    rw [h0]; nlinarith [norm_nonneg (gradW_w0 α m x W - gradW_w0 α m x W0),
      norm_nonneg (gradW_w α m x W - gradW_w α m x W0)]
  linarith

/-- **Deterministic exit-time bootstrap** (`FFP_ntk.tex`, lines 1365–1469): if on the ball
`‖W' - W0‖ ≤ (log m) ^ (2 / α)` the NTK minimum eigenvalue stays above `lam / 2`, the gradients
are bounded by `B * (log m) ^ (-(1 / α))`, and the integrated displacement bound is strictly less
than `(log m) ^ (2 / α)`, then the gradient-flow trajectory never exits the ball. -/
theorem norm_sub_lt_log_rpow_of_gradFlow {d k : ℕ} [NeZero k] {α : ℝ} {m : ℕ} (hm : 2 ≤ m)
    {X : Fin k → EuclideanSpace ℝ (Fin d)} {Y : EuclideanSpace ℝ (Fin k)}
    {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m ((Real.log m) ^ (2 / α)) X Y W0 W)
    {lam B : ℝ} (hlam : 0 < lam)
    (hmin : ∀ W' : NNWeights d m, ‖W' - W0‖ ≤ (Real.log m) ^ (2 / α) →
      lam / 2 < (posSemidef_rescaledNTK α m X W').isHermitian.minEigenvalue)
    (hgrad : ∀ W' : NNWeights d m, ‖W' - W0‖ ≤ (Real.log m) ^ (2 / α) →
      ∀ j : Fin k, ‖gradW α m (X j) W'‖ ≤ B * (Real.log m) ^ (-(1 / α)))
    (hsmall : (2 * (Real.log m) ^ (1 / α) / lam) * ((k : ℝ) * B) *
      ‖Y - rescaledNNOutput α m X W0‖ < (Real.log m) ^ (2 / α))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖W t - W0‖ < (Real.log m) ^ (2 / α) := by
  by_contra! hexit
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hR_pos : 0 < (Real.log m) ^ (2 / α) := Real.rpow_pos_of_pos hlog_pos _
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ (Real.log m) ^ (2 / α) ≤ ‖W s - W0‖}
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  have hS_closed : IsClosed S :=
    ((hW.continuousOn.sub continuousOn_const).norm).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_Ici
  set t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem ⟨t, ht, hexit⟩ hS_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ by
    have hnorm0 : ‖W t₀ - W0‖ = 0 := by rw [← h0, hW.zero, sub_self, norm_zero]
    linarith [ht₀_mem.2]
  have hball_Ico : ∀ s ∈ Set.Ico 0 t₀, ‖W s - W0‖ < (Real.log m) ^ (2 / α) := fun s hs ↦ by
    by_contra! hge; exact (csInf_le hS_bdd ⟨hs.1, hge⟩).not_gt hs.2
  have ht₀_le : ‖W t₀ - W0‖ ≤ (Real.log m) ^ (2 / α) :=
    le_at_endpoint_of_Ico_lt ht₀_pos
      ((hW.continuousOn.mono Set.Icc_subset_Ici_self).sub continuousOn_const).norm hball_Ico
  have hball_Icc : ∀ s ∈ Set.Icc 0 t₀, ‖W s - W0‖ ≤ (Real.log m) ^ (2 / α) := fun s hs ↦
    (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ ht₀_le) (fun hlt ↦ (hball_Ico s ⟨hs.1, hlt⟩).le)
  have hloss : ∀ s ∈ Set.Icc 0 t₀, ‖Y - rescaledNNOutput α m X (W s)‖ ≤
      Real.exp (-(lam / 2) * s) * ‖Y - rescaledNNOutput α m X W0‖ := fun s hs ↦ by
    have hsq := Real.sqrt_le_sqrt (hW.sq_norm_sub_rescaledNNOutput_le hm hs.1 fun r hr ↦
      (hmin (W r) (hball_Icc r ⟨hr.1, hr.2.trans hs.2⟩)).le)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Real.exp_pos _).le,
      Real.sqrt_sq (norm_nonneg _), ← Real.exp_half] at hsq
    exact hsq.trans_eq (by ring_nf)
  have h0B : 0 ≤ B := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hlog_pos _)).mp
    ((norm_nonneg _).trans (hgrad W0 (by simp [hR_pos.le]) 0))
  have hvel_bound : ∀ s ∈ Set.Icc 0 t₀,
      ‖gradFlowVelocity α m ((Real.log m) ^ (2 / α)) X Y (W s)‖ ≤
        (Real.log m) ^ (1 / α) * ((k : ℝ) * B) * ‖Y - rescaledNNOutput α m X W0‖ *
          Real.exp (-(lam / 2) * s) := fun s hs ↦ by
    rw [gradFlowVelocity_apply, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _)]
    have hsum : ‖∑ j : Fin k, (rescaledNNOutput α m X (W s) j - Y j) • gradW α m (X j) (W s)‖ ≤
        (k : ℝ) * (‖Y - rescaledNNOutput α m X (W s)‖ * (B * (Real.log m) ^ (-(1 / α)))) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_).trans_eq
        (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl))
      rw [norm_smul, Real.norm_eq_abs]
      have hj : |rescaledNNOutput α m X (W s) j - Y j| ≤ ‖Y - rescaledNNOutput α m X (W s)‖ := by
        rw [abs_sub_comm]; simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (Y - rescaledNNOutput α m X (W s)) j
      exact mul_le_mul hj (hgrad (W s) (hball_Icc s hs) j) (norm_nonneg _) (norm_nonneg _)
    have hexp_log : (Real.log m) ^ (2 / α) * (Real.log m) ^ (-(1 / α)) =
        (Real.log m) ^ (1 / α) := by rw [← Real.rpow_add hlog_pos]; congr 1; ring
    calc (Real.log m) ^ (2 / α) *
          ‖∑ j : Fin k, (rescaledNNOutput α m X (W s) j - Y j) • gradW α m (X j) (W s)‖
        ≤ ((Real.log m) ^ (2 / α) * (Real.log m) ^ (-(1 / α))) * ((k : ℝ) * B) *
            ‖Y - rescaledNNOutput α m X (W s)‖ :=
          (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hlog_pos.le _)).trans_eq (by ring)
      _ ≤ (Real.log m) ^ (1 / α) * ((k : ℝ) * B) *
            (Real.exp (-(lam / 2) * s) * ‖Y - rescaledNNOutput α m X W0‖) := by
          rw [hexp_log]; exact mul_le_mul_of_nonneg_left (hloss s hs)
            (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (mul_nonneg (Nat.cast_nonneg k) h0B))
      _ = _ := by ring
  have hnorm_sub : ‖W t₀ - W0‖ ≤ ((Real.log m) ^ (1 / α) * ((k : ℝ) * B) *
      ‖Y - rescaledNNOutput α m X W0‖) * ∫ s in (0 : ℝ)..t₀, Real.exp (-(lam / 2) * s) := by
    rw [hW.eq_integral ht₀_mem.1, add_sub_cancel_left, ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.norm_integral_le_integral_norm ht₀_mem.1).trans
      (intervalIntegral.integral_mono_on ht₀_mem.1 (hW.intervalIntegrable_velocity ht₀_mem.1).norm
        (Continuous.intervalIntegrable (by fun_prop) 0 t₀) hvel_bound)
  have hexp_le : ∫ s in (0 : ℝ)..t₀, Real.exp (-(lam / 2) * s) ≤ 2 / lam := by
    have hc_ne : -(lam / 2) ≠ 0 := by linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t₀)
      (f := fun s ↦ Real.exp (-(lam / 2) * s) / (-(lam / 2)))
      (f' := fun s ↦ Real.exp (-(lam / 2) * s)) (fun s _ ↦ by
        simpa only [mul_div_cancel_left₀ _ hc_ne] using
          (hasDerivAt_exp_const_mul (-(lam / 2)) s).div_const (-(lam / 2)))
      (Continuous.intervalIntegrable (by fun_prop) 0 t₀)
    rw [hftc, ← sub_div, show (Real.exp (-(lam / 2) * t₀) - Real.exp (-(lam / 2) * 0)) /
        (-(lam / 2)) = (2 / lam) * (1 - Real.exp (-(lam / 2) * t₀)) by
      simp only [mul_zero, Real.exp_zero]; field_simp [hlam.ne']; ring]
    exact mul_le_of_le_one_right (div_nonneg two_pos.le hlam.le)
      (by linarith [Real.exp_pos (-(lam / 2) * t₀)])
  have hc0 : 0 ≤ (Real.log m) ^ (1 / α) * ((k : ℝ) * B) * ‖Y - rescaledNNOutput α m X W0‖ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (by positivity)) (norm_nonneg _)
  have hlt_step := hnorm_sub.trans (mul_le_mul_of_nonneg_left hexp_le hc0)
  have hident : (Real.log m) ^ (1 / α) * ((k : ℝ) * B) * ‖Y - rescaledNNOutput α m X W0‖ *
      (2 / lam) = (2 * (Real.log m) ^ (1 / α) / lam) * ((k : ℝ) * B) *
      ‖Y - rescaledNNOutput α m X W0‖ := by ring
  linarith [ht₀_mem.2, hlt_step, hident, hsmall]

/-! ### Global Existence for Orthonormal Coordinate Inputs (Intended-Domain Witness) -/

/-- Canonical orthonormal coordinate input vectors `X j = e_j` in `EuclideanSpace ℝ (Fin d)` for
`k ≤ d`. -/
def orthonormalInputs {d k : ℕ} (hkd : k ≤ d) : Fin k → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ EuclideanSpace.single (Fin.castLE hkd j) (1 : ℝ)

/-- Unapplied definition of `orthonormalInputs`. -/
theorem orthonormalInputs_def {d k : ℕ} (hkd : k ≤ d) :
    orthonormalInputs hkd = fun j ↦ EuclideanSpace.single (Fin.castLE hkd j) (1 : ℝ) := by rfl

/-- Pointwise formula for `orthonormalInputs`. -/
@[simp]
theorem orthonormalInputs_apply {d k : ℕ} (hkd : k ≤ d) (j : Fin k) :
    orthonormalInputs hkd j = EuclideanSpace.single (Fin.castLE hkd j) (1 : ℝ) := by rfl

/-- The canonical coordinate inputs `orthonormalInputs hkd` are linearly independent over `ℝ`. -/
theorem linearIndependent_orthonormalInputs {d k : ℕ} (hkd : k ≤ d) :
    LinearIndependent ℝ (orthonormalInputs hkd) :=
  (EuclideanSpace.orthonormal_single.comp _ (Fin.castLE_injective hkd)).linearIndependent

/-- Every canonical coordinate input `orthonormalInputs hkd j` has Euclidean norm `1`. -/
theorem norm_orthonormalInputs {d k : ℕ} (hkd : k ≤ d) (j : Fin k) :
    ‖orthonormalInputs hkd j‖ = 1 :=
  (EuclideanSpace.orthonormal_single.comp _ (Fin.castLE_injective hkd)).1 j

private def activeOutput {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ)
    (A : Finset (Fin m × Fin k)) (W : NNWeights d m) (j : Fin k) : ℝ :=
  ((m : ℝ) * Real.log m) ^ (-(1 / α)) *
    ∑ i : Fin m, if (i, j) ∈ A then W.w i * (W.w0 i (Fin.castLE hkd j)) else 0

private def activeGradW {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ)
    (A : Finset (Fin m × Fin k)) (j : Fin k) (W : NNWeights d m) : NNWeights d m :=
  NNWeights.mk
    (fun i ↦ (((m : ℝ) * Real.log m) ^ (-(1 / α)) * W.w i *
      (if (i, j) ∈ A then (1 : ℝ) else 0)) • orthonormalInputs hkd j)
    (fun i ↦ ((m : ℝ) * Real.log m) ^ (-(1 / α)) *
      (if (i, j) ∈ A then W.w0 i (Fin.castLE hkd j) else 0))

private def activeField {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ) (η : ℝ)
    (Y : EuclideanSpace ℝ (Fin k)) (A : Finset (Fin m × Fin k)) (W : NNWeights d m) :
    NNWeights d m :=
  -η • ∑ j : Fin k, (activeOutput hkd α m A W j - Y j) • activeGradW hkd α m A j W

private lemma activeGradW_sub {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ)
    (A : Finset (Fin m × Fin k)) (j : Fin k) (W₁ W₂ : NNWeights d m) :
    activeGradW hkd α m A j W₁ - activeGradW hkd α m A j W₂ =
      activeGradW hkd α m A j (W₁ - W₂) := by
  refine NNWeights.ext (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [NNWeights.sub_w0, activeGradW, NNWeights.w0_mk, NNWeights.sub_w, ← sub_smul]
    congr 1; ring
  · simp only [NNWeights.sub_w, activeGradW, NNWeights.w_mk, NNWeights.sub_w0, PiLp.sub_apply]
    split_ifs <;> ring

private lemma norm_activeGradW_le {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ)
    (A : Finset (Fin m × Fin k)) (j : Fin k) (W : NNWeights d m) :
    ‖activeGradW hkd α m A j W‖ ≤ ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ‖W‖ := by
  set c := ((m : ℝ) * Real.log m) ^ (-(1 / α))
  have hc : 0 ≤ c := Real.rpow_nonneg (nonneg_cast_mul_log m) _
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), NNWeights.norm_sq_eq]
  have hw0 : ∑ i : Fin m, ‖(activeGradW hkd α m A j W).w0 i‖ ^ 2 ≤
      c ^ 2 * ∑ i : Fin m, (W.w i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [activeGradW, NNWeights.w0_mk, norm_smul, norm_orthonormalInputs, mul_one,
      Real.norm_eq_abs, sq_abs, mul_pow]
    exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg c) (sq_nonneg (W.w i)))
      (by split_ifs <;> norm_num)).trans_eq (by ring)
  have hw : ∑ i : Fin m, ((activeGradW hkd α m A j W).w i) ^ 2 ≤
      c ^ 2 * ∑ i : Fin m, ‖W.w0 i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [activeGradW, NNWeights.w_mk, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    split_ifs
    · rw [← sq_abs (W.w0 i (Fin.castLE hkd j))]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (W.w0 i) (Fin.castLE hkd j)) 2
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  exact (add_le_add hw0 hw).trans_eq
    (by rw [← mul_add, add_comm (∑ i : Fin m, (W.w i) ^ 2), ← NNWeights.norm_sq_eq, mul_pow])

private lemma abs_activeOutput_bounds {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ)
    (A : Finset (Fin m × Fin k)) (W₁ W₂ : NNWeights d m) (j : Fin k) :
    |activeOutput hkd α m A W₁ j| ≤ ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ‖W₁‖ ^ 2 ∧
      |activeOutput hkd α m A W₁ j - activeOutput hkd α m A W₂ j| ≤
        ((m : ℝ) * Real.log m) ^ (-(1 / α)) * (‖W₁‖ + ‖W₂‖) * ‖W₁ - W₂‖ := by
  set c := ((m : ℝ) * Real.log m) ^ (-(1 / α))
  have hc : 0 ≤ c := Real.rpow_nonneg (nonneg_cast_mul_log m) _
  have hcoord : ∀ (U : NNWeights d m) (i : Fin m), |U.w0 i (Fin.castLE hkd j)| ≤ ‖U.w0 i‖ :=
    fun U i ↦ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (U.w0 i) (Fin.castLE hkd j)
  refine ⟨?_, ?_⟩
  · rw [activeOutput, abs_mul, abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ ?_).trans
        ((sum_abs_w_mul_norm_w0_le W₁ W₁).trans_eq (sq ‖W₁‖).symm))) hc
    split_ifs
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord W₁ i) (abs_nonneg _)
    · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
  · rw [activeOutput, activeOutput, ← mul_sub, abs_mul, abs_of_nonneg hc,
      ← Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin m, (if (i, j) ∈ A then |(W₁.w i - W₂.w i) *
        W₁.w0 i (Fin.castLE hkd j)| else 0) ≤ ‖W₁ - W₂‖ * ‖W₁‖ :=
      (Finset.sum_le_sum fun i _ ↦ by
        split_ifs
        · rw [abs_mul, NNWeights.sub_w]
          exact mul_le_mul_of_nonneg_left (hcoord W₁ i) (abs_nonneg _)
        · exact mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans
        (sum_abs_w_mul_norm_w0_le (W₁ - W₂) W₁)
    have h2 : ∑ i : Fin m, (if (i, j) ∈ A then |W₂.w i *
        (W₁.w0 i (Fin.castLE hkd j) - W₂.w0 i (Fin.castLE hkd j))| else 0) ≤ ‖W₂‖ * ‖W₁ - W₂‖ :=
      (Finset.sum_le_sum fun i _ ↦ by
        split_ifs
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (by simpa only [PiLp.sub_apply, NNWeights.sub_w0] using hcoord (W₁ - W₂) i)
            (abs_nonneg _)
        · exact mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans
        (sum_abs_w_mul_norm_w0_le W₂ (W₁ - W₂))
    have hsum : ∑ i : Fin m, |(if (i, j) ∈ A then W₁.w i * W₁.w0 i (Fin.castLE hkd j) else 0) -
          if (i, j) ∈ A then W₂.w i * W₂.w0 i (Fin.castLE hkd j) else 0| ≤
        (∑ i : Fin m,
          if (i, j) ∈ A then |(W₁.w i - W₂.w i) * W₁.w0 i (Fin.castLE hkd j)| else 0) +
        ∑ i : Fin m, (if (i, j) ∈ A then
          |W₂.w i * (W₁.w0 i (Fin.castLE hkd j) - W₂.w0 i (Fin.castLE hkd j))| else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · rw [show W₁.w i * W₁.w0 i (Fin.castLE hkd j) - W₂.w i * W₂.w0 i (Fin.castLE hkd j) =
          (W₁.w i - W₂.w i) * W₁.w0 i (Fin.castLE hkd j) +
            W₂.w i * (W₁.w0 i (Fin.castLE hkd j) - W₂.w0 i (Fin.castLE hkd j)) by ring]
        exact abs_add_le _ _
      · simp
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (hsum.trans (add_le_add h1 h2))) hc).trans_eq (by ring)

private lemma lipschitzOnWith_activeField {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ) (η : ℝ)
    (Y : EuclideanSpace ℝ (Fin k)) (A : Finset (Fin m × Fin k)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : NNReal, LipschitzOnWith K (activeField hkd α m η Y A) (Metric.closedBall 0 R) := by
  set c := ((m : ℝ) * Real.log m) ^ (-(1 / α))
  have hc : 0 ≤ c := Real.rpow_nonneg (nonneg_cast_mul_log m) _
  set L : ℝ := |η| * (∑ j : Fin k, (2 * c ^ 2 * R ^ 2 + c * (c * R ^ 2 + |Y j|)))
  have hL : 0 ≤ L := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine ⟨(⟨L, hL⟩ : ℝ≥0), LipschitzOnWith.of_dist_le_mul fun W₁ hW₁ W₂ hW₂ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hW₁ hW₂
  rw [dist_eq_norm (activeField hkd α m η Y A W₁) (activeField hkd α m η Y A W₂),
    dist_eq_norm W₁ W₂, activeField, activeField, ← smul_sub, norm_smul, norm_neg,
    Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  change _ ≤ (|η| * ∑ j : Fin k, (2 * c ^ 2 * R ^ 2 + c * (c * R ^ 2 + |Y j|))) * ‖W₁ - W₂‖
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show (activeOutput hkd α m A W₁ j - Y j) • activeGradW hkd α m A j W₁ -
      (activeOutput hkd α m A W₂ j - Y j) • activeGradW hkd α m A j W₂ =
    (activeOutput hkd α m A W₁ j - activeOutput hkd α m A W₂ j) • activeGradW hkd α m A j W₁ +
      (activeOutput hkd α m A W₂ j - Y j) • activeGradW hkd α m A j (W₁ - W₂) by
    rw [← activeGradW_sub]; module]
  refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hout1 := (abs_activeOutput_bounds hkd α m A W₁ W₂ j).2.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hW₁ hW₂) hc) (norm_nonneg _))
  have hout2 : |activeOutput hkd α m A W₂ j - Y j| ≤ c * R ^ 2 + |Y j| :=
    (abs_sub _ _).trans (add_le_add ((abs_activeOutput_bounds hkd α m A W₂ W₁ j).1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hW₂ 2) hc)) le_rfl)
  exact (add_le_add
    (mul_le_mul hout1 ((norm_activeGradW_le hkd α m A j W₁).trans
      (mul_le_mul_of_nonneg_left hW₁ hc)) (norm_nonneg _) (by positivity))
    (mul_le_mul hout2 (norm_activeGradW_le hkd α m A j (W₁ - W₂)) (norm_nonneg _)
      (by positivity))).trans_eq (by dsimp only [c]; ring)

private lemma hasDerivAt_activeOutput {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ)
    (A : Finset (Fin m × Fin k)) {γ : ℝ → NNWeights d m} {γ' : NNWeights d m} {s : ℝ}
    (hγ : HasDerivAt γ γ' s) (j : Fin k) :
    HasDerivAt (fun t ↦ activeOutput hkd α m A (γ t) j)
      ⟪activeGradW hkd α m A j (γ s), γ'⟫_ℝ s := by
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun t ↦ if (i, j) ∈ A then (γ t).w i * (γ t).w0 i (Fin.castLE hkd j) else 0)
        (if (i, j) ∈ A then γ'.w i * (γ s).w0 i (Fin.castLE hkd j) +
          (γ s).w i * γ'.w0 i (Fin.castLE hkd j) else 0) s := fun i ↦ by
    split_ifs
    · have hw : HasDerivAt (fun t ↦ (γ t).w i) (γ'.w i) s := by
        simpa only [Function.comp_def, NNWeights.wCLM_apply] using
          (NNWeights.wCLM d m i).hasFDerivAt.comp_hasDerivAt s hγ
      have hw0 : HasDerivAt (fun t ↦ (γ t).w0 i (Fin.castLE hkd j))
          (γ'.w0 i (Fin.castLE hkd j)) s := by
        have h1 : HasDerivAt (fun t ↦ (γ t).w0 i) (γ'.w0 i) s := by
          simpa only [Function.comp_def, NNWeights.w0CLM_apply] using
            (NNWeights.w0CLM d m i).hasFDerivAt.comp_hasDerivAt s hγ
        simpa only [Function.comp_def, PiLp.proj_apply] using
          (EuclideanSpace.proj (Fin.castLE hkd j)).hasFDerivAt.comp_hasDerivAt s h1
      exact hw.mul hw0
    · exact hasDerivAt_const s (0 : ℝ)
  have hsum : HasDerivAt
      (fun t ↦ ∑ i : Fin m, if (i, j) ∈ A then (γ t).w i * (γ t).w0 i (Fin.castLE hkd j) else 0)
      (∑ i : Fin m, if (i, j) ∈ A then γ'.w i * (γ s).w0 i (Fin.castLE hkd j) +
        (γ s).w i * γ'.w0 i (Fin.castLE hkd j) else 0) s := HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hscaled := hsum.const_mul (((m : ℝ) * Real.log m) ^ (-(1 / α)))
  have hid : ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ∑ i : Fin m,
        (if (i, j) ∈ A then γ'.w i * (γ s).w0 i (Fin.castLE hkd j) +
          (γ s).w i * γ'.w0 i (Fin.castLE hkd j) else 0) =
      ⟪activeGradW hkd α m A j (γ s), γ'⟫_ℝ := by
    rw [NNWeights.inner_eq, Finset.mul_sum]
    simp only [activeGradW, NNWeights.w0_mk, NNWeights.w_mk, real_inner_smul_left,
      orthonormalInputs_apply, EuclideanSpace.inner_single_left, conj_trivial]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  simpa only [activeOutput, hid] using hscaled

private lemma norm_bound_active_ode {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (Y : EuclideanSpace ℝ (Fin k)) (A : Finset (Fin m × Fin k))
    {γ : ℝ → NNWeights d m} {T : ℝ} (hT : 0 ≤ T)
    (hγ : ∀ s ∈ Set.Icc 0 T, HasDerivAt γ (activeField hkd α m η Y A (γ s)) s) :
    ∀ s ∈ Set.Icc 0 T, ‖γ s‖ ≤ ‖γ 0‖ * Real.exp
      ((η * (k : ℝ) * Real.sqrt (∑ j : Fin k, (activeOutput hkd α m A (γ 0) j - Y j) ^ 2) *
        ((m : ℝ) * Real.log m) ^ (-(1 / α))) * s) := by
  let E : ℝ → ℝ := fun s ↦ ∑ j : Fin k, (activeOutput hkd α m A (γ s) j - Y j) ^ 2
  have hE_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt E (-2 * η * ‖∑ j : Fin k,
      (activeOutput hkd α m A (γ s) j - Y j) •
        activeGradW hkd α m A j (γ s)‖ ^ 2) s := fun s hs ↦ by
    have hd : HasDerivAt E (∑ j : Fin k, 2 * (activeOutput hkd α m A (γ s) j - Y j) *
        ⟪activeGradW hkd α m A j (γ s), activeField hkd α m η Y A (γ s)⟫_ℝ) s :=
      HasDerivAt.fun_sum fun j _ ↦ by
        have h := hasDerivAt_activeOutput hkd α m A (hγ s hs) j
        simp only [sq]; convert (h.sub_const _).mul (h.sub_const _) using 1; ring
    have hid : ∑ j : Fin k, 2 * (activeOutput hkd α m A (γ s) j - Y j) *
          ⟪activeGradW hkd α m A j (γ s), activeField hkd α m η Y A (γ s)⟫_ℝ =
        -2 * η * ‖∑ j : Fin k, (activeOutput hkd α m A (γ s) j - Y j) •
          activeGradW hkd α m A j (γ s)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [real_inner_smul_left, inner_sum, real_inner_smul_right, activeField,
        real_inner_smul_right, inner_sum, real_inner_smul_right]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hid] at hd
  have hE_anti : AntitoneOn E (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hE_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hE_deriv s (interior_subset hs)).hasDerivWithinAt)
      fun _ _ ↦ mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hη)
        (sq_nonneg _)
  set M₀ : ℝ := Real.sqrt (E 0)
  set K₀ : ℝ := η * (k : ℝ) * M₀ * ((m : ℝ) * Real.log m) ^ (-(1 / α))
  have hbound :
      ∀ s ∈ Set.Ico 0 T, ‖activeField hkd α m η Y A (γ s)‖ ≤ K₀ * ‖γ s‖ + 0 := fun s hs ↦ by
    have hEs : E s ≤ E 0 := hE_anti ⟨le_rfl, hT⟩ (Set.Ico_subset_Icc_self hs) hs.1
    rw [activeField, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hη, add_zero]
    have hsum : ‖∑ j : Fin k, (activeOutput hkd α m A (γ s) j - Y j) •
          activeGradW hkd α m A j (γ s)‖ ≤
        (k : ℝ) * (M₀ * (((m : ℝ) * Real.log m) ^ (-(1 / α)) * ‖γ s‖)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ ?_).trans_eq
        (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl))
      rw [norm_smul, Real.norm_eq_abs]
      have hj : |activeOutput hkd α m A (γ s) j - Y j| ≤ M₀ := by
        simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt
          ((Finset.single_le_sum (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hEs)
      exact mul_le_mul hj (norm_activeGradW_le hkd α m A j (γ s)) (norm_nonneg _)
        (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left hsum hη).trans_eq (by ring)
  intro s hs
  simpa only [gronwallBound_ε0, sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hγ s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (le_rfl : ‖γ 0‖ ≤ ‖γ 0‖) hbound s hs

private lemma exists_local_active_ode {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ) {η : ℝ}
    (hη : 0 ≤ η) (Y : EuclideanSpace ℝ (Fin k)) (A : Finset (Fin m × Fin k))
    (W_start : NNWeights d m) {T : ℝ} (hT : 0 ≤ T) :
    ∃ γ : ℝ → NNWeights d m, γ 0 = W_start ∧
      ∀ s ∈ Set.Icc 0 T, HasDerivAt γ (activeField hkd α m η Y A (γ s)) s := by
  set K₀ : ℝ := η * (k : ℝ) *
    Real.sqrt (∑ j : Fin k, (activeOutput hkd α m A W_start j - Y j) ^ 2) *
    ((m : ℝ) * Real.log m) ^ (-(1 / α))
  have hK₀ : 0 ≤ K₀ := mul_nonneg (by positivity) (Real.rpow_nonneg (nonneg_cast_mul_log m) _)
  set R : ℝ := ‖W_start‖ * Real.exp (K₀ * T) + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨L, hL⟩ := lipschitzOnWith_activeField hkd α m η Y A hR_pos.le
  let v := activeField hkd α m η Y A ∘ TauCeti.radialRetraction R
  have hv : LipschitzWith (L * 2) v := hL.comp_radialRetraction hR_pos.le
  let γ := ODE.globalSolution v hv W_start
  have hγ_stay : ∀ s ∈ Set.Icc 0 T, ‖γ s‖ < R := by
    by_contra! hbad; obtain ⟨tbad, htbad, hge⟩ := hbad
    let S : Set ℝ := {s ∈ Set.Icc 0 T | R ≤ ‖γ s‖}
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter
      (isClosed_Ici.preimage (ODE.continuous_globalSolution_apply v hv W_start).norm)
    set t₀ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem ⟨tbad, htbad, hge⟩ hS_bdd
    have hball_Ico : ∀ s ∈ Set.Ico 0 t₀, ‖γ s‖ < R := fun s hs ↦ by
      by_contra! hge'
      exact (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, hge'⟩).not_gt hs.2
    have hball : ∀ s ∈ Set.Icc 0 t₀, ‖γ s‖ ≤ R := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · by_cases h0 : t₀ = 0
        · dsimp only [γ]; rw [h0, ODE.globalSolution_zero]
          linarith [le_mul_of_one_le_right (norm_nonneg W_start)
            (Real.one_le_exp (mul_nonneg hK₀ hT))]
        · exact le_at_endpoint_of_Ico_lt (lt_of_le_of_ne ht₀_mem.1.1 (Ne.symm h0))
            (ODE.continuous_globalSolution_apply v hv W_start).norm.continuousOn hball_Ico
      · exact (hball_Ico s ⟨hs.1, hlt⟩).le
    have hderiv_Icc : ∀ s ∈ Set.Icc 0 t₀, HasDerivAt γ (activeField hkd α m η Y A (γ s)) s :=
      fun s hs ↦ by
        have hd := ODE.hasDerivAt_globalSolution v hv W_start s
        rwa [show v (γ s) = activeField hkd α m η Y A (γ s) by
          simp only [v, Function.comp_apply,
            TauCeti.radialRetraction_of_norm_le (hball s hs)]] at hd
    have hgron := norm_bound_active_ode hkd α m hη Y A ht₀_mem.1.1 hderiv_Icc t₀
      ⟨ht₀_mem.1.1, le_rfl⟩
    dsimp only [γ] at hgron; rw [ODE.globalSolution_zero] at hgron
    linarith [ht₀_mem.2, hgron.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₀_mem.1.2 hK₀)) (norm_nonneg _))]
  refine ⟨γ, ODE.globalSolution_zero v hv W_start, fun s hs ↦ ?_⟩
  have hd := ODE.hasDerivAt_globalSolution v hv W_start s
  rwa [show v (γ s) = activeField hkd α m η Y A (γ s) by
    simp only [v, Function.comp_apply,
      TauCeti.radialRetraction_of_norm_le (hγ_stay s hs).le]] at hd

private lemma exists_global_active_ode {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ) {η : ℝ}
    (hη : 0 ≤ η) (Y : EuclideanSpace ℝ (Fin k)) (A : Finset (Fin m × Fin k))
    (W_start : NNWeights d m) :
    ∃ γ : ℝ → NNWeights d m, γ 0 = W_start ∧ ContinuousOn γ (Set.Ici 0) ∧
      (∀ s > 0, HasDerivAt γ (activeField hkd α m η Y A (γ s)) s) ∧
      (∀ t ≥ 0, γ t = W_start + ∫ s in (0 : ℝ)..t, activeField hkd α m η Y A (γ s)) := by
  let γ_n : ℕ → ℝ → NNWeights d m := fun n ↦
    Classical.choose (exists_local_active_ode hkd α m hη Y A W_start (Nat.cast_nonneg n))
  have hγ_n_spec : ∀ n : ℕ, (γ_n n) 0 = W_start ∧
      ∀ s ∈ Set.Icc 0 (n : ℝ), HasDerivAt (γ_n n) (activeField hkd α m η Y A ((γ_n n) s)) s :=
    fun n ↦ Classical.choose_spec
      (exists_local_active_ode hkd α m hη Y A W_start (Nat.cast_nonneg n))
  have huniq : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → ∀ s ∈ Set.Icc 0 (n₁ : ℝ), γ_n n₁ s = γ_n n₂ s := by
    intro n₁ n₂ hle s hs
    have hc₁ : ContinuousOn (γ_n n₁) (Set.Icc 0 (n₁ : ℝ)) :=
      fun r hr ↦ ((hγ_n_spec n₁).2 r hr).continuousAt.continuousWithinAt
    have hc₂ : ContinuousOn (γ_n n₂) (Set.Icc 0 (n₁ : ℝ)) := fun r hr ↦ ((hγ_n_spec n₂).2 r
      ⟨hr.1, hr.2.trans (Nat.cast_le.mpr hle)⟩).continuousAt.continuousWithinAt
    obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
    obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
    set R := max (max R₁ R₂) 0
    obtain ⟨L, hL⟩ := lipschitzOnWith_activeField hkd α m η Y A (le_max_right (max R₁ R₂) 0)
    have hmem₁ : ∀ r ∈ Set.Ico 0 (n₁ : ℝ), γ_n n₁ r ∈ Metric.closedBall 0 R := fun r hr ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₁ r ⟨hr.1, hr.2.le⟩).trans ((le_max_left R₁ R₂).trans (le_max_left _ 0))
    have hmem₂ : ∀ r ∈ Set.Ico 0 (n₁ : ℝ), γ_n n₂ r ∈ Metric.closedBall 0 R := fun r hr ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₂ r ⟨hr.1, hr.2.le⟩).trans ((le_max_right R₁ R₂).trans (le_max_left _ 0))
    have hd₁ : ∀ r ∈ Set.Ico 0 (n₁ : ℝ), HasDerivWithinAt (γ_n n₁)
        (activeField hkd α m η Y A (γ_n n₁ r)) (Set.Ici r) r :=
      fun r hr ↦ ((hγ_n_spec n₁).2 r (Set.Ico_subset_Icc_self hr)).hasDerivWithinAt
    have hd₂ : ∀ r ∈ Set.Ico 0 (n₁ : ℝ), HasDerivWithinAt (γ_n n₂)
        (activeField hkd α m η Y A (γ_n n₂ r)) (Set.Ici r) r := fun r hr ↦
      ((hγ_n_spec n₂).2 r ⟨hr.1, hr.2.le.trans (Nat.cast_le.mpr hle)⟩).hasDerivWithinAt
    have hdist := dist_le_of_trajectories_ODE_of_mem (s := fun _ ↦ Metric.closedBall 0 R)
      (fun _ _ ↦ hL) hc₁ hd₁ hmem₁ hc₂ hd₂ hmem₂
      (by rw [(hγ_n_spec n₁).1, (hγ_n_spec n₂).1, dist_self]) s hs
    rwa [zero_mul, dist_le_zero] at hdist
  let γ : ℝ → NNWeights d m := fun t ↦ if t ≤ 0 then W_start else γ_n (Nat.ceil t) t
  have hγ_eq : ∀ n : ℕ, ∀ s ∈ Set.Icc 0 (n : ℝ), γ s = γ_n n s := fun n s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [γ, (hγ_n_spec n).1]
    · simp only [γ, not_le.mpr hs_pos, ↓reduceIte]
      exact huniq (Nat.ceil_le.mpr hs.2) s ⟨hs.1, Nat.le_ceil s⟩
  have hγ_cont : ContinuousOn γ (Set.Ici 0) := fun t ht ↦ by
    let n : ℕ := Nat.floor t + 1
    have htn : t < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one t
    exact ContinuousWithinAt.congr_of_eventuallyEq
      (((hγ_n_spec n).2 t ⟨ht, htn.le⟩).continuousAt.continuousWithinAt)
      (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds htn)))
        fun s hs ↦ hγ_eq n s ⟨hs.1, hs.2.le⟩) (hγ_eq n t ⟨ht, htn.le⟩)
  have hγ_deriv : ∀ s > 0, HasDerivAt γ (activeField hkd α m η Y A (γ s)) s := fun s hs ↦ by
    let n : ℕ := Nat.floor s + 1
    have hsn : s < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one s
    rw [hγ_eq n s ⟨hs.le, hsn.le⟩]
    exact ((hγ_n_spec n).2 s ⟨hs.le, hsn.le⟩).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs hsn) fun r hr ↦ hγ_eq n r ⟨hr.1.le, hr.2.le⟩)
  refine ⟨γ, by simp [γ], hγ_cont, hγ_deriv, fun t ht ↦ ?_⟩
  let n : ℕ := Nat.ceil t; have htn : t ≤ (n : ℝ) := Nat.le_ceil t
  have hγ_Icc : ContinuousOn γ (Set.Icc 0 t) := hγ_cont.mono Set.Icc_subset_Ici_self
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_Icc
  obtain ⟨L, hL⟩ := lipschitzOnWith_activeField hkd α m η Y A
    ((norm_nonneg (γ 0)).trans (hR 0 ⟨le_rfl, ht⟩))
  have hint : IntervalIntegrable (fun s ↦ activeField hkd α m η Y A (γ s)) volume 0 t :=
    (hL.continuousOn.comp hγ_Icc fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR s hs).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun s hs ↦ ((hγ_n_spec n).2 s ⟨hs.1, hs.2.trans htn⟩).continuousAt.continuousWithinAt)
    (fun s hs ↦ by
      rw [hγ_eq n s ⟨hs.1.le, hs.2.le.trans htn⟩]
      exact (hγ_n_spec n).2 s ⟨hs.1.le, hs.2.le.trans htn⟩) hint
  rw [hftc, (hγ_n_spec n).1, hγ_eq n t ⟨ht, htn⟩]; abel

private lemma activeField_w0_coord_eq_zero {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ) (η : ℝ)
    (Y : EuclideanSpace ℝ (Fin k)) (A : Finset (Fin m × Fin k)) {i : Fin m} {j : Fin k}
    (hij : (i, j) ∉ A) (W : NNWeights d m) :
    (activeField hkd α m η Y A W).w0 i (Fin.castLE hkd j) = 0 := by
  simp only [activeField, NNWeights.smul_w0, PiLp.smul_apply, smul_eq_mul]
  have hsum_w0 : ∀ s : Finset (Fin k),
      (∑ j' ∈ s, (activeOutput hkd α m A W j' - Y j') •
        activeGradW hkd α m A j' W).w0 i (Fin.castLE hkd j) =
      ∑ j' ∈ s, ((activeOutput hkd α m A W j' - Y j') •
        activeGradW hkd α m A j' W).w0 i (Fin.castLE hkd j) := fun s ↦ by
    induction s using Finset.induction with | empty => simp | insert a s ha ih =>
      rw [Finset.sum_insert ha, NNWeights.add_w0, PiLp.add_apply, ih, Finset.sum_insert ha]
  rw [hsum_w0, Finset.sum_eq_zero, mul_zero]; intro j' _
  simp only [NNWeights.smul_w0, activeGradW, NNWeights.w0_mk, PiLp.smul_apply, smul_eq_mul,
    orthonormalInputs_apply]
  by_cases hjj' : j' = j
  · subst hjj'; simp [hij]
  · have hne : Fin.castLE hkd j' ≠ Fin.castLE hkd j := fun h ↦ hjj' (Fin.castLE_injective hkd h)
    simp [EuclideanSpace.single, hne]

private lemma activeField_eq_gradFlowVelocity {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ) (η : ℝ)
    (Y : EuclideanSpace ℝ (Fin k)) (A : Finset (Fin m × Fin k)) {W : NNWeights d m}
    (hpos : ∀ p ∈ A, 0 < W.w0 p.1 (Fin.castLE hkd p.2))
    (hnpos : ∀ p ∉ A, W.w0 p.1 (Fin.castLE hkd p.2) ≤ 0) :
    activeField hkd α m η Y A W = gradFlowVelocity α m η (orthonormalInputs hkd) Y W := by
  have hout : ∀ j : Fin k,
      activeOutput hkd α m A W j = rescaledNNOutput α m (orthonormalInputs hkd) W j := fun j ↦ by
    rw [activeOutput, rescaledNNOutput_apply]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [orthonormalInputs_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    by_cases hij : (i, j) ∈ A
    · simp only [hij, ↓reduceIte, relu_of_nonneg (hpos (i, j) hij).le]
    · simp only [hij, ↓reduceIte, relu_of_nonpos (hnpos (i, j) hij), mul_zero]
  have hgrad : ∀ j : Fin k,
      activeGradW hkd α m A j W = gradW α m (orthonormalInputs hkd j) W := fun j ↦ by
    refine NNWeights.ext (fun i ↦ ?_) (fun i ↦ ?_)
    · simp only [activeGradW, NNWeights.w0_mk, gradW_w0_eq, gradW_w0_apply,
        orthonormalInputs_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      by_cases hij : (i, j) ∈ A <;> [simp [hij, hpos (i, j) hij];
        simp [hij, not_lt.mpr (hnpos (i, j) hij)]]
    · simp only [activeGradW, NNWeights.w_mk, gradW_w_eq, gradW_w_apply,
        orthonormalInputs_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      by_cases hij : (i, j) ∈ A <;> [simp [hij, (hpos _ hij).le]; simp [hij, hnpos _ hij]]
  rw [activeField, gradFlowVelocity_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hout j, hgrad j]

private lemma exists_trajectory_of_card_le {d k : ℕ} (hkd : k ≤ d) (α : ℝ) (m : ℕ) {η : ℝ}
    (hη : 0 ≤ η) (Y : EuclideanSpace ℝ (Fin k)) :
    ∀ n : ℕ, ∀ W_start : NNWeights d m,
      (Finset.univ.filter fun p : Fin m × Fin k ↦
        0 < W_start.w0 p.1 (Fin.castLE hkd p.2)).card ≤ n →
      ∃ W : ℝ → NNWeights d m,
        IsGradientFlowTrajectory α m η (orthonormalInputs hkd) Y W_start W := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro W_start hcard
  set A := Finset.univ.filter fun p : Fin m × Fin k ↦ 0 < W_start.w0 p.1 (Fin.castLE hkd p.2)
  obtain ⟨γ, hγ0, hγ_cont, hγ_deriv, hγ_int⟩ := exists_global_active_ode hkd α m hη Y A W_start
  have hcont_coord : ∀ (i : Fin m) (j : Fin k),
      ContinuousOn (fun r ↦ (γ r).w0 i (Fin.castLE hkd j)) (Set.Ici 0) := fun i j ↦ by
    have heq : (fun r ↦ (γ r).w0 i (Fin.castLE hkd j)) =
        (EuclideanSpace.proj (Fin.castLE hkd j)) ∘ (NNWeights.w0CLM d m i) ∘ γ := by
      ext r; simp only [Function.comp_apply, PiLp.proj_apply, NNWeights.w0CLM_apply]
    rw [heq]; exact ((EuclideanSpace.proj (Fin.castLE hkd j)).continuous.comp
      (NNWeights.w0CLM d m i).continuous).comp_continuousOn hγ_cont
  have hnpos_out : ∀ p ∉ A, ∀ t ≥ 0, (γ t).w0 p.1 (Fin.castLE hkd p.2) ≤ 0 := by
    intro ⟨i, j⟩ hij t ht
    let φ : ℝ → ℝ := fun s ↦ (γ s).w0 i (Fin.castLE hkd j)
    have hφ_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt φ 0 s := fun s hs ↦ by
      have h1 : HasDerivAt (fun r ↦ (γ r).w0 i) ((activeField hkd α m η Y A (γ s)).w0 i) s := by
        simpa only [Function.comp_def, NNWeights.w0CLM_apply] using
          (NNWeights.w0CLM d m i).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s hs.1)
      have h2 : HasDerivAt φ ((activeField hkd α m η Y A (γ s)).w0 i (Fin.castLE hkd j)) s := by
        simpa only [Function.comp_def, PiLp.proj_apply] using
          (EuclideanSpace.proj (Fin.castLE hkd j)).hasFDerivAt.comp_hasDerivAt s h1
      rwa [activeField_w0_coord_eq_zero hkd α m η Y A hij (γ s)] at h2
    have heq : φ t = φ 0 := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rfl
      · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) ht_pos
          ((hcont_coord i j).mono Set.Icc_subset_Ici_self) fun s hs ↦ hφ_deriv s hs
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right
          (sub_ne_zero.mpr ht_pos.ne'))
    rw [show (γ t).w0 i (Fin.castLE hkd j) = φ t from rfl, heq,
      show φ 0 = W_start.w0 i (Fin.castLE hkd j) by simp [φ, hγ0]]
    exact le_of_not_gt (by simpa [A] using hij)
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ p ∈ A, (γ t).w0 p.1 (Fin.castLE hkd p.2) ≤ 0}
  by_cases hSne : S.Nonempty
  · have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
    have hS_closed : IsClosed S := by
      rw [show S = Set.Ici 0 ∩
          ⋃ p ∈ A, {t : ℝ | t ∈ Set.Ici 0 ∧ (γ t).w0 p.1 (Fin.castLE hkd p.2) ≤ 0} by
        ext t; simp [S]]
      exact isClosed_Ici.inter (A.finite_toSet.isClosed_biUnion fun p _ ↦
        (hcont_coord p.1 p.2).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
    generalize ht₁_def : sInf S = t₁
    have ht₁_mem : t₁ ∈ S := ht₁_def ▸ hS_closed.csInf_mem hSne hS_bdd
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h0 ↦ by
      obtain ⟨p, hpA, hp_le⟩ := ht₁_mem.2; rw [← h0, hγ0] at hp_le
      linarith [(Finset.mem_filter.mp hpA).2]
    have hpos_Ico : ∀ s ∈ Set.Ico 0 t₁, ∀ p ∈ A, 0 < (γ s).w0 p.1 (Fin.castLE hkd p.2) :=
      fun s hs p hpA ↦ by
        by_contra! hp_le; exact (ht₁_def ▸ csInf_le hS_bdd ⟨hs.1, p, hpA, hp_le⟩).not_gt hs.2
    let A' := Finset.univ.filter fun p : Fin m × Fin k ↦ 0 < (γ t₁).w0 p.1 (Fin.castLE hkd p.2)
    obtain ⟨p₀, hp₀A, hp₀_le⟩ := ht₁_mem.2
    have hA'_lt : A'.card < A.card := Finset.card_lt_card ⟨fun p hp ↦ by
        by_contra hnot; linarith [hnpos_out p hnot t₁ ht₁_mem.1, (Finset.mem_filter.mp hp).2],
      fun h ↦ by have := h hp₀A; simp only [A', Finset.mem_filter] at this; linarith⟩
    obtain ⟨W_tail, hW_tail⟩ := ih A'.card (lt_of_lt_of_le hA'_lt hcard) (γ t₁) le_rfl
    let W : ℝ → NNWeights d m := fun t ↦ if t ≤ t₁ then γ t else W_tail (t - t₁)
    refine ⟨W, ?_⟩; rw [isGradientFlowTrajectory_iff]
    refine ⟨by simp only [W, ht₁_pos.le, ↓reduceIte, hγ0], ?_, fun t ht ↦ ?_⟩
    · rw [(Set.Icc_union_Ici_eq_Ici ht₁_mem.1).symm]
      refine ContinuousOn.union_of_isClosed
        ((hγ_cont.mono Set.Icc_subset_Ici_self).congr fun t ht ↦ by simp [W, ht.2])
        ((hW_tail.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ sub_nonneg.mpr ht).congr fun t ht ↦ by
            dsimp only [Function.comp_def, Pi.sub_apply, id_eq]
            rcases eq_or_lt_of_le ht with rfl | hgt
            · simp only [W, le_rfl, ↓reduceIte, sub_self, hW_tail.zero]
            · simp only [W, not_le.mpr hgt, ↓reduceIte]) isClosed_Icc isClosed_Ici
    · have hIoc_eq : ∀ b : ℝ, 0 ≤ b → b ≤ t₁ →
          ∫ s in (0 : ℝ)..b, gradFlowVelocity α m η (orthonormalInputs hkd) Y (W s) =
            ∫ s in (0 : ℝ)..b, activeField hkd α m η Y A (γ s) := fun b hb0 hb ↦ by
        refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le hb0]
        filter_upwards [show ∀ᵐ s : ℝ, s ≠ b from by simp [ae_iff]] with s hsb hsIoc
        have hs_lt : s < t₁ := (lt_of_le_of_ne hsIoc.2 hsb).trans_le hb
        simp only [W, hs_lt.le, ↓reduceIte]
        exact (activeField_eq_gradFlowVelocity hkd α m η Y A
          (hpos_Ico s ⟨hsIoc.1.le, hs_lt⟩) (fun p hp ↦ hnpos_out p hp s hsIoc.1.le)).symm
      rcases le_or_gt t t₁ with hle | hgt
      · simp only [W, hle, ↓reduceIte]; rw [hIoc_eq t ht hle, hγ_int t ht]
      · have hint1 : IntervalIntegrable
            (fun s ↦ gradFlowVelocity α m η (orthonormalInputs hkd) Y (W s)) volume 0 t₁ :=
          intervalIntegrable_velocity_of_continuousOn α m η (orthonormalInputs hkd) Y ht₁_mem.1
            ((hγ_cont.mono Set.Icc_subset_Ici_self).congr fun s hs ↦ by simp [W, hs.2])
        have hint2 : IntervalIntegrable
            (fun s ↦ gradFlowVelocity α m η (orthonormalInputs hkd) Y (W s)) volume t₁ t :=
          intervalIntegrable_velocity_of_continuousOn α m η (orthonormalInputs hkd) Y hgt.le
            ((hW_tail.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
              fun s (hs : s ∈ Set.Icc t₁ t) ↦ sub_nonneg.mpr hs.1).congr fun s hs ↦ by
                dsimp only [Function.comp_def, Pi.sub_apply, id_eq]
                rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
                · simp only [W, le_rfl, ↓reduceIte, sub_self, hW_tail.zero]
                · simp only [W, not_le.mpr hs_gt, ↓reduceIte])
        have htail_int : ∫ s in t₁..t, gradFlowVelocity α m η (orthonormalInputs hkd) Y (W s) =
            W_tail (t - t₁) - γ t₁ := by
          have hcongr : ∫ s in t₁..t, gradFlowVelocity α m η (orthonormalInputs hkd) Y (W s) =
              ∫ s in t₁..t,
                gradFlowVelocity α m η (orthonormalInputs hkd) Y (W_tail (s - t₁)) := by
            refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le hgt.le]
            exact Eventually.of_forall fun s hs ↦ by simp only [W, not_le.mpr hs.1, ↓reduceIte]
          rw [hcongr, intervalIntegral.integral_comp_sub_right
            (fun u ↦ gradFlowVelocity α m η (orthonormalInputs hkd) Y (W_tail u)) t₁,
            sub_self, hW_tail.eq_integral (sub_nonneg.mpr hgt.le)]; abel
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        rw [hIoc_eq t₁ ht₁_mem.1 le_rfl, htail_int] at hadd
        simp only [W, not_le.mpr hgt, ↓reduceIte]
        calc W_tail (t - t₁) = γ t₁ + (W_tail (t - t₁) - γ t₁) := by abel
          _ = W_start + ((∫ s in (0 : ℝ)..t₁, activeField hkd α m η Y A (γ s)) +
                (W_tail (t - t₁) - γ t₁)) := by rw [hγ_int t₁ ht₁_mem.1]; abel
          _ = W_start + ∫ s in (0 : ℝ)..t,
                gradFlowVelocity α m η (orthonormalInputs hkd) Y (W s) := by rw [hadd]
  · refine ⟨γ, ?_⟩; rw [isGradientFlowTrajectory_iff]; refine ⟨hγ0, hγ_cont, fun t ht ↦ ?_⟩
    have hcongr : ∫ s in (0 : ℝ)..t, gradFlowVelocity α m η (orthonormalInputs hkd) Y (γ s) =
        ∫ s in (0 : ℝ)..t, activeField hkd α m η Y A (γ s) := by
      refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le ht]
      exact Eventually.of_forall fun s hs ↦ (activeField_eq_gradFlowVelocity hkd α m η Y A
        (fun p hpA ↦ by by_contra! hle; exact hSne ⟨s, hs.1.le, p, hpA, hle⟩)
        (fun p hp ↦ hnpos_out p hp s hs.1.le)).symm
    rw [hcongr, hγ_int t ht]

/-- **Intended-domain global trajectory existence**: for any orthonormal coordinate inputs
`orthonormalInputs hkd` (`k ≤ d`), any targets `Y`, any `α : ℝ`, any width `m : ℕ`, any
learning rate `η ≥ 0`, and any initial weights `W0`, there exists a global gradient-flow
trajectory `W : ℝ → NNWeights d m` starting at `W0`. -/
theorem exists_isGradientFlowTrajectory_orthonormal {d k : ℕ} (hkd : k ≤ d)
    (α : ℝ) (m : ℕ) {η : ℝ} (hη : 0 ≤ η) (Y : EuclideanSpace ℝ (Fin k)) (W0 : NNWeights d m) :
    ∃ W : ℝ → NNWeights d m, IsGradientFlowTrajectory α m η (orthonormalInputs hkd) Y W0 W :=
  exists_trajectory_of_card_le hkd α m hη Y (m * k) W0
    ((Finset.card_filter_le _ _).trans (by simp))

end Papers.arxiv_2206_08065
