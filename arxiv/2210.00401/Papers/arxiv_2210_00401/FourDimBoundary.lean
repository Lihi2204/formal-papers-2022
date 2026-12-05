module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rim Adenane, Eric Avila-Vales, Florin
   Avram, Andrei Halanay, Angel G. C. Pérez, "On a three-dimensional and two four-dimensional
   oncolytic viro-therapy models", arXiv:2210.00401, https://arxiv.org/abs/2210.00401, DOI:
   https://doi.org/10.1007/s40590-023-00534-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2210_00401.Defs
public import Papers.arxiv_2210_00401.FourDimBoundedness

import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Analysis.ODE.SpectralInstability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Four-Dimensional Boundary Equilibrium Stability for `arxiv:2210.00401`

Formalization of boundary equilibrium stability and instability (`E_0`, `E_K`, `E_*`,
`bd.tex:53-186`) for Adenane–Avila-Vales–Avram–Halanay–Pérez (`arXiv:2210.00401`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `E_0` saddle analysis: `viroJacobian_viroE0_charpoly`, `viroE0_saddle_eigenvalues`,
  `not_isLyapunovStable_viroE0`, `isLocalUnstableOn_viroE0_viroDomain_one`,
  `isLocalUnstableOn_viroE0_viroDomain0Repaired`.
- `E_K` stability/instability (`eps = 0, 1`):
  `isLocalUnstableOn_viroEK_viroDomain_one_of_one_lt_R0`,
  `isLocallyAsymptoticallyStable_viroEK_epsZero`, `not_isLyapunovStable_viroEK_epsOne_univ`,
  `isLocalLyapunovStableOn_viroEK_epsOne_nonnegOrthant4`,
  `tendsto_xyz_viroEK_epsOne_nonnegOrthant4`.
- `E_*` instability (`eps = 1`, `eps = 0` with `y_* > y_e`):
  `isLocalUnstableOn_viroEStar_viroDomain_one`,
  `isLocalUnstableOn_viroEStar_viroDomain0Repaired_of_ye_lt`,
  `viroEStar_epsZero_stable_counterexample`.

## Formalization notes

- **Label swap and restricted domain for `E_K` (`bd.tex:88-97`, `eps = 1`)**: `bd.tex:90-92` swaps
  `eps = 0` and `eps = 1` labels, and local stability for `eps = 1, R_0 < 1` fails on
  unconstrained `ℝ^4` (`not_isLyapunovStable_viroEK_epsOne_univ`) while holding on
  `nonnegOrthant4` (`isLocalLyapunovStableOn_viroEK_epsOne_nonnegOrthant4`,
  `tendsto_xyz_viroEK_epsOne_nonnegOrthant4`).
- **Additional hypothesis for `E_*` instability (`bd.tex:146`)**: the theorem omits `eps = 1`;
  for `eps = 0` at the `BiifT17` parameters with `b = 3`, `1 < R_0` yet `E_*` is locally
  asymptotically stable (`viroEStar_epsZero_stable_counterexample`).
-/

public section

open Filter Matrix Metric Polynomial Set Topology
open scoped NNReal

namespace Papers.arxiv_2210_00401

private lemma fin4_eq_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma nonneg_vec4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : ∀ i : Fin 4, 0 ≤ ![a, b, c, d] i := by
  intro i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exacts [ha, hb, hc, hd]

private lemma hasDerivWithinAt_coord {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Ω : Set (Fin n → ℝ)} {u : ℝ → Fin n → ℝ} {T : ℝ}
    (hu : ODE.IsLocalForwardODESol f Ω (u 0) T u) (i : Fin n) {s : ℝ} (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (fun t ↦ u t i) (f (u s) i) (Ici s) s :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    |>.comp_hasDerivWithinAt s (hu.hasDerivWithinAt_Ici hs)

/-! ### 4. Stability Analysis of `E_0` (`bd.tex:53-63`) -/

private lemma viroJacobian_viroE0_3_3
    (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps viroE0 3 3 =
      if eps = 0 then -c else 0 := by
  rw [viroJacobian_3_3, viroE0_apply_one, viroE0_apply_three]
  cases eps with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_zero, mul_one, zero_sub, ↓reduceIte]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero]

theorem viroJacobian_viroE0_charpoly
    (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ) :
    (viroJacobian lam K beta rho betaY gamma b delta betaV c eps viroE0).charpoly =
      (X - C lam) * (X + C gamma) * (X + C delta) *
        (X - C (if eps = 0 then -c else 0)) := by
  have h33 := viroJacobian_viroE0_3_3 lam K beta rho betaY gamma b delta betaV c eps
  rw [Matrix.charpoly_fin_four, Matrix.trace_fin_four, Matrix.principalMinorSum_two_fin_four,
    Matrix.principalMinorSum_three_fin_four, Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [viroJacobian_0_0, viroJacobian_0_1, viroJacobian_0_2, viroJacobian_0_3,
    viroJacobian_1_0, viroJacobian_1_1, viroJacobian_1_2, viroJacobian_1_3,
    viroJacobian_2_0, viroJacobian_2_1, viroJacobian_2_2, viroJacobian_2_3,
    viroJacobian_3_0, viroJacobian_3_1, viroJacobian_3_2,
    viroE0_apply_zero, viroE0_apply_one, viroE0_apply_two, viroE0_apply_three,
    mul_zero, zero_mul, add_zero, sub_zero, zero_div] at h33 ⊢
  rw [h33]; simp only [map_add, map_sub, map_mul, map_neg, map_zero]; ring

private lemma viroJacobian_viroE0_mulVec_e0
    (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps viroE0 *ᵥ ![1, 0, 0, 0] =
      lam • ![1, 0, 0, 0] := by
  ext i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      viroJacobian_0_0, viroJacobian_0_1, viroJacobian_0_2, viroJacobian_0_3,
      viroJacobian_1_0, viroJacobian_1_1, viroJacobian_1_2, viroJacobian_1_3,
      viroJacobian_2_0, viroJacobian_2_1, viroJacobian_2_2, viroJacobian_2_3,
      viroJacobian_3_0, viroJacobian_3_1, viroJacobian_3_2, viroJacobian_3_3,
      viroE0_apply_zero, viroE0_apply_one, viroE0_apply_two, viroE0_apply_three,
      mul_zero, zero_div, add_zero, sub_zero, mul_one]

theorem viroE0_saddle_eigenvalues
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hlam : 0 < lam) (hgamma : 0 < gamma) (hdelta : 0 < delta) :
    let J := viroJacobian lam K beta rho betaY gamma b delta betaV c eps (viroE0)
    let e0 : Fin 4 → ℝ := ![1, 0, 0, 0]
    0 < lam ∧ -gamma < 0 ∧ -delta < 0 ∧ J *ᵥ e0 = lam • e0 ∧
      aeval (lam : ℂ) J.charpoly = 0 ∧ aeval ((-gamma : ℝ) : ℂ) J.charpoly = 0 ∧
      aeval ((-delta : ℝ) : ℂ) J.charpoly = 0 ∧
      aeval (((if eps = 0 then -c else 0 : ℝ) : ℂ)) J.charpoly = 0 := by
  have hchar := viroJacobian_viroE0_charpoly lam K beta rho betaY gamma b delta betaV c eps
  refine ⟨hlam, neg_lt_zero.mpr hgamma, neg_lt_zero.mpr hdelta,
    viroJacobian_viroE0_mulVec_e0 lam K beta rho betaY gamma b delta betaV c eps,
    by rw [hchar]; simp, by rw [hchar]; simp, by rw [hchar]; simp, by rw [hchar]; simp⟩

theorem not_isLyapunovStable_viroE0
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ} (hlam : 0 < lam) :
    ¬ ODE.IsLyapunovStable (viroField lam K beta rho betaY gamma b delta betaV c eps) viroE0 :=
  ODE.not_isLyapunovStable_of_contDiffAt_matrix_mulVec_pos
    (viroField_viroE0 lam K beta rho betaY gamma b delta betaV c eps)
    (contDiff_one_viroField lam K beta rho betaY gamma b delta betaV c eps).contDiffAt
    (hasFDerivAt_viroField lam K beta rho betaY gamma b delta betaV c eps (viroE0))
    ⟨lam, ![1, 0, 0, 0], hlam, fun h ↦ by simpa using congrFun h 0,
      viroJacobian_viroE0_mulVec_e0 lam K beta rho betaY gamma b delta betaV c eps⟩

private lemma viroE0_mem_nonnegOrthant4 : viroE0 ∈ nonnegOrthant4 :=
  mem_nonnegOrthant4_iff.mpr fun i ↦ by
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> simp

private lemma seed_e0_norm {r δ : ℝ} (hr0 : 0 < r) (hrδ : r < δ) :
    ‖![r, 0, 0, 0] - viroE0‖ < δ := by
  refine (pi_norm_lt_iff (hr0.trans hrδ)).mpr fun i ↦ ?_
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp [Real.norm_eq_abs, abs_of_pos hr0, hrδ, hr0.trans hrδ]

theorem isLocalUnstableOn_viroE0_of_inv
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) {S : Set (Fin 4 → ℝ)}
    (hS_sub : S ⊆ nonnegOrthant4) (hS_zero : viroE0 ∈ S)
    (hS_inv : ∀ T ≥ 0, ∀ x : ℝ → Fin 4 → ℝ,
      ODE.IsLocalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
        univ (x 0) T x → x 0 ∈ S → ∀ t ∈ Icc 0 T, x t ∈ S)
    (hseed : ∀ δ > 0, ∃ y₀ ∈ S, ‖y₀ - viroE0‖ < δ ∧ 0 < y₀ 0) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c eps) S
      viroE0 := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (0 : Fin 4)
  refine isLocalUnstableOn_of_linear_growth_invariant
    (contDiff_one_viroField lam K beta rho betaY gamma b delta betaV c eps) hS_inv hS_zero
    (viroField_viroE0 lam K beta rho betaY gamma b delta betaV c eps) L
    (lt_min (by positivity) (by positivity) : 0 < min (K / 4) (lam / (4 * (beta + 1))))
    (by positivity : 0 < lam / 4) (fun u huS hu ↦ ?_) (fun δ hδ ↦ by simpa [L] using hseed δ hδ)
  have hunn := mem_nonnegOrthant4_iff.mp (hS_sub huS)
  have hpi : ∀ i : Fin 4, |u i| < min (K / 4) (lam / (4 * (beta + 1))) := fun i ↦ by
    have h0 := (norm_le_pi_norm (u - viroE0) i).trans_lt hu
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
      simpa only [Pi.sub_apply, viroE0_apply_zero, viroE0_apply_one, viroE0_apply_two,
        viroE0_apply_three, sub_zero, Real.norm_eq_abs] using h0
  have h01 : (u 0 + u 1) / K ≤ 1 / 2 := by
    have hlt : u 0 + u 1 ≤ K / 2 := by
      linarith [(abs_lt.mp (hpi 0)).2, (abs_lt.mp (hpi 1)).2,
        min_le_left (K / 4) (lam / (4 * (beta + 1)))]
    rw [div_le_div_iff₀ hK two_pos]; linarith
  have hbv : beta * u 2 ≤ lam / 4 := by
    have hu2 : u 2 ≤ lam / (4 * (beta + 1)) := (abs_lt.mp (hpi 2)).2.le.trans (min_le_right _ _)
    have hbp : 0 < beta + 1 := by positivity
    calc beta * u 2 ≤ beta * (lam / (4 * (beta + 1))) := mul_le_mul_of_nonneg_left hu2 hbeta
      _ ≤ (beta + 1) * (lam / (4 * (beta + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = lam / 4 := by field_simp [hbp.ne']
  have hlu : 0 ≤ lam * u 0 := mul_nonneg hlam.le (hunn 0)
  have h1 : lam / 2 * u 0 ≤ lam * u 0 * (1 - (u 0 + u 1) / K) := by nlinarith
  have h2 : beta * u 0 * u 2 ≤ lam / 4 * u 0 := by nlinarith [hbv, hunn 0]
  simp only [L, ContinuousLinearMap.proj_apply, viroE0_apply_zero, sub_zero, viroField_apply_zero]
  linarith

theorem isLocalUnstableOn_viroE0_nonnegOrthant4
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c eps)
      nonnegOrthant4 viroE0 :=
  isLocalUnstableOn_viroE0_of_inv hlam hK hbeta Subset.rfl viroE0_mem_nonnegOrthant4
    (fun _ _ _ hu hu0 t ht ↦ nonnegOrthant4_local_positivelyInvariant hbeta hgamma hb hu hu0 t ht)
    fun δ hδ ↦ ⟨![δ / 2, 0, 0, 0],
      mem_nonnegOrthant4_iff.mpr (nonneg_vec4 (half_pos hδ).le le_rfl le_rfl le_rfl),
      seed_e0_norm (half_pos hδ) (half_lt_self hδ), by simp [hδ]⟩

theorem isLocalUnstableOn_viroE0_viroDomain_one
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c 1)
      (viroDomain beta rho betaY gamma b delta K c 1) viroE0 := by
  refine isLocalUnstableOn_viroE0_of_inv hlam hK hbeta viroDomain_subset_nonnegOrthant4
    (mem_viroDomain_iff.mpr ⟨mem_nonnegOrthant4_iff.mp viroE0_mem_nonnegOrthant4,
      by simp only [viroE0_apply_zero, viroE0_apply_one, add_zero, hK.le],
      by simp only [viroE0_apply_two]; positivity,
      by simp only [viroE0_apply_three, viroZeta_one]; positivity⟩)
    (fun _ _ _ hu hu0 t ht ↦ viroDomain_one_local_positivelyInvariant hlam.le hK hbeta hrho
      hbetaY hgamma.le hb hdelta hbetaV hc hu hu0 t ht) fun δ hδ ↦ ?_
  let r : ℝ := min (δ / 2) K; have hr : 0 < r := lt_min (half_pos hδ) hK
  refine ⟨![r, 0, 0, 0], mem_viroDomain_iff.mpr
      ⟨nonneg_vec4 hr.le le_rfl le_rfl le_rfl,
       by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, min_le_right, r],
       by simp only [Matrix.cons_val]; positivity,
       by simp only [Matrix.cons_val, viroZeta_one]; positivity⟩,
    seed_e0_norm hr ((min_le_left _ _).trans_lt (half_lt_self hδ)), by simp [hr]⟩

theorem isLocalUnstableOn_viroE0_viroDomain0Repaired
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 < rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c 0)
      (viroDomain0Repaired beta rho gamma b delta K c) viroE0 := by
  have hσ : 0 < min gamma c := lt_min hgamma hc
  refine isLocalUnstableOn_viroE0_of_inv hlam hK hbeta viroDomain0Repaired_subset_nonnegOrthant4
    (mem_viroDomain0Repaired_iff.mpr ⟨mem_nonnegOrthant4_iff.mp viroE0_mem_nonnegOrthant4,
      by simp only [viroE0_apply_zero, viroE0_apply_one, add_zero, hK.le],
      by simp only [viroE0_apply_two]; positivity,
      by simp only [viroE0_apply_one, viroE0_apply_three, zero_div, add_zero]; positivity⟩)
    (fun _ _ _ hu hu0 t ht ↦ viroDomain0Repaired_local_positivelyInvariant hlam.le hK hbeta hrho
      hbetaY hgamma hb hdelta hbetaV hc hu hu0 t ht) fun δ hδ ↦ ?_
  let r : ℝ := min (δ / 2) K; have hr : 0 < r := lt_min (half_pos hδ) hK
  refine ⟨![r, 0, 0, 0], mem_viroDomain0Repaired_iff.mpr
      ⟨nonneg_vec4 hr.le le_rfl le_rfl le_rfl,
       by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, min_le_right, r],
       by simp only [Matrix.cons_val]; positivity,
       by simp only [Matrix.cons_val_one, Matrix.cons_val, zero_div, add_zero]; positivity⟩,
    seed_e0_norm hr ((min_le_left _ _).trans_lt (half_lt_self hδ)), by simp [hr]⟩


/-! ### 5. Stability Analysis of `E_K` (`bd.tex:88-134`) -/

/-- Top-left/bottom-right `2×2` infected block `(y, v)` of the Jacobian at `E_K`. -/
def viroEKBlock2 (beta gamma b delta K : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-gamma, beta * K; b * gamma, -(beta * K + delta)]

theorem viroEKBlock2_charpoly (beta gamma b delta K : ℝ) :
    (viroEKBlock2 beta gamma b delta K).charpoly =
      X ^ 2 + C (gamma + beta * K + delta) * X +
        C (gamma * (beta * K + delta) - b * gamma * beta * K) := by
  change (Matrix.charmatrix (viroEKBlock2 beta gamma b delta K)).det = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    viroEKBlock2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, map_sub, map_mul, map_neg]
  ring

theorem viroEKBlock2_det_eq_R0 {beta gamma b delta K : ℝ} (hden : beta * K + delta ≠ 0) :
    (viroEKBlock2 beta gamma b delta K).det =
      gamma * (beta * K + delta) * (1 - basicReprNumber K beta b delta) := by
  rw [Matrix.det_fin_two, viroEKBlock2, basicReprNumber_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hden]

theorem viroJacobian_viroEK_charpoly
    {lam K beta rho betaY gamma b delta betaV c : ℝ} (eps : ℕ) (hK : K ≠ 0) :
    (viroJacobian lam K beta rho betaY gamma b delta betaV c eps (viroEK K)).charpoly =
      (X + C lam) * (X - C (if eps = 0 then -c else 0)) *
        (viroEKBlock2 beta gamma b delta K).charpoly := by
  have h33 : viroJacobian lam K beta rho betaY gamma b delta betaV c eps (viroEK K) 3 3 =
      if eps = 0 then -c else 0 := by
    rw [viroJacobian_3_3, viroEK_apply_one, viroEK_apply_three]
    cases eps with
    | zero => simp
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  have h00 : lam - lam * (2 * K + 0) / K - beta * 0 = -lam := by field_simp [hK]; ring
  rw [Matrix.charpoly_fin_four, Matrix.trace_fin_four, Matrix.principalMinorSum_two_fin_four,
    Matrix.principalMinorSum_three_fin_four, Matrix.det_fin_four_quartic_routh_hurwitz,
    viroEKBlock2_charpoly]
  simp only [viroJacobian_0_0, viroJacobian_0_1, viroJacobian_0_2, viroJacobian_0_3,
    viroJacobian_1_0, viroJacobian_1_1, viroJacobian_1_2, viroJacobian_1_3,
    viroJacobian_2_0, viroJacobian_2_1, viroJacobian_2_2, viroJacobian_2_3,
    viroJacobian_3_0, viroJacobian_3_1, viroJacobian_3_2,
    viroEK_apply_zero, viroEK_apply_one, viroEK_apply_two, viroEK_apply_three] at h33 ⊢
  rw [h33, h00]
  simp only [mul_zero, zero_mul, add_zero, sub_zero, map_add, map_sub, map_mul, map_neg]
  ring

private lemma viroEK_pos_eig {K beta gamma b delta : ℝ}
    (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ∃ mu : ℝ, 0 < mu ∧
      mu ^ 2 + (gamma + beta * K + delta) * mu +
        (gamma * (beta * K + delta) - b * gamma * beta * K) = 0 := by
  let tr2 := gamma + beta * K + delta
  let d2 := gamma * (beta * K + delta) - b * gamma * beta * K
  have hd2_neg : d2 < 0 := by
    have h1 : d2 = (viroEKBlock2 beta gamma b delta K).det := by
      rw [Matrix.det_fin_two]; simp [viroEKBlock2, d2]; ring
    rw [h1, viroEKBlock2_det_eq_R0 (by positivity)]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hR0)
  have htr2_pos : 0 < tr2 := by positivity
  have hsqrt_gt : tr2 < Real.sqrt (tr2 ^ 2 - 4 * d2) :=
    (Real.lt_sqrt htr2_pos.le).mpr (by linarith)
  let mu := (-tr2 + Real.sqrt (tr2 ^ 2 - 4 * d2)) / 2
  refine ⟨mu, by dsimp only [mu]; linarith, ?_⟩
  have hsq : Real.sqrt (tr2 ^ 2 - 4 * d2) ^ 2 = tr2 ^ 2 - 4 * d2 :=
    Real.sq_sqrt (by linarith [sq_nonneg tr2])
  have hquad : (2 * mu + tr2) ^ 2 = tr2 ^ 2 - 4 * d2 := by
    rw [show 2 * mu + tr2 = Real.sqrt (tr2 ^ 2 - 4 * d2) by dsimp only [mu]; ring, hsq]
  linarith

theorem isLocalUnstableOn_viroEK_of_inv
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hK : 0 < K) (hbeta : 0 < beta) (hbetaY : 0 ≤ betaY) (hgamma : 0 < gamma)
    (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hR0 : 1 < basicReprNumber K beta b delta)
    {S : Set (Fin 4 → ℝ)} (hS_sub : S ⊆ nonnegOrthant4) (hS_EK : viroEK K ∈ S)
    (hS_inv : ∀ T ≥ 0, ∀ x : ℝ → Fin 4 → ℝ,
      ODE.IsLocalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
        univ (x 0) T x → x 0 ∈ S → ∀ t ∈ Icc 0 T, x t ∈ S)
    (hseed : ∀ δ > 0, ∃ y₀ ∈ S, ‖y₀ - viroEK K‖ < δ ∧ 0 < y₀ 1) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c eps) S
      (viroEK K) := by
  obtain ⟨mu, hmu, hquad⟩ := viroEK_pos_eig hK hbeta hgamma hdelta hR0
  let w₁ : ℝ := mu + beta * K + delta; let w₂ : ℝ := beta * K
  have hw₁ : 0 < w₁ := by positivity
  have hw₂ : 0 < w₂ := by positivity
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    w₁ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 +
    w₂ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2
  let C : ℝ := |w₁ - w₂| * beta + w₁ * betaY + w₂ * betaV
  let ε : ℝ := (mu / 2 * min w₁ w₂) / (C + 1)
  refine isLocalUnstableOn_of_linear_growth_invariant
    (contDiff_one_viroField lam K beta rho betaY gamma b delta betaV c eps) hS_inv hS_EK
    (viroField_viroEK eps hK.ne') L (by positivity : 0 < ε) (half_pos hmu)
    (fun u huS hu ↦ ?_) fun δ hδ ↦ ?_
  · have hunn := mem_nonnegOrthant4_iff.mp (hS_sub huS)
    have hu1 := hunn 1; have hu2 := hunn 2
    have hrel : (mu + gamma) * w₁ = b * gamma * w₂ := by dsimp only [w₁, w₂]; linarith
    have hid : L (viroField lam K beta rho betaY gamma b delta betaV c eps u) - mu * L u =
        (w₁ - w₂) * beta * (u 0 - K) * u 2 - w₁ * betaY * u 1 * u 3 -
          w₂ * betaV * u 2 * u 3 := by
      simp only [L, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        viroField_apply_one, viroField_apply_two]
      have h3 : (w₁ - w₂) * beta * K * u 2 = (mu + delta) * beta * K * u 2 := by
        dsimp only [w₁, w₂]; ring
      linear_combination (-(u 1)) * hrel + h3
    have hx_bd : |u 0 - K| ≤ ε := by
      simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u - viroEK K) 0).trans_lt hu).le
    have hz_bd : |u 3| ≤ ε := by
      simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (u - viroEK K) 3).trans_lt hu).le
    have herr : |(w₁ - w₂) * beta * (u 0 - K) * u 2 - w₁ * betaY * u 1 * u 3 -
        w₂ * betaV * u 2 * u 3| ≤ C * ε * (u 1 + u 2) := by
      have ht1 : |(w₁ - w₂) * beta * (u 0 - K) * u 2| ≤ |w₁ - w₂| * beta * ε * u 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hbeta.le, abs_of_nonneg hu2]; gcongr
      have ht2 : |w₁ * betaY * u 1 * u 3| ≤ w₁ * betaY * ε * u 1 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw₁.le, abs_of_nonneg hbetaY,
          abs_of_nonneg hu1]
        calc w₁ * betaY * u 1 * |u 3| ≤ w₁ * betaY * u 1 * ε := by gcongr
          _ = w₁ * betaY * ε * u 1 := by ring
      have ht3 : |w₂ * betaV * u 2 * u 3| ≤ w₂ * betaV * ε * u 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw₂.le, abs_of_nonneg hbetaV,
          abs_of_nonneg hu2]
        calc w₂ * betaV * u 2 * |u 3| ≤ w₂ * betaV * u 2 * ε := by gcongr
          _ = w₂ * betaV * ε * u 2 := by ring
      have hC13 : |w₁ - w₂| * beta + w₂ * betaV ≤ C := by
        dsimp only [C]; linarith [mul_nonneg hw₁.le hbetaY]
      have hC2 : w₁ * betaY ≤ C := by
        dsimp only [C]
        linarith [mul_nonneg (abs_nonneg (w₁ - w₂)) hbeta.le, mul_nonneg hw₂.le hbetaV]
      calc |(w₁ - w₂) * beta * (u 0 - K) * u 2 - w₁ * betaY * u 1 * u 3 -
              w₂ * betaV * u 2 * u 3|
          ≤ |(w₁ - w₂) * beta * (u 0 - K) * u 2 - w₁ * betaY * u 1 * u 3| +
              |w₂ * betaV * u 2 * u 3| := abs_sub _ _
        _ ≤ |(w₁ - w₂) * beta * (u 0 - K) * u 2| + |w₁ * betaY * u 1 * u 3| +
              |w₂ * betaV * u 2 * u 3| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ (w₁ * betaY) * (ε * u 1) + (|w₁ - w₂| * beta + w₂ * betaV) * (ε * u 2) := by
            linarith
        _ ≤ C * (ε * u 1) + C * (ε * u 2) := by gcongr
        _ = C * ε * (u 1 + u 2) := by ring
    have hCε : C * ε ≤ mu / 2 * min w₁ w₂ := by
      calc C * ε = (C / (C + 1)) * (mu / 2 * min w₁ w₂) := by dsimp only [ε]; ring
        _ ≤ 1 * (mu / 2 * min w₁ w₂) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
              (by positivity)
        _ = mu / 2 * min w₁ w₂ := one_mul _
    have hmin : min w₁ w₂ * (u 1 + u 2) ≤ w₁ * u 1 + w₂ * u 2 := by
      linarith [mul_le_mul_of_nonneg_right (min_le_left w₁ w₂) hu1,
        mul_le_mul_of_nonneg_right (min_le_right w₁ w₂) hu2]
    have hLu : L u = w₁ * u 1 + w₂ * u 2 := by simp [L]
    have h1 := (neg_le_abs _).trans herr
    have h2 : C * ε * (u 1 + u 2) ≤ mu / 2 * min w₁ w₂ * (u 1 + u 2) :=
      mul_le_mul_of_nonneg_right hCε (add_nonneg hu1 hu2)
    have h3 : mu / 2 * min w₁ w₂ * (u 1 + u 2) ≤ mu / 2 * L u := by
      rw [hLu, mul_assoc]; exact mul_le_mul_of_nonneg_left hmin (half_pos hmu).le
    have hLEK : L (viroEK K) = 0 := by simp [L]
    rw [hLEK, sub_zero]; linarith
  · obtain ⟨y₀, hy₀S, hy₀_ball, hy₀1⟩ := hseed δ hδ
    have hy0_nn := mem_nonnegOrthant4_iff.mp (hS_sub hy₀S)
    refine ⟨y₀, hy₀S, hy₀_ball, ?_⟩
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      viroEK_apply_one, viroEK_apply_two, mul_zero, add_zero]
    nlinarith [hy0_nn 2]

private lemma viroEK_nonneg {K : ℝ} (hK : 0 ≤ K) : ∀ i : Fin 4, 0 ≤ viroEK K i := fun i ↦ by
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp only [viroEK_apply_zero, viroEK_apply_one, viroEK_apply_two, viroEK_apply_three]
  exacts [hK, le_rfl, le_rfl, le_rfl]

private lemma seed_ek_norm {K r δ : ℝ} (hr0 : 0 < r) (hrδ : r < δ) :
    ‖![K - r, r, 0, 0] - viroEK K‖ < δ := by
  refine (pi_norm_lt_iff (hr0.trans hrδ)).mpr fun i ↦ ?_
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp [Real.norm_eq_abs, abs_of_pos hr0, hrδ, hr0.trans hrδ]

theorem isLocalUnstableOn_viroEK_nonnegOrthant4_of_one_lt_R0
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hK : 0 < K) (hbeta : 0 < beta) (hbetaY : 0 ≤ betaY) (hgamma : 0 < gamma)
    (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c eps)
      nonnegOrthant4 (viroEK K) := by
  refine isLocalUnstableOn_viroEK_of_inv hK hbeta hbetaY hgamma hdelta hbetaV hR0 Subset.rfl
    (mem_nonnegOrthant4_iff.mpr (viroEK_nonneg hK.le))
    (fun _ _ _ hu hu0 t ht ↦ nonnegOrthant4_local_positivelyInvariant hbeta.le hgamma.le hb hu
      hu0 t ht) fun δ hδ ↦ ?_
  let r : ℝ := min (δ / 2) (K / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hK)
  have hrK : r ≤ K := (min_le_right _ _).trans (half_le_self hK.le)
  refine ⟨![K - r, r, 0, 0], mem_nonnegOrthant4_iff.mpr (nonneg_vec4 (sub_nonneg.mpr hrK)
      hr.le le_rfl le_rfl),
    seed_ek_norm hr ((min_le_left _ _).trans_lt (half_lt_self hδ)), by simp [hr]⟩

theorem isLocalUnstableOn_viroEK_viroDomain_one_of_one_lt_R0
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c 1)
      (viroDomain beta rho betaY gamma b delta K c 1) (viroEK K) := by
  refine isLocalUnstableOn_viroEK_of_inv hK hbeta hbetaY hgamma hdelta hbetaV hR0
    viroDomain_subset_nonnegOrthant4
    (mem_viroDomain_iff.mpr ⟨viroEK_nonneg hK.le,
      by simp only [viroEK_apply_zero, viroEK_apply_one, add_zero, le_rfl],
      by simp only [viroEK_apply_two]; positivity,
      by simp only [viroEK_apply_three, viroZeta_one]; positivity⟩)
    (fun _ _ _ hu hu0 t ht ↦ viroDomain_one_local_positivelyInvariant hlam hK hbeta.le hrho
      hbetaY hgamma.le hb hdelta hbetaV hc hu hu0 t ht) fun δ hδ ↦ ?_
  let r : ℝ := min (δ / 2) (K / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hK)
  have hrK : r ≤ K := (min_le_right _ _).trans (half_le_self hK.le)
  refine ⟨![K - r, r, 0, 0], mem_viroDomain_iff.mpr
      ⟨nonneg_vec4 (sub_nonneg.mpr hrK) hr.le le_rfl le_rfl,
      by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel, le_rfl],
      by simp only [Matrix.cons_val]; positivity,
      by simp only [Matrix.cons_val, viroZeta_one]; positivity⟩,
    seed_ek_norm hr ((min_le_left _ _).trans_lt (half_lt_self hδ)), by simp [hr]⟩

theorem isLocalUnstableOn_viroEK_viroDomain0Repaired_of_one_lt_R0
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 < b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c 0)
      (viroDomain0Repaired beta rho gamma b delta K c) (viroEK K) := by
  have hσ : 0 < min gamma c := lt_min hgamma hc
  refine isLocalUnstableOn_viroEK_of_inv hK hbeta hbetaY hgamma hdelta hbetaV hR0
    viroDomain0Repaired_subset_nonnegOrthant4
    (mem_viroDomain0Repaired_iff.mpr ⟨viroEK_nonneg hK.le,
      by simp only [viroEK_apply_zero, viroEK_apply_one, add_zero, le_rfl],
      by simp only [viroEK_apply_two]; positivity,
      by simp only [viroEK_apply_one, viroEK_apply_three, zero_div, add_zero]; positivity⟩)
    (fun _ _ _ hu hu0 t ht ↦ viroDomain0Repaired_local_positivelyInvariant hlam hK hbeta.le hrho
      hbetaY hgamma hb.le hdelta hbetaV hc hu hu0 t ht) fun δ hδ ↦ ?_
  let B : ℝ := beta * b * gamma * K ^ 2 / (delta * min gamma c)
  have hB : 0 < B := by positivity
  let r : ℝ := min (δ / 2) (min (K / 2) B)
  have hr : 0 < r := lt_min (half_pos hδ) (lt_min (half_pos hK) hB)
  have hrK : r ≤ K := (min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hK.le))
  refine ⟨![K - r, r, 0, 0], mem_viroDomain0Repaired_iff.mpr
      ⟨nonneg_vec4 (sub_nonneg.mpr hrK) hr.le le_rfl le_rfl,
      by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel, le_rfl],
      by simp only [Matrix.cons_val]; positivity,
      by simp only [Matrix.cons_val_one, Matrix.cons_val, zero_div, add_zero]
         exact (min_le_right _ _).trans (min_le_right _ _)⟩,
    seed_ek_norm hr ((min_le_left _ _).trans_lt (half_lt_self hδ)), by simp [hr]⟩

theorem not_isLyapunovStable_viroEK_of_one_lt_R0
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ¬ ODE.IsLyapunovStable (viroField lam K beta rho betaY gamma b delta betaV c eps)
      (viroEK K) := by
  obtain ⟨mu, hmu, hquad⟩ := viroEK_pos_eig hK hbeta hgamma hdelta hR0
  refine ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_eigenvalue
    (viroField_viroEK eps hK.ne')
    (contDiff_one_viroField lam K beta rho betaY gamma b delta betaV c eps).contDiffAt
    (hasFDerivAt_viroField lam K beta rho betaY gamma b delta betaV c eps (viroEK K))
    ⟨mu, hmu, ?_⟩
  rw [viroJacobian_viroEK_charpoly eps hK.ne', viroEKBlock2_charpoly]
  simp only [map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
  have hC : (mu : ℂ) ^ 2 + ((gamma : ℂ) + (beta : ℂ) * (K : ℂ) + (delta : ℂ)) * (mu : ℂ) +
      ((gamma : ℂ) * ((beta : ℂ) * (K : ℂ) + (delta : ℂ)) -
        (b : ℂ) * (gamma : ℂ) * (beta : ℂ) * (K : ℂ)) = 0 := by exact_mod_cast hquad
  rw [hC, mul_zero]

private lemma isHurwitzStable_viroEKBlock2 {K beta gamma b delta : ℝ}
    (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : basicReprNumber K beta b delta < 1) :
    (viroEKBlock2 beta gamma b delta K).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  refine ⟨?_, ?_⟩
  · simp only [Matrix.trace_fin_two, viroEKBlock2, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith [mul_pos hbeta hK]
  · rw [viroEKBlock2_det_eq_R0 (by positivity)]
    exact mul_pos (by positivity) (sub_pos.mpr hR0)

theorem isHurwitzStable_viroJacobian_viroEK_epsZero
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma)
    (hdelta : 0 < delta) (hc : 0 < c) (hR0 : basicReprNumber K beta b delta < 1) :
    (viroJacobian lam K beta rho betaY gamma b delta betaV c 0 (viroEK K)).IsHurwitzStable := by
  have h2 := isHurwitzStable_viroEKBlock2 hK hbeta hgamma hdelta hR0
  rw [Matrix.isHurwitzStable_iff]; intro z hz
  rw [viroJacobian_viroEK_charpoly 0 hK.ne'] at hz
  simp only [↓reduceIte, map_mul, map_add, map_sub, aeval_X, aeval_C,
    Complex.coe_algebraMap, mul_eq_zero] at hz
  rcases hz with (hz1 | hz2) | hz3
  · have hre : z = ((-lam : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg]; exact eq_neg_of_add_eq_zero_left hz1
    rw [hre, Complex.ofReal_re]; linarith
  · have hre : z = ((-c : ℝ) : ℂ) := sub_eq_zero.mp hz2
    rw [hre, Complex.ofReal_re]; linarith
  · exact (Matrix.isHurwitzStable_iff.mp h2) z hz3

theorem isLocallyAsymptoticallyStable_viroEK_epsZero
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma)
    (hdelta : 0 < delta) (hc : 0 < c) (hR0 : basicReprNumber K beta b delta < 1) :
    ODE.IsLocallyAsymptoticallyStable
      (viroField lam K beta rho betaY gamma b delta betaV c 0) (viroEK K) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    (viroField_viroEK 0 hK.ne')
    (hasFDerivAt_viroField lam K beta rho betaY gamma b delta betaV c 0 (viroEK K))
    (isHurwitzStable_viroJacobian_viroEK_epsZero hlam hK hbeta hgamma hdelta hc hR0)

/-- **Unrestricted instability of `E_K` (`bd.tex:88-97`, `eps = 1`)**: on unconstrained `ℝ^4`,
`E_K` is unstable even when `R_0 < 1` along `(K, 0, 0, z(t))` with `z(0) < 0`. -/
theorem not_isLyapunovStable_viroEK_epsOne_univ
    {lam K beta rho betaY gamma b delta betaV c : ℝ} (hK : K ≠ 0) (hc : 0 < c) :
    ¬ ODE.IsLyapunovStable (viroField lam K beta rho betaY gamma b delta betaV c 1)
      (viroEK K) := by
  intro hstab
  obtain ⟨δ, hδ, hbound⟩ := hstab.2 1 one_pos
  let δ₀ : ℝ := min (δ / 2) (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hδ) (by norm_num)
  have hδ₀_lt1 : δ₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let T : ℝ := (1 - δ₀) / (c * δ₀)
  have hT : 0 ≤ T := by dsimp only [T]; exact div_nonneg (sub_nonneg.mpr hδ₀_lt1.le) (by positivity)
  let z : ℝ → ℝ := fun t ↦ -δ₀ / (1 - c * δ₀ * t)
  let u : ℝ → Fin 4 → ℝ := fun t ↦ ![K, 0, 0, z t]
  have hden_pos : ∀ t ∈ Icc 0 T, 0 < 1 - c * δ₀ * t := fun t ht ↦ by
    have h1 : c * δ₀ * t ≤ c * δ₀ * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have h2 : c * δ₀ * T = 1 - δ₀ := by dsimp only [T]; field_simp [hc.ne', hδ₀.ne']
    linarith
  have hz_deriv : ∀ t ∈ Icc 0 T, HasDerivAt z (-(c * (z t) ^ 2)) t := fun t ht ↦ by
    have hden_ne : 1 - c * δ₀ * t ≠ 0 := (hden_pos t ht).ne'
    have hlin : HasDerivAt (fun s ↦ 1 - c * δ₀ * s) (-(c * δ₀)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul (c * δ₀))
    convert (hasDerivAt_const t (-δ₀)).mul (hlin.inv hden_ne) using 1
    · ext s; simp [z, div_eq_mul_inv]
    · simp only [z]; field_simp [hden_ne]; ring
  have hu_sol : ODE.IsLocalForwardODESol
      (viroField lam K beta rho betaY gamma b delta betaV c 1) univ (u 0) T u := by
    refine ⟨hT, rfl, fun t _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    rw [hasDerivWithinAt_pi]; intro i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · exact ((hasDerivWithinAt_const t (Icc 0 T) K).congr (fun s _ ↦ by simp [u])
        (by simp [u])).congr_deriv (by
          simp only [viroField_apply_zero, u, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, add_zero, div_self hK, sub_self, mul_zero])
    · exact ((hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr (fun s _ ↦ by simp [u])
        (by simp [u])).congr_deriv (by
          simp only [viroField_apply_one, u, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, mul_zero, zero_mul, sub_zero])
    · exact ((hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr (fun s _ ↦ by simp [u])
        (by simp [u])).congr_deriv (by
          simp only [viroField_apply_two, u, Matrix.cons_val_one, Matrix.cons_val,
            mul_zero, zero_mul, sub_zero])
    · exact (((hz_deriv t ht).hasDerivWithinAt (s := Icc 0 T)).congr (fun s _ ↦ by simp [u])
        (by simp [u])).congr_deriv (by
          simp only [viroField_apply_three, u, Matrix.cons_val_one, Matrix.cons_val, pow_one]; ring)
  have hu0_ball : ‖u 0 - viroEK K‖ < δ := by
    refine (pi_norm_lt_iff hδ).mpr fun i ↦ ?_
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · change ‖u 0 0 - viroEK K 0‖ < δ; simpa [u] using hδ
    · change ‖u 0 1 - viroEK K 1‖ < δ; simpa [u] using hδ
    · change ‖u 0 2 - viroEK K 2‖ < δ; simpa [u] using hδ
    · simp only [u, z, Matrix.cons_val, Pi.sub_apply, viroEK_apply_three, sub_zero, mul_zero,
        div_one, Real.norm_eq_abs, abs_neg, abs_of_pos hδ₀]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have huT := hbound T hT u hu_sol hu0_ball T ⟨hT, le_rfl⟩
  have hzT : z T = -1 := by
    have hdenT : 1 - c * δ₀ * T = δ₀ := by dsimp only [T]; field_simp [hc.ne', hδ₀.ne']; ring
    simp only [z, hdenT]; exact neg_div_self hδ₀.ne'
  have hnorm3 : (1 : ℝ) ≤ ‖u T - viroEK K‖ := by
    simpa [u, hzT, Real.norm_eq_abs] using norm_le_pi_norm (u T - viroEK K) 3
  linarith

/-- Leading `3×3` block `(x, y, v)` of the Jacobian at `E_K`. -/
def viroEKBlock3 (lam K beta gamma b delta : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-lam, -lam, -beta * K; 0, -gamma, beta * K; 0, b * gamma, -(beta * K + delta)]

theorem viroEKBlock3_charpoly (lam K beta gamma b delta : ℝ) :
    (viroEKBlock3 lam K beta gamma b delta).charpoly =
      (X + C lam) * (viroEKBlock2 beta gamma b delta K).charpoly := by
  rw [Matrix.charpoly_fin_three, Matrix.trace_fin_three, Matrix.principalMinorSum_two_fin_three,
    Matrix.det_fin_three, viroEKBlock2_charpoly]
  simp only [viroEKBlock3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_add, map_sub, map_mul, map_neg, map_zero]
  ring

theorem isHurwitzStable_viroEKBlock3 {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma)
    (hdelta : 0 < delta) (hR0 : basicReprNumber K beta b delta < 1) :
    (viroEKBlock3 lam K beta gamma b delta).IsHurwitzStable := by
  have h2 := isHurwitzStable_viroEKBlock2 hK hbeta hgamma hdelta hR0
  rw [Matrix.isHurwitzStable_iff]; intro z hz
  rw [viroEKBlock3_charpoly] at hz
  simp only [map_mul, map_add, aeval_X, aeval_C, Complex.coe_algebraMap, mul_eq_zero] at hz
  rcases hz with hz1 | hz2
  · have hre : z = ((-lam : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg]; exact eq_neg_of_add_eq_zero_left hz1
    rw [hre, Complex.ofReal_re]; linarith
  · exact (Matrix.isHurwitzStable_iff.mp h2) z hz2

private noncomputable def viroPi3 : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u i ↦ u i.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def viroEquiv3 : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv

private noncomputable def viroL3 : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (viroEquiv3 : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp viroPi3

private lemma viroEK_epsOne_rem_le
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hbetaY : 0 ≤ betaY)
    (hbetaV : 0 ≤ betaV) (u : Fin 4 → ℝ) :
    let B3 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      LinearMap.toContinuousLinearMap (viroEKBlock3 lam K beta gamma b delta).mulVecLin
    let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (viroEquiv3 : (Fin 3 → ℝ) →L[ℝ] _).comp (B3.comp (viroEquiv3.symm : _ →L[ℝ] (Fin 3 → ℝ)))
    let p : EuclideanSpace ℝ (Fin 3) := viroL3 (u - viroEK K)
    ‖viroL3 (viroField lam K beta rho betaY gamma b delta betaV c 1 u) - B p‖ ≤
      (2 * (lam / K) + 3 * beta + betaY + betaV) * (‖p‖ + |u 3|) * ‖p‖ := by
  intro B3 B p
  have he_app (r : Fin 3 → ℝ) (i : Fin 3) : viroEquiv3 r i = r i := rfl
  have hpi_app (w : Fin 4 → ℝ) (i : Fin 3) : viroPi3 w i = w i.castSucc := rfl
  have hp_of (i : Fin 3) : p i = (u - viroEK K) i.castSucc := rfl
  have hc0 : (0 : Fin 3).castSucc = 0 := rfl
  have hc1 : (1 : Fin 3).castSucc = 1 := rfl
  have hc2 : (2 : Fin 3).castSucc = 2 := rfl
  have hB_eq : B p = viroEquiv3 ((viroEKBlock3 lam K beta gamma b delta) *ᵥ
      viroPi3 (u - viroEK K)) := by
    dsimp only [B, B3, p, viroL3]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  let r : Fin 3 → ℝ := viroPi3 (viroField lam K beta rho betaY gamma b delta betaV c 1 u) -
    (viroEKBlock3 lam K beta gamma b delta) *ᵥ viroPi3 (u - viroEK K)
  have hL_eq : viroL3 (viroField lam K beta rho betaY gamma b delta betaV c 1 u) - B p =
      viroEquiv3 r := by
    dsimp only [viroL3, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at *
    rw [hB_eq, ← map_sub]
  have hnorm_e : ‖viroEquiv3 r‖ ≤ |r 0| + |r 1| + |r 2| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [he_app, Real.norm_eq_abs, sq_abs]
    have ha := abs_nonneg (r 0); have hb := abs_nonneg (r 1); have hc := abs_nonneg (r 2)
    nlinarith [sq_abs (r 0), sq_abs (r 1), sq_abs (r 2)]
  have hp0 : |u 0 - K| ≤ ‖p‖ := by
    have h : p 0 = u 0 - K := by rw [hp_of 0, hc0, Pi.sub_apply, viroEK_apply_zero]
    simpa only [h, Real.norm_eq_abs] using PiLp.norm_apply_le p 0
  have hp1 : |u 1| ≤ ‖p‖ := by
    have h : p 1 = u 1 := by rw [hp_of 1, hc1, Pi.sub_apply, viroEK_apply_one, sub_zero]
    simpa only [h, Real.norm_eq_abs] using PiLp.norm_apply_le p 1
  have hp2 : |u 2| ≤ ‖p‖ := by
    have h : p 2 = u 2 := by rw [hp_of 2, hc2, Pi.sub_apply, viroEK_apply_two, sub_zero]
    simpa only [h, Real.norm_eq_abs] using PiLp.norm_apply_le p 2
  have hr0 : r 0 = -(lam / K) * (u 0 - K) * ((u 0 - K) + u 1) - beta * (u 0 - K) * u 2 := by
    simp only [r, Pi.sub_apply, hpi_app, hc0, hc1, hc2, viroField_apply_zero, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, viroEKBlock3, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, viroEK_apply_zero, viroEK_apply_one, viroEK_apply_two]
    field_simp [hK.ne']; ring
  have hr1 : r 1 = beta * (u 0 - K) * u 2 - betaY * u 1 * u 3 := by
    simp only [r, Pi.sub_apply, hpi_app, hc0, hc1, hc2, viroField_apply_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, viroEKBlock3, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, viroEK_apply_zero, viroEK_apply_one, viroEK_apply_two]
    ring
  have hr2 : r 2 = -beta * (u 0 - K) * u 2 - betaV * u 2 * u 3 := by
    simp only [r, Pi.sub_apply, hpi_app, hc0, hc1, hc2, viroField_apply_two, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, viroEKBlock3, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, viroEK_apply_zero, viroEK_apply_one, viroEK_apply_two]
    ring
  have hadd01 : |u 0 - K + u 1| ≤ |u 0 - K| + |u 1| := by
    simpa only [Real.norm_eq_abs] using norm_add_le (u 0 - K) (u 1)
  have h0 : |r 0| ≤ (2 * (lam / K) + beta) * ‖p‖ ^ 2 := by
    rw [hr0]
    calc |-(lam / K) * (u 0 - K) * (u 0 - K + u 1) - beta * (u 0 - K) * u 2|
        ≤ |-(lam / K) * (u 0 - K) * (u 0 - K + u 1)| + |beta * (u 0 - K) * u 2| := abs_sub _ _
      _ = (lam / K) * |u 0 - K| * |u 0 - K + u 1| + beta * |u 0 - K| * |u 2| := by
          simp only [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hlam hK.le), abs_of_nonneg hbeta]
      _ ≤ (lam / K) * ‖p‖ * (‖p‖ + ‖p‖) + beta * ‖p‖ * ‖p‖ := by
          gcongr; exact hadd01.trans (add_le_add hp0 hp1)
      _ = (2 * (lam / K) + beta) * ‖p‖ ^ 2 := by ring
  have h1 : |r 1| ≤ beta * ‖p‖ ^ 2 + betaY * ‖p‖ * |u 3| := by
    rw [hr1]
    calc |beta * (u 0 - K) * u 2 - betaY * u 1 * u 3|
        ≤ |beta * (u 0 - K) * u 2| + |betaY * u 1 * u 3| := abs_sub _ _
      _ = beta * |u 0 - K| * |u 2| + betaY * |u 1| * |u 3| := by
          simp only [abs_mul, abs_of_nonneg hbeta, abs_of_nonneg hbetaY]
      _ ≤ beta * ‖p‖ * ‖p‖ + betaY * ‖p‖ * |u 3| := by gcongr
      _ = beta * ‖p‖ ^ 2 + betaY * ‖p‖ * |u 3| := by ring
  have h2 : |r 2| ≤ beta * ‖p‖ ^ 2 + betaV * ‖p‖ * |u 3| := by
    rw [hr2]
    calc |-beta * (u 0 - K) * u 2 - betaV * u 2 * u 3|
        ≤ |-beta * (u 0 - K) * u 2| + |betaV * u 2 * u 3| := abs_sub _ _
      _ = beta * |u 0 - K| * |u 2| + betaV * |u 2| * |u 3| := by
          simp only [abs_mul, abs_neg, abs_of_nonneg hbeta, abs_of_nonneg hbetaV]
      _ ≤ beta * ‖p‖ * ‖p‖ + betaV * ‖p‖ * |u 3| := by gcongr
      _ = beta * ‖p‖ ^ 2 + betaV * ‖p‖ * |u 3| := by ring
  rw [hL_eq]
  calc ‖viroEquiv3 r‖ ≤ |r 0| + |r 1| + |r 2| := hnorm_e
    _ ≤ (2 * (lam / K) + 3 * beta) * ‖p‖ ^ 2 + (betaY + betaV) * ‖p‖ * |u 3| := by linarith
    _ ≤ (2 * (lam / K) + 3 * beta + betaY + betaV) * (‖p‖ + |u 3|) * ‖p‖ := by
        nlinarith [sq_nonneg ‖p‖, mul_nonneg (norm_nonneg p) (abs_nonneg (u 3)), hbetaY, hbetaV,
          hbeta, div_nonneg hlam hK.le]

private lemma viroEK_epsOne_local_decay
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hR0 : basicReprNumber K beta b delta < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ c₁ c₂ α : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < α ∧
      ∀ T ≥ (0 : ℝ), ∀ u : ℝ → Fin 4 → ℝ,
        ODE.IsLocalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c 1)
          nonnegOrthant4 (u 0) T u → ‖u 0 - viroEK K‖ < δ → ∀ t ∈ Icc 0 T,
          ‖u t - viroEK K‖ < ε ∧
          c₁ * ‖viroL3 (u t - viroEK K)‖ ^ 2 ≤
            c₂ * ‖viroL3 (u 0 - viroEK K)‖ ^ 2 * Real.exp (-α * t) := by
  let B3 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap (viroEKBlock3 lam K beta gamma b delta).mulVecLin
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (viroEquiv3 : (Fin 3 → ℝ) →L[ℝ] _).comp (B3.comp (viroEquiv3.symm : _ →L[ℝ] (Fin 3 → ℝ)))
  have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff viroEquiv3 B3).mpr
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff _).mpr
      (isHurwitzStable_viroEKBlock3 hlam hK hbeta hgamma hdelta hR0))
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hlow := hB.le_lyapunovQuadratic
  have hup (w : EuclideanSpace ℝ (Fin 3)) : B.lyapunovQuadratic w ≤ c₂ * ‖w‖ ^ 2 :=
    (le_abs_self _).trans ((hub w w).trans_eq (by ring))
  let Crem : ℝ := 2 * (lam / K) + 3 * beta + betaY + betaV
  let η : ℝ := 1 / (4 * c₂ * (Crem + 1))
  let r₀ : ℝ := min (ε / 2) (η / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos hε) (by dsimp only [η, Crem]; positivity)
  let Bbar : ℝ := c₁ * r₀ ^ 2
  have hBbar : 0 < Bbar := by positivity
  let α : ℝ := 1 / (2 * c₂)
  have hα : 0 < α := by positivity
  let βr : ℝ := α / 2
  have hβr : 0 < βr := half_pos hα
  let M₀ : ℝ := rho * betaY * r₀ / βr
  have hM₀ : 0 ≤ M₀ := by positivity
  let δ : ℝ := min (Real.sqrt (Bbar / c₂) / (Real.sqrt 3 + 1)) (r₀ * Real.exp (-M₀))
  refine ⟨δ, lt_min (by positivity) (by positivity), c₁, c₂, α, hc₁, hc₂, hα,
    fun T _ u hu hu0 ↦ ?_⟩
  let q : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ viroL3 (u s - viroEK K)
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (q s)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (q s)
    (viroL3 (viroField lam K beta rho betaY gamma b delta betaV c 1 (u s)))
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn
      (viroL3.continuous.comp_continuousOn (hu.continuousOn.sub continuousOn_const))
  have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp
      (viroL3.hasFDerivAt.comp_hasDerivWithinAt s ((hu.hasDerivWithinAt_Ici hs).sub_const _))
  have hq_of (s : ℝ) (i : Fin 3) : q s i = (u s - viroEK K) i.castSucc := rfl
  have hc0 : (0 : Fin 3).castSucc = 0 := rfl
  have hc1' : (1 : Fin 3).castSucc = 1 := rfl
  have hc2' : (2 : Fin 3).castSucc = 2 := rfl
  have hq0_sq : ‖q 0‖ ≤ Real.sqrt 3 * ‖u 0 - viroEK K‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
    have hsq_le (i : Fin 4) : ((u 0 - viroEK K) i) ^ 2 ≤ ‖u 0 - viroEK K‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u 0 - viroEK K) i) 2
    rw [hq_of 0 0, hq_of 0 1, hq_of 0 2, hc0, hc1', hc2']
    linarith [hsq_le 0, hsq_le 1, hsq_le 2]
  have hq0_lt : ‖q 0‖ < Real.sqrt (Bbar / c₂) := by
    have h1 := hq0_sq.trans_lt (mul_lt_mul_of_pos_left
      (hu0.trans_le (min_le_left _ _)) (Real.sqrt_pos.mpr (by norm_num)))
    have h2 : Real.sqrt 3 < Real.sqrt 3 + 1 := lt_add_one _
    calc ‖q 0‖ < Real.sqrt 3 * (Real.sqrt (Bbar / c₂) / (Real.sqrt 3 + 1)) := h1
      _ < (Real.sqrt 3 + 1) * (Real.sqrt (Bbar / c₂) / (Real.sqrt 3 + 1)) := by gcongr
      _ = Real.sqrt (Bbar / c₂) := mul_div_cancel₀ _ (by positivity)
  have hV0_lt : V 0 < Bbar := by
    have hsq : ‖q 0‖ ^ 2 < Bbar / c₂ := by
      have h := sq_lt_sq' (by linarith [norm_nonneg (q 0)]) hq0_lt
      rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at h
    calc V 0 ≤ c₂ * ‖q 0‖ ^ 2 := hup _
      _ < c₂ * (Bbar / c₂) := mul_lt_mul_of_pos_left hsq hc₂
      _ = Bbar := mul_div_cancel₀ _ hc₂.ne'
  have hz0_exp : u 0 3 * Real.exp M₀ < r₀ := by
    have hz0_le : u 0 3 ≤ ‖u 0 - viroEK K‖ := by
      have h := norm_le_pi_norm (u 0 - viroEK K) 3
      rw [Pi.sub_apply, viroEK_apply_three, sub_zero, Real.norm_eq_abs] at h
      exact (le_abs_self (u 0 3)).trans h
    calc u 0 3 * Real.exp M₀ ≤ ‖u 0 - viroEK K‖ * Real.exp M₀ :=
          mul_le_mul_of_nonneg_right hz0_le (Real.exp_pos _).le
      _ < (r₀ * Real.exp (-M₀)) * Real.exp M₀ :=
          mul_lt_mul_of_pos_right (hu0.trans_le (min_le_right _ _)) (Real.exp_pos _)
      _ = r₀ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hV_step : ∀ s ∈ Ico 0 T, V s < Bbar → u s 3 < r₀ → V' s ≤ -α * V s :=
      fun s hs hVs hzs ↦ by
    have hsnn := mem_nonnegOrthant4_iff.mp (hu.mem_domain (Ico_subset_Icc_self hs))
    have hqs : ‖q s‖ ≤ r₀ :=
      le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow (q s)).trans hVs.le) hc₁) hr₀.le
    have hsum : ‖q s‖ + |u s 3| ≤ η := by
      rw [abs_of_nonneg (hsnn 3)]
      linarith [min_le_right (ε / 2) (η / 2)]
    let w := viroL3 (viroField lam K beta rho betaY gamma b delta betaV c 1 (u s)) - B (q s)
    have hrem_s : ‖w‖ ≤ (1 / (4 * c₂)) * ‖q s‖ := by
      have h1 := viroEK_epsOne_rem_le (rho := rho) (gamma := gamma) (b := b) (delta := delta)
        (c := c) hlam.le hK hbeta.le hbetaY hbetaV (u s)
      have h2 : Crem * (‖q s‖ + |u s 3|) ≤ 1 / (4 * c₂) := by
        calc Crem * (‖q s‖ + |u s 3|) ≤ Crem * η := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ ≤ (Crem + 1) * η :=
            mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [η]; positivity)
          _ = 1 / (4 * c₂) := by
            dsimp only [η]; field_simp [hc₂.ne', show Crem + 1 ≠ 0 by positivity]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hV's : V' s = -(‖q s‖ ^ 2) + 2 * B.lyapunovBilinForm (q s) w := by
      dsimp only [V']
      rw [show viroL3 (viroField lam K beta rho betaY gamma b delta betaV c 1 (u s)) = B (q s) + w
          by simp [w], hB.lyapunovBilinForm_add_right, mul_add, hB.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * B.lyapunovBilinForm (q s) w ≤ (1 / 2 : ℝ) * ‖q s‖ ^ 2 := by
      have h1 := (le_abs_self _).trans (hub (q s) w)
      have h2 := mul_le_mul_of_nonneg_left hrem_s (by positivity : 0 ≤ c₂ * ‖q s‖)
      have h3 : c₂ * ‖q s‖ * ((1 / (4 * c₂)) * ‖q s‖) = (1 / 4 : ℝ) * ‖q s‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    have hdiv : V s / c₂ ≤ ‖q s‖ ^ 2 := (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hup _)
    calc V' s ≤ -(1 / 2 : ℝ) * ‖q s‖ ^ 2 := by linarith
      _ ≤ -(1 / 2 : ℝ) * (V s / c₂) := mul_le_mul_of_nonpos_left hdiv (by norm_num)
      _ = -α * V s := by dsimp only [α]; ring
  have hstay : ∀ t ∈ Icc 0 T, V t < Bbar ∧ u t 3 < r₀ := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁, hfail⟩ := hnot
    let S₁ : Set ℝ := {s ∈ Icc 0 T | Bbar ≤ V s}
    let S₂ : Set ℝ := {s ∈ Icc 0 T | r₀ ≤ u s 3}
    have hS_cl : IsClosed (S₁ ∪ S₂) :=
      (hV_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
        (((continuous_apply (3 : Fin 4)).comp_continuousOn
          hu.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    have ht₁_mem : t₁ ∈ S₁ ∪ S₂ := by
      rcases lt_or_ge (V t₁) Bbar with hV | hV
      · exact Or.inr ⟨ht₁, hfail hV⟩
      · exact Or.inl ⟨ht₁, hV⟩
    let τ : ℝ := sInf (S₁ ∪ S₂)
    have hτ_mem : τ ∈ S₁ ∪ S₂ := hS_cl.csInf_mem ⟨t₁, ht₁_mem⟩
      ⟨0, fun _ h ↦ h.elim (·.1.1) (·.1.1)⟩
    have hτ_icc : τ ∈ Icc 0 T := hτ_mem.elim (·.1) (·.1)
    have h0_lt : 0 < τ := lt_of_le_of_ne hτ_icc.1 fun h0τ ↦ by
      have hz0_lt : u 0 3 < r₀ := by
        calc u 0 3 ≤ u 0 3 * Real.exp M₀ := le_mul_of_one_le_right
              (mem_nonnegOrthant4_iff.mp (hu.mem_domain ⟨le_rfl, hu.nonneg⟩) 3)
              (Real.one_le_exp hM₀)
          _ < r₀ := hz0_exp
      rcases hτ_mem with h1 | h2
      · linarith [h0τ ▸ h1.2]
      · linarith [h0τ ▸ h2.2]
    have hbefore : ∀ s ∈ Ico 0 τ, V s < Bbar ∧ u s 3 < r₀ := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hτ_icc.2⟩
      refine ⟨?_, ?_⟩
      · by_contra hge; push Not at hge
        exact (not_le_of_gt hs.2)
          (csInf_le ⟨0, fun _ h ↦ h.elim (·.1.1) (·.1.1)⟩ (Or.inl ⟨hsT, hge⟩))
      · by_contra hge; push Not at hge
        exact (not_le_of_gt hs.2)
          (csInf_le ⟨0, fun _ h ↦ h.elim (·.1.1) (·.1.1)⟩ (Or.inr ⟨hsT, hge⟩))
    have hV_exp : ∀ s ∈ Icc 0 τ, V s ≤ V 0 * Real.exp (-α * s) := fun s hs ↦ by
      simpa only [sub_zero, neg_mul] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
        (hV_cont.mono (Icc_subset_Icc_right hτ_icc.2))
        (fun r hr ↦ hV_deriv r ⟨hr.1, hr.2.trans_le hτ_icc.2⟩)
        (fun r hr ↦ hV_step r ⟨hr.1, hr.2.trans_le hτ_icc.2⟩ (hbefore r hr).1 (hbefore r hr).2)
        hs
    have hVτ_lt : V τ < Bbar := by
      have h1 := hV_exp τ ⟨h0_lt.le, le_rfl⟩
      have h2 : Real.exp (-α * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hα, h0_lt])
      nlinarith [B.lyapunovQuadratic_nonneg (q 0)]
    let Φ : ℝ → ℝ := fun s ↦ u s 3 * Real.exp (M₀ * Real.exp (-βr * s))
    have hΦ_cont : ContinuousOn Φ (Icc 0 τ) :=
      ((continuous_apply (3 : Fin 4)).comp_continuousOn
        (hu.continuousOn.mono (Icc_subset_Icc_right hτ_icc.2))).mul
        (Continuous.continuousOn (by fun_prop))
    let Φ' : ℝ → ℝ := fun s ↦ u s 3 * Real.exp (M₀ * Real.exp (-βr * s)) *
      (rho * betaY * u s 1 - c * u s 3 - rho * betaY * r₀ * Real.exp (-βr * s))
    have hΦ_deriv : ∀ s ∈ Ico 0 τ, HasDerivWithinAt Φ (Φ' s) (Ici s) s := fun s hs ↦ by
      have hsd := hasDerivWithinAt_coord hu 3 ⟨hs.1, hs.2.trans_le hτ_icc.2⟩
      have hexp : HasDerivWithinAt (fun t ↦ Real.exp (M₀ * Real.exp (-βr * t)))
          (-(rho * betaY * r₀) * Real.exp (-βr * s) * Real.exp (M₀ * Real.exp (-βr * s)))
          (Ici s) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -βr * t) (-βr) s := by
          simpa using (hasDerivAt_id s).const_mul (-βr)
        have h2 := ((h1.exp).const_mul M₀).exp.hasDerivWithinAt (s := Ici s)
        exact h2.congr_deriv (by dsimp only [M₀]; field_simp [hβr.ne'])
      have hmul : HasDerivWithinAt Φ (Φ' s) (Ici s) s := (hsd.mul hexp).congr_deriv (by
        simp only [viroField_apply_three, pow_one]; dsimp only [Φ']; ring)
      exact hmul
    have hΦ_le : ∀ s ∈ Ico 0 τ, Φ' s ≤ -0 * Φ s := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hτ_icc.2⟩
      have hsnn := mem_nonnegOrthant4_iff.mp (hu.mem_domain hsT)
      have hsq_q : ‖q s‖ ^ 2 ≤ (r₀ * Real.exp (-βr * s)) ^ 2 := by
        have hVs := (hV_exp s (Ico_subset_Icc_self hs)).trans
          (mul_le_mul_of_nonneg_right hV0_lt.le (Real.exp_pos _).le)
        have hc1q := (hlow (q s)).trans hVs
        have hdiv := le_of_mul_le_mul_left (hc1q.trans_eq (by
          dsimp only [Bbar]; rw [mul_assoc])) hc₁
        have hexp_sq : Real.exp (-α * s) = (Real.exp (-βr * s)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; dsimp only [βr]; ring
        rw [mul_pow, ← hexp_sq]; exact hdiv
      have hy_le : u s 1 ≤ r₀ * Real.exp (-βr * s) := by
        have hq1 : q s 1 = u s 1 := by
          rw [hq_of s 1, hc1', Pi.sub_apply, viroEK_apply_one, sub_zero]
        have h1 : |u s 1| ≤ ‖q s‖ := by
          simpa only [hq1, Real.norm_eq_abs] using PiLp.norm_apply_le (q s) 1
        exact ((le_abs_self (u s 1)).trans h1).trans (le_of_sq_le_sq hsq_q (by positivity))
      have hfac : rho * betaY * u s 1 - c * u s 3 - rho * betaY * r₀ * Real.exp (-βr * s) ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hy_le (mul_nonneg hrho hbetaY),
          mul_nonneg hc.le (hsnn 3)]
      rw [neg_zero, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hsnn 3) (Real.exp_pos _).le) hfac
    have hΦτ := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hΦ_cont hΦ_deriv hΦ_le
      ⟨h0_lt.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hΦτ
    have hzτ_lt : u τ 3 < r₀ := by
      have hτnn := mem_nonnegOrthant4_iff.mp (hu.mem_domain hτ_icc) 3
      have h1le : 1 ≤ Real.exp (M₀ * Real.exp (-βr * τ)) := Real.one_le_exp (by positivity)
      have hle : u τ 3 ≤ Φ τ := le_mul_of_one_le_right hτnn h1le
      have hΦ0 : Φ 0 = u 0 3 * Real.exp M₀ := by simp [Φ]
      linarith [hz0_exp]
    rcases hτ_mem with h1 | h2
    · exact not_lt_of_ge h1.2 hVτ_lt
    · exact not_lt_of_ge h2.2 hzτ_lt
  have hV_all : ∀ t ∈ Icc 0 T, V t ≤ V 0 * Real.exp (-α * t) := fun t ht ↦ by
    simpa only [sub_zero, neg_mul] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      hV_cont hV_deriv (fun s hs ↦ hV_step s hs (hstay s (Ico_subset_Icc_self hs)).1
        (hstay s (Ico_subset_Icc_self hs)).2) ht
  intro t ht
  have hqt : ‖q t‖ < r₀ := by
    have hlt : ‖q t‖ ^ 2 < r₀ ^ 2 :=
      lt_of_mul_lt_mul_left ((hlow (q t)).trans_lt (hstay t ht).1) hc₁.le
    by_contra hle; push Not at hle; nlinarith [norm_nonneg (q t)]
  have hsnn := mem_nonnegOrthant4_iff.mp (hu.mem_domain ht)
  have hnorm_lt : ‖u t - viroEK K‖ < ε := by
    refine (pi_norm_lt_iff hε).mpr fun i ↦ ?_
    have hrε : r₀ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · have h0 : ‖(u t - viroEK K) 0‖ ≤ ‖q t‖ := by
        simpa only [hq_of t 0, hc0] using PiLp.norm_apply_le (q t) 0
      exact (h0.trans_lt hqt).trans hrε
    · have h1 : ‖(u t - viroEK K) 1‖ ≤ ‖q t‖ := by
        simpa only [hq_of t 1, hc1'] using PiLp.norm_apply_le (q t) 1
      exact (h1.trans_lt hqt).trans hrε
    · have h2 : ‖(u t - viroEK K) 2‖ ≤ ‖q t‖ := by
        simpa only [hq_of t 2, hc2'] using PiLp.norm_apply_le (q t) 2
      exact (h2.trans_lt hqt).trans hrε
    · simpa only [Pi.sub_apply, viroEK_apply_three, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (hsnn 3)] using (hstay t ht).2.trans hrε
  refine ⟨hnorm_lt, ?_⟩
  calc c₁ * ‖q t‖ ^ 2 ≤ V t := hlow (q t)
    _ ≤ V 0 * Real.exp (-α * t) := hV_all t ht
    _ ≤ (c₂ * ‖q 0‖ ^ 2) * Real.exp (-α * t) :=
        mul_le_mul_of_nonneg_right (hup (q 0)) (Real.exp_pos _).le

/-- **Restricted stability of `E_K` (`bd.tex:92-97`, `eps = 1`)**: restricted to `nonnegOrthant4`,
`E_K` is Lyapunov stable when `R_0 < 1`. -/
theorem isLocalLyapunovStableOn_viroEK_epsOne_nonnegOrthant4
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hR0 : basicReprNumber K beta b delta < 1) :
    ODE.IsLocalLyapunovStableOn (viroField lam K beta rho betaY gamma b delta betaV c 1)
      nonnegOrthant4 (viroEK K) := by
  refine ⟨mem_nonnegOrthant4_iff.mpr (viroEK_nonneg hK.le),
    viroField_viroEK 1 hK.ne', fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, _, _, _, _, _, _, hdec⟩ :=
    viroEK_epsOne_local_decay hlam hK hbeta hrho hbetaY hgamma hdelta hbetaV hc hR0 hε
  exact ⟨δ, hδ, fun T hT u hu hu0 t ht ↦ (hdec T hT u hu hu0 t ht).1⟩

/-- **Partial asymptotic stability of `E_K` on `nonnegOrthant4` for `eps = 1` (`bd.tex:92-95`)**:
every trajectory starting sufficiently close to `E_K` inside `nonnegOrthant4` satisfies
`(x t, y t, v t) → (K, 0, 0)` as `t → ∞`. -/
theorem tendsto_xyz_viroEK_epsOne_nonnegOrthant4
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hR0 : basicReprNumber K beta b delta < 1) :
    ∃ δ > (0 : ℝ), ∀ u : ℝ → Fin 4 → ℝ,
      ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c 1)
        nonnegOrthant4 (u 0) u → ‖u 0 - viroEK K‖ < δ →
      Tendsto (fun t ↦ (u t 0, u t 1, u t 2)) atTop (𝓝 (K, 0, 0)) := by
  obtain ⟨δ, hδ, c₁, c₂, α, hc₁, hc₂, hα, hdec⟩ :=
    viroEK_epsOne_local_decay hlam hK hbeta hrho hbetaY hgamma hdelta hbetaV hc hR0 one_pos
  refine ⟨δ, hδ, fun u hu hu0 ↦ ?_⟩
  have hsq_lim : Tendsto (fun t : ℝ ↦ ‖viroL3 (u t - viroEK K)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t ↦ (c₂ / c₁) * ‖viroL3 (u 0 - viroEK K)‖ ^ 2 *
        Real.exp (-α * t)) (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h1 := (hdec t ht u (by simpa [hu.apply_zero] using hu.restrict_Icc ht)
        hu0 t ⟨ht, le_rfl⟩).2
      rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hc₁]
      linarith
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      simpa using hexp.const_mul ((c₂ / c₁) * ‖viroL3 (u 0 - viroEK K)‖ ^ 2)
  have hcoord : ∀ i : Fin 3,
      Tendsto (fun t ↦ (u t - viroEK K) i.castSucc) atTop (𝓝 0) := fun i ↦ by
    have hsq : Tendsto (fun t ↦ ((u t - viroEK K) i.castSucc) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun t ↦ ?_) hsq_lim
      have heq : viroL3 (u t - viroEK K) i = (u t - viroEK K) i.castSucc := rfl
      have h1 : |(u t - viroEK K) i.castSucc| ≤ ‖viroL3 (u t - viroEK K)‖ := by
        simpa only [heq, Real.norm_eq_abs] using PiLp.norm_apply_le (viroL3 (u t - viroEK K)) i
      rw [← sq_abs ((u t - viroEK K) i.castSucc)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have habs : Tendsto (fun t ↦ |(u t - viroEK K) i.castSucc|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  have hsub0 : ∀ t, (u t - viroEK K) (0 : Fin 3).castSucc = u t 0 - K := fun t ↦ by
    simp only [Pi.sub_apply, show (0 : Fin 3).castSucc = 0 from rfl, viroEK_apply_zero]
  have hsub1 : ∀ t, (u t - viroEK K) (1 : Fin 3).castSucc = u t 1 := fun t ↦ by
    simp only [Pi.sub_apply, show (1 : Fin 3).castSucc = 1 from rfl, viroEK_apply_one, sub_zero]
  have hsub2 : ∀ t, (u t - viroEK K) (2 : Fin 3).castSucc = u t 2 := fun t ↦ by
    simp only [Pi.sub_apply, show (2 : Fin 3).castSucc = 2 from rfl, viroEK_apply_two, sub_zero]
  have h0 : Tendsto (fun t ↦ u t 0) atTop (𝓝 K) :=
    tendsto_sub_nhds_zero_iff.mp (by simpa only [hsub0] using hcoord 0)
  have h1 : Tendsto (fun t ↦ u t 1) atTop (𝓝 0) := by
    simpa only [hsub1] using hcoord 1
  have h2 : Tendsto (fun t ↦ u t 2) atTop (𝓝 0) := by
    simpa only [hsub2] using hcoord 2
  rw [nhds_prod_eq, nhds_prod_eq]
  exact h0.prodMk (h1.prodMk h2)

/-! ### 6. Stability Analysis of `E_*` (`bd.tex:146-179`) -/

theorem viroJacobian_viroEStar_charpoly
    (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ) :
    (viroJacobian lam K beta rho betaY gamma b delta betaV c eps
        (viroEStar lam K beta gamma b delta)).charpoly =
      (X - C (rho * betaY * viroEStar lam K beta gamma b delta 1 -
        (if eps = 0 then c else 0))) *
        (viralJacobian3 lam K beta gamma b delta
          (viralEStar lam K beta gamma b delta)).charpoly := by
  have he0 : viroEStar lam K beta gamma b delta 0 = viralEStar lam K beta gamma b delta 0 := by
    simp only [viroEStar_apply_zero, viralEStar_apply_zero]
  have he1 : viroEStar lam K beta gamma b delta 1 = viralEStar lam K beta gamma b delta 1 := by
    simp only [viroEStar_apply_one, viralEStar_apply_one]
  have he2 : viroEStar lam K beta gamma b delta 2 = viralEStar lam K beta gamma b delta 2 := by
    simp only [viroEStar_apply_two, viralEStar_apply_two]
  have he3 : viroEStar lam K beta gamma b delta 3 = 0 := by simp only [viroEStar_apply_three]
  have h33 : viroJacobian lam K beta rho betaY gamma b delta betaV c eps
      (viroEStar lam K beta gamma b delta) 3 3 =
      rho * betaY * viralEStar lam K beta gamma b delta 1 - (if eps = 0 then c else 0) := by
    rw [viroJacobian_3_3, he1, he3]
    cases eps with | zero => simp | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  rw [Matrix.charpoly_fin_four, Matrix.trace_fin_four, Matrix.principalMinorSum_two_fin_four,
    Matrix.principalMinorSum_three_fin_four, Matrix.det_fin_four_quartic_routh_hurwitz,
    Matrix.charpoly_fin_three,
    Matrix.trace_fin_three, Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
  simp only [viroJacobian_0_0, viroJacobian_0_1, viroJacobian_0_2, viroJacobian_0_3,
    viroJacobian_1_0, viroJacobian_1_1, viroJacobian_1_2, viroJacobian_1_3,
    viroJacobian_2_0, viroJacobian_2_1, viroJacobian_2_2, viroJacobian_2_3,
    viroJacobian_3_0, viroJacobian_3_1, viroJacobian_3_2,
    viralJacobian3_0_0, viralJacobian3_0_1, viralJacobian3_0_2,
    viralJacobian3_1_0, viralJacobian3_1_1, viralJacobian3_1_2,
    viralJacobian3_2_0, viralJacobian3_2_1, viralJacobian3_2_2] at h33 ⊢
  rw [h33, he0, he1, he2, he3]
  simp only [mul_zero, zero_mul, add_zero, sub_zero, map_add, map_sub, map_mul, map_neg]; ring

theorem isLocalUnstableOn_viroEStar_of_inv
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ} (heps : eps = 0 ∨ eps = 1)
    (hK : K ≠ 0) (hbeta : beta ≠ 0) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hb1 : b - 1 ≠ 0) (hc : 0 ≤ c) (hden : K * beta * gamma * (b - 1) + lam * delta ≠ 0)
    (hmu : 0 < rho * betaY * viroEStar lam K beta gamma b delta 1 -
      (if eps = 0 then c else 0))
    {S : Set (Fin 4 → ℝ)} (hS_sub : S ⊆ nonnegOrthant4)
    (hS_mem : viroEStar lam K beta gamma b delta ∈ S)
    (hS_inv : ∀ T ≥ 0, ∀ x : ℝ → Fin 4 → ℝ,
      ODE.IsLocalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
        univ (x 0) T x → x 0 ∈ S → ∀ t ∈ Icc 0 T, x t ∈ S)
    (hseed : ∀ δ > 0, ∃ y₀ ∈ S, ‖y₀ - viroEStar lam K beta gamma b delta‖ < δ ∧ 0 < y₀ 3) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c eps) S
      (viroEStar lam K beta gamma b delta) := by
  let mu := rho * betaY * viroEStar lam K beta gamma b delta 1 - (if eps = 0 then c else 0)
  let ε := mu / (2 * (rho * betaY + c + 1))
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)
  refine isLocalUnstableOn_of_linear_growth_invariant
    (contDiff_one_viroField lam K beta rho betaY gamma b delta betaV c eps) hS_inv hS_mem
    (viroField_viroEStar eps hK hbeta hb1 hden) L (by positivity : 0 < ε) (half_pos hmu)
    (fun u huS hu ↦ ?_) (fun δ hδ ↦ by simpa [L] using hseed δ hδ)
  have hunn := mem_nonnegOrthant4_iff.mp (hS_sub huS)
  have hy_bd : |u 1 - viroEStar lam K beta gamma b delta 1| ≤ ε := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using ((norm_le_pi_norm (u - _) 1).trans_lt hu).le
  have hz_bd : u 3 ≤ ε := by
    simpa only [Pi.sub_apply, viroEStar_apply_three, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (hunn 3)] using ((norm_le_pi_norm (u - _) 3).trans_lt hu).le
  have hrb_bd : (rho * betaY + c) * ε ≤ mu / 2 := by
    have hle : rho * betaY + c ≤ rho * betaY + c + 1 := by linarith
    calc (rho * betaY + c) * ε
        ≤ (rho * betaY + c + 1) * ε := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = mu / 2 := by dsimp only [ε]; field_simp [show rho * betaY + c + 1 ≠ 0 by positivity]
  have hy_ge : viroEStar lam K beta gamma b delta 1 - ε ≤ u 1 := by linarith [(abs_le.mp hy_bd).1]
  have hfac : mu / 2 ≤ rho * betaY * u 1 - c * u 3 ^ eps := by
    rcases heps with rfl | rfl
    · simp only [pow_zero, mul_one]
      have : rho * betaY * ε ≤ mu / 2 := by nlinarith [mul_nonneg hc (by positivity : 0 ≤ ε)]
      dsimp only [mu] at this ⊢; simp only [↓reduceIte] at this ⊢
      nlinarith [mul_le_mul_of_nonneg_left hy_ge (mul_nonneg hrho hbetaY)]
    · simp only [pow_one]
      dsimp only [mu] at hrb_bd ⊢; simp only [Nat.one_ne_zero, ↓reduceIte] at hrb_bd ⊢
      nlinarith [mul_le_mul_of_nonneg_left hy_ge (mul_nonneg hrho hbetaY),
        mul_le_mul_of_nonneg_left hz_bd hc]
  simp only [L, ContinuousLinearMap.proj_apply, viroEStar_apply_three, sub_zero,
    viroField_apply_three]
  change (mu / 2) * u 3 ≤ u 3 * (rho * betaY * u 1 - c * u 3 ^ eps)
  rw [mul_comm (mu / 2)]; exact mul_le_mul_of_nonneg_left hfac (hunn 3)

private lemma seed_estar_norm {lam K beta gamma b delta η δ : ℝ} (hη : 0 < η) (hηδ : η < δ) :
    ‖![viroEStar lam K beta gamma b delta 0, viroEStar lam K beta gamma b delta 1,
      viroEStar lam K beta gamma b delta 2, η] - viroEStar lam K beta gamma b delta‖ < δ := by
  refine (pi_norm_lt_iff (hη.trans hηδ)).mpr fun i ↦ ?_
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp [Real.norm_eq_abs, abs_of_pos hη, hηδ, hη.trans hηδ]

private lemma isLocalUnstableOn_viroEStar_nonnegOrthant4_aux
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ} (heps : eps = 0 ∨ eps = 1)
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hc : 0 ≤ c)
    (hR0 : 1 < basicReprNumber K beta b delta)
    (hmu : 0 < rho * betaY * viroEStar lam K beta gamma b delta 1 -
      (if eps = 0 then c else 0)) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c eps)
      nonnegOrthant4 (viroEStar lam K beta gamma b delta) := by
  obtain ⟨hb1, hx_pos, _, hy_pos, hv_pos, _, _⟩ :=
    viroEStar_pos_bounds hlam hK hbeta hgamma hdelta hR0
  have hbm1 : 0 < b - 1 := sub_pos.mpr hb1
  refine isLocalUnstableOn_viroEStar_of_inv heps hK.ne' hbeta.ne' hrho hbetaY hbm1.ne' hc
    (by positivity) hmu Subset.rfl
    (viroDomain_subset_nonnegOrthant4
      (viroEStar_mem_viroDomain_one hlam hK hbeta le_rfl le_rfl hgamma hdelta one_pos hR0))
    (fun _ _ _ hu hu0 t ht ↦ nonnegOrthant4_local_positivelyInvariant hbeta.le hgamma.le
      (zero_le_one.trans hb1.le) hu hu0 t ht) fun δ hδ ↦
    ⟨![viroEStar lam K beta gamma b delta 0, viroEStar lam K beta gamma b delta 1,
        viroEStar lam K beta gamma b delta 2, δ / 2],
      mem_nonnegOrthant4_iff.mpr (nonneg_vec4 hx_pos.le hy_pos.le hv_pos.le (half_pos hδ).le),
      seed_estar_norm (half_pos hδ) (half_lt_self hδ), by simp [hδ]⟩

private lemma not_isLyapunovStable_viroEStar_aux
    {lam K beta rho betaY gamma b delta betaV c : ℝ} (eps : ℕ)
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta)
    (hmu : 0 < rho * betaY * viroEStar lam K beta gamma b delta 1 -
      (if eps = 0 then c else 0)) :
    ¬ ODE.IsLyapunovStable (viroField lam K beta rho betaY gamma b delta betaV c eps)
      (viroEStar lam K beta gamma b delta) := by
  obtain ⟨hb1, _, _, _, _, _, _⟩ := viroEStar_pos_bounds hlam hK hbeta hgamma hdelta hR0
  have hbm1 : 0 < b - 1 := sub_pos.mpr hb1
  refine ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_eigenvalue
    (viroField_viroEStar eps hK.ne' hbeta.ne' hbm1.ne' (by positivity))
    (contDiff_one_viroField lam K beta rho betaY gamma b delta betaV c eps).contDiffAt
    (hasFDerivAt_viroField lam K beta rho betaY gamma b delta betaV c eps _)
    ⟨_, hmu, ?_⟩
  rw [viroJacobian_viroEStar_charpoly]
  simp only [map_mul, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap]
  push_cast; ring

theorem isLocalUnstableOn_viroEStar_viroDomain_one
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c 1)
      (viroDomain beta rho betaY gamma b delta K c 1) (viroEStar lam K beta gamma b delta) := by
  obtain ⟨hb1, hx_pos, _, hy_pos, hv_pos, hxy_lt, hv_lt⟩ :=
    viroEStar_pos_bounds hlam hK hbeta hgamma hdelta hR0
  have hbm1 : 0 < b - 1 := sub_pos.mpr hb1
  refine isLocalUnstableOn_viroEStar_of_inv (Or.inr rfl) hK.ne' hbeta.ne' hrho.le hbetaY.le
    hbm1.ne' hc.le (by positivity)
    (by simp only [Nat.one_ne_zero, ↓reduceIte, sub_zero]; positivity)
    viroDomain_subset_nonnegOrthant4
    (viroEStar_mem_viroDomain_one hlam hK hbeta hrho.le hbetaY.le hgamma hdelta hc hR0)
    (fun _ _ _ hu hu0 t ht ↦ viroDomain_one_local_positivelyInvariant hlam.le hK hbeta.le hrho.le
      hbetaY.le hgamma.le (by positivity) hdelta hbetaV hc hu hu0 t ht) fun δ hδ ↦ ?_
  let η : ℝ := min (δ / 2) (viroZeta beta rho betaY gamma b delta K c 1)
  have hζ : 0 < viroZeta beta rho betaY gamma b delta K c 1 := by rw [viroZeta_one]; positivity
  have hη : 0 < η := lt_min (half_pos hδ) hζ
  refine ⟨![viroEStar lam K beta gamma b delta 0, viroEStar lam K beta gamma b delta 1,
      viroEStar lam K beta gamma b delta 2, η],
    mem_viroDomain_iff.mpr ⟨nonneg_vec4 hx_pos.le hy_pos.le hv_pos.le hη.le,
      by simpa using hxy_lt.le, by simpa using hv_lt.le,
      by simp only [η, Matrix.cons_val, min_le_right]⟩,
    seed_estar_norm hη ((min_le_left _ _).trans_lt (half_lt_self hδ)), by simp [hη]⟩

/-- For `eps = 1` and `R_0 > 1`, `E_*` is locally unstable on `nonnegOrthant4` (`bd.tex:146`). -/
theorem isLocalUnstableOn_viroEStar_nonnegOrthant4_epsOne
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hc : 0 ≤ c)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c 1)
      nonnegOrthant4 (viroEStar lam K beta gamma b delta) :=
  have ⟨_, _, _, hy_pos, _, _, _⟩ := viroEStar_pos_bounds hlam hK hbeta hgamma hdelta hR0
  isLocalUnstableOn_viroEStar_nonnegOrthant4_aux (Or.inr rfl) hlam hK hbeta hrho.le hbetaY.le
    hgamma hdelta hc hR0 (by simp only [Nat.one_ne_zero, ↓reduceIte, sub_zero]; positivity)

/-- For `eps = 1` and `R_0 > 1`, `E_*` is not Lyapunov stable on `ℝ^4` (`bd.tex:146`). -/
theorem not_isLyapunovStable_viroEStar_epsOne
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ¬ ODE.IsLyapunovStable (viroField lam K beta rho betaY gamma b delta betaV c 1)
      (viroEStar lam K beta gamma b delta) :=
  have ⟨_, _, _, hy_pos, _, _, _⟩ := viroEStar_pos_bounds hlam hK hbeta hgamma hdelta hR0
  not_isLyapunovStable_viroEStar_aux 1 hlam hK hbeta hgamma hdelta hR0
    (by simp only [Nat.one_ne_zero, ↓reduceIte, sub_zero]; positivity)

/-- For `eps = 0`, `R_0 > 1`, and `y_* > c / (rho * betaY)`, `E_*` is locally unstable on
`nonnegOrthant4` (`bd.tex:168-170`). -/
theorem isLocalUnstableOn_viroEStar_nonnegOrthant4_epsZero_of_ye_lt
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hc : 0 ≤ c)
    (hR0 : 1 < basicReprNumber K beta b delta)
    (hye : c / (rho * betaY) < viroEStar lam K beta gamma b delta 1) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c 0)
      nonnegOrthant4 (viroEStar lam K beta gamma b delta) :=
  isLocalUnstableOn_viroEStar_nonnegOrthant4_aux (Or.inl rfl) hlam hK hbeta hrho.le hbetaY.le
    hgamma hdelta hc hR0 (by simp only [↓reduceIte]; linarith [(div_lt_iff₀
      (mul_pos hrho hbetaY)).mp hye])

/-- For `eps = 0`, `R_0 > 1`, and `y_* > c / (rho * betaY)`, `E_*` is locally unstable on
`viroDomain0Repaired` (`bd.tex:168-170`). -/
theorem isLocalUnstableOn_viroEStar_viroDomain0Repaired_of_ye_lt
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hR0 : 1 < basicReprNumber K beta b delta)
    (hye : c / (rho * betaY) < viroEStar lam K beta gamma b delta 1) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c 0)
      (viroDomain0Repaired beta rho gamma b delta K c)
      (viroEStar lam K beta gamma b delta) := by
  obtain ⟨hb1, hx_pos, _, hy_pos, hv_pos, hxy_lt, hv_lt⟩ :=
    viroEStar_pos_bounds hlam hK hbeta hgamma hdelta hR0
  have hbm1 : 0 < b - 1 := sub_pos.mpr hb1
  have hmu : 0 < rho * betaY * viroEStar lam K beta gamma b delta 1 - c := by
    linarith [(div_lt_iff₀ (mul_pos hrho hbetaY)).mp hye]
  let B := beta * b * gamma * K ^ 2 / (delta * min gamma c)
  have hy_lt_B := viroEStar_y_lt_B hlam hK hbeta hgamma hdelta hc hR0
  refine isLocalUnstableOn_viroEStar_of_inv (Or.inl rfl) hK.ne' hbeta.ne' hrho.le hbetaY.le
    hbm1.ne' hc.le (by positivity) (by simpa only [↓reduceIte] using hmu)
    viroDomain0Repaired_subset_nonnegOrthant4
    (viroEStar_mem_viroDomain0Repaired hlam hK hbeta hgamma hdelta hc hR0)
    (fun _ _ _ hu hu0 t ht ↦ viroDomain0Repaired_local_positivelyInvariant hlam.le hK hbeta.le
      hrho hbetaY.le hgamma (zero_le_one.trans hb1.le) hdelta hbetaV hc hu hu0 t ht)
    fun δ hδ ↦ ?_
  let η := min (δ / 2) (rho * (B - viroEStar lam K beta gamma b delta 1))
  have hη : 0 < η := lt_min (half_pos hδ) (mul_pos hrho (sub_pos.mpr hy_lt_B))
  have hη_le : η ≤ rho * (B - viroEStar lam K beta gamma b delta 1) := min_le_right _ _
  have hdiv : η / rho ≤ B - viroEStar lam K beta gamma b delta 1 :=
    (div_le_iff₀ hrho).mpr (by linarith)
  refine ⟨![viroEStar lam K beta gamma b delta 0, viroEStar lam K beta gamma b delta 1,
      viroEStar lam K beta gamma b delta 2, η],
    mem_viroDomain0Repaired_iff.mpr ⟨nonneg_vec4 hx_pos.le hy_pos.le hv_pos.le hη.le,
      by simpa using hxy_lt.le, by simpa using hv_lt.le,
      by simp only [Matrix.cons_val_one, Matrix.cons_val]; linarith⟩,
    seed_estar_norm hη ((min_le_left _ _).trans_lt (half_lt_self hδ)), by simp [hη]⟩

/-- For `eps = 0`, `R_0 > 1`, and `y_* > c / (rho * betaY)`, `E_*` is not Lyapunov stable. -/
theorem not_isLyapunovStable_viroEStar_epsZero_of_ye_lt
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta)
    (hye : c / (rho * betaY) < viroEStar lam K beta gamma b delta 1) :
    ¬ ODE.IsLyapunovStable (viroField lam K beta rho betaY gamma b delta betaV c 0)
      (viroEStar lam K beta gamma b delta) :=
  not_isLyapunovStable_viroEStar_aux 0 hlam hK hbeta hgamma hdelta hR0
    (by simp only [↓reduceIte]; linarith [(div_lt_iff₀ (mul_pos hrho hbetaY)).mp hye])

/-- **Counterexample for `bd.tex:146` (`E_*`, `eps = 0`)**: `bd.tex:146` omits `eps = 1`. At the
`BiifT17` parameters (`inter.tex:68`) with `b = 3` and `eps = 0`, we have `1 < R_0` and
`E_* ∈ viroDomain0Repaired`, yet `y_* < c / (rho * betaY)` and `E_*` is locally asymptotically
stable. -/
theorem viroEStar_epsZero_stable_counterexample :
    let lam : ℝ := 36 / 100
    let K : ℝ := 1
    let beta : ℝ := 11 / 100
    let rho : ℝ := 5 / 4
    let betaY : ℝ := 48 / 100
    let gamma : ℝ := 1
    let b : ℝ := 3
    let delta : ℝ := 2 / 10
    let betaV : ℝ := 16 / 100
    let c : ℝ := 36 / 1000
    let eStar := viroEStar lam K beta gamma b delta
    1 < basicReprNumber K beta b delta ∧
      eStar ∈ viroDomain0Repaired beta rho gamma b delta K c ∧
      eStar 1 < c / (rho * betaY) ∧
      (viroJacobian lam K beta rho betaY gamma b delta betaV c 0 eStar).IsHurwitzStable ∧
      ODE.IsLocallyAsymptoticallyStable
        (viroField lam K beta rho betaY gamma b delta betaV c 0) eStar := by
  intro lam K beta rho betaY gamma b delta betaV c eStar
  have hR0 : 1 < basicReprNumber K beta b delta := by
    dsimp only [lam, K, beta, rho, betaY, gamma, b, delta, betaV, c]
    rw [basicReprNumber_def]; norm_num
  have hmem := viroEStar_mem_viroDomain0Repaired (rho := rho) (by norm_num : 0 < lam)
    (by norm_num : 0 < K) (by norm_num : 0 < beta) (by norm_num : 0 < gamma)
    (by norm_num : 0 < delta) (by norm_num : 0 < c) hR0
  have hy_lt : eStar 1 < c / (rho * betaY) := by
    dsimp only [eStar, lam, K, beta, rho, betaY, gamma, b, delta, betaV, c]
    rw [viroEStar_apply_one]; norm_num
  have hneg : rho * betaY * eStar 1 - c < 0 := by
    dsimp only [eStar, lam, K, beta, rho, betaY, gamma, b, delta, betaV, c]
    rw [viroEStar_apply_one]; norm_num
  have hJ3 : (viralJacobian3 lam K beta gamma b delta
      (viralEStar lam K beta gamma b delta)).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_three_iff_minimal, Matrix.trace_fin_three,
      Matrix.det_fin_three, Matrix.principalMinorSum_two_fin_three]
    dsimp only [lam, K, beta, gamma, b, delta]
    simp only [viralJacobian3_0_0, viralJacobian3_0_1, viralJacobian3_0_2,
      viralJacobian3_1_0, viralJacobian3_1_1, viralJacobian3_1_2,
      viralJacobian3_2_0, viralJacobian3_2_1, viralJacobian3_2_2,
      viralEStar_apply_zero, viralEStar_apply_one, viralEStar_apply_two]
    norm_num
  have hJ4 : (viroJacobian lam K beta rho betaY gamma b delta betaV c 0 eStar).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]; intro z hz
    rw [viroJacobian_viroEStar_charpoly] at hz
    simp only [↓reduceIte, map_mul, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap,
      mul_eq_zero] at hz
    rcases hz with hz1 | hz3
    · have hre : z = ((rho * betaY * eStar 1 - c : ℝ) : ℂ) := by
        dsimp only [eStar]; push_cast; exact sub_eq_zero.mp hz1
      rw [hre, Complex.ofReal_re]; exact hneg
    · exact (Matrix.isHurwitzStable_iff.mp hJ3) z hz3
  exact ⟨hR0, hmem, hy_lt, hJ4,
    isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
      (viroField_viroEStar 0 (by norm_num) (by norm_num) (by norm_num)
        (by dsimp only [lam, K, beta, gamma, b, delta]; norm_num))
      (hasFDerivAt_viroField lam K beta rho betaY gamma b delta betaV c 0 eStar) hJ4⟩

end Papers.arxiv_2210_00401
