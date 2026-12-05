module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the behavior of
   multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations",
   arXiv:2201.11099, https://arxiv.org/abs/2201.11099, DOI:
   https://doi.org/10.1016/j.physd.2022.133578. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11099.EulerPoissonSystem
public import Papers.arxiv_2201_11099.Characteristics

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Curve Integration, Variational Jacobian, and Derivative Dynamics

Characteristic radius curve integration (`charRadiusCurve`), variational Jacobian identities
(`charFlowDeriv`, `charVarP1`, `charVarP2`, `charVarQ`, `polarSol_radon_jacobian_eq`), and the
characteristic ODEs for `u = r F_r`, `v = r G_r` and divergences `(D, λ)` for Olga S. Rozanova,
*On the behavior of multidimensional radially symmetric solutions of the repulsive Euler–Poisson
equations* (`arXiv:2201.11099v2`, `Radial_EP_5.tex`, Section 3, lines 464–578).

## Main declarations

* `timeInterval`: forward existence interval `[0, t_*)` with `t_star : WithTop ℝ`.
* `charRadiusCurve`, `characteristic_curve_exists`, `polarSol_eq_charTraj_along_char`:
  integration and uniqueness of radial characteristics `r' = F(t, r) r`.
* `charFlowDeriv`, `charVarP1`, `charVarP2`, `charVarQ`, `polarSol_radon_jacobian_eq`:
  variational Jacobian `q = r_0⁻¹ ∂_{r₀} r(t, r₀)` solving `\eqref{matr}` and the exact density
  ratio formula along characteristics.
* `polarSol_uv_hasDerivWithinAt`, `polarSol_div_hasDerivWithinAt`: characteristic Riccati-coupled
  ODEs `\eqref{uv}` and `\eqref{lamD}`.

## Source correspondence

Corresponds to `Radial_EP_5.tex` (`arXiv:2201.11099v2`): Section 2 characteristic equation
`\eqref{char}` (lines 301–311) and Section 3 derivative equations (`\eqref{DJ}`, `\eqref{2J}`,
`\eqref{lamD}`, `\eqref{uv}`, lines 464–543).

## Formalization Notes

None.
-/

open Filter Interval MeasureTheory Set Topology
open scoped ContDiff NNReal
namespace Papers.arxiv_2201_11099
public noncomputable section

/-! ### 0. Forward Time Intervals `[0, t_*)` -/

/-- Half-open forward time interval `[0, t_*)` for `t_star : WithTop ℝ`. -/
def timeInterval (t_star : WithTop ℝ) : Set ℝ := {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < t_star}
theorem timeInterval_def (t_star : WithTop ℝ) :
    timeInterval t_star = {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < t_star} := by rfl
@[simp, grind =] theorem mem_timeInterval_iff (t_star : WithTop ℝ) (t : ℝ) :
    t ∈ timeInterval t_star ↔ 0 ≤ t ∧ (t : WithTop ℝ) < t_star := by rfl
@[simp, grind =] theorem timeInterval_top : timeInterval ⊤ = Ici (0 : ℝ) := by ext; simp
@[simp, grind =] theorem timeInterval_coe (T : ℝ) :
    timeInterval (T : WithTop ℝ) = Ico 0 T := by ext; simp
theorem timeInterval_subset_Ici (t_star : WithTop ℝ) : timeInterval t_star ⊆ Ici 0 := fun _ h ↦ h.1
theorem zero_mem_timeInterval {t_star : WithTop ℝ} (ht : 0 < t_star) :
    (0 : ℝ) ∈ timeInterval t_star := ⟨le_rfl, ht⟩
theorem convex_timeInterval (t_star : WithTop ℝ) : Convex ℝ (timeInterval t_star) := by
  cases t_star <;> simp [convex_Ici, convex_Ico]
theorem uniqueDiffOn_timeInterval {t_star : WithTop ℝ} (ht : 0 < t_star) :
    UniqueDiffOn ℝ (timeInterval t_star) := by
  cases t_star with
  | top => simpa using uniqueDiffOn_Ici 0
  | coe T => have := WithTop.coe_lt_coe.mp ht; simpa using uniqueDiffOn_Ico 0 T

/-! ### 1. Characteristic Curve Integration for `C¹` Polar Solutions -/

/-- Radial characteristic curve `r(t) = r₀ * exp (∫ τ in 0..t, F̃(τ))` starting at `r₀`. -/
def charRadiusCurve (d : ℕ) (G F : ℝ → ℝ → ℝ) (r₀ t : ℝ) : ℝ :=
  r₀ * Real.exp (∫ τ in (0 : ℝ)..t, (charTraj d (G 0 r₀) (F 0 r₀) τ).2)
theorem charRadiusCurve_def (d : ℕ) (G F : ℝ → ℝ → ℝ) (r₀ t : ℝ) : charRadiusCurve d G F r₀ t =
    r₀ * Real.exp (∫ τ in (0 : ℝ)..t, (charTraj d (G 0 r₀) (F 0 r₀) τ).2) := by rfl
@[simp, grind =] theorem charRadiusCurve_zero (d : ℕ) (G F : ℝ → ℝ → ℝ) (r₀ : ℝ) :
    charRadiusCurve d G F r₀ 0 = r₀ := by simp [charRadiusCurve_def]
@[simp, grind =] theorem charRadiusCurve_origin (d : ℕ) (G F : ℝ → ℝ → ℝ) (t : ℝ) :
    charRadiusCurve d G F 0 t = 0 := by simp [charRadiusCurve_def]
theorem charRadiusCurve_pos (d : ℕ) (G F : ℝ → ℝ → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (t : ℝ) :
    0 < charRadiusCurve d G F r₀ t := mul_pos hr₀ (Real.exp_pos _)
theorem hasDerivAt_charRadiusCurve {d : ℕ} (hd : 2 ≤ d) (G F : ℝ → ℝ → ℝ) {r₀ : ℝ}
    (hG₀ : G 0 r₀ < 1 / (d : ℝ)) (t : ℝ) : HasDerivAt (charRadiusCurve d G F r₀)
      ((charTraj d (G 0 r₀) (F 0 r₀) t).2 * charRadiusCurve d G F r₀ t) t := by
  have hF := (isCharSol_charTraj hd (F₀ := F 0 r₀) hG₀).continuous_F
  refine ((hF.integral_hasStrictDerivAt 0 t).hasDerivAt.exp.const_mul r₀).congr_deriv ?_
  dsimp [charRadiusCurve]; ring

private lemma one_sub_mul_pos {d : ℕ} (hd : 1 ≤ d) {G : ℝ} (hG : G < 1 / (d : ℝ)) :
    0 < 1 - (d : ℝ) * G := by
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm, ← sub_pos] at hG; exact hG
theorem lt_inv_dim_init {d : ℕ} (hd : 2 ≤ d) {F₀ G₀ : ℝ → ℝ}
    (hinit : IsInitialData d F₀ G₀) : ∀ r ≥ 0, G₀ r < 1 / (d : ℝ) :=
  let ⟨_, hG, hn⟩ := (isInitialData_def d F₀ G₀).mp hinit
  lt_inv_dim_of_pos_density_profile (by omega) (hG.of_le one_le_two) fun r hr ↦ by
    rw [← radialDivProfile_def, ← radialDensityProfile_def]; exact hn r hr
private lemma Icc_sub_conv {I : Set ℝ} (hI0 : (0 : ℝ) ∈ I) (hI_sub : I ⊆ Ici 0)
    (hI_conv : Convex ℝ I) {t : ℝ} (ht : t ∈ I) : Icc 0 t ⊆ I := by
  have h := hI_conv.ordConnected.uIcc_subset hI0 ht; rwa [uIcc_of_le (hI_sub ht)] at h
private lemma cont_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hf : ∀ s, HasDerivAt f (f' s) s) : Continuous f :=
  continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt
theorem hasDerivAt_Ici_of_c1 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) {r : ℝ}
    (hr : 0 < r) : HasDerivAt f (derivWithin f (Ici 0) r) r :=
  ((hf.differentiableOn one_ne_zero r hr.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds hr)
theorem isOpen_charDom (d : ℕ) :
    IsOpen ({p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} ×ˢ (univ : Set ℝ)) :=
  (isOpen_lt continuous_fst continuous_const).prod isOpen_univ
private lemma hasFDerivAt_inl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) (y : F) :
    HasFDerivAt (fun p : E ↦ (p, y)) (ContinuousLinearMap.inl ℝ E F) x :=
  ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp)
theorem derivWithin_rad_eq_fderiv {I : Set ℝ} {H : ℝ → ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0)) {t r : ℝ} (ht : t ∈ I) (hr : 0 ≤ r) :
    HasDerivWithinAt (H t) (fderivWithin ℝ (Function.uncurry H) (I ×ˢ Ici 0) (t, r) (0, 1))
      (Ici 0) r ∧ derivWithin (H t) (Ici 0) r =
      fderivWithin ℝ (Function.uncurry H) (I ×ˢ Ici 0) (t, r) (0, 1) := by
  have hd := ((hH.differentiableOn one_ne_zero) (t, r) ⟨ht, hr⟩).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt r ((hasDerivAt_const r t).prodMk (hasDerivAt_id' r)).hasDerivWithinAt
      fun _ hρ ↦ ⟨ht, hρ⟩
  exact ⟨hd, hd.derivWithin (uniqueDiffOn_Ici 0 r hr)⟩
theorem hasDerivWithinAt_along_curve {I J : Set ℝ} (hI : UniqueDiffOn ℝ I) (hJI : J ⊆ I)
    {H : ℝ → ℝ → ℝ} (hH : ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0))
    {r : ℝ → ℝ} (hr_nn : ∀ s ∈ J, 0 ≤ r s) {t r' : ℝ} (ht : t ∈ J)
    (hr_d : HasDerivWithinAt r r' J t) : HasDerivWithinAt (fun s ↦ H s (r s))
      (derivWithin (fun s ↦ H s (r t)) I t + r' * derivWithin (H t) (Ici 0) (r t)) J t := by
  have hHf := ((hH.differentiableOn one_ne_zero) (t, r t) ⟨hJI ht, hr_nn t ht⟩).hasFDerivWithinAt
  have hmI : MapsTo (fun s : ℝ ↦ (s, r t)) I (I ×ˢ Ici 0) := fun _ hs ↦ ⟨hs, hr_nn t ht⟩
  have hmJ : MapsTo (fun s : ℝ ↦ (s, r s)) J (I ×ˢ Ici 0) := fun s hs ↦ ⟨hJI hs, hr_nn s hs⟩
  have hLt := (hHf.comp_hasDerivWithinAt t ((hasDerivAt_id' t).prodMk
    (hasDerivAt_const t (r t))).hasDerivWithinAt hmI).derivWithin (hI t (hJI ht))
  change derivWithin (fun s ↦ H s (r t)) I t = _ at hLt
  refine (hHf.comp_hasDerivWithinAt t ((hasDerivAt_id' t).hasDerivWithinAt.prodMk hr_d)
    hmJ).congr_deriv ?_
  rw [show ((1 : ℝ), r') = (1, 0) + r' • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add, map_smul,
    smul_eq_mul, ← hLt, ← (derivWithin_rad_eq_fderiv hH (hJI ht) (hr_nn t ht)).2]

private lemma eqOn_Icc_charTraj_of_isCharSolOn {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 ≤ T)
    {g f : ℝ → ℝ} (hsol : IsCharSolOn d (Icc 0 T) g f) (hg₀ : g 0 < 1 / (d : ℝ)) :
    EqOn (fun t ↦ (g t, f t)) (charTraj d (g 0) (f 0)) (Icc 0 T) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · intro t ht; rw [Icc_self, mem_singleton_iff] at ht; subst ht; simp [charTraj_zero]
  let c := charTraj d (g 0) (f 0); have hc := isCharSol_charTraj hd (F₀ := f 0) hg₀
  let y : ℝ → ℝ × ℝ := fun t ↦ (g t, f t) - c t
  obtain ⟨M, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hsol.continuousOn_G.abs.add
    (hsol.continuousOn_F.abs.add hc.continuous_F.abs.continuousOn) : ContinuousOn _ (Icc 0 T))
  let K : ℝ := 1 + (2 + 2 * (d : ℝ)) * M
  have hdiff : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt y (charVecField d (g t, f t) - charVecField d (c t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc 0 T ∈ 𝓝[Ici t] t := ht.1.eq_or_lt.elim (fun h ↦ h ▸ mem_of_superset
      (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hT_pos)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩)
      fun h ↦ mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h ht.2)
    have h1 := (isCharSolOn_iff d (Icc 0 T) g f).mp hsol t ⟨ht.1, ht.2.le⟩
    have h2 := (isCharSol_iff d _ _).mp hc t; rw [charVecField_def, charVecField_def]
    exact ((h1.1.prodMk h1.2).mono_of_mem_nhdsWithin hnhds).sub (h2.1.prodMk h2.2).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico 0 T, ‖charVecField d (g t, f t) - charVecField d (c t)‖ ≤ K * ‖y t‖ := by
    intro t ht
    have h0 := (Real.norm_of_nonneg (by positivity :
      0 ≤ |g t| + (|f t| + |(c t).2|))) ▸ hM₀ t ⟨ht.1, ht.2.le⟩
    have hg : |g t| ≤ M := by linarith [abs_nonneg (f t), abs_nonneg (c t).2]
    have hf : |f t| ≤ M := by linarith [abs_nonneg (g t), abs_nonneg (c t).2]
    have hc2 : |(c t).2| ≤ M := by linarith [abs_nonneg (g t), abs_nonneg (f t)]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hg
    have hy1 : |g t - (c t).1| ≤ ‖y t‖ := Real.norm_eq_abs _ ▸ norm_fst_le (y t)
    have hy2 : |f t - (c t).2| ≤ ‖y t‖ := Real.norm_eq_abs _ ▸ norm_snd_le (y t)
    have hMy : 0 ≤ M * ‖y t‖ := mul_nonneg hM0 (norm_nonneg (y t))
    have hdm : 0 ≤ (d : ℝ) * M * ‖y t‖ := by positivity
    rw [charVecField_def, charVecField_def, Prod.norm_def, max_le_iff]; constructor
    · rw [Real.norm_eq_abs, Prod.fst_sub, show f t - (d : ℝ) * f t * g t - ((c t).2 -
        (d : ℝ) * (c t).2 * (c t).1) = (1 - (d : ℝ) * g t) * (f t - (c t).2) -
        (d : ℝ) * (c t).2 * (g t - (c t).1) by ring]
      have h1 : |1 - (d : ℝ) * g t| ≤ 1 + (d : ℝ) * M :=
        (abs_sub 1 _).trans (by rw [abs_one, abs_mul, Nat.abs_cast]; gcongr)
      have h2 : |(d : ℝ) * (c t).2| ≤ (d : ℝ) * M := by rw [abs_mul, Nat.abs_cast]; gcongr
      exact calc |((1 - (d : ℝ) * g t) * (f t - (c t).2) - (d : ℝ) * (c t).2 * (g t - (c t).1))|
          ≤ |(1 - (d : ℝ) * g t) * (f t - (c t).2)| +
            |(d : ℝ) * (c t).2 * (g t - (c t).1)| := abs_sub _ _
        _ = |1 - (d : ℝ) * g t| * |f t - (c t).2| +
            |(d : ℝ) * (c t).2| * |g t - (c t).1| := by rw [abs_mul, abs_mul]
        _ ≤ (1 + (d : ℝ) * M) * ‖y t‖ + (d : ℝ) * M * ‖y t‖ :=
          add_le_add (mul_le_mul h1 hy2 (abs_nonneg _) (by positivity))
            (mul_le_mul h2 hy1 (abs_nonneg _) (by positivity))
        _ ≤ K * ‖y t‖ := by dsimp [K]; linarith
    · rw [Real.norm_eq_abs, Prod.snd_sub, show -f t ^ 2 - g t - (-(c t).2 ^ 2 - (c t).1) =
        -(f t + (c t).2) * (f t - (c t).2) - (g t - (c t).1) by ring]
      have h1 : |-(f t + (c t).2)| ≤ 2 * M := by
        rw [abs_neg]; exact (abs_add_le _ _).trans (by linarith)
      exact calc |-(f t + (c t).2) * (f t - (c t).2) - (g t - (c t).1)|
          ≤ |-(f t + (c t).2) * (f t - (c t).2)| + |g t - (c t).1| := abs_sub _ _
        _ = |-(f t + (c t).2)| * |f t - (c t).2| + |g t - (c t).1| := by rw [abs_mul]
        _ ≤ 2 * M * ‖y t‖ + ‖y t‖ :=
          add_le_add (mul_le_mul h1 hy2 (abs_nonneg _) (by positivity)) hy1
        _ ≤ K * ‖y t‖ := by dsimp [K]; linarith
  exact fun t ht ↦ sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    ((hsol.continuousOn_G.prodMk hsol.continuousOn_F).sub (hc.continuous_G.prodMk
      hc.continuous_F).continuousOn) hdiff (by simp [charTraj_zero]) hbd t ht)

private def clampIcc (a b y : ℝ) : ℝ := max a (min y b)
private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (y : ℝ) : clampIcc a b y ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
private lemma clampIcc_of_mem {a b y : ℝ} (hy : y ∈ Icc a b) : clampIcc a b y = y := by
  dsimp [clampIcc]; rw [min_eq_left hy.2, max_eq_right hy.1]
private lemma cont_clamp (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma isCaratheodory_clamped_logF {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {F : ℝ → ℝ → ℝ} (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ Ici 0))
    {T y_min y_max : ℝ} (hT : 0 < T) (hIT : Icc 0 T ⊆ I) (hym : y_min ≤ y_max) :
    ∃ K : ℝ, 0 ≤ K ∧ ODE.IsCaratheodoryLipschitzOn
      (fun t y ↦ F t (Real.exp (clampIcc y_min y_max y))) 0 T (fun _ ↦ K) := by
  let a := Real.exp y_min; let b := Real.exp y_max
  have ha : 0 < a := Real.exp_pos _; have hb : 0 < b := Real.exp_pos _
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      (hF.continuousOn_fderivWithin (hI.prod (uniqueDiffOn_Ici 0)) le_rfl)).mono
      fun _ hp ↦ ⟨hIT hp.1, ha.le.trans hp.2.1⟩ : ContinuousOn _ (Icc 0 T ×ˢ Icc a b))
  have hFy : ∀ y, ContinuousOn (fun t ↦ F t (Real.exp (clampIcc y_min y_max y))) (Icc 0 T) :=
    fun y ↦ hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ ht ↦ ⟨hIT ht, (Real.exp_pos _).le⟩
  refine ⟨max L₀ 0 * b, mul_nonneg (le_max_right L₀ 0) hb.le, hT.le,
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ mul_nonneg (le_max_right L₀ 0) hb.le,
    fun y ↦ (hFy y).aestronglyMeasurable measurableSet_Icc, (hFy 0).integrableOn_Icc,
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht y₁ y₂ ↦ ?_)⟩
  have hc₁ := clampIcc_mem hym y₁; have hc₂ := clampIcc_mem hym y₂
  have hF_lip := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F t)
    (fun (ρ : ℝ) (hρ : ρ ∈ Icc a b) ↦ (derivWithin_rad_eq_fderiv hF (hIT ht)
      (ha.le.trans hρ.1)).1.mono fun (_ : ℝ) (hz : _ ∈ Icc a b) ↦ ha.le.trans hz.1)
    (fun ρ hρ ↦ (hL₀ (t, ρ) ⟨ht, hρ⟩).trans (le_max_left L₀ 0))
    ⟨Real.exp_le_exp.mpr hc₂.1, Real.exp_le_exp.mpr hc₂.2⟩
    ⟨Real.exp_le_exp.mpr hc₁.1, Real.exp_le_exp.mpr hc₁.2⟩
  have hexp := (convex_Icc y_min y_max).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) (fun x hx ↦
      (Real.norm_of_nonneg (Real.exp_pos _).le).symm ▸ Real.exp_le_exp.mpr hx.2) hc₂ hc₁
  have hcl : |clampIcc y_min y_max y₁ - clampIcc y_min y_max y₂| ≤ |y₁ - y₂| :=
    (abs_max_sub_max_le_max y_min _ y_min _).trans
      (by simpa [abs_nonneg] using abs_min_sub_min_le_max y₁ y_max y₂ y_max)
  simp only [Real.norm_eq_abs] at hF_lip hexp ⊢; rw [mul_assoc]
  exact hF_lip.trans (mul_le_mul_of_nonneg_left
    (hexp.trans (mul_le_mul_of_nonneg_left hcl hb.le)) (le_max_right L₀ 0))

private lemma polarSol_charPair_on_Icc {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G) {T : ℝ} (hT : 0 ≤ T)
    (hIT : Icc 0 T ⊆ I) {r : ℝ → ℝ} (hr_nn : ∀ t ∈ Icc 0 T, 0 ≤ r t)
    (hr_d : ∀ t ∈ Icc 0 T, HasDerivWithinAt r (F t (r t) * r t) (Icc 0 T) t)
    (hG₀ : G 0 (r 0) < 1 / (d : ℝ)) :
    ∀ t ∈ Icc 0 T, G t (r t) = (charTraj d (G 0 (r 0)) (F 0 (r 0)) t).1 ∧
      F t (r t) = (charTraj d (G 0 (r 0)) (F 0 (r 0)) t).2 := by
  have hp := (isPolarColdPlasmaSolOn_def d I F G).mp hpol
  have heq := eqOn_Icc_charTraj_of_isCharSolOn hd hT ((isCharSolOn_iff d (Icc 0 T) _ _).mpr
    fun t ht ↦ ⟨(hasDerivWithinAt_along_curve hI hIT hp.2.1 hr_nn ht (hr_d t ht)).congr_deriv
      (by linarith [hp.2.2.1 t (hIT ht) (r t) (hr_nn t ht)]),
      (hasDerivWithinAt_along_curve hI hIT hp.1 hr_nn ht (hr_d t ht)).congr_deriv
      (by linarith [hp.2.2.2 t (hIT ht) (r t) (hr_nn t ht)])⟩) hG₀
  exact fun t ht ↦ ⟨congrArg Prod.fst (heq ht), congrArg Prod.snd (heq ht)⟩

private lemma characteristic_curve_on_Icc {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hG₀ : G 0 r₀ < 1 / (d : ℝ)) {T : ℝ} (hT : 0 ≤ T) (hIT : Icc 0 T ⊆ I) :
    (∀ t ∈ Icc 0 T, G t (charRadiusCurve d G F r₀ t) = (charTraj d (G 0 r₀) (F 0 r₀) t).1 ∧
      F t (charRadiusCurve d G F r₀ t) = (charTraj d (G 0 r₀) (F 0 r₀) t).2) ∧
    ∀ r₁ : ℝ → ℝ, r₁ 0 = r₀ →
      (∀ t ∈ Icc 0 T, 0 < r₁ t ∧ HasDerivWithinAt r₁ (F t (r₁ t) * r₁ t) (Icc 0 T) t) →
      EqOn r₁ (charRadiusCurve d G F r₀) (Icc 0 T) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · exact ⟨fun t ht ↦ by rw [Icc_self, mem_singleton_iff] at ht; subst ht; simp [charTraj_zero],
      fun r₁ hr₁0 _ t ht ↦ by rw [Icc_self, mem_singleton_iff] at ht; subst ht; simp [hr₁0]⟩
  have hp := (isPolarColdPlasmaSolOn_def d I F G).mp hpol
  let f_ref : ℝ → ℝ := fun τ ↦ (charTraj d (G 0 r₀) (F 0 r₀) τ).2
  have hf_cont : Continuous f_ref := (isCharSol_charTraj hd (F₀ := F 0 r₀) hG₀).continuous_F
  have hr_eq : ∀ r₁ : ℝ → ℝ, r₁ 0 = r₀ →
      (∀ t ∈ Icc 0 T, 0 < r₁ t ∧ HasDerivWithinAt r₁ (F t (r₁ t) * r₁ t) (Icc 0 T) t) →
      EqOn r₁ (charRadiusCurve d G F r₀) (Icc 0 T) := fun r₁ hr₁0 hr₁_d t ht ↦ by
    have hc1 := polarSol_charPair_on_Icc hd hI hpol hT_pos.le hIT
      (fun s hs ↦ (hr₁_d s hs).1.le) (fun s hs ↦ (hr₁_d s hs).2) (by rwa [hr₁0])
    simpa [charRadiusCurve_def, hr₁0, f_ref] using charRadius_eq_exp (convex_Icc 0 T)
      (fun s hs ↦ (hr₁_d s hs).2.congr_deriv (by dsimp [f_ref]; rw [(hc1 s hs).2, hr₁0]))
      hf_cont.continuousOn ⟨le_rfl, hT_pos.le⟩ ht
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.continuousOn : ContinuousOn f_ref (Icc 0 T))
  let B := max M₀ 0 + 1; let y₀ := Real.log r₀
  let y_min := y₀ - (B * T + 1); let y_max := y₀ + (B * T + 1)
  have hym : y_min ≤ y_max := by dsimp [y_min, y_max, B]; nlinarith [le_max_right M₀ 0]
  obtain ⟨K, _, hcar⟩ := isCaratheodory_clamped_logF hI hp.1 hT_pos hIT hym
  let y := hcar.forwardSol y₀; have hy_cont := hcar.continuousOn_forwardSol y₀
  have hy0 : y 0 = y₀ := hcar.forwardSol_initial y₀
  have hy0_exp : Real.exp (y 0) = r₀ := by rw [hy0, Real.exp_log hr₀]
  let f_clamp : ℝ → ℝ → ℝ := fun t z ↦ F t (Real.exp (clampIcc y_min y_max z))
  have hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f_clamp t (y t)) (Icc 0 T) t := fun t ht ↦ by
    let g_ext : ℝ → ℝ := fun s ↦ f_clamp (clampIcc 0 T s) (y (clampIcc 0 T s))
    have hg_c : Continuous g_ext := hp.1.continuousOn.comp_continuous
      ((cont_clamp 0 T).prodMk (Real.continuous_exp.comp ((cont_clamp y_min y_max).comp
        (hy_cont.comp_continuous (cont_clamp 0 T) fun s ↦ clampIcc_mem hT_pos.le s))))
      fun s ↦ ⟨hIT (clampIcc_mem hT_pos.le s), (Real.exp_pos _).le⟩
    have heq : EqOn (fun u ↦ y₀ + ∫ s in (0 : ℝ)..u, g_ext s) y (Icc 0 T) := fun u hu ↦ by
      change y₀ + ∫ s in (0 : ℝ)..u, g_ext s = hcar.forwardSol y₀ u
      rw [hcar.forwardSol_eq_add_intervalIntegral y₀ u hu]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le hu.1] at hs
      simp only [g_ext, f_clamp, y, clampIcc_of_mem ⟨hs.1, hs.2.trans hu.2⟩]
    simpa only [g_ext, clampIcc_of_mem ht] using ((hg_c.integral_hasStrictDerivAt 0
      t).hasDerivAt.const_add y₀).hasDerivWithinAt.congr (fun u hu ↦ (heq hu).symm) (heq ht).symm
  have hy_trap : ∀ t ∈ Icc 0 T, y t ∈ Icc y_min y_max := by
    by_contra! hnot; obtain ⟨tbad, htbad, hnot_Icc⟩ := hnot
    let E : Set ℝ := {t ∈ Icc 0 T | B * T + 1 ≤ |y t - y₀|}
    have hbad : tbad ∈ E := ⟨htbad, by rcases not_and_or.mp hnot_Icc with h | h <;>
      dsimp [y_min, y_max] at h <;> linarith [neg_le_abs (y tbad - y₀), le_abs_self (y tbad - y₀)]⟩
    let τ := sInf E
    have hτ_E : τ ∈ E := ((hy_cont.sub continuousOn_const).abs.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csInf_mem ⟨tbad, hbad⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have hB0 : 0 ≤ B - 1 := by dsimp [B]; linarith [le_max_right M₀ 0]
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_E.1.1 fun h0 ↦ by
      have := hτ_E.2; rw [← h0, hy0, sub_self, abs_zero] at this; nlinarith
    have hy_τ : ∀ s ∈ Icc 0 τ, y s ∈ Icc y_min y_max := fun s hs ↦ by
      have hm : ∀ u ∈ Ico 0 τ, |y u - y₀| ≤ B * T + 1 := fun u hu ↦ le_of_lt <| lt_of_not_ge
        fun h ↦ notMem_of_lt_csInf hu.2 ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hu.1, hu.2.le.trans hτ_E.1.2⟩, h⟩
      have hle : |y s - y₀| ≤ B * T + 1 := hs.2.eq_or_lt.elim (fun h ↦ h ▸
        isClosed_Iic.mem_of_tendsto (((hy_cont τ hτ_E.1).sub continuousWithinAt_const).abs.mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hτ_pos)
            fun u hu ↦ ⟨hu.1.le, hu.2.le.trans hτ_E.1.2⟩)))
          (Eventually.mono (Ioo_mem_nhdsLT hτ_pos) fun u hu ↦ hm u ⟨hu.1.le, hu.2⟩))
        fun h ↦ hm s ⟨hs.1, h⟩
      exact ⟨by dsimp [y_min]; linarith [(abs_le.mp hle).1],
        by dsimp [y_max]; linarith [(abs_le.mp hle).2]⟩
    have hcl_τ : ∀ s ∈ Icc 0 τ, f_clamp s (y s) = F s (Real.exp (y s)) := fun s hs ↦ by
      dsimp [f_clamp]; rw [clampIcc_of_mem (hy_τ s hs)]
    have hchar_τ := polarSol_charPair_on_Icc hd hI hpol hτ_pos.le
      (fun _ hs ↦ hIT ⟨hs.1, hs.2.trans hτ_E.1.2⟩) (fun _ _ ↦ (Real.exp_pos _).le)
      (fun s hs ↦ ((hcl_τ s hs ▸ (hy_deriv s ⟨hs.1, hs.2.trans hτ_E.1.2⟩).mono
        (Icc_subset_Icc_right hτ_E.1.2)).exp).congr_deriv (by ring)) (by rwa [hy0_exp])
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
      (f := fun s ↦ f_clamp s (y s)) (C := B - 1) fun s hs ↦ by
        rw [uIoc_of_le hτ_pos.le] at hs
        rw [Real.norm_eq_abs, hcl_τ s ⟨hs.1.le, hs.2⟩, (hchar_τ s ⟨hs.1.le, hs.2⟩).2, hy0_exp]
        have hle := hM₀ s ⟨hs.1.le, hs.2.trans hτ_E.1.2⟩
        rw [Real.norm_eq_abs] at hle; dsimp [B, f_ref]; linarith [le_max_left M₀ 0]
    have hi := hcar.forwardSol_eq_add_intervalIntegral y₀ τ hτ_E.1
    rw [← sub_eq_iff_eq_add'.mpr hi, Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ_pos.le] at hn
    linarith [hτ_E.2, (by nlinarith [hτ_E.1.2] : (B - 1) * τ ≤ (B - 1) * T)]
  let r_sol : ℝ → ℝ := fun t ↦ Real.exp (y t)
  have hr_sol_d : ∀ t ∈ Icc 0 T, HasDerivWithinAt r_sol (F t (r_sol t) * r_sol t) (Icc 0 T) t :=
    fun t ht ↦ ((show f_clamp t (y t) = F t (r_sol t) by
      dsimp [f_clamp, r_sol]; rw [clampIcc_of_mem (hy_trap t ht)]).symm ▸
      (hy_deriv t ht).exp).congr_deriv (by ring)
  have hchar_sol := polarSol_charPair_on_Icc hd hI hpol hT_pos.le hIT
    (fun _ _ ↦ (Real.exp_pos _).le) hr_sol_d (by rwa [show Real.exp (y 0) = r₀ from hy0_exp])
  have hr_sol_eq := hr_eq r_sol hy0_exp fun t ht ↦ ⟨Real.exp_pos _, hr_sol_d t ht⟩
  refine ⟨fun t ht ↦ ?_, hr_eq⟩
  have h := hchar_sol t ht; change G t (r_sol t) = _ ∧ F t (r_sol t) = _ at h
  rwa [hy0_exp, hr_sol_eq ht] at h

/-- **Characteristic ODE integration and uniqueness**: along `r = charRadiusCurve d G F r₀`,
`r' = F(t, r) r`, `r(0) = r₀`, `(G, F)` matches `charTraj`, and positive solutions are unique. -/
theorem characteristic_curve_exists {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ}
    (hI0 : (0 : ℝ) ∈ I) (hI_sub : I ⊆ Ici 0) (hI_conv : Convex ℝ I) (hI_ud : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hG₀ : G 0 r₀ < 1 / (d : ℝ)) :
    let r := charRadiusCurve d G F r₀
    r 0 = r₀ ∧ (∀ t ∈ I, 0 < r t ∧ HasDerivWithinAt r (F t (r t) * r t) I t) ∧
    (∀ t ∈ I, G t (r t) = (charTraj d (G 0 r₀) (F 0 r₀) t).1 ∧
      F t (r t) = (charTraj d (G 0 r₀) (F 0 r₀) t).2) ∧
    ∀ r₁ : ℝ → ℝ, r₁ 0 = r₀ →
      (∀ t ∈ I, 0 < r₁ t ∧ HasDerivWithinAt r₁ (F t (r₁ t) * r₁ t) I t) → EqOn r₁ r I := by
  intro r; have hIT : ∀ {t : ℝ}, t ∈ I → Icc 0 t ⊆ I := fun ht ↦ Icc_sub_conv hI0 hI_sub hI_conv ht
  have hchar : ∀ t ∈ I, G t (r t) = (charTraj d (G 0 r₀) (F 0 r₀) t).1 ∧
      F t (r t) = (charTraj d (G 0 r₀) (F 0 r₀) t).2 := fun t ht ↦
    (characteristic_curve_on_Icc hd hI_ud hpol hr₀ hG₀ (hI_sub ht) (hIT ht)).1 t ⟨hI_sub ht, le_rfl⟩
  refine ⟨charRadiusCurve_zero d G F r₀, fun t ht ↦ ⟨charRadiusCurve_pos d G F hr₀ t, by
      have hd_r := (hasDerivAt_charRadiusCurve hd G F hG₀ t).hasDerivWithinAt (s := I)
      rwa [← (hchar t ht).2] at hd_r⟩, hchar, fun r₁ hr₁0 hr₁_d t ht ↦
    (characteristic_curve_on_Icc hd hI_ud hpol hr₀ hG₀ (hI_sub ht) (hIT ht)).2 r₁ hr₁0
      (fun s hs ↦ ⟨(hr₁_d s (hIT ht hs)).1, (hr₁_d s (hIT ht hs)).2.mono (hIT ht)⟩)
      ⟨hI_sub ht, le_rfl⟩⟩

/-- Along any characteristic from `r₀ ≥ 0` with `G 0 r₀ < 1 / d`, `(G(t, r(t)), F(t, r(t)))`
equals `charTraj d (G 0 r₀) (F 0 r₀) t` for all `t ∈ I`. -/
theorem polarSol_eq_charTraj_along_char {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ}
    (hI0 : (0 : ℝ) ∈ I) (hI_sub : I ⊆ Ici 0) (hI_conv : Convex ℝ I) (hI_ud : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hG₀ : G 0 r₀ < 1 / (d : ℝ)) {t : ℝ} (ht : t ∈ I) :
    G t (charRadiusCurve d G F r₀ t) = (charTraj d (G 0 r₀) (F 0 r₀) t).1 ∧
    F t (charRadiusCurve d G F r₀ t) = (charTraj d (G 0 r₀) (F 0 r₀) t).2 := by
  rcases hr₀.eq_or_lt with rfl | hr₀_pos
  · simp only [charRadiusCurve_origin]
    exact polarSol_charPair_on_Icc hd hI_ud hpol (hI_sub ht)
      (Icc_sub_conv hI0 hI_sub hI_conv ht) (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ (hasDerivWithinAt_const _ _ 0).congr_deriv (by ring)) hG₀ t ⟨hI_sub ht, le_rfl⟩
  · exact (characteristic_curve_exists hd hI0 hI_sub hI_conv hI_ud hpol hr₀_pos hG₀).2.2.1 t ht

/-! ### 2. Variational Jacobian Identity Along Characteristics -/

/-- Directional derivative of `charTraj d · · t` wrt `(G₀, F₀)` in direction `(δG, δF)`. -/
def charFlowDeriv (d : ℕ) (G₀ F₀ δG δF t : ℝ) : ℝ × ℝ :=
  fderiv ℝ (fun p : ℝ × ℝ ↦ charTraj d p.1 p.2 t) (G₀, F₀) (δG, δF)
theorem charFlowDeriv_def (d : ℕ) (G₀ F₀ δG δF t : ℝ) : charFlowDeriv d G₀ F₀ δG δF t =
    fderiv ℝ (fun p : ℝ × ℝ ↦ charTraj d p.1 p.2 t) (G₀, F₀) (δG, δF) := by rfl
@[simp, grind =] theorem charFlowDeriv_zero (d : ℕ) (G₀ F₀ δG δF : ℝ) :
    charFlowDeriv d G₀ F₀ δG δF 0 = (δG, δF) := by
  rw [charFlowDeriv_def, show (fun p : ℝ × ℝ ↦ charTraj d p.1 p.2 0) = id from
    funext fun p ↦ charTraj_zero d p.1 p.2, fderiv_id]; rfl
/-- Lagrangian velocity variation `p₁(t) = r₀ ∂_{r₀} F̃(t, r₀)`. -/
def charVarP1 (d : ℕ) (G₀ F₀ : ℝ → ℝ) (r₀ t : ℝ) : ℝ :=
  r₀ * deriv (fun ρ ↦ (charTraj d (G₀ ρ) (F₀ ρ) t).2) r₀
theorem charVarP1_def (d : ℕ) (G₀ F₀ : ℝ → ℝ) (r₀ t : ℝ) :
    charVarP1 d G₀ F₀ r₀ t = r₀ * deriv (fun ρ ↦ (charTraj d (G₀ ρ) (F₀ ρ) t).2) r₀ := by rfl
/-- Lagrangian field variation `p₂(t) = r₀ ∂_{r₀} G̃(t, r₀)`. -/
def charVarP2 (d : ℕ) (G₀ F₀ : ℝ → ℝ) (r₀ t : ℝ) : ℝ :=
  r₀ * deriv (fun ρ ↦ (charTraj d (G₀ ρ) (F₀ ρ) t).1) r₀
theorem charVarP2_def (d : ℕ) (G₀ F₀ : ℝ → ℝ) (r₀ t : ℝ) :
    charVarP2 d G₀ F₀ r₀ t = r₀ * deriv (fun ρ ↦ (charTraj d (G₀ ρ) (F₀ ρ) t).1) r₀ := by rfl
/-- Variational Jacobian `q(t) = 1 + ∫ τ in 0..t, p₁(τ)`. -/
def charVarQ (d : ℕ) (G₀ F₀ : ℝ → ℝ) (r₀ t : ℝ) : ℝ :=
  1 + ∫ τ in (0 : ℝ)..t, charVarP1 d G₀ F₀ r₀ τ
theorem charVarQ_def (d : ℕ) (G₀ F₀ : ℝ → ℝ) (r₀ t : ℝ) :
    charVarQ d G₀ F₀ r₀ t = 1 + ∫ τ in (0 : ℝ)..t, charVarP1 d G₀ F₀ r₀ τ := by rfl
@[simp, grind =] theorem charVarQ_zero (d : ℕ) (G₀ F₀ : ℝ → ℝ) (r₀ : ℝ) :
    charVarQ d G₀ F₀ r₀ 0 = 1 := by simp [charVarQ_def]
@[simp, grind =] theorem charVarP1_origin (d : ℕ) (G₀ F₀ : ℝ → ℝ) (t : ℝ) :
    charVarP1 d G₀ F₀ 0 t = 0 := by simp [charVarP1_def]
@[simp, grind =] theorem charVarP2_origin (d : ℕ) (G₀ F₀ : ℝ → ℝ) (t : ℝ) :
    charVarP2 d G₀ F₀ 0 t = 0 := by simp [charVarP2_def]
@[simp, grind =] theorem charVarQ_origin (d : ℕ) (G₀ F₀ : ℝ → ℝ) (t : ℝ) :
    charVarQ d G₀ F₀ 0 t = 1 := by simp [charVarQ_def]

theorem charFlowDeriv_eq_fderivWithin {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) (δG δF t : ℝ) :
    charFlowDeriv d G₀ F₀ δG δF t = fderivWithin ℝ
      (fun q : (ℝ × ℝ) × ℝ ↦ charTraj d q.1.1 q.1.2 q.2)
      ({p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} ×ˢ univ) ((G₀, F₀), t) ((δG, δF), 0) := by
  have hm : ((G₀, F₀), t) ∈ ({p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} ×ˢ univ) := ⟨hG₀, mem_univ _⟩
  have hd1 := ((contDiffOn_charTraj hd).contDiffAt
    ((isOpen_charDom d).mem_nhds hm)).differentiableAt (by simp)
  rw [charFlowDeriv_def, fderivWithin_eq_fderiv ((isOpen_charDom d).uniqueDiffWithinAt hm) hd1,
    show (fun x : ℝ × ℝ ↦ charTraj d x.1 x.2 t) =
      (fun q : (ℝ × ℝ) × ℝ ↦ charTraj d q.1.1 q.1.2 q.2) ∘ (fun x ↦ (x, t)) from rfl,
    (hd1.hasFDerivAt.comp (G₀, F₀) (hasFDerivAt_inl (G₀, F₀) t)).fderiv]; rfl

private lemma hasDerivAt_charFlowDeriv {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) (δG δF t : ℝ) : HasDerivAt (charFlowDeriv d G₀ F₀ δG δF)
      ((1 - (d : ℝ) * (charTraj d G₀ F₀ t).1) * (charFlowDeriv d G₀ F₀ δG δF t).2 -
          (d : ℝ) * (charTraj d G₀ F₀ t).2 * (charFlowDeriv d G₀ F₀ δG δF t).1,
        -2 * (charTraj d G₀ F₀ t).2 * (charFlowDeriv d G₀ F₀ δG δF t).2 -
          (charFlowDeriv d G₀ F₀ δG δF t).1) t := by
  let ψ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ charTraj d q.1.1 q.1.2 q.2
  have hψ_at : ∀ s : ℝ, ContDiffAt ℝ (⊤ : ℕ∞) ψ ((G₀, F₀), s) := fun s ↦
    (contDiffOn_charTraj hd).contDiffAt ((isOpen_charDom d).mem_nhds ⟨hG₀, mem_univ _⟩)
  have hDψ : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) ((G₀, F₀), t)) ((G₀, F₀), t) :=
    ((((hψ_at t).of_le (by simp)).fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h_w_eq : (fun s ↦ fderiv ℝ ψ ((G₀, F₀), s) ((δG, δF), (0 : ℝ))) =
      charFlowDeriv d G₀ F₀ δG δF := funext fun s ↦ by
    rw [charFlowDeriv_eq_fderivWithin hd hG₀ δG δF s,
      fderivWithin_eq_fderiv ((isOpen_charDom d).uniqueDiffWithinAt ⟨hG₀, mem_univ _⟩)
        ((hψ_at s).differentiableAt (by simp))]
  have h_tl : HasDerivAt (charFlowDeriv d G₀ F₀ δG δF) (fderiv ℝ (fderiv ℝ ψ) ((G₀, F₀), t)
      (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) ((δG, δF), (0 : ℝ))) t := by
    rw [← h_w_eq]
    exact ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((δG, δF), (0 : ℝ))).hasFDerivAt.comp
      ((G₀, F₀), t) hDψ).comp_hasDerivAt t ((hasDerivAt_const t _).prodMk (hasDerivAt_id' t))
  have h_p_ev : (fun p : ℝ × ℝ ↦ fderiv ℝ ψ (p, t) (((0 : ℝ), (0 : ℝ)), (1 : ℝ))) =ᶠ[𝓝 (G₀, F₀)]
      (fun p : ℝ × ℝ ↦ charVecField d (charTraj d p.1 p.2 t)) := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hG₀] with p hp
    have ht := (isCharSol_iff d _ _).mp (isCharSol_charTraj hd (F₀ := p.2) hp) t
    exact ((((contDiffOn_charTraj hd).contDiffAt ((isOpen_charDom d).mem_nhds
      ⟨hp, mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t p).prodMk (hasDerivAt_id' t))).unique
      (by rw [charVecField_def]; exact ht.1.prodMk ht.2)
  have h_rhs_d1 : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ ψ (p, t) (((0 : ℝ), (0 : ℝ)), (1 : ℝ)))
      (((fderiv ℝ (fderiv ℝ ψ) ((G₀, F₀), t)).comp
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)).flip (((0 : ℝ), (0 : ℝ)), (1 : ℝ))) (G₀, F₀) :=
    (((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (((0 : ℝ), (0 : ℝ)), (1 : ℝ))).hasFDerivAt.comp
      ((G₀, F₀), t) hDψ).comp (G₀, F₀) (hasFDerivAt_inl (G₀, F₀) t)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
  have h_td := ((hψ_at t).differentiableAt (by simp)).hasFDerivAt.comp (G₀, F₀)
    (hasFDerivAt_inl (G₀, F₀) t)
  have hc1 := h_td.fst
  have hc2 := h_td.snd
  have h_cv : HasFDerivAt (fun p : ℝ × ℝ ↦ charVecField d (ψ (p, t))) _ (G₀, F₀) :=
    ((hc2.sub ((hc2.mul hc1).const_mul (d : ℝ))).prodMk
      ((hc2.mul hc2).neg.sub hc1)).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
        dsimp only; rw [charVecField_def]; ext <;> dsimp [ψ] <;> ring)
  have h_eval := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (δG, δF))
    ((h_rhs_d1.congr_of_eventuallyEq h_p_ev.symm).unique h_cv)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.prod_apply, sub_apply, smul_apply,
    neg_apply, add_apply, smul_eq_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply] at h_eval
  rw [show (fderiv ℝ ψ ((G₀, F₀), t)) ((δG, δF), (0 : ℝ)) = charFlowDeriv d G₀ F₀ δG δF t from
    congrFun h_w_eq t] at h_eval
  refine h_tl.congr_deriv ?_
  rw [((hψ_at t).isSymmSndFDerivAt (by simp)).eq (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) ((δG, δF), 0),
    h_eval]
  ext <;> dsimp [ψ] <;> ring

theorem charVarPair_eq_charFlowDeriv {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ → ℝ}
    (hG₀_c1 : ContDiffOn ℝ 1 G₀ (Ici 0)) (hF₀_c1 : ContDiffOn ℝ 1 F₀ (Ici 0))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hG₀_lt : G₀ r₀ < 1 / (d : ℝ)) (t : ℝ) :
    (charVarP2 d G₀ F₀ r₀ t, charVarP1 d G₀ F₀ r₀ t) = charFlowDeriv d (G₀ r₀) (F₀ r₀)
      (r₀ * derivWithin G₀ (Ici 0) r₀) (r₀ * derivWithin F₀ (Ici 0) r₀) t := by
  have h_td : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ charTraj d p.1 p.2 t) (G₀ r₀, F₀ r₀) :=
    (((contDiffOn_charTraj hd).contDiffAt ((isOpen_charDom d).mem_nhds
      ⟨hG₀_lt, mem_univ _⟩)).differentiableAt (by simp)).comp (G₀ r₀, F₀ r₀)
      (differentiableAt_id.prodMk (differentiableAt_const t))
  have hc := h_td.hasFDerivAt.comp_hasDerivAt r₀
    ((hasDerivAt_Ici_of_c1 hG₀_c1 hr₀).prodMk (hasDerivAt_Ici_of_c1 hF₀_c1 hr₀))
  have hf := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r₀ hc).deriv
  have hs := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r₀ hc).deriv
  change deriv (fun ρ ↦ (charTraj d (G₀ ρ) (F₀ ρ) t).1) r₀ = _ at hf
  change deriv (fun ρ ↦ (charTraj d (G₀ ρ) (F₀ ρ) t).2) r₀ = _ at hs
  have hsm : r₀ • (derivWithin G₀ (Ici 0) r₀, derivWithin F₀ (Ici 0) r₀) =
      (r₀ * derivWithin G₀ (Ici 0) r₀, r₀ * derivWithin F₀ (Ici 0) r₀) := by ext <;> simp
  have hlin := (fderiv ℝ (fun p : ℝ × ℝ ↦ charTraj d p.1 p.2 t) (G₀ r₀, F₀ r₀)).map_smul r₀
    (derivWithin G₀ (Ici 0) r₀, derivWithin F₀ (Ici 0) r₀)
  rw [charVarP2_def, charVarP1_def, hf, hs, charFlowDeriv_def, ← hsm, hlin]; rfl

theorem hasDerivAt_charVar_matr {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ → ℝ}
    (hG₀_c1 : ContDiffOn ℝ 1 G₀ (Ici 0)) (hF₀_c1 : ContDiffOn ℝ 1 F₀ (Ici 0))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hG₀_lt : G₀ r₀ < 1 / (d : ℝ)) (t : ℝ) :
    let q := charVarQ d G₀ F₀ r₀; let p₁ := charVarP1 d G₀ F₀ r₀; let p₂ := charVarP2 d G₀ F₀ r₀
    let c := charTraj d (G₀ r₀) (F₀ r₀) t
    q 0 = 1 ∧ p₁ 0 = r₀ * derivWithin F₀ (Ici 0) r₀ ∧ p₂ 0 = r₀ * derivWithin G₀ (Ici 0) r₀ ∧
    HasDerivAt q (p₁ t) t ∧ HasDerivAt p₁ (-2 * c.2 * p₁ t - p₂ t) t ∧
    HasDerivAt p₂ ((1 - (d : ℝ) * c.1) * p₁ t - (d : ℝ) * c.2 * p₂ t) t := by
  intro q p₁ p₂ c
  have hpair : (fun s ↦ (p₂ s, p₁ s)) = charFlowDeriv d (G₀ r₀) (F₀ r₀)
      (r₀ * derivWithin G₀ (Ici 0) r₀) (r₀ * derivWithin F₀ (Ici 0) r₀) :=
    funext (charVarPair_eq_charFlowDeriv hd hG₀_c1 hF₀_c1 hr₀ hG₀_lt)
  have hd_flow := hasDerivAt_charFlowDeriv hd (F₀ := F₀ r₀) hG₀_lt
    (r₀ * derivWithin G₀ (Ici 0) r₀) (r₀ * derivWithin F₀ (Ici 0) r₀)
  have hp₁_cont : Continuous p₁ := (continuous_snd.comp (cont_of_deriv hd_flow)).congr
    fun s ↦ congrArg Prod.snd (congrFun hpair s).symm
  have h0 := congrFun hpair 0; rw [charFlowDeriv_zero] at h0
  refine ⟨charVarQ_zero d G₀ F₀ r₀, congrArg Prod.snd h0, congrArg Prod.fst h0, ?_,
    by have h2 := (hd_flow t).snd; rwa [← hpair] at h2,
    by have h1 := (hd_flow t).fst; rwa [← hpair] at h1⟩
  rw [show q = fun t ↦ 1 + ∫ τ in (0 : ℝ)..t, p₁ τ from funext (charVarQ_def d G₀ F₀ r₀)]
  exact (hp₁_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add 1

theorem hasDerivAt_charRadius_rad_open {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ → ℝ} {u : Set ℝ}
    (hu : IsOpen u) {r₀ : ℝ} (hr₀ : r₀ ∈ u) (hG₀_c1 : ContDiffOn ℝ 1 G₀ u)
    (hF₀_c1 : ContDiffOn ℝ 1 F₀ u) (hG₀_lt : ∀ ρ ∈ u, G₀ ρ < 1 / (d : ℝ)) (t : ℝ) :
    HasDerivAt (fun ρ ↦ ρ * Real.exp (∫ τ in (0 : ℝ)..t, (charTraj d (G₀ ρ) (F₀ ρ) τ).2))
      (Real.exp (∫ τ in (0 : ℝ)..t, (charTraj d (G₀ r₀) (F₀ r₀) τ).2) *
        charVarQ d G₀ F₀ r₀ t) r₀ := by
  let g : ℝ → ℝ → ℝ := fun ρ τ ↦ (charTraj d (G₀ ρ) (F₀ ρ) τ).2
  have hg_c1 : ContDiffOn ℝ 1 g.uncurry (u ×ˢ univ) := contDiff_snd.contDiffOn.comp
    (((contDiffOn_charTraj hd).of_le (by simp)).comp
      (((hG₀_c1.comp contDiff_fst.contDiffOn fun _ (h : _ ∈ u ×ˢ (univ : Set ℝ)) ↦ h.1).prodMk
        (hF₀_c1.comp contDiff_fst.contDiffOn fun _ (h : _ ∈ u ×ˢ (univ : Set ℝ)) ↦ h.1)).prodMk
          contDiff_snd.contDiffOn) fun _ hq ↦ ⟨hG₀_lt _ hq.1, mem_univ _⟩) (mapsTo_univ _ _)
  have hint_fd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (a := 0)
    (b := t) (hu.mem_nhds hr₀) (hg_c1.mono (prod_mono_right (subset_univ _)))
  have hS_open : IsOpen (u ×ˢ (univ : Set ℝ)) := hu.prod isOpen_univ
  have hEq : (fun τ ↦ fderiv ℝ (fun x ↦ g x τ) r₀) = fun τ ↦
      (fderivWithin ℝ g.uncurry (u ×ˢ univ) (r₀, τ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    funext fun τ ↦ by
      have hd1 := (hg_c1.contDiffAt (hS_open.mem_nhds (x := (r₀, τ))
        ⟨hr₀, mem_univ _⟩)).differentiableAt one_ne_zero
      rw [fderivWithin_eq_fderiv (hS_open.uniqueDiffWithinAt ⟨hr₀, mem_univ _⟩) hd1]
      exact (hd1.hasFDerivAt.comp r₀ (hasFDerivAt_inl r₀ τ)).fderiv
  have hcont_fd : Continuous (fun τ ↦ fderiv ℝ (fun x ↦ g x τ) r₀) := by
    rw [hEq]; exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
      ((hg_c1.continuousOn_fderivWithin hS_open.uniqueDiffOn le_rfl).comp_continuous
        (continuous_const.prodMk (continuous_id : Continuous (fun τ : ℝ ↦ τ)))
        fun τ ↦ ⟨hr₀, mem_univ τ⟩)
  have hint_d : HasDerivAt (fun ρ ↦ ∫ τ in (0 : ℝ)..t, g ρ τ)
      (∫ τ in (0 : ℝ)..t, deriv (fun ρ ↦ g ρ τ) r₀) r₀ := hint_fd.hasDerivAt.congr_deriv
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm (μ := volume)
      (hcont_fd.intervalIntegrable 0 t)).symm
  refine ((hasDerivAt_id' r₀).mul hint_d.exp).congr_deriv ?_
  rw [← show 1 + r₀ * ∫ τ in (0 : ℝ)..t, deriv (fun ρ ↦ g ρ τ) r₀ = charVarQ d G₀ F₀ r₀ t by
    rw [charVarQ_def, ← intervalIntegral.integral_const_mul]; rfl]; ring

/-- **Variational Jacobian identity along characteristics**: `(q, p₁, p₂)` solves the linear ODE,
satisfies `q * (r F_r) = p₁`, `q * (r G_r) = p₂`, `0 < q = exp (∫ r F_r)`, and the exact density
ratio formula. -/
theorem polarSol_radon_jacobian_eq {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ}
    (hI0 : (0 : ℝ) ∈ I) (hI_sub : I ⊆ Ici 0) (hI_conv : Convex ℝ I) (hI_ud : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hG₀ : G 0 r₀ < 1 / (d : ℝ)) :
    let F₀ := F 0; let G₀ := G 0; let r := charRadiusCurve d G F r₀
    let p₁ := charVarP1 d G₀ F₀ r₀; let p₂ := charVarP2 d G₀ F₀ r₀; let q := charVarQ d G₀ F₀ r₀
    (∀ t : ℝ, let c := charTraj d (G₀ r₀) (F₀ r₀) t
      q 0 = 1 ∧ p₁ 0 = r₀ * derivWithin F₀ (Ici 0) r₀ ∧ p₂ 0 = r₀ * derivWithin G₀ (Ici 0) r₀ ∧
      HasDerivAt q (p₁ t) t ∧ HasDerivAt p₁ (-2 * c.2 * p₁ t - p₂ t) t ∧
      HasDerivAt p₂ ((1 - (d : ℝ) * c.1) * p₁ t - (d : ℝ) * c.2 * p₂ t) t) ∧
    (∀ t ∈ I, q t * (r t * derivWithin (F t) (Ici 0) (r t)) = p₁ t ∧
      q t * (r t * derivWithin (G t) (Ici 0) (r t)) = p₂ t ∧ 0 < q t ∧
      q t = Real.exp (∫ τ in (0 : ℝ)..t, r τ * derivWithin (F τ) (Ici 0) (r τ)) ∧
      radialDensityProfile d (G t) (r t) =
        ((1 - (d : ℝ) * (charTraj d (G₀ r₀) (F₀ r₀) t).1) / (1 - (d : ℝ) * G₀ r₀)) *
          (radialDensityProfile d G₀ r₀ / q t)) := by
  intro F₀ G₀ r p₁ p₂ q; have hp := (isPolarColdPlasmaSolOn_def d I F G).mp hpol
  have hF₀_c1 : ContDiffOn ℝ 1 F₀ (Ici 0) :=
    hp.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hρ ↦ ⟨hI0, hρ⟩
  have hG₀_c1 : ContDiffOn ℝ 1 G₀ (Ici 0) :=
    hp.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hρ ↦ ⟨hI0, hρ⟩
  have hmatr := fun t ↦ hasDerivAt_charVar_matr hd hG₀_c1 hF₀_c1 hr₀ hG₀ t
  obtain ⟨u, hu_sub, hu_open, hr₀_u⟩ := mem_nhds_iff.mp (Filter.inter_mem (Ioi_mem_nhds hr₀)
    ((hG₀_c1.continuousOn.continuousAt (Ici_mem_nhds hr₀)).preimage_mem_nhds (Iio_mem_nhds hG₀)))
  have hrad_FG : ∀ s ∈ I, q s * (r s * derivWithin (F s) (Ici 0) (r s)) = p₁ s ∧
      q s * (r s * derivWithin (G s) (Ici 0) (r s)) = p₂ s := fun s hs ↦ by
    have hR_d := hasDerivAt_charRadius_rad_open hd hu_open hr₀_u
      (hG₀_c1.mono fun _ h ↦ (hu_sub h).1.le) (hF₀_c1.mono fun _ h ↦ (hu_sub h).1.le)
      (fun _ h ↦ (hu_sub h).2) s
    have hsd {H : ℝ → ℝ → ℝ} (hH : ContDiffOn ℝ 1 (Function.uncurry H) (I ×ˢ Ici 0)) :
        HasDerivAt (H s) (derivWithin (H s) (Ici 0) (r s)) (r s) := hasDerivAt_Ici_of_c1
      (hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hρ ↦ ⟨hs, hρ⟩)
      (charRadiusCurve_pos d G F hr₀ s)
    have h_ev : (fun ρ ↦ (G s (charRadiusCurve d G F ρ s), F s (charRadiusCurve d G F ρ s)))
        =ᶠ[𝓝 r₀] fun ρ ↦ charTraj d (G₀ ρ) (F₀ ρ) s := by
      filter_upwards [hu_open.mem_nhds hr₀_u] with ρ hρ
      have h := polarSol_eq_charTraj_along_char hd hI0 hI_sub hI_conv hI_ud hpol
        (hu_sub hρ).1.le (hu_sub hρ).2 hs; exact Prod.ext h.1 h.2
    have h1 := (((hsd hp.1).comp r₀ hR_d).congr_of_eventuallyEq
      (h_ev.mono fun _ h ↦ congrArg Prod.snd h.symm)).deriv
    have h2 := (((hsd hp.2.1).comp r₀ hR_d).congr_of_eventuallyEq
      (h_ev.mono fun _ h ↦ congrArg Prod.fst h.symm)).deriv
    have hrs : r s = r₀ * Real.exp (∫ τ in (0 : ℝ)..s, (charTraj d (G₀ r₀) (F₀ r₀) τ).2) := rfl
    exact ⟨by dsimp [p₁]; rw [charVarP1_def, h1, hrs]; ring,
      by dsimp [p₂]; rw [charVarP2_def, h2, hrs]; ring⟩
  refine ⟨hmatr, fun t ht ↦ ?_⟩; obtain ⟨hF_eq, hG_eq⟩ := hrad_FG t ht
  have hIT := Icc_sub_conv hI0 hI_sub hI_conv ht
  have hr_cont : Continuous r := cont_of_deriv (hasDerivAt_charRadiusCurve hd G F hG₀)
  have hA_cont : ContinuousOn (fun τ ↦ r τ * derivWithin (F τ) (Ici 0) (r τ)) (Icc 0 t) :=
    (hr_cont.continuousOn.mul (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous
      |>.comp_continuousOn (hp.1.continuousOn_fderivWithin (hI_ud.prod (uniqueDiffOn_Ici 0))
        le_rfl)).comp (continuous_id.prodMk hr_cont).continuousOn
      fun τ hτ ↦ ⟨hIT hτ, (charRadiusCurve_pos d G F hr₀ τ).le⟩)).congr fun τ hτ ↦ by
        dsimp; rw [(derivWithin_rad_eq_fderiv hp.1 (hIT hτ) (charRadiusCurve_pos d G F hr₀ τ).le).2]
  have hq_exp : q t = Real.exp (∫ τ in (0 : ℝ)..t, r τ * derivWithin (F τ) (Ici 0) (r τ)) := by
    have he := charRadius_eq_exp (convex_Icc 0 t) (fun τ hτ ↦
      (hmatr τ).2.2.2.1.hasDerivWithinAt.congr_deriv (by rw [mul_comm, (hrad_FG τ (hIT hτ)).1]))
      hA_cont ⟨le_rfl, hI_sub ht⟩ ⟨hI_sub ht, le_rfl⟩; rwa [(hmatr 0).1, one_mul] at he
  have hq_pos : 0 < q t := hq_exp ▸ Real.exp_pos _
  let c := charTraj d (G₀ r₀) (F₀ r₀); let N : ℝ → ℝ := fun τ ↦ (1 - (d : ℝ) * (c τ).1) * q τ - p₂ τ
  have hsol_c := isCharSol_charTraj hd (F₀ := F₀ r₀) hG₀
  have hN_exp := charRadius_eq_exp convex_univ (fun τ _ ↦ (by
    have hc := (isCharSol_iff d _ _).mp hsol_c τ
    exact ((((hasDerivAt_const τ (1 : ℝ)).sub (hc.1.const_mul (d : ℝ))).mul
      (hmatr τ).2.2.2.1).sub (hmatr τ).2.2.2.2.2).congr_deriv (by dsimp [N, c]; ring) :
      HasDerivAt N (-(d : ℝ) * (c τ).2 * N τ) τ).hasDerivWithinAt)
    (continuous_const.mul hsol_c.continuous_F).continuousOn (mem_univ 0) (mem_univ t)
  have hG_exp :=
    one_sub_mul_G_eq_exp convex_univ (hsol_c.isCharSolOn univ) (mem_univ 0) (mem_univ t)
  have hN0 : N 0 = radialDensityProfile d G₀ r₀ := by
    dsimp [N, c, q, p₂]; rw [charTraj_zero]; dsimp only
    rw [(hmatr 0).1, (hmatr 0).2.2.1, radialDensityProfile_def, radialDivProfile_def]; ring
  have hD0_pos : 0 < 1 - (d : ℝ) * G₀ r₀ := one_sub_mul_pos (by omega) hG₀
  have hNt : radialDensityProfile d (G t) (r t) = N t / q t := by
    have hGt := (polarSol_eq_charTraj_along_char hd hI0 hI_sub hI_conv hI_ud hpol hr₀.le hG₀ ht).1
    rw [radialDensityProfile_def, radialDivProfile_def, hGt]; dsimp [N, c]
    field_simp [hq_pos.ne']; linarith [hG_eq]
  rw [charTraj_zero] at hG_exp; refine ⟨hF_eq, hG_eq, hq_pos, hq_exp, ?_⟩
  rw [hNt, hN_exp, hN0, intervalIntegral.integral_const_mul, hG_exp]
  field_simp [hD0_pos.ne', hq_pos.ne']; ring

/-! ### 3. Characteristic Derivative Evolution -/

/-- Along any characteristic from `r₀ ≥ 0` with `G 0 r₀ < 1 / d`, `u = r F_r` and `v = r G_r`
solve the characteristic Riccati-coupled ODE system. -/
theorem polarSol_uv_hasDerivWithinAt {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ}
    (hI0 : (0 : ℝ) ∈ I) (hI_sub : I ⊆ Ici 0) (hI_conv : Convex ℝ I) (hI_ud : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hG₀ : G 0 r₀ < 1 / (d : ℝ)) {t : ℝ} (ht : t ∈ I) :
    let r := charRadiusCurve d G F r₀
    let u := fun s ↦ r s * derivWithin (F s) (Ici 0) (r s)
    let v := fun s ↦ r s * derivWithin (G s) (Ici 0) (r s)
    HasDerivWithinAt u (-u t ^ 2 - 2 * F t (r t) * u t - v t) I t ∧
    HasDerivWithinAt v (-u t * v t + (1 - (d : ℝ) * G t (r t)) * u t -
      (d : ℝ) * F t (r t) * v t) I t := by
  intro r u v; rcases hr₀.eq_or_lt with rfl | hr₀_pos
  · have hu : ∀ s, u s = 0 := fun s ↦ by simp [u, r]
    have hv : ∀ s, v s = 0 := fun s ↦ by simp [v, r]
    exact ⟨((hasDerivWithinAt_const t I (0 : ℝ)).congr (fun s _ ↦ hu s) (hu t)).congr_deriv
      (by rw [hu t, hv t]; ring), ((hasDerivWithinAt_const t I (0 : ℝ)).congr
      (fun s _ ↦ hv s) (hv t)).congr_deriv (by rw [hu t, hv t]; ring)⟩
  obtain ⟨hmatr, hjac⟩ := polarSol_radon_jacobian_eq hd hI0 hI_sub hI_conv hI_ud hpol hr₀_pos hG₀
  let p₁ := charVarP1 d (G 0) (F 0) r₀; let p₂ := charVarP2 d (G 0) (F 0) r₀
  let q := charVarQ d (G 0) (F 0) r₀
  have hu_eq : ∀ s ∈ I, u s = p₁ s / q s := fun s hs ↦
    eq_div_of_mul_eq (hjac s hs).2.2.1.ne' ((mul_comm (u s) (q s)).trans (hjac s hs).1)
  have hv_eq : ∀ s ∈ I, v s = p₂ s / q s := fun s hs ↦
    eq_div_of_mul_eq (hjac s hs).2.2.1.ne' ((mul_comm (v s) (q s)).trans (hjac s hs).2.1)
  have hchar := polarSol_eq_charTraj_along_char hd hI0 hI_sub hI_conv hI_ud hpol hr₀ hG₀ ht
  obtain ⟨_, _, _, hqd, hp₁d, hp₂d⟩ := hmatr t; obtain ⟨_, _, hqt, _, _⟩ := hjac t ht
  refine ⟨(((HasDerivAt.fun_div hp₁d hqd hqt.ne').hasDerivWithinAt).congr
      hu_eq (hu_eq t ht)).congr_deriv (by
        rw [hu_eq t ht, hv_eq t ht, hchar.2]; dsimp [p₁, p₂, q]; field_simp [hqt.ne']; ring),
    (((HasDerivAt.fun_div hp₂d hqd hqt.ne').hasDerivWithinAt).congr
      hv_eq (hv_eq t ht)).congr_deriv (by
        rw [hu_eq t ht, hv_eq t ht, hchar.1, hchar.2]; dsimp [p₁, p₂, q]
        field_simp [hqt.ne']; ring)⟩

/-- Along any characteristic from `r₀ ≥ 0` with `G 0 r₀ < 1 / d`,
`D = radialDivProfile d (F t) r` and `λ = radialDivProfile d (G t) r` solve the divergence ODE. -/
theorem polarSol_div_hasDerivWithinAt {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ}
    (hI0 : (0 : ℝ) ∈ I) (hI_sub : I ⊆ Ici 0) (hI_conv : Convex ℝ I) (hI_ud : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hG₀ : G 0 r₀ < 1 / (d : ℝ)) {t : ℝ} (ht : t ∈ I) :
    let r := charRadiusCurve d G F r₀
    let D := fun s ↦ radialDivProfile d (F s) (r s)
    let lam := fun s ↦ radialDivProfile d (G s) (r s)
    HasDerivWithinAt D (-D t ^ 2 + 2 * ((d : ℝ) - 1) * F t (r t) * D t - lam t -
      ((d : ℝ) - 1) * (d : ℝ) * F t (r t) ^ 2) I t ∧
    HasDerivWithinAt lam (D t * (1 - lam t)) I t := by
  intro r D lam
  obtain ⟨hud, hvd⟩ := polarSol_uv_hasDerivWithinAt hd hI0 hI_sub hI_conv hI_ud hpol hr₀ hG₀ ht
  have hsol_c := (isCharSol_iff d _ _).mp (isCharSol_charTraj hd (F₀ := F 0 r₀) hG₀) t
  have hchar : ∀ s ∈ I, G s (r s) = (charTraj d (G 0 r₀) (F 0 r₀) s).1 ∧
      F s (r s) = (charTraj d (G 0 r₀) (F 0 r₀) s).2 :=
    fun s hs ↦ polarSol_eq_charTraj_along_char hd hI0 hI_sub hI_conv hI_ud hpol hr₀ hG₀ hs
  have hFd : HasDerivWithinAt (fun s ↦ F s (r s)) (-F t (r t) ^ 2 - G t (r t)) I t :=
    (hsol_c.2.hasDerivWithinAt.congr (fun s hs ↦ (hchar s hs).2) (hchar t ht).2).congr_deriv
      (by rw [(hchar t ht).1, (hchar t ht).2])
  have hGd : HasDerivWithinAt (fun s ↦ G s (r s))
      (F t (r t) - (d : ℝ) * F t (r t) * G t (r t)) I t :=
    (hsol_c.1.hasDerivWithinAt.congr (fun s hs ↦ (hchar s hs).1) (hchar t ht).1).congr_deriv
      (by rw [(hchar t ht).1, (hchar t ht).2])
  refine ⟨?_, ?_⟩
  · rw [show D = fun s ↦ (d : ℝ) * F s (r s) + r s * derivWithin (F s) (Ici 0) (r s) from
      funext fun s ↦ radialDivProfile_def d (F s) (r s)]
    exact ((hFd.const_mul (d : ℝ)).add hud).congr_deriv
      (by dsimp [lam]; simp only [radialDivProfile_def]; ring)
  · rw [show lam = fun s ↦ (d : ℝ) * G s (r s) + r s * derivWithin (G s) (Ici 0) (r s) from
      funext fun s ↦ radialDivProfile_def d (G s) (r s)]
    exact ((hGd.const_mul (d : ℝ)).add hvd).congr_deriv
      (by dsimp [D]; simp only [radialDivProfile_def]; ring)

end

end Papers.arxiv_2201_11099
