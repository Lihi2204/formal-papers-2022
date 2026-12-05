module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Masakazu Onitsuka,
   "Hyers-Ulam stability for differential systems with $2\times 2$ constant coefficient matrix",
   arXiv:2203.13065, https://arxiv.org/abs/2203.13065. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2203_13065.PutzerAndLowerBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Improper Integrals and Forward-Tail Hyers-Ulam Stability Criterion

Improper-integral evaluations on $(t, \infty)$ and $(-\infty, t]$ together with the master
forward-tail Hyers-Ulam stability bound used throughout Section 3 of `arXiv:2203.13065`.

## Main declarations

- `Papers.«arxiv-2203.13065».integrableOn_exp_sub_Ioi`, `integral_exp_sub_Ioi`:
  $\int_t^\infty e^{r(t - s)}\,ds = 1/r$ for $r > 0$.
- `Papers.«arxiv-2203.13065».integrableOn_exp_sub_Iic`, `integral_exp_sub_Iic`:
  $\int_{-\infty}^t e^{r(t - s)}\,ds = 1/(-r)$ for $r < 0$.
- `Papers.«arxiv-2203.13065».integrableOn_sub_mul_exp_sub_Ioi`, `integral_sub_mul_exp_sub_Ioi`:
  $\int_t^\infty (s - t) e^{r(t - s)}\,ds = 1/r^2$ for $r > 0$.
- `Papers.«arxiv-2203.13065».integral_abs_Ioi_split`: splitting $\int_t^\infty |h(s)|\,ds$ at a
  sign-change point $t_0 > t$.
- `Papers.«arxiv-2203.13065».abs_exp_mulVec_le_kernel`: rowwise domination of
  $e^{(t-s)A}\mathbf{q}(s)$ by the $\ell^1$-row kernel of $e^{(t-s)A}$.
- `Papers.«arxiv-2203.13065».isHUSWithConstant_of_Ioi_bound`: forward-tail domination criterion
  for Hyers-Ulam stability constants.

## Source correspondence

- `main.tex` (`arXiv:2203.13065`): variation-of-parameters tail
  estimates in Section 3 (Theorems `\ref{thm-cases}`, `\ref{thm-opp}`, and `\ref{thm-comp}`).
-/

public section

namespace Papers.arxiv_2203_13065

open MeasureTheory Filter Set Topology

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Integrability of $s \mapsto e^{r(t - s)}$ on $(t, \infty)$ for $r > 0$. -/
theorem integrableOn_exp_sub_Ioi {r : ℝ} (hr : 0 < r) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (r * (t - s))) (Ioi t) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (r * t) * Real.exp ((-r) * s)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) t).const_mul _
  refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [← Real.exp_add]
  ring_nf

/-- Improper integral $\int_t^\infty e^{r(t - s)}\,ds = 1/r$ for $r > 0$. -/
theorem integral_exp_sub_Ioi {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ s in Ioi t, Real.exp (r * (t - s))) = 1 / r := by
  have h1 : (fun s : ℝ ↦ Real.exp (r * (t - s))) =
      fun s : ℝ ↦ Real.exp (r * t) * Real.exp ((-r) * s) := by
    funext s
    rw [← Real.exp_add]
    ring_nf
  rw [h1, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) t]
  calc
    Real.exp (r * t) * (-Real.exp (-r * t) / -r)
      = (Real.exp (r * t) * Real.exp (-r * t)) / r := by ring
    _ = 1 / r := by
        rw [← Real.exp_add]
        have : r * t + -r * t = 0 := by ring
        rw [this, Real.exp_zero]

/-- Integrability of $s \mapsto e^{r(t - s)}$ on $(-\infty, t]$ for $r < 0$. -/
theorem integrableOn_exp_sub_Iic {r : ℝ} (hr : r < 0) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (r * (t - s))) (Iic t) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (r * t) * Real.exp ((-r) * s)) (Iic t) :=
    (integrableOn_exp_mul_Iic (neg_pos.mpr hr) t).const_mul _
  refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Iic
  dsimp only
  rw [← Real.exp_add]
  ring_nf

/-- Improper integral $\int_{-\infty}^t e^{r(t - s)}\,ds = 1/(-r)$ for $r < 0$. -/
theorem integral_exp_sub_Iic {r : ℝ} (hr : r < 0) (t : ℝ) :
    (∫ s in Iic t, Real.exp (r * (t - s))) = 1 / (-r) := by
  have h1 : (fun s : ℝ ↦ Real.exp (r * (t - s))) =
      fun s : ℝ ↦ Real.exp (r * t) * Real.exp ((-r) * s) := by
    funext s
    rw [← Real.exp_add]
    ring_nf
  rw [h1, integral_const_mul, integral_exp_mul_Iic (neg_pos.mpr hr) t]
  calc
    Real.exp (r * t) * (Real.exp (-r * t) / -r)
      = (Real.exp (r * t) * Real.exp (-r * t)) / (-r) := by ring
    _ = 1 / (-r) := by
        rw [← Real.exp_add]
        have : r * t + -r * t = 0 := by ring
        rw [this, Real.exp_zero]

/-- Integrability of $s \mapsto (s - t) e^{r(t - s)}$ on $(t, \infty)$ for $r > 0$. -/
theorem integrableOn_sub_mul_exp_sub_Ioi {r : ℝ} (hr : 0 < r) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (s - t) * Real.exp (r * (t - s))) (Ioi t) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hdom : IntegrableOn (fun s : ℝ ↦ (2 / r) * Real.exp ((r / 2) * (t - s))) (Ioi t) :=
    (integrableOn_exp_sub_Ioi (half_pos hr) t).const_mul (2 / r)
  refine hdom.mono' ?_ ?_
  · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hst : 0 < s - t := sub_pos.mpr hs
    rw [Real.norm_of_nonneg (mul_nonneg hst.le (Real.exp_nonneg _))]
    have hlin : (r / 2) * (s - t) + 1 ≤ Real.exp ((r / 2) * (s - t)) :=
      Real.add_one_le_exp _
    have hexp : Real.exp (r * (t - s)) =
        Real.exp (-((r / 2) * (s - t))) * Real.exp ((r / 2) * (t - s)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    have hprod : ((r / 2) * (s - t)) * Real.exp (-((r / 2) * (s - t))) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      linarith
    calc
      (s - t) * (Real.exp (-((r / 2) * (s - t))) * Real.exp ((r / 2) * (t - s)))
        = (2 / r) * (((r / 2) * (s - t)) * Real.exp (-((r / 2) * (s - t)))) *
            Real.exp ((r / 2) * (t - s)) := by field_simp [hr0]
      _ ≤ (2 / r) * 1 * Real.exp ((r / 2) * (t - s)) := by gcongr
      _ = (2 / r) * Real.exp ((r / 2) * (t - s)) := by ring

/-- Improper integral $\int_t^\infty (s - t) e^{r(t - s)}\,ds = 1/r^2$ for $r > 0$. -/
theorem integral_sub_mul_exp_sub_Ioi {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ s in Ioi t, (s - t) * Real.exp (r * (t - s))) = 1 / r ^ 2 := by
  have hr0 : r ≠ 0 := hr.ne'
  let F : ℝ → ℝ := fun s ↦ (-(s - t) / r - 1 / r ^ 2) * Real.exp (r * (t - s))
  have hderiv : ∀ s ∈ Ici t, HasDerivAt F ((s - t) * Real.exp (r * (t - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u - t) / r - 1 / r ^ 2) (-1 / r) s := by
      convert (((hasDerivAt_id s).sub_const t).neg.div_const r).sub_const (1 / r ^ 2) using 1
      ext u; simp
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (r * (t - u)))
        ((-r) * Real.exp (r * (t - s))) s := by
      convert (Real.hasDerivAt_exp (r * (t - s))).comp s
        (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul r) using 1
      · rfl
      · ring
    convert h1.mul h2 using 1
    field_simp [hr0]
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlim1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      convert Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 using 1
      ext u; simp
    have harg : Tendsto (fun s : ℝ ↦ r * (s - t)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-t) tendsto_id).const_mul_atTop hr
    have hterm1 : Tendsto (fun s : ℝ ↦ (r * (s - t)) * Real.exp (-(r * (s - t)))) atTop (𝓝 0) :=
      hlim1.comp harg
    have hterm2 : Tendsto (fun s : ℝ ↦ Real.exp (-(r * (s - t)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg)
    have hcomb : Tendsto (fun s : ℝ ↦
        (-1 / r ^ 2) * ((r * (s - t)) * Real.exp (-(r * (s - t)))) -
          (1 / r ^ 2) * Real.exp (-(r * (s - t)))) atTop (𝓝 0) := by
      convert (hterm1.const_mul (-1 / r ^ 2)).sub (hterm2.const_mul (1 / r ^ 2)) using 1
      congr 1
      ring
    refine hcomb.congr fun s ↦ ?_
    dsimp [F]
    have hexp : r * (t - s) = -(r * (s - t)) := by ring
    rw [hexp]
    field_simp [hr0]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_sub_mul_exp_sub_Ioi hr t) htend
  simpa [F, sub_self, Real.exp_zero] using h

/-- Splitting $\int_t^\infty |h(s)|\,ds$ at a unique root $t_0 > t$ where $h \ge 0$ on $(t, t_0)$
and $h \le 0$ on $(t_0, \infty)$. -/
theorem integral_abs_Ioi_split {h : ℝ → ℝ} {t t₀ : ℝ} (ht₀ : t < t₀)
    (hint : IntegrableOn h (Ioi t))
    (hpos : ∀ s ∈ Ioo t t₀, 0 ≤ h s)
    (hneg : ∀ s ∈ Ioi t₀, h s ≤ 0) :
    (∫ s in Ioi t, |h s|) = (∫ s in Ioc t t₀, h s) - (∫ s in Ioi t₀, h s) := by
  have hunion : Ioi t = Ioc t t₀ ∪ Ioi t₀ := (Ioc_union_Ioi_eq_Ioi ht₀.le).symm
  have hdisj : Disjoint (Ioc t t₀) (Ioi t₀) := Ioc_disjoint_Ioi_same
  have hint_abs : IntegrableOn (fun s ↦ |h s|) (Ioi t) := hint.norm
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (hint_abs.mono_set Ioc_subset_Ioi_self) (hint_abs.mono_set (Ioi_subset_Ioi ht₀.le))]
  have hleft : (∫ s in Ioc t t₀, |h s|) = ∫ s in Ioc t t₀, h s := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hae : ∀ᵐ s ∂volume, s ≠ t₀ := compl_mem_ae_iff.mpr (measure_singleton t₀)
    filter_upwards [hae] with s hsne hs
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · exact abs_of_nonneg (hpos s ⟨hs.1, hlt⟩)
    · exact False.elim (hsne rfl)
  have hright : (∫ s in Ioi t₀, |h s|) = -(∫ s in Ioi t₀, h s) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    exact abs_of_nonpos (hneg s hs)
  rw [hleft, hright, sub_eq_add_neg]

/-- Rowwise domination of $e^{(t-s)A}\mathbf{q}(s)$ by the $\ell^1$-row kernel of $e^{(t-s)A}$
when $\|\mathbf{q}(s)\|_\infty \le 1$. -/
theorem abs_exp_mulVec_le_kernel {A : Matrix (Fin 2) (Fin 2) ℝ}
    {q : ℝ → (Fin 2 → ℝ)} (hq : ∀ s : ℝ, ‖q s‖ ≤ 1) (t s : ℝ) (i : Fin 2) :
    |((NormedSpace.exp ((t - s) • A)).mulVec (q s)) i| ≤
      |NormedSpace.exp ((t - s) • A) i 0| + |NormedSpace.exp ((t - s) • A) i 1| := by
  have hq0 : |q s 0| ≤ 1 := by
    have := hq s; rw [norm_vec2_eq] at this; exact le_trans (le_max_left _ _) this
  have hq1 : |q s 1| ≤ 1 := by
    have := hq s; rw [norm_vec2_eq] at this; exact le_trans (le_max_right _ _) this
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  calc
    |NormedSpace.exp ((t - s) • A) i 0 * q s 0 + NormedSpace.exp ((t - s) • A) i 1 * q s 1|
      ≤ |NormedSpace.exp ((t - s) • A) i 0 * q s 0| +
          |NormedSpace.exp ((t - s) • A) i 1 * q s 1| := abs_add_le _ _
    _ = |NormedSpace.exp ((t - s) • A) i 0| * |q s 0| +
          |NormedSpace.exp ((t - s) • A) i 1| * |q s 1| := by rw [abs_mul, abs_mul]
    _ ≤ |NormedSpace.exp ((t - s) • A) i 0| * 1 + |NormedSpace.exp ((t - s) • A) i 1| * 1 := by
        gcongr
    _ = |NormedSpace.exp ((t - s) • A) i 0| + |NormedSpace.exp ((t - s) • A) i 1| := by ring

/-- Master forward-tail HUS bound: if $\|e^{-sA}\|_\infty$ decays exponentially for $s \ge 0$
and the two rows of $e^{(t-s)A}\mathbf{q}$ for $\|\mathbf{q}\|_\infty \le 1$ are dominated on
$s > t$ by integrable functions with integrals $K_0$ and $K_1$, then $A$ is Hyers-Ulam stable
with constant $\max(K_0, K_1)$. -/
theorem isHUSWithConstant_of_Ioi_bound {A : Matrix (Fin 2) (Fin 2) ℝ}
    {C r K₀ K₁ : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hdecay : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp ((-s) • A)‖ ≤ C * Real.exp (-r * s))
    (hrow : ∀ (t : ℝ) (q : ℝ → (Fin 2 → ℝ)), (∀ s : ℝ, ‖q s‖ ≤ 1) →
      (∃ g₀ : ℝ → ℝ, IntegrableOn g₀ (Ioi t) ∧ (∫ s in Ioi t, g₀ s) = K₀ ∧
        ∀ s ∈ Ioi t, |((NormedSpace.exp ((t - s) • A)).mulVec (q s)) 0| ≤ g₀ s) ∧
      (∃ g₁ : ℝ → ℝ, IntegrableOn g₁ (Ioi t) ∧ (∫ s in Ioi t, g₁ s) = K₁ ∧
        ∀ s ∈ Ioi t, |((NormedSpace.exp ((t - s) • A)).mulVec (q s)) 1| ≤ g₁ s)) :
    IsHUSWithConstant A (max K₀ K₁) := by
  rw [isHUSWithConstant_def]
  intro ε hε φ hφ
  rw [isPerturbedSolution_def] at hφ
  obtain ⟨hdiff, hbound⟩ := hφ
  let q : ℝ → (Fin 2 → ℝ) := fun s ↦ deriv φ s - A.mulVec (φ s)
  let f : ℝ → (Fin 2 → ℝ) := fun s ↦ (NormedSpace.exp ((-s) • A)).mulVec (q s)
  have hf_meas : Measurable f := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hE : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
      (differentiable_exp_smul_const ℝ A).comp differentiable_neg |>.continuous
    have hq_meas : Measurable q :=
      (measurable_deriv φ).sub
        ((Matrix.mulVecLin A).toContinuousLinearMap.continuous.measurable.comp
          hdiff.continuous.measurable)
    have h0 : Measurable (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) i 0 * q s 0) :=
      ((continuous_apply 0).comp ((continuous_apply i).comp hE)).measurable.mul
        (measurable_pi_iff.mp hq_meas 0)
    have h1 : Measurable (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) i 1 * q s 1) :=
      ((continuous_apply 1).comp ((continuous_apply i).comp hE)).measurable.mul
        (measurable_pi_iff.mp hq_meas 1)
    convert h0.add h1 using 1
    ext s
    simp [f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hf_int_Ioi0 : IntegrableOn f (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (C * ε) * Real.exp ((-r) * s)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul (C * ε)
    refine hdom.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hspos : 0 ≤ s := le_of_lt hs
    calc
      ‖f s‖ ≤ ‖NormedSpace.exp ((-s) • A)‖ * ‖q s‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ (C * Real.exp (-r * s)) * ε :=
        mul_le_mul (hdecay s hspos) (hbound s) (norm_nonneg _)
          (mul_nonneg hC.le (Real.exp_nonneg _))
      _ = (C * ε) * Real.exp ((-r) * s) := by ring
  have hf_int_Ioi : ∀ a : ℝ, IntegrableOn f (Ioi a) := by
    intro a
    let m : ℝ := min a 0
    have hm0 : m ≤ 0 := min_le_right a 0
    have hcont : ContinuousOn (fun s : ℝ ↦ ‖NormedSpace.exp ((-s) • A)‖) (Icc m 0) :=
      ((differentiable_exp_smul_const ℝ A |>.comp
        differentiable_neg).continuous.norm).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hint_Ioc : IntegrableOn f (Ioc m 0) := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M * ε)).mono'
        hf_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Icc m 0 := Ioc_subset_Icc_self hs
      have hMs : ‖NormedSpace.exp ((-s) • A)‖ ≤ M := by
        have h1 := hM s hs'
        rwa [Real.norm_of_nonneg (norm_nonneg _)] at h1
      calc
        ‖f s‖ ≤ ‖NormedSpace.exp ((-s) • A)‖ * ‖q s‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ M * ε :=
          mul_le_mul hMs (hbound s) (norm_nonneg _) ((norm_nonneg _).trans hMs)
    have hint_m : IntegrableOn f (Ioi m) := by
      rw [← Ioc_union_Ioi_eq_Ioi hm0]
      exact hint_Ioc.union hf_int_Ioi0
    exact hint_m.mono_set (Ioi_subset_Ioi (min_le_left a 0))
  let x₀ : Fin 2 → ℝ := φ 0 + ∫ s in Ioi (0 : ℝ), f s
  refine ⟨fun t ↦ (NormedSpace.exp (t • A)).mulVec x₀, exp_smul_isSystemSolution A x₀, ?_⟩
  intro t
  let g_t : ℝ → (Fin 2 → ℝ) := fun s ↦ (NormedSpace.exp ((t - s) • A)).mulVec (q s)
  have hgt_eq : g_t = fun s ↦ (NormedSpace.exp (t • A)).mulVec (f s) := by
    funext s
    dsimp [g_t, f]
    rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, ← sub_eq_add_neg]
  have hgt_int : IntegrableOn g_t (Ioi t) := by
    rw [hgt_eq]
    exact (Matrix.mulVecLin (NormedSpace.exp (t • A))).toContinuousLinearMap.integrable_comp
      (hf_int_Ioi t)
  have hdiff_eq : φ t - (NormedSpace.exp (t • A)).mulVec x₀ = -(∫ s in Ioi t, g_t s) := by
    have hvop := variation_of_parameters ((isPerturbedSolution_def A ε φ).mpr ⟨hdiff, hbound⟩) t
    have hlin : (NormedSpace.exp (t • A)).mulVec (∫ s in Ioi (0 : ℝ), f s) =
        ∫ s in Ioi (0 : ℝ), g_t s := by
      rw [hgt_eq]
      exact ((Matrix.mulVecLin (NormedSpace.exp (t • A))).toContinuousLinearMap.integral_comp_comm
        (hf_int_Ioi 0)).symm
    have hsplit : (∫ s in Ioi (0 : ℝ), g_t s) =
        (∫ s in (0 : ℝ)..t, g_t s) + (∫ s in Ioi t, g_t s) := by
      have hg0 : IntegrableOn g_t (Ioi 0) := by
        rw [hgt_eq]
        exact (Matrix.mulVecLin (NormedSpace.exp (t • A))).toContinuousLinearMap.integrable_comp
          (hf_int_Ioi 0)
      rcases le_total 0 t with h0t | ht0
      · rw [intervalIntegral.integral_of_le h0t, ← setIntegral_union Ioc_disjoint_Ioi_same
          measurableSet_Ioi (hg0.mono_set Ioc_subset_Ioi_self) hgt_int,
          Ioc_union_Ioi_eq_Ioi h0t]
      · have hunion : (∫ s in Ioc t 0, g_t s) + (∫ s in Ioi 0, g_t s) = ∫ s in Ioi t, g_t s := by
          rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hgt_int.mono_set Ioc_subset_Ioi_self) hg0, Ioc_union_Ioi_eq_Ioi ht0]
        rw [intervalIntegral.integral_of_ge ht0, ← hunion]
        abel
    calc
      φ t - (NormedSpace.exp (t • A)).mulVec x₀
        = ((NormedSpace.exp (t • A)).mulVec (φ 0) + ∫ s in (0 : ℝ)..t, g_t s) -
            ((NormedSpace.exp (t • A)).mulVec (φ 0) +
              (NormedSpace.exp (t • A)).mulVec (∫ s in Ioi (0 : ℝ), f s)) := by
          rw [hvop, Matrix.mulVec_add]
      _ = (∫ s in (0 : ℝ)..t, g_t s) - (∫ s in Ioi (0 : ℝ), g_t s) := by
          rw [hlin]; abel
      _ = -(∫ s in Ioi t, g_t s) := by rw [hsplit]; abel
  let q_unit : ℝ → (Fin 2 → ℝ) := fun s ↦ ε⁻¹ • q s
  have hq_unit : ∀ s : ℝ, ‖q_unit s‖ ≤ 1 := by
    intro s
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_le_iff₀ hε, mul_one]
    exact hbound s
  obtain ⟨⟨g₀, hg₀_int, hg₀_val, hg₀_le⟩, ⟨g₁, hg₁_int, hg₁_val, hg₁_le⟩⟩ :=
    hrow t q_unit hq_unit
  rw [hdiff_eq, norm_neg, norm_vec2_eq]
  refine max_le ?_ ?_
  · have hcomp0 : (∫ s in Ioi t, g_t s) 0 = ∫ s in Ioi t, g_t s 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).integral_comp_comm
        hgt_int).symm
    rw [hcomp0]
    have hle : ∫ s in Ioi t, |g_t s 0| ≤ ∫ s in Ioi t, ε * g₀ s := by
      refine integral_mono_of_nonneg (ae_of_all _ fun s ↦ abs_nonneg _)
        (hg₀_int.const_mul ε) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hscale : g_t s 0 = ε * ((NormedSpace.exp ((t - s) • A)).mulVec (q_unit s)) 0 := by
        simp only [g_t, q_unit, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      rw [hscale, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hg₀_le s hs) hε.le
    calc
      |∫ s in Ioi t, g_t s 0| ≤ ∫ s in Ioi t, |g_t s 0| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioi t, ε * g₀ s := hle
      _ = ε * K₀ := by rw [integral_const_mul, hg₀_val]
      _ ≤ max K₀ K₁ * ε := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
  · have hcomp1 : (∫ s in Ioi t, g_t s) 1 = ∫ s in Ioi t, g_t s 1 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).integral_comp_comm
        hgt_int).symm
    rw [hcomp1]
    have hle : ∫ s in Ioi t, |g_t s 1| ≤ ∫ s in Ioi t, ε * g₁ s := by
      refine integral_mono_of_nonneg (ae_of_all _ fun s ↦ abs_nonneg _)
        (hg₁_int.const_mul ε) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hscale : g_t s 1 = ε * ((NormedSpace.exp ((t - s) • A)).mulVec (q_unit s)) 1 := by
        simp only [g_t, q_unit, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      rw [hscale, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hg₁_le s hs) hε.le
    calc
      |∫ s in Ioi t, g_t s 1| ≤ ∫ s in Ioi t, |g_t s 1| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioi t, ε * g₁ s := hle
      _ = ε * K₁ := by rw [integral_const_mul, hg₁_val]
      _ ≤ max K₀ K₁ * ε := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le

end Papers.arxiv_2203_13065

end
