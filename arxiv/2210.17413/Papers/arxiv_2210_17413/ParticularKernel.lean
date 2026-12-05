module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2210_17413.PDESolution
public import Papers.arxiv_2210_17413.SpacetimeFourier

/-!
# Smooth Partition and Schwartz Kernel Bounds for the Particular Solution

Constructs the smooth cutoff decomposition into far-shell and near-shell parts for the
particular solution $u^f$ (`\label{uf}`, `main.tex` lines 410–457)
of M. N. Demchenko, *Asymptotic properties of solutions to a certain ultrahyperbolic equation*
(`arXiv:2210.17413`), establishing $C^\infty$ regularity and differential-operator action on the
far part and uniform weighted $C^1$ Schwartz bounds on the near-shell principal-value kernel and
its spacetime derivatives.

## Main declarations

- `particularFar`, `contDiff_particularFar`, `ultrahyperbolicOp_particularFar`:
  smooth away-from-shell component of $u^f$ and its image under $\Delta_t - \Delta_x + m^2$.
- `nearKernelSchwartz`, `nearKernelDerivSchwartz`, `schwartzFunctional_nearKernelDeriv_le`:
  Schwartz realization of the near-shell principal-value integrand and locally uniform weighted
  $C^1$ bounds on its spacetime parameter derivatives.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 410–457.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform InnerProductSpace Laplacian RealInnerProductSpace
open scoped SchwartzMap

section ParticularKernelHelpers

private lemma norm_cexp_I_mul_ofReal (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma hasFDerivAt_cexp_I_linear {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (L : Λ →L[ℝ] ℝ) (y : Λ) :
    HasFDerivAt (fun z : Λ ↦ Complex.exp (Complex.I * ((L z : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((L y : ℝ) : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp L))) y := by
  simpa [mul_comm] using
    ((Complex.ofRealCLM.hasFDerivAt.comp y L.hasFDerivAt).const_smul Complex.I).cexp

private lemma contDiff_cexp_I_linear {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (L : Λ →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun z : Λ ↦ Complex.exp (Complex.I * ((L z : ℝ) : ℂ))) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp L.contDiff))

private lemma iteratedFDeriv_cexp_I_linear {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (L : Λ →L[ℝ] ℝ) (c : ℂ) :
    ∀ (k : ℕ) (p : Λ) (v : Fin k → Λ),
      iteratedFDeriv ℝ k
        (fun y : Λ ↦ Complex.exp (Complex.I * ((L y : ℝ) : ℂ)) * c) p v =
      (∏ i : Fin k, Complex.I * ((L (v i) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((L p : ℝ) : ℂ)) * c
  | 0, p, _ => by simp
  | k + 1, p, v => by
      have hcd : ContDiff ℝ ∞ (fun y : Λ ↦ Complex.exp (Complex.I * ((L y : ℝ) : ℂ)) * c) :=
        (contDiff_cexp_I_linear L).mul contDiff_const
      have hdiff_k : DifferentiableAt ℝ
          (iteratedFDeriv ℝ k (fun y : Λ ↦ Complex.exp (Complex.I * ((L y : ℝ) : ℂ)) * c)) p :=
        ((hcd.iteratedFDeriv_right (by simp : (1 : WithTop ℕ∞) + k ≤ ∞)).differentiable
          one_ne_zero p)
      rw [hdiff_k.iteratedFDeriv_succ_apply_left']
      have hslice : (fun y : Λ ↦
          iteratedFDeriv ℝ k (fun z : Λ ↦ Complex.exp (Complex.I * ((L z : ℝ) : ℂ)) * c)
            y (Fin.tail v)) =
          fun y : Λ ↦
            ((∏ i : Fin k, Complex.I * ((L (Fin.tail v i) : ℝ) : ℂ)) * c) *
              Complex.exp (Complex.I * ((L y : ℝ) : ℂ)) := by
        ext y; rw [iteratedFDeriv_cexp_I_linear L c k y (Fin.tail v)]; ring
      rw [hslice, ((hasFDerivAt_cexp_I_linear L p).const_mul _).fderiv]
      simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        Complex.ofRealCLM_apply, smul_eq_mul, Fin.prod_univ_succ, Fin.tail]; ring

private lemma continuous_inner_fst {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun q : E × F ↦ (innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ E F)) :=
  ((ContinuousLinearMap.compL ℝ (E × F) E ℝ).flip
    (ContinuousLinearMap.fst ℝ E F)).continuous.comp
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp continuous_fst)

private lemma continuous_inner_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    Continuous (fun q : E × F ↦ (innerSL ℝ q.2).comp (ContinuousLinearMap.snd ℝ E F)) :=
  ((ContinuousLinearMap.compL ℝ (E × F) F ℝ).flip
    (ContinuousLinearMap.snd ℝ E F)).continuous.comp
    ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).continuous.comp continuous_snd)

/-- Smooth radial cutoff supported in $[7/8, 9/8]$ and identically $1$ on $[15/16, 17/16]$. -/
noncomputable def nearBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

lemma nearBump_def : nearBump = ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩ := rfl

/-- Smooth bridge cutoff supported in $[1/2, 3/2]$ and identically $1$ on $[3/4, 5/4]$. -/
noncomputable def bridgeBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

lemma bridgeBump_def : bridgeBump = ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ := rfl

private lemma hasTemperateGrowth_of_hasCompactSupport {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hc : HasCompactSupport g) (hd : ContDiff ℝ ∞ g) : g.HasTemperateGrowth :=
  (hc.toSchwartzMap hd).hasTemperateGrowth

/-- Smooth radial factor $\chi_{\mathrm{near}}(1 - y) / (2 - y)$ in the variable $y = 1 - \rho$. -/
noncomputable def nearFactor (y : ℝ) : ℝ :=
  if y < 1 then nearBump (1 - y) / (2 - y) else 0

lemma nearFactor_def (y : ℝ) :
    nearFactor y = if y < 1 then nearBump (1 - y) / (2 - y) else 0 := rfl

lemma nearFactor_eq_of_lt_one {y : ℝ} (hy : y < 1) :
    nearFactor y = nearBump (1 - y) / (2 - y) := by simp [nearFactor, hy]

lemma nearFactor_eq_zero_of_abs_ge {y : ℝ} (hy : 1 / 8 ≤ |y|) : nearFactor y = 0 := by
  by_cases h1 : y < 1
  · rw [nearFactor_eq_of_lt_one h1, nearBump.zero_of_le_dist (by
      rw [Real.dist_eq, show 1 - y - 1 = -y by ring, abs_neg]; exact hy), zero_div]
  · simp [nearFactor, h1]

private lemma contDiff_nearFactor : ContDiff ℝ ∞ nearFactor := by
  rw [contDiff_iff_contDiffAt]; intro y₀
  by_cases hy₀ : y₀ < 1
  · have hev : nearFactor =ᶠ[𝓝 y₀] fun y ↦ nearBump (1 - y) / (2 - y) := by
      filter_upwards [Iio_mem_nhds hy₀] with y hy; exact nearFactor_eq_of_lt_one hy
    exact ((nearBump.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffAt.div
      ((contDiff_const.sub contDiff_id).contDiffAt (x := y₀))
      (by change 2 - y₀ ≠ 0; linarith)).congr_of_eventuallyEq hev
  · have hev : nearFactor =ᶠ[𝓝 y₀] 0 := by
      filter_upwards [Ioi_mem_nhds (by linarith : 1 / 2 < y₀)] with y (hy : 1 / 2 < y)
      exact nearFactor_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma hasCompactSupport_nearFactor : HasCompactSupport nearFactor := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 8) (b := 1 / 8))
    fun y hy ↦ ?_
  by_contra hnot
  have habs : 1 / 8 ≤ |y| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlo | hhi <;> rw [le_abs] <;> [right; left] <;> linarith
  exact hy (nearFactor_eq_zero_of_abs_ge habs)

lemma hasTemperateGrowth_nearFactor : nearFactor.HasTemperateGrowth :=
  hasTemperateGrowth_of_hasCompactSupport hasCompactSupport_nearFactor contDiff_nearFactor

/-- Smooth bridge agreeing with $\rho = 1 - y$ for $|y| \le 1/4$ and with $y$ for $|y| \ge 1/2$. -/
noncomputable def radialBridge (y : ℝ) : ℝ :=
  (1 - y) * bridgeBump (1 - y) + y * (1 - bridgeBump (1 - y))

lemma radialBridge_def (y : ℝ) :
    radialBridge y = (1 - y) * bridgeBump (1 - y) + y * (1 - bridgeBump (1 - y)) := rfl

lemma radialBridge_eq_one_sub_of_abs_le {y : ℝ} (hy : |y| ≤ 1 / 4) :
    radialBridge y = 1 - y := by
  have hb : bridgeBump (1 - y) = 1 := bridgeBump.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq, show 1 - y - 1 = -y by ring, abs_neg]; exact hy)
  simp [radialBridge, hb]

lemma abs_le_half_add_abs_radialBridge (y : ℝ) : |y| ≤ 1 / 2 + |radialBridge y| := by
  by_cases hy : |y| ≤ 1 / 2
  · linarith [abs_nonneg (radialBridge y)]
  · push Not at hy
    have hb : bridgeBump (1 - y) = 0 := bridgeBump.zero_of_le_dist (by
      rw [Real.dist_eq, show 1 - y - 1 = -y by ring, abs_neg]; exact hy.le)
    simp [radialBridge, hb]

lemma hasTemperateGrowth_radialBridge : radialBridge.HasTemperateGrowth := by
  have hb : (bridgeBump : ℝ → ℝ).HasTemperateGrowth :=
    hasTemperateGrowth_of_hasCompactSupport bridgeBump.hasCompactSupport bridgeBump.contDiff
  have hb1 : (fun y : ℝ ↦ bridgeBump (1 - y)).HasTemperateGrowth :=
    hb.comp (Function.HasTemperateGrowth.const 1 |>.sub Function.HasTemperateGrowth.id')
  unfold radialBridge; fun_prop

/-- Smooth factor $(1 - \chi_{\mathrm{near}}(\sqrt{u})) / (1 - u)$ away from $u = 1$. -/
noncomputable def farFactor (u : ℝ) : ℝ :=
  if u < 1 / 4 then (1 - u)⁻¹
  else if |1 - u| < 1 / 16 then 0
  else (1 - nearBump (Real.sqrt u)) / (1 - u)

lemma farFactor_def (u : ℝ) :
    farFactor u =
      if u < 1 / 4 then (1 - u)⁻¹
      else if |1 - u| < 1 / 16 then 0
      else (1 - nearBump (Real.sqrt u)) / (1 - u) := rfl

private lemma nearBump_sqrt_eq_one_of_abs_one_sub_lt {u : ℝ} (hu : |1 - u| < 1 / 16) :
    nearBump (Real.sqrt u) = 1 := by
  rw [abs_lt] at hu
  have hlo : 15 / 16 < Real.sqrt u := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hhi : Real.sqrt u < 17 / 16 := by rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  refine nearBump.one_of_mem_closedBall ?_
  rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> dsimp [nearBump] <;> linarith

lemma farFactor_sq_mul {r : ℝ} (hr : 0 ≤ r) :
    (1 - r ^ 2) * farFactor (r ^ 2) = 1 - nearBump r := by
  dsimp only [farFactor]
  split_ifs with h1 h2
  · have hb : nearBump r = 0 := nearBump.zero_of_le_dist (by
      rw [Real.dist_eq, le_abs]; right; dsimp [nearBump]; nlinarith)
    have hne : 1 - r ^ 2 ≠ 0 := by linarith
    rw [hb, sub_zero]; field_simp [hne]
  · simp [show nearBump r = 1 by
      simpa [Real.sqrt_sq hr] using nearBump_sqrt_eq_one_of_abs_one_sub_lt h2]
  · rw [Real.sqrt_sq hr]
    have hne : 1 - r ^ 2 ≠ 0 := fun h0 ↦ h2 (by rw [h0, abs_zero]; norm_num)
    field_simp [hne]

private lemma contDiff_farFactor : ContDiff ℝ ∞ farFactor := by
  rw [contDiff_iff_contDiffAt]; intro u₀
  by_cases h2 : u₀ < 9 / 16
  · have hev : farFactor =ᶠ[𝓝 u₀] fun u ↦ (1 - u)⁻¹ := by
      filter_upwards [Iio_mem_nhds h2] with u (hu : u < 9 / 16)
      dsimp only [farFactor]; split_ifs with ha hb
      · rfl
      · rw [abs_lt] at hb; linarith
      · have hsqrt : nearBump (Real.sqrt u) = 0 := nearBump.zero_of_le_dist (by
          rw [Real.dist_eq, le_abs]; right
          have hsq : Real.sqrt u ≤ 3 / 4 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
          dsimp [nearBump]; linarith)
        simp [hsqrt]
    exact ((contDiffAt_const.sub contDiffAt_id).inv
      (by change 1 - u₀ ≠ 0; linarith)).congr_of_eventuallyEq hev
  push Not at h2
  by_cases h3 : |1 - u₀| < 1 / 16
  · have hev : farFactor =ᶠ[𝓝 u₀] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {u : ℝ | |1 - u| < 1 / 16} :=
        isOpen_lt (continuous_abs.comp (continuous_const.sub continuous_id)) continuous_const
      filter_upwards [hopen.mem_nhds h3] with u hu
      dsimp only [farFactor]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [abs_lt.mp hu]),
        ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  push Not at h3
  have hev : farFactor =ᶠ[𝓝 u₀] fun u ↦ (1 - nearBump (Real.sqrt u)) / (1 - u) := by
    filter_upwards [Ioi_mem_nhds (by linarith : 1 / 4 < u₀)] with u (hu : 1 / 4 < u)
    dsimp only [farFactor]; split_ifs with ha hb
    · linarith
    · simp [nearBump_sqrt_eq_one_of_abs_one_sub_lt hb]
    · rfl
  have hne : 1 - u₀ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at h3; linarith
  exact ((contDiffAt_const.sub (nearBump.contDiffAt.comp _
      (contDiffAt_id.sqrt (by dsimp only [id]; linarith)))).div
    (contDiffAt_const.sub contDiffAt_id) hne).congr_of_eventuallyEq hev

private lemma iteratedDeriv_sub_one_inv :
    ∀ (N : ℕ) (u : ℝ), u ≠ 1 →
      iteratedDeriv N (fun x : ℝ ↦ (x - 1)⁻¹) u =
        (-1 : ℝ) ^ N * (N.factorial : ℝ) * ((u - 1) ^ (N + 1))⁻¹
  | 0, u, _ => by simp
  | N + 1, u, hu => by
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv N (fun x : ℝ ↦ (x - 1)⁻¹) =ᶠ[𝓝 u]
          fun x : ℝ ↦ (-1 : ℝ) ^ N * (N.factorial : ℝ) * ((x - 1) ^ (N + 1))⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hu] with x hx; exact iteratedDeriv_sub_one_inv N x hx
      rw [hev.deriv_eq]
      have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu
      have hd1 : HasDerivAt (fun x : ℝ ↦ ((x - 1) ^ (N + 1))⁻¹)
          (-(((N + 1 : ℕ) : ℝ) * (u - 1) ^ N * 1) / ((u - 1) ^ (N + 1)) ^ 2) u :=
        (((hasDerivAt_id u).sub_const 1).pow (N + 1)).inv (pow_ne_zero _ hne)
      rw [(hd1.const_mul ((-1 : ℝ) ^ N * (N.factorial : ℝ))).deriv]
      field_simp [hne]; rw [Nat.factorial_succ, pow_succ]; push_cast; ring

private lemma hasTemperateGrowth_farFactor : farFactor.HasTemperateGrowth := by
  refine ⟨contDiff_farFactor, fun N ↦ ?_⟩
  let gNorm : ℝ → ℝ := fun u ↦ ‖iteratedFDeriv ℝ N farFactor u‖
  have hg_cont : Continuous gNorm :=
    (contDiff_farFactor.of_le (mod_cast le_top)).continuous_iteratedFDeriv'.norm
  obtain ⟨u₀, _, hu₀_max⟩ := isCompact_Icc (a := (1 / 4 : ℝ)) (b := (2 : ℝ)).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num)) hg_cont.continuousOn
  let C : ℝ := max (gNorm u₀) ((N.factorial : ℝ) * 2 ^ (N + 1))
  have hout : ∀ {u : ℝ}, (1 / 2 : ℝ) ≤ |u - 1| →
      (farFactor =ᶠ[𝓝 u] fun x : ℝ ↦ -(x - 1)⁻¹) → ‖iteratedDeriv N farFactor u‖ ≤ C := by
    intro u hu hev
    have hu1 : u ≠ 1 := fun h0 ↦ by rw [h0, sub_self, abs_zero] at hu; linarith
    have hev_neg : farFactor =ᶠ[𝓝 u] -fun x : ℝ ↦ (x - 1)⁻¹ := hev
    rw [hev_neg.iteratedDeriv_eq N, iteratedDeriv_neg, iteratedDeriv_sub_one_inv N u hu1,
      norm_neg, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, abs_inv, abs_pow]
    have hinv : (|u - 1| ^ (N + 1))⁻¹ ≤ 2 ^ (N + 1) := by
      calc (|u - 1| ^ (N + 1))⁻¹ ≤ ((1 / 2 : ℝ) ^ (N + 1))⁻¹ := by gcongr
        _ = 2 ^ (N + 1) := by rw [one_div, inv_pow, inv_inv]
    exact (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)).trans (le_max_right _ _)
  refine ⟨0, C, fun u ↦ ?_⟩
  simp only [pow_zero, mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases hlo : u < 1 / 4
  · refine hout (by rw [abs_of_neg (by linarith)]; linarith) ?_
    filter_upwards [Iio_mem_nhds hlo] with x (hx : x < 1 / 4)
    have hne : x - 1 ≠ 0 := by linarith
    have hne' : 1 - x ≠ 0 := by linarith
    dsimp only [farFactor]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    field_simp [hne, hne']; ring
  push Not at hlo
  by_cases hhi : u ≤ 2
  · have hmax : ‖iteratedFDeriv ℝ N farFactor u‖ ≤ gNorm u₀ := hu₀_max ⟨hlo, hhi⟩
    dsimp only [C, gNorm] at hmax ⊢
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hmax.trans (le_max_left _ _)
  push Not at hhi
  refine hout (by rw [abs_of_pos (by linarith)]; linarith) ?_
  filter_upwards [Ioi_mem_nhds hhi] with x (hx : 2 < x)
  have hsqrt : nearBump (Real.sqrt x) = 0 := nearBump.zero_of_le_dist (by
    rw [Real.dist_eq, le_abs]; left
    have hsq : 9 / 8 ≤ Real.sqrt x :=
      Real.le_sqrt (by norm_num) (by linarith) |>.mpr (by nlinarith)
    dsimp [nearBump]; linarith)
  have hne : x - 1 ≠ 0 := by linarith
  have hne' : 1 - x ≠ 0 := by linarith
  dsimp only [farFactor]; split_ifs with ha hb
  · linarith
  · rw [abs_lt] at hb; linarith
  · simp only [hsqrt, sub_zero]; field_simp [hne, hne']; ring

/-- Dispersion factor $\sqrt{\|\xi\|^2 + m^2}$. -/
noncomputable def energyFactor {d : ℕ} (m : ℝ) (ξ : SpaceVec d) : ℝ :=
  Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)

lemma energyFactor_def {d : ℕ} (m : ℝ) (ξ : SpaceVec d) :
    energyFactor m ξ = Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) := rfl

lemma energyFactor_pos {d : ℕ} {m : ℝ} (hm : 0 < m) (ξ : SpaceVec d) :
    0 < energyFactor m ξ := Real.sqrt_pos.mpr (by positivity)

private lemma norm_sq_add_sq_eq_mul {d : ℕ} {m : ℝ} (hm : 0 < m) (ξ : SpaceVec d) :
    ‖ξ‖ ^ 2 + m ^ 2 = m ^ 2 * (1 + ‖m⁻¹ • ξ‖ ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), mul_pow, inv_pow]
  field_simp [hm.ne']; ring

lemma hasTemperateGrowth_energyFactor {d : ℕ} {m : ℝ} (hm : 0 < m) :
    (energyFactor (d := d) m).HasTemperateGrowth := by
  have heq : energyFactor (d := d) m =
      fun ξ : SpaceVec d ↦ m * (1 + ‖m⁻¹ • ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    ext ξ; rw [energyFactor, norm_sq_add_sq_eq_mul hm, Real.sqrt_mul (sq_nonneg m),
      Real.sqrt_sq hm.le, Real.sqrt_eq_rpow]
  rw [heq]
  exact (Function.HasTemperateGrowth.const m).mul
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (SpaceVec d) (1 / 2)).comp
      (m⁻¹ • ContinuousLinearMap.id ℝ (SpaceVec d)).hasTemperateGrowth)

lemma hasTemperateGrowth_energyFactor_cpow {d : ℕ} {m : ℝ} (hm : 0 < m) (r : ℝ) :
    (fun ξ : SpaceVec d ↦ (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (r : ℂ))).HasTemperateGrowth := by
  have heq : (fun ξ : SpaceVec d ↦ (((‖ξ‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (r : ℂ))) =
      fun ξ : SpaceVec d ↦
        ((((m ^ 2) ^ r : ℝ) : ℂ)) * (((1 + ‖m⁻¹ • ξ‖ ^ 2) ^ r : ℝ) : ℂ) := by
    ext ξ; rw [← Complex.ofReal_cpow (by positivity), norm_sq_add_sq_eq_mul hm,
      Real.mul_rpow (sq_nonneg m) (by positivity), Complex.ofReal_mul]
  rw [heq]
  exact (Function.HasTemperateGrowth.const _).mul
    (Complex.hasTemperateGrowth_ofReal.comp
      ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (SpaceVec d) r).comp
        (m⁻¹ • ContinuousLinearMap.id ℝ (SpaceVec d)).hasTemperateGrowth))

lemma hasTemperateGrowth_cexp_I :
    (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))).HasTemperateGrowth := by
  have heq : (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) =
      fun t : ℝ ↦ (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
    ext t; rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [heq]; fun_prop

end ParticularKernelHelpers

section ParticularSolutionFar

/-- Multiplier $(|\xi|^2 + m^2)^{n/2 - 1} \chi_{\mathrm{far}}(|\eta|^2)$ entering the
far-zone part of the particular solution kernel. -/
noncomputable def farMult {d n : ℕ} (m : ℝ) (q : SpacetimeVec d n) : ℂ :=
  (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) * ((farFactor (‖q.2‖ ^ 2) : ℝ) : ℂ)

lemma hasTemperateGrowth_farMult {d n : ℕ} {m : ℝ} (hm : 0 < m) :
    (farMult (d := d) (n := n) m).HasTemperateGrowth := by
  have hpow : (((n : ℂ) / 2) - 1) = ((((n : ℝ) / 2) - 1 : ℝ) : ℂ) := by push_cast; ring
  have hm1 : (fun q : SpacetimeVec d n ↦
      (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))).HasTemperateGrowth := by
    have heq : (fun q : SpacetimeVec d n ↦
        (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))) =
        fun q : SpacetimeVec d n ↦
          (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((((n : ℝ) / 2) - 1 : ℝ) : ℂ)) := by ext q; rw [hpow]
    rw [heq]
    exact (hasTemperateGrowth_energyFactor_cpow hm (((n : ℝ) / 2) - 1)).comp
      (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth
  exact hm1.mul (Complex.hasTemperateGrowth_ofReal.comp
    (hasTemperateGrowth_farFactor.comp
      ((Function.hasTemperateGrowth_norm_sq (TimeVec n)).comp
        (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth)))

/-- Far-zone Schwartz amplitude obtained by rescaling $\eta \mapsto \langle \xi \rangle_m \eta$
in $\hat{f}$ and multiplying by `farMult`. -/
noncomputable def farAmplitudeSchwartz {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) : 𝓢(SpacetimeVec d n, ℂ) :=
  let g : SpacetimeVec d n → SpacetimeVec d n := fun q ↦ (q.1, energyFactor m q.1 • q.2)
  have hg_eq : g =
      (fun q : SpacetimeVec d n ↦ ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n) q.1) +
      (fun q : SpacetimeVec d n ↦
        ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n) (energyFactor m q.1 • q.2)) := by
    ext q <;> simp [g]
  have hg_tg : g.HasTemperateGrowth := by
    rw [hg_eq]
    have h1 := (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth
    have h2 : (fun q : SpacetimeVec d n ↦ energyFactor m q.1).HasTemperateGrowth :=
      (hasTemperateGrowth_energyFactor hm).comp h1
    have h3 := (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth
    exact ((ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth.comp h1).add
      ((ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth.comp (h2.smul h3))
  have hg_up : ∃ (k : ℕ) (C : ℝ), ∀ q : SpacetimeVec d n, ‖q‖ ≤ C * (1 + ‖g q‖) ^ k := by
    refine ⟨1, 1 + m⁻¹, fun q ↦ ?_⟩
    rw [pow_one, Prod.norm_def, max_le_iff]
    have hq1 : ‖q.1‖ ≤ ‖g q‖ := le_max_left _ _
    have hq2_le : ‖q.2‖ ≤ m⁻¹ * ‖g q‖ := by
      have hm_le : m ≤ energyFactor m q.1 :=
        Real.le_sqrt hm.le (by positivity) |>.mpr (by nlinarith [sq_nonneg ‖q.1‖])
      have hstep : m * ‖q.2‖ ≤ ‖g q‖ := by
        calc m * ‖q.2‖ ≤ energyFactor m q.1 * ‖q.2‖ := by gcongr
          _ = ‖energyFactor m q.1 • q.2‖ := by
              rw [norm_smul, Real.norm_of_nonneg (energyFactor_pos hm q.1).le]
          _ ≤ ‖g q‖ := le_max_right _ _
      rw [inv_mul_eq_div, le_div_iff₀' hm]; exact hstep
    exact ⟨by nlinarith [norm_nonneg (g q), inv_pos.mpr hm],
      by nlinarith [norm_nonneg (g q), inv_pos.mpr hm]⟩
  have := hasTemperateGrowth_farMult (d := d) (n := n) hm
  SchwartzMap.smulLeftCLM ℂ (farMult m)
    ((paperFourierTransformSchwartz f).compCLM ℂ hg_tg hg_up)

lemma farAmplitudeSchwartz_apply {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (q : SpacetimeVec d n) :
    farAmplitudeSchwartz hm f q =
      (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
        paperFourierTransform f (q.1, energyFactor m q.1 • q.2) *
        ((farFactor (‖q.2‖ ^ 2) : ℝ) : ℂ) := by
  unfold farAmplitudeSchwartz
  rw [SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_farMult hm), SchwartzMap.compCLM_apply]
  dsimp only [Pi.smul_apply, Function.comp_apply, farMult]
  rw [paperFourierTransformSchwartz_apply, smul_eq_mul]; ring

/-- Real phase linear form
$p \mapsto \langle p_1, \xi \rangle - \langle p_2, \eta \rangle \langle \xi \rangle_m$. -/
noncomputable def fullPhaseForm {d n : ℕ} (m : ℝ) (q : SpacetimeVec d n) :
    SpacetimeVec d n →L[ℝ] ℝ :=
  ((innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n))) -
    ((energyFactor m q.1 • (innerSL ℝ q.2)).comp
      (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n)))

lemma fullPhaseForm_apply {d n : ℕ} (m : ℝ) (q p : SpacetimeVec d n) :
    fullPhaseForm m q p = ⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ * energyFactor m q.1 := by
  simp [fullPhaseForm, real_inner_comm]; ring

private lemma continuous_fullPhaseForm {d n : ℕ} (m : ℝ) :
    Continuous (fullPhaseForm (d := d) (n := n) m) := by
  have heq : fullPhaseForm (d := d) (n := n) m =
      fun q : SpacetimeVec d n ↦
        ((innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n))) -
        energyFactor m q.1 •
          ((innerSL ℝ q.2).comp (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n))) := by
    ext q : 1; exact ContinuousLinearMap.ext fun p ↦ by simp [fullPhaseForm]
  rw [heq]
  have hsqrt : Continuous (fun q : SpacetimeVec d n ↦ energyFactor m q.1) :=
    ((continuous_norm.comp continuous_fst).pow 2 |>.add continuous_const).sqrt
  exact continuous_inner_fst.sub (hsqrt.smul continuous_inner_snd)

private lemma norm_fullPhaseForm_le {d n : ℕ} (m : ℝ) (q : SpacetimeVec d n) :
    ‖fullPhaseForm m q‖ ≤ (2 + |m|) * (1 + ‖q‖) ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
  rw [fullPhaseForm_apply]
  have hq1 : ‖q.1‖ ≤ ‖q‖ := le_max_left _ _
  have hq2 : ‖q.2‖ ≤ ‖q‖ := le_max_right _ _
  have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have hp2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  have hsqrt : energyFactor m q.1 ≤ ‖q‖ + |m| := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [norm_nonneg q.1, norm_nonneg q, abs_nonneg m, sq_abs m]⟩
  have hq_quad : ‖q‖ + ‖q‖ * (‖q‖ + |m|) ≤ (2 + |m|) * (1 + ‖q‖) ^ 2 := by
    have h1 : ‖q‖ + ‖q‖ ^ 2 ≤ 2 * (1 + ‖q‖) ^ 2 := by nlinarith [norm_nonneg q]
    have h2 : |m| * ‖q‖ ≤ |m| * (1 + ‖q‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg q]) (abs_nonneg m)
    linarith
  dsimp only [energyFactor] at hsqrt ⊢
  calc |⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)|
      ≤ ‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖q.2‖ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) := by
        grw [abs_sub, abs_mul, abs_real_inner_le_norm, abs_real_inner_le_norm,
          abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ ‖p‖ * ‖q‖ + ‖p‖ * ‖q‖ * (‖q‖ + |m|) := by gcongr
    _ = ‖p‖ * (‖q‖ + ‖q‖ * (‖q‖ + |m|)) := by ring
    _ ≤ ‖p‖ * ((2 + |m|) * (1 + ‖q‖) ^ 2) := by gcongr
    _ = (2 + |m|) * (1 + ‖q‖) ^ 2 * ‖p‖ := by ring

private lemma integrable_spacetime_weight (d n : ℕ) :
    Integrable (fun q : SpacetimeVec d n ↦
      (1 + ‖q‖) ^ (-((Module.finrank ℝ (SpaceVec d) +
        Module.finrank ℝ (TimeVec n) + 2 : ℕ) : ℝ))) volume := by
  set p₁ := Module.finrank ℝ (SpaceVec d) + 1
  set p₂ := Module.finrank ℝ (TimeVec n) + 1
  refine ((integrable_one_add_norm_rpow_neg (SpaceVec d)).mul_prod
    (integrable_one_add_norm_rpow_neg (TimeVec n))).mono'
    (((continuous_const.add continuous_norm).rpow_const fun q ↦
      Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg q)).ne').aestronglyMeasurable)
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← mul_inv,
    inv_le_inv₀ (by positivity) (by positivity), Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_natCast]
  have h1 : 1 + ‖q.1‖ ≤ 1 + ‖q‖ := by gcongr; exact le_max_left _ _
  have h2 : 1 + ‖q.2‖ ≤ 1 + ‖q‖ := by gcongr; exact le_max_right _ _
  calc (1 + ‖q.1‖) ^ p₁ * (1 + ‖q.2‖) ^ p₂ ≤ (1 + ‖q‖) ^ p₁ * (1 + ‖q‖) ^ p₂ := by gcongr
    _ = (1 + ‖q‖) ^ (Module.finrank ℝ (SpaceVec d) + Module.finrank ℝ (TimeVec n) + 2) := by
        rw [← pow_add]; congr 1; dsimp [p₁, p₂]; omega

private lemma integrable_fullPhaseForm_mul_far {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (k : ℕ) :
    Integrable
      (fun q : SpacetimeVec d n ↦ ‖fullPhaseForm m q‖ ^ k * ‖farAmplitudeSchwartz hm f q‖)
      volume := by
  set p₀ := Module.finrank ℝ (SpaceVec d) + Module.finrank ℝ (TimeVec n) + 2
  let C : ℝ := (2 + |m|) ^ k * schwartzFunctional 0 (p₀ + 2 * k) (farAmplitudeSchwartz hm f)
  refine ((integrable_spacetime_weight d n).const_mul C).mono' ?_ (ae_of_all _ fun q ↦ ?_)
  · exact ((continuous_fullPhaseForm m).norm.pow k).aestronglyMeasurable.mul
      (farAmplitudeSchwartz hm f).continuous.norm.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hL : ‖fullPhaseForm m q‖ ^ k ≤ (2 + |m|) ^ k * (1 + ‖q‖) ^ (2 * k) := by
      calc ‖fullPhaseForm m q‖ ^ k ≤ ((2 + |m|) * (1 + ‖q‖) ^ 2) ^ k := by
            gcongr; exact norm_fullPhaseForm_le m q
        _ = (2 + |m|) ^ k * (1 + ‖q‖) ^ (2 * k) := by rw [mul_pow, ← pow_mul]
    have hF : ‖farAmplitudeSchwartz hm f q‖ ≤
        schwartzFunctional 0 (p₀ + 2 * k) (farAmplitudeSchwartz hm f) *
          (1 + ‖q‖) ^ (-((p₀ + 2 * k : ℕ) : ℝ)) := by
      rw [mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
        Real.rpow_natCast]
      exact norm_apply_le_schwartzFunctional (farAmplitudeSchwartz hm f) 0 (p₀ + 2 * k) q
    have hsf := schwartzFunctional_nonneg 0 (p₀ + 2 * k) (farAmplitudeSchwartz hm f)
    calc ‖fullPhaseForm m q‖ ^ k * ‖farAmplitudeSchwartz hm f q‖
        ≤ ((2 + |m|) ^ k * (1 + ‖q‖) ^ (2 * k)) *
            (schwartzFunctional 0 (p₀ + 2 * k) (farAmplitudeSchwartz hm f) *
              (1 + ‖q‖) ^ (-((p₀ + 2 * k : ℕ) : ℝ))) := by gcongr
      _ = C * ((1 + ‖q‖) ^ ((2 * k : ℕ) : ℝ) * (1 + ‖q‖) ^ (-((p₀ + 2 * k : ℕ) : ℝ))) := by
          dsimp only [C]; rw [Real.rpow_natCast]; ring
      _ = C * (1 + ‖q‖) ^ (-(p₀ : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; push_cast; ring

/-- Away-from-shell component of $(2\pi)^{d+n} u^f$. -/
noncomputable def particularFar {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (p : SpacetimeVec d n) : ℂ :=
  ∫ q : SpacetimeVec d n,
    Complex.exp
        (Complex.I *
          ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
      (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
      paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2) *
      ((farFactor (‖q.2‖ ^ 2) : ℝ) : ℂ)

lemma particularFar_eq_integral {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    particularFar m f p =
      ∫ q : SpacetimeVec d n,
        Complex.exp (Complex.I * ((fullPhaseForm m q p : ℝ) : ℂ)) *
          farAmplitudeSchwartz hm f q := by
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only [particularFar]
  rw [fullPhaseForm_apply, farAmplitudeSchwartz_apply hm]; dsimp only [energyFactor]; ring

lemma contDiff_particularFar {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) : ContDiff ℝ ∞ (particularFar m f) := by
  rw [show particularFar m f = fun p ↦ ∫ q : SpacetimeVec d n,
    Complex.exp (Complex.I * ((fullPhaseForm m q p : ℝ) : ℂ)) * farAmplitudeSchwartz hm f q from
      funext (particularFar_eq_integral hm f)]
  exact contDiff_integral_cexp_linear volume (fullPhaseForm m) (farAmplitudeSchwartz hm f)
    (continuous_fullPhaseForm m).aestronglyMeasurable
    (farAmplitudeSchwartz hm f).continuous.aestronglyMeasurable
    (integrable_fullPhaseForm_mul_far hm f)

private lemma cpow_half_mul_sub_one {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ((x : ℂ)) * (((x : ℂ)) ^ (((n : ℂ) / 2) - 1)) = ((x : ℂ) ^ ((n : ℂ) / 2)) := by
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  conv_rhs => rw [show (n : ℂ) / 2 = (((n : ℂ) / 2) - 1) + 1 by ring,
    Complex.cpow_add _ _ hne, Complex.cpow_one]
  ring

lemma ultrahyperbolicOp_particularFar {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) :
    ultrahyperbolicOp m (particularFar m f) p =
      ∫ q : SpacetimeVec d n,
        Complex.exp
            (Complex.I *
              ((⟪p.1, q.1⟫_ℝ - ⟪p.2, q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) : ℝ) : ℂ)) *
          (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2)) *
          paperFourierTransform f (q.1, (Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) • q.2) *
          ((1 - nearBump ‖q.2‖ : ℝ) : ℂ) := by
  rw [show particularFar m f = fun y ↦ ∫ q : SpacetimeVec d n,
    Complex.exp (Complex.I * ((fullPhaseForm m q y : ℝ) : ℂ)) * farAmplitudeSchwartz hm f q from
      funext (particularFar_eq_integral hm f),
    ultrahyperbolicOp_integral_cexp_linear m volume (fullPhaseForm m) (farAmplitudeSchwartz hm f)
      (continuous_fullPhaseForm m).aestronglyMeasurable
      (farAmplitudeSchwartz hm f).continuous.aestronglyMeasurable
      (integrable_fullPhaseForm_mul_far hm f) p]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); dsimp only
  have hplane :
      (fun y : SpacetimeVec d n ↦ Complex.exp (Complex.I * ((fullPhaseForm m q y : ℝ) : ℂ))) =
      fun y : SpacetimeVec d n ↦
        Complex.exp (Complex.I *
          ((⟪y.1, q.1⟫_ℝ - ⟪y.2, energyFactor m q.1 • q.2⟫_ℝ : ℝ) : ℂ)) := by
    ext y; rw [fullPhaseForm_apply]; simp only [inner_smul_right, mul_comm]
  rw [hplane, ultrahyperbolicOp_cexp_planeWave, farAmplitudeSchwartz_apply hm]
  have heig : ‖q.1‖ ^ 2 + m ^ 2 - ‖energyFactor m q.1 • q.2‖ ^ 2 =
      (‖q.1‖ ^ 2 + m ^ 2) * (1 - ‖q.2‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (energyFactor_pos hm q.1).le, mul_pow]
    dsimp [energyFactor]; rw [Real.sq_sqrt (by positivity)]; ring
  have hfar_c : ((1 - ‖q.2‖ ^ 2 : ℝ) : ℂ) * ((farFactor (‖q.2‖ ^ 2) : ℝ) : ℂ) =
      ((1 - nearBump ‖q.2‖ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, farFactor_sq_mul (norm_nonneg q.2)]
  rw [heig, inner_smul_right, mul_comm (energyFactor m q.1), Complex.ofReal_mul]
  dsimp only [energyFactor]
  have hcpow := cpow_half_mul_sub_one (by positivity : 0 < ‖q.1‖ ^ 2 + m ^ 2) n
  calc (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) * ((1 - ‖q.2‖ ^ 2 : ℝ) : ℂ)) * _ * (_ * _ * _)
      = Complex.exp _ * (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) *
          (((‖q.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))) *
          paperFourierTransform f _ *
          (((1 - ‖q.2‖ ^ 2 : ℝ) : ℂ) * ((farFactor (‖q.2‖ ^ 2) : ℝ) : ℂ)) := by ring
    _ = _ := by rw [hcpow, hfar_c]

end ParticularSolutionFar

section ParticularSolutionNear

/-- Linear spacetime phase form in the near-shell principal-value coordinates $(\xi, y)$. -/
noncomputable def nearPhaseForm {d n : ℕ} (m : ℝ) (σ : sphere (0 : TimeVec n) 1)
    (w : SpaceVec d × ℝ) : SpacetimeVec d n →L[ℝ] ℝ :=
  ((innerSL ℝ w.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) (TimeVec n))) -
    (((radialBridge w.2 * energyFactor m w.1) • (innerSL ℝ (σ : TimeVec n))).comp
      (ContinuousLinearMap.snd ℝ (SpaceVec d) (TimeVec n)))

lemma nearPhaseForm_apply {d n : ℕ} (m : ℝ) (σ : sphere (0 : TimeVec n) 1)
    (w : SpaceVec d × ℝ) (p : SpacetimeVec d n) :
    nearPhaseForm m σ w p =
      ⟪p.1, w.1⟫_ℝ - ⟪p.2, (σ : TimeVec n)⟫_ℝ * radialBridge w.2 * energyFactor m w.1 := by
  simp [nearPhaseForm, real_inner_comm]; ring

lemma hasTemperateGrowth_nearPhaseForm_apply {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (σ : sphere (0 : TimeVec n) 1) (p : SpacetimeVec d n) :
    (fun w : SpaceVec d × ℝ ↦ nearPhaseForm m σ w p).HasTemperateGrowth := by
  have heq : (fun w : SpaceVec d × ℝ ↦ nearPhaseForm m σ w p) =
      (fun w : SpaceVec d × ℝ ↦ ⟪p.1, w.1⟫_ℝ) -
      (fun w : SpaceVec d × ℝ ↦
        ⟪p.2, (σ : TimeVec n)⟫_ℝ * (radialBridge w.2 * energyFactor m w.1)) := by
    ext w; simp only [Pi.sub_apply]; rw [nearPhaseForm_apply]; ring
  rw [heq]
  have h1 : (fun w : SpaceVec d × ℝ ↦ ⟪p.1, w.1⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ)).hasTemperateGrowth
  have h2 : (fun w : SpaceVec d × ℝ ↦ radialBridge w.2).HasTemperateGrowth :=
    hasTemperateGrowth_radialBridge.comp
      (ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ).hasTemperateGrowth
  have h3 : (fun w : SpaceVec d × ℝ ↦ energyFactor m w.1).HasTemperateGrowth :=
    (hasTemperateGrowth_energyFactor hm).comp
      (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ).hasTemperateGrowth
  exact h1.sub ((Function.HasTemperateGrowth.const _).mul (h2.mul h3))

/-- Smooth multiplier factor in the near-shell principal-value integrand. -/
noncomputable def nearMult {d n : ℕ} (m : ℝ) (w : SpaceVec d × ℝ) : ℂ :=
  (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
    ((nearFactor w.2 : ℝ) : ℂ) * ((radialBridge w.2 ^ (n - 1) : ℝ) : ℂ)

lemma nearMult_def {d n : ℕ} (m : ℝ) (w : SpaceVec d × ℝ) :
    nearMult (n := n) m w =
      (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
        ((nearFactor w.2 : ℝ) : ℂ) * ((radialBridge w.2 ^ (n - 1) : ℝ) : ℂ) := rfl

lemma hasTemperateGrowth_nearMult {d n : ℕ} {m : ℝ} (hm : 0 < m) :
    (nearMult (d := d) (n := n) m).HasTemperateGrowth := by
  have hpow : (((n : ℂ) / 2) - 1) = ((((n : ℝ) / 2) - 1 : ℝ) : ℂ) := by push_cast; ring
  have hm1 : (fun w : SpaceVec d × ℝ ↦
      (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))).HasTemperateGrowth := by
    have heq : (fun w : SpaceVec d × ℝ ↦
        (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))) =
        fun w : SpaceVec d × ℝ ↦
          (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((((n : ℝ) / 2) - 1 : ℝ) : ℂ)) := by ext w; rw [hpow]
    rw [heq]
    exact (hasTemperateGrowth_energyFactor_cpow hm (((n : ℝ) / 2) - 1)).comp
      (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ).hasTemperateGrowth
  have hm2 : (fun w : SpaceVec d × ℝ ↦ ((nearFactor w.2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (hasTemperateGrowth_nearFactor.comp
        (ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ).hasTemperateGrowth)
  have hm3 : (fun w : SpaceVec d × ℝ ↦ ((radialBridge w.2 ^ (n - 1) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((hasTemperateGrowth_radialBridge.pow (n - 1)).comp
        (ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ).hasTemperateGrowth)
  exact (hm1.mul hm2).mul hm3

/-- Schwartz-space coefficient factor in the near-shell principal-value integrand. -/
noncomputable def nearCoeffSchwartz {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (σ : sphere (0 : TimeVec n) 1) : 𝓢(SpaceVec d × ℝ, ℂ) :=
  let g : SpaceVec d × ℝ → SpacetimeVec d n :=
    fun w ↦ (w.1, (radialBridge w.2 * energyFactor m w.1) • (σ : TimeVec n))
  have hg_eq : g =
      (fun w : SpaceVec d × ℝ ↦ ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n) w.1) +
      (fun w : SpaceVec d × ℝ ↦
        ((ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n)).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (σ : TimeVec n)))
          (radialBridge w.2 * energyFactor m w.1)) := by
    ext w <;> simp [g]
  have hg_tg : g.HasTemperateGrowth := by
    rw [hg_eq]
    have h1 := (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ).hasTemperateGrowth
    have h2 := (ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ).hasTemperateGrowth
    exact ((ContinuousLinearMap.inl ℝ (SpaceVec d) (TimeVec n)).hasTemperateGrowth.comp h1).add
      ((((ContinuousLinearMap.inr ℝ (SpaceVec d) (TimeVec n)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (σ : TimeVec n))).hasTemperateGrowth).comp
        ((hasTemperateGrowth_radialBridge.comp h2).mul
          ((hasTemperateGrowth_energyFactor hm).comp h1)))
  have hg_up : ∃ (k : ℕ) (C : ℝ), ∀ w : SpaceVec d × ℝ, ‖w‖ ≤ C * (1 + ‖g w‖) ^ k := by
    refine ⟨1, 1 + m⁻¹, fun w ↦ ?_⟩
    rw [pow_one, Prod.norm_def, max_le_iff]
    have h1 : ‖w.1‖ ≤ ‖g w‖ := le_max_left _ _
    have hm_le : m ≤ energyFactor m w.1 :=
      Real.le_sqrt hm.le (by positivity) |>.mpr (by nlinarith [sq_nonneg ‖w.1‖])
    have hrb_le : |radialBridge w.2| ≤ m⁻¹ * ‖g w‖ := by
      have hstep : m * |radialBridge w.2| ≤ ‖g w‖ := by
        calc m * |radialBridge w.2| ≤ energyFactor m w.1 * |radialBridge w.2| := by gcongr
          _ = ‖(radialBridge w.2 * energyFactor m w.1) • (σ : TimeVec n)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_comm, norm_eq_of_mem_sphere, mul_one,
                abs_of_pos (energyFactor_pos hm w.1)]
          _ ≤ ‖g w‖ := le_max_right _ _
      rw [inv_mul_eq_div, le_div_iff₀' hm]; exact hstep
    have h2 : ‖w.2‖ ≤ 1 / 2 + m⁻¹ * ‖g w‖ := by
      rw [Real.norm_eq_abs]; linarith [abs_le_half_add_abs_radialBridge w.2]
    exact ⟨by nlinarith [norm_nonneg (g w), inv_pos.mpr hm],
      by nlinarith [norm_nonneg (g w), inv_pos.mpr hm]⟩
  have := hasTemperateGrowth_nearMult (d := d) (n := n) hm
  SchwartzMap.smulLeftCLM ℂ (nearMult (d := d) (n := n) m)
    ((paperFourierTransformSchwartz f).compCLM ℂ hg_tg hg_up)

lemma nearCoeffSchwartz_apply {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (σ : sphere (0 : TimeVec n) 1) (w : SpaceVec d × ℝ) :
    nearCoeffSchwartz hm f σ w =
      (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
        paperFourierTransform f (w.1, (radialBridge w.2 * energyFactor m w.1) • (σ : TimeVec n)) *
        ((nearFactor w.2 : ℝ) : ℂ) * ((radialBridge w.2 ^ (n - 1) : ℝ) : ℂ) := by
  unfold nearCoeffSchwartz
  rw [SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_nearMult hm), SchwartzMap.compCLM_apply]
  dsimp only [Pi.smul_apply, Function.comp_apply, nearMult]
  rw [paperFourierTransformSchwartz_apply, smul_eq_mul]; ring

/-- Schwartz-space realization of the near-shell principal-value numerator in $(\xi, y)$. -/
noncomputable def nearKernelSchwartz {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) (σ : sphere (0 : TimeVec n) 1) :
    𝓢(SpaceVec d × ℝ, ℂ) :=
  have := hasTemperateGrowth_cexp_I.comp (hasTemperateGrowth_nearPhaseForm_apply hm σ p)
  SchwartzMap.smulLeftCLM ℂ
    (fun w : SpaceVec d × ℝ ↦ Complex.exp (Complex.I * ((nearPhaseForm m σ w p : ℝ) : ℂ)))
    (nearCoeffSchwartz hm f σ)

lemma nearKernelSchwartz_apply {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) (σ : sphere (0 : TimeVec n) 1)
    (w : SpaceVec d × ℝ) :
    nearKernelSchwartz hm f p σ w =
      Complex.exp (Complex.I * ((nearPhaseForm m σ w p : ℝ) : ℂ)) *
        nearCoeffSchwartz hm f σ w := by
  unfold nearKernelSchwartz
  exact congrFun (SchwartzMap.smulLeftCLM_apply
    (hasTemperateGrowth_cexp_I.comp (hasTemperateGrowth_nearPhaseForm_apply hm σ p))
    (nearCoeffSchwartz hm f σ)) w

lemma nearKernelSchwartz_apply_explicit {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (p : SpacetimeVec d n) (σ : sphere (0 : TimeVec n) 1)
    (w : SpaceVec d × ℝ) :
    nearKernelSchwartz hm f p σ w =
      Complex.exp (Complex.I * ((nearPhaseForm m σ w p : ℝ) : ℂ)) *
        (((‖w.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
        paperFourierTransform f (w.1, (radialBridge w.2 * energyFactor m w.1) • (σ : TimeVec n)) *
        ((nearFactor w.2 : ℝ) : ℂ) * ((radialBridge w.2 ^ (n - 1) : ℝ) : ℂ) := by
  rw [nearKernelSchwartz_apply, nearCoeffSchwartz_apply]; ring

private lemma hasTemperateGrowth_finset_prod {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (φ : ι → E → ℂ)
    (hφ : ∀ i ∈ s, (φ i).HasTemperateGrowth) :
    (fun w : E ↦ ∏ i ∈ s, φ i w).HasTemperateGrowth := by
  classical
  revert hφ
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
      intro hφ
      have heq : (fun w : E ↦ ∏ i ∈ insert a s, φ i w) = fun w : E ↦ φ a w * ∏ i ∈ s, φ i w := by
        ext w; exact Finset.prod_insert ha
      rw [heq]
      exact (hφ a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

lemma hasTemperateGrowth_nearPhaseProd {d n k : ℕ} {m : ℝ} (hm : 0 < m)
    (σ : sphere (0 : TimeVec n) 1) (v : Fin k → SpacetimeVec d n) :
    (fun w : SpaceVec d × ℝ ↦
      ∏ i : Fin k, Complex.I * ((nearPhaseForm m σ w (v i) : ℝ) : ℂ)).HasTemperateGrowth :=
  hasTemperateGrowth_finset_prod Finset.univ _ fun i _ ↦
    (Function.HasTemperateGrowth.const Complex.I).mul
      (Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_nearPhaseForm_apply hm σ (v i)))

/-- $k$-th spacetime directional derivative of `nearKernelSchwartz hm f p σ` in Schwartz space. -/
noncomputable def nearKernelDerivSchwartz {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (σ : sphere (0 : TimeVec n) 1) (k : ℕ)
    (p : SpacetimeVec d n) (v : Fin k → SpacetimeVec d n) : 𝓢(SpaceVec d × ℝ, ℂ) :=
  have := hasTemperateGrowth_nearPhaseProd hm σ v
  SchwartzMap.smulLeftCLM ℂ
    (fun w : SpaceVec d × ℝ ↦ ∏ i : Fin k, Complex.I * ((nearPhaseForm m σ w (v i) : ℝ) : ℂ))
    (nearKernelSchwartz hm f p σ)

lemma nearKernelDerivSchwartz_apply {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (σ : sphere (0 : TimeVec n) 1) (k : ℕ)
    (p : SpacetimeVec d n) (v : Fin k → SpacetimeVec d n) (w : SpaceVec d × ℝ) :
    nearKernelDerivSchwartz hm f σ k p v w =
      (∏ i : Fin k, Complex.I * ((nearPhaseForm m σ w (v i) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((nearPhaseForm m σ w p : ℝ) : ℂ)) *
        nearCoeffSchwartz hm f σ w := by
  unfold nearKernelDerivSchwartz
  rw [SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_nearPhaseProd hm σ v)]
  dsimp only
  rw [smul_eq_mul, nearKernelSchwartz_apply]; ring

lemma iteratedFDeriv_nearKernelSchwartz {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (σ : sphere (0 : TimeVec n) 1) (k : ℕ)
    (p : SpacetimeVec d n) (v : Fin k → SpacetimeVec d n) (w : SpaceVec d × ℝ) :
    iteratedFDeriv ℝ k (fun y : SpacetimeVec d n ↦ nearKernelSchwartz hm f y σ w) p v =
      nearKernelDerivSchwartz hm f σ k p v w := by
  have hfun : (fun y : SpacetimeVec d n ↦ nearKernelSchwartz hm f y σ w) =
      fun y : SpacetimeVec d n ↦
        Complex.exp (Complex.I * ((nearPhaseForm m σ w y : ℝ) : ℂ)) *
          nearCoeffSchwartz hm f σ w := by
    ext y; exact nearKernelSchwartz_apply hm f y σ w
  rw [hfun, iteratedFDeriv_cexp_I_linear, nearKernelDerivSchwartz_apply]

private lemma norm_fderiv_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → ℂ} {x : E} (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    ‖fderiv ℝ (fun y ↦ A y * B y) x‖ ≤ ‖fderiv ℝ A x‖ * ‖B x‖ + ‖A x‖ * ‖fderiv ℝ B x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  calc ‖fderiv ℝ (fun y ↦ A y * B y) x v‖
      = ‖A x * fderiv ℝ B x v + fderiv ℝ A x v * B x‖ := by
          rw [fderiv_fun_mul hA hB, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
          congr 1; ring
    _ ≤ ‖A x‖ * ‖fderiv ℝ B x v‖ + ‖fderiv ℝ A x v‖ * ‖B x‖ := by
        grw [norm_add_le, norm_mul, norm_mul]
    _ ≤ ‖A x‖ * (‖fderiv ℝ B x‖ * ‖v‖) + (‖fderiv ℝ A x‖ * ‖v‖) * ‖B x‖ := by
        gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ = (‖fderiv ℝ A x‖ * ‖B x‖ + ‖A x‖ * ‖fderiv ℝ B x‖) * ‖v‖ := by ring

private lemma norm_fderiv_finset_prod_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (φ : ι → E → ℂ) (c : ι → ℝ) {x : E} {M : ℝ} (hM : 1 ≤ M)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hdiff : ∀ i ∈ s, DifferentiableAt ℝ (φ i) x)
    (hb0 : ∀ i ∈ s, ‖φ i x‖ ≤ M * c i)
    (hb1 : ∀ i ∈ s, ‖fderiv ℝ (φ i) x‖ ≤ M * c i) :
    ‖∏ i ∈ s, φ i x‖ ≤ M ^ s.card * ∏ i ∈ s, c i ∧
      ‖fderiv ℝ (fun y ↦ ∏ i ∈ s, φ i y) x‖ ≤ s.card * M ^ s.card * ∏ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hcs : ∀ i ∈ s, 0 ≤ c i := fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
      have hds : ∀ i ∈ s, DifferentiableAt ℝ (φ i) x := fun i hi ↦
        hdiff i (Finset.mem_insert_of_mem hi)
      obtain ⟨ih0, ih1⟩ := ih hcs (fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hb0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hb1 i (Finset.mem_insert_of_mem hi))
      have hprod_diff : DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, φ i y) x := by
        generalize hs_eq : s = t
        rw [hs_eq] at hds
        clear hs_eq
        revert hds
        induction t using Finset.induction_on with
        | empty => intro _; exact differentiableAt_const 1
        | @insert b s' hb ih' =>
            intro hds
            have heq : (fun y ↦ ∏ i ∈ insert b s', φ i y) = fun y ↦ φ b y * ∏ i ∈ s', φ i y := by
              ext y; exact Finset.prod_insert hb
            rw [heq]
            exact (hds b (Finset.mem_insert_self b s')).fun_mul
              (ih' fun i hi ↦ hds i (Finset.mem_insert_of_mem hi))
      have hca := hc a (Finset.mem_insert_self a s)
      have hp_nn : 0 ≤ ∏ i ∈ s, c i := Finset.prod_nonneg hcs
      have ha0 := hb0 a (Finset.mem_insert_self a s)
      have ha1 := hb1 a (Finset.mem_insert_self a s)
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
      refine ⟨?_, ?_⟩
      · calc ‖φ a x * ∏ i ∈ s, φ i x‖ = ‖φ a x‖ * ‖∏ i ∈ s, φ i x‖ := norm_mul _ _
          _ ≤ (M * c a) * (M ^ s.card * ∏ i ∈ s, c i) := by gcongr
          _ = M ^ (s.card + 1) * (c a * ∏ i ∈ s, c i) := by rw [pow_succ]; ring
      · have hfn : (fun y ↦ ∏ i ∈ insert a s, φ i y) = fun y ↦ φ a y * ∏ i ∈ s, φ i y := by
          ext y; exact Finset.prod_insert ha
        rw [hfn]
        calc ‖fderiv ℝ (fun y ↦ φ a y * ∏ i ∈ s, φ i y) x‖
            ≤ ‖fderiv ℝ (φ a) x‖ * ‖∏ i ∈ s, φ i x‖ +
                ‖φ a x‖ * ‖fderiv ℝ (fun y ↦ ∏ i ∈ s, φ i y) x‖ :=
              norm_fderiv_mul_le (hdiff a (Finset.mem_insert_self a s)) hprod_diff
          _ ≤ (M * c a) * (M ^ s.card * ∏ i ∈ s, c i) +
                (M * c a) * (s.card * M ^ s.card * ∏ i ∈ s, c i) := by gcongr
          _ = ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1) * (c a * ∏ i ∈ s, c i) := by
              rw [pow_succ]; push_cast; ring

private lemma hasFDerivAt_spaceNormSq {d : ℕ} (ξ : SpaceVec d) :
    HasFDerivAt (fun x : SpaceVec d ↦ ‖x‖ ^ 2) (2 • innerSL ℝ ξ) ξ := by
  have heq : (fun x : SpaceVec d ↦ ‖x‖ ^ 2) = fun x : SpaceVec d ↦ ⟪x, x⟫_ℝ := by
    ext x; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  refine ((hasFDerivAt_id ξ).inner ℝ (hasFDerivAt_id ξ)).congr_fderiv ?_
  ext v
  simp [fderivInnerCLM_apply, real_inner_comm]
  ring

private lemma norm_fderiv_energyFactor_le {d : ℕ} {m : ℝ} (hm : 0 < m) (ξ : SpaceVec d) :
    ‖fderiv ℝ (energyFactor m) ξ‖ ≤ 1 := by
  have hsq : HasFDerivAt (fun x : SpaceVec d ↦ ‖x‖ ^ 2 + m ^ 2) (2 • innerSL ℝ ξ) ξ :=
    (hasFDerivAt_spaceNormSq ξ).add_const (m ^ 2)
  have hpos : 0 < ‖ξ‖ ^ 2 + m ^ 2 := by positivity
  have hd : HasFDerivAt (energyFactor m)
      ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))) • (2 • innerSL ℝ ξ)) ξ :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt ξ hsq
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, one_div,
    Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))),
    abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul]
  have hne : Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hle : ‖ξ‖ ≤ Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) :=
    Real.le_sqrt (norm_nonneg _) hpos.le |>.mpr (by nlinarith [sq_nonneg m])
  calc (2 * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))⁻¹ * (2 * |⟪ξ, v⟫_ℝ|)
      = |⟪ξ, v⟫_ℝ| / Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) := by field_simp [hne]
    _ ≤ (‖ξ‖ * ‖v‖) / Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) := by gcongr; exact abs_real_inner_le_norm ξ v
    _ ≤ (Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) * ‖v‖) / Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) := by gcongr
    _ = ‖v‖ := mul_div_cancel_left₀ _ hne

private lemma norm_fderiv_one_sub_mul_energy_le {d : ℕ} {m : ℝ} (hm : 0 < m)
    {w : SpaceVec d × ℝ} (hw : |w.2| ≤ 1 / 8) :
    DifferentiableAt ℝ (fun x : SpaceVec d × ℝ ↦ (1 - x.2) * energyFactor m x.1) w ∧
      ‖fderiv ℝ (fun x : SpaceVec d × ℝ ↦ (1 - x.2) * energyFactor m x.1) w‖ ≤
        (3 + |m|) * (1 + ‖w.1‖) := by
  have he_diff : DifferentiableAt ℝ (energyFactor m) w.1 :=
    ((Real.hasDerivAt_sqrt (by positivity : 0 < ‖w.1‖ ^ 2 + m ^ 2).ne').comp_hasFDerivAt w.1
      ((hasFDerivAt_spaceNormSq w.1).add_const (m ^ 2))).differentiableAt
  have h1 : HasFDerivAt (fun x : SpaceVec d × ℝ ↦ (1 : ℝ) - x.2)
      (-ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ) w :=
    ((hasFDerivAt_const (1 : ℝ) w).sub hasFDerivAt_snd).congr_fderiv (zero_sub _)
  have h2 : HasFDerivAt (fun x : SpaceVec d × ℝ ↦ energyFactor m x.1)
      ((fderiv ℝ (energyFactor m) w.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ)) w :=
    he_diff.hasFDerivAt.comp w hasFDerivAt_fst
  refine ⟨h1.differentiableAt.mul h2.differentiableAt, ?_⟩
  rw [(h1.fun_mul h2).fderiv]
  have hfd1 : ‖-ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ‖ ≤ 1 := by
    rw [norm_neg]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    simp [Prod.norm_def]
  have hfst_le : ‖ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    simp [Prod.norm_def]
  have hfd2 :
      ‖(fderiv ℝ (energyFactor m) w.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ)‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      nlinarith [norm_fderiv_energyFactor_le hm w.1, norm_nonneg (fderiv ℝ (energyFactor m) w.1)])
  have h1w : |1 - w.2| ≤ 2 := by rw [abs_le] at hw ⊢; constructor <;> linarith
  have he0 : 0 ≤ energyFactor m w.1 := (energyFactor_pos hm w.1).le
  have he_le : energyFactor m w.1 ≤ ‖w.1‖ + |m| := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [norm_nonneg w.1, abs_nonneg m, sq_abs m]⟩
  calc ‖(1 - w.2) •
          ((fderiv ℝ (energyFactor m) w.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ)) +
          energyFactor m w.1 • (-ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ)‖
      ≤ |1 - w.2| * 1 + energyFactor m w.1 * 1 := by
        grw [norm_add_le, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg he0, hfd1, hfd2]
    _ ≤ 2 * 1 + (‖w.1‖ + |m|) * 1 := by gcongr
    _ ≤ (3 + |m|) * (1 + ‖w.1‖) := by nlinarith [norm_nonneg w.1, abs_nonneg m]

/-- Uniform weighted $C^1$ Schwartz seminorm bound on `nearKernelDerivSchwartz` over $\sigma \in
S^{n-1}$. -/
theorem schwartzFunctional_nearKernelDeriv_le {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (k r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : SpacetimeVec d n) (v : Fin k → SpacetimeVec d n)
      (σ : sphere (0 : TimeVec n) 1),
      schwartzFunctional 1 r (nearKernelDerivSchwartz hm f σ k p v) ≤
        C * (1 + ‖p‖) * ∏ i : Fin k, ‖v i‖ := by
  let nearBase : SpaceVec d × ℝ → ℂ := fun x ↦
    (((‖x.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
      ((nearFactor x.2 * (1 - x.2) ^ (n - 1) : ℝ) : ℂ)
  have hbase_tg : nearBase.HasTemperateGrowth := by
    have hpow : (((n : ℂ) / 2) - 1) = ((((n : ℝ) / 2) - 1 : ℝ) : ℂ) := by push_cast; ring
    have hm1 : (fun x : SpaceVec d × ℝ ↦
        (((‖x.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))).HasTemperateGrowth := by
      have heq : (fun x : SpaceVec d × ℝ ↦
          (((‖x.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1))) =
          fun x : SpaceVec d × ℝ ↦
            (((‖x.1‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ ((((n : ℝ) / 2) - 1 : ℝ) : ℂ)) := by ext x; rw [hpow]
      rw [heq]; exact (hasTemperateGrowth_energyFactor_cpow hm (((n : ℝ) / 2) - 1)).comp
        (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ).hasTemperateGrowth
    exact hm1.mul (Complex.hasTemperateGrowth_ofReal.comp ((hasTemperateGrowth_nearFactor.mul
      ((Function.HasTemperateGrowth.const 1 |>.sub Function.HasTemperateGrowth.id').pow
        (n - 1))).comp (ContinuousLinearMap.snd ℝ (SpaceVec d) ℝ).hasTemperateGrowth))
  obtain ⟨k₀, C₀, hC₀⟩ := hbase_tg.2 0
  obtain ⟨k₁, C₁, hC₁⟩ := hbase_tg.2 1
  set K := max k₀ k₁ + k + 2
  set Cb := max (max C₀ C₁) 1
  set M := max (4 + 2 * |m|) 1
  let fHat := paperFourierTransformSchwartz f
  set S := max (schwartzFunctional 1 (r + 2 * K) fHat) 1
  let C : ℝ := 2 ^ (r + K + 2) * Cb * (k + 3 : ℝ) * M ^ (k + 2) * S
  refine ⟨C, by positivity, fun p v σ ↦ ciSup_le fun j ↦ ciSup_le fun w ↦ ?_⟩
  by_cases hw : 1 / 8 < |w.2|
  · have hev : nearKernelDerivSchwartz hm f σ k p v =ᶠ[𝓝 w] 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds hw]
        with x (hx : 1 / 8 < |x.2|)
      rw [nearKernelDerivSchwartz_apply, nearCoeffSchwartz_apply,
        nearFactor_eq_zero_of_abs_ge hx.le]
      simp
    fin_cases j
    · rw [norm_iteratedFDeriv_zero, hev.eq_of_nhds]
      simp only [Pi.zero_apply, norm_zero, mul_zero]; positivity
    · rw [norm_iteratedFDeriv_one, hev.fderiv_eq]
      simp only [fderiv_zero, Pi.zero_apply, norm_zero, mul_zero]; positivity
  push Not at hw
  have hw_norm : 1 + ‖w‖ ≤ 2 * (1 + ‖w.1‖) := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    rcases le_max_iff.mp (le_refl (max ‖w.1‖ |w.2|)) with h | h <;> linarith [norm_nonneg w.1]
  obtain ⟨hprod_diff, hprod_b1⟩ := norm_fderiv_one_sub_mul_energy_le hm hw
  let g₀ : SpaceVec d × ℝ → SpacetimeVec d n :=
    fun x ↦ (x.1, ((1 - x.2) * energyFactor m x.1) • (σ : TimeVec n))
  let ph₀ : (SpaceVec d × ℝ) → SpacetimeVec d n → ℝ :=
    fun x u ↦ ⟪u.1, x.1⟫_ℝ - ⟪u.2, (σ : TimeVec n)⟫_ℝ * ((1 - x.2) * energyFactor m x.1)
  let P : SpaceVec d × ℝ → ℂ := fun x ↦
    (∏ i : Fin k, Complex.I * ((ph₀ x (v i) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((ph₀ x p : ℝ) : ℂ))
  have hev_eq : nearKernelDerivSchwartz hm f σ k p v =ᶠ[𝓝 w]
      fun x ↦ nearBase x * (P x * fHat (g₀ x)) := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd)
      (continuous_const : Continuous fun _ : SpaceVec d × ℝ ↦ (1 / 4 : ℝ))).mem_nhds
      (by change |w.2| < 1 / 4; linarith)] with x (hx : |x.2| < 1 / 4)
    have hrb : radialBridge x.2 = 1 - x.2 := radialBridge_eq_one_sub_of_abs_le hx.le
    rw [nearKernelDerivSchwartz_apply, nearCoeffSchwartz_apply]
    have hph : ∀ u, nearPhaseForm m σ x u = ph₀ x u := fun u ↦ by
      rw [nearPhaseForm_apply, hrb]; dsimp only [ph₀]; ring
    simp_rw [hph]
    have hg : fHat (g₀ x) =
        paperFourierTransform f
          (x.1, (radialBridge x.2 * energyFactor m x.1) • (σ : TimeVec n)) := by
      dsimp only [fHat, g₀]; rw [paperFourierTransformSchwartz_apply, hrb]
    rw [← hg]; dsimp only [nearBase, P]; rw [hrb, Complex.ofReal_mul]; ring
  have hg₀_norm : 1 + ‖w.1‖ ≤ 1 + ‖g₀ w‖ := by gcongr; exact le_max_left _ _
  have h1w : |1 - w.2| ≤ 2 := by rw [abs_le] at hw ⊢; constructor <;> linarith
  have he0 : 0 ≤ energyFactor m w.1 := (energyFactor_pos hm w.1).le
  have he_le : energyFactor m w.1 ≤ ‖w.1‖ + |m| := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [norm_nonneg w.1, abs_nonneg m, sq_abs m]⟩
  have hph_diff : ∀ u, DifferentiableAt ℝ (fun x ↦ ph₀ x u) w := fun u ↦
    (((innerSL ℝ u.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ)).differentiableAt).sub
      (hprod_diff.const_mul _)
  have hM4 : 4 + 2 * |m| ≤ M := le_max_left _ _
  have hph_b0 : ∀ u, |ph₀ w u| ≤ M * (1 + ‖w.1‖) * ‖u‖ := fun u ↦ by
    have hu1 : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _; have hu2 : ‖u.2‖ ≤ ‖u‖ := le_max_right _ _
    dsimp only [ph₀]
    calc |⟪u.1, w.1⟫_ℝ - ⟪u.2, (σ : TimeVec n)⟫_ℝ * ((1 - w.2) * energyFactor m w.1)|
        ≤ ‖u.1‖ * ‖w.1‖ + ‖u.2‖ * ‖(σ : TimeVec n)‖ * (|1 - w.2| * energyFactor m w.1) := by
          grw [abs_sub, abs_mul, abs_mul, abs_real_inner_le_norm, abs_real_inner_le_norm,
            abs_of_nonneg he0]
      _ ≤ ‖u‖ * ‖w.1‖ + ‖u‖ * 1 * (2 * (‖w.1‖ + |m|)) := by rw [norm_eq_of_mem_sphere]; gcongr
      _ = (3 * ‖w.1‖ + 2 * |m|) * ‖u‖ := by ring
      _ ≤ ((4 + 2 * |m|) * (1 + ‖w.1‖)) * ‖u‖ := by
          gcongr
          have hm_w : 0 ≤ |m| * ‖w.1‖ := mul_nonneg (abs_nonneg m) (norm_nonneg w.1)
          linarith [norm_nonneg w.1, abs_nonneg m]
      _ ≤ M * (1 + ‖w.1‖) * ‖u‖ := by gcongr
  have hph_b1 : ∀ u, ‖fderiv ℝ (fun x ↦ ph₀ x u) w‖ ≤ M * (1 + ‖w.1‖) * ‖u‖ := fun u ↦ by
    have hu1 : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _; have hu2 : ‖u.2‖ ≤ ‖u‖ := le_max_right _ _
    have hlin1 : HasFDerivAt (fun x : SpaceVec d × ℝ ↦ ⟪u.1, x.1⟫_ℝ)
        ((innerSL ℝ u.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ)) w := by
      have heq : (fun x : SpaceVec d × ℝ ↦ ⟪u.1, x.1⟫_ℝ) =
          (fun y : SpaceVec d ↦ innerSL ℝ u.1 y) ∘ Prod.fst := by
        ext x; simp [real_inner_comm]
      rw [heq]
      exact (innerSL ℝ u.1).hasFDerivAt.comp w hasFDerivAt_fst
    have hph_fd : HasFDerivAt (fun x ↦ ph₀ x u)
        (((innerSL ℝ u.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ)) -
          ⟪u.2, (σ : TimeVec n)⟫_ℝ •
            fderiv ℝ (fun x : SpaceVec d × ℝ ↦ (1 - x.2) * energyFactor m x.1) w) w :=
      hlin1.sub ((hprod_diff.hasFDerivAt.const_smul ⟪u.2, (σ : TimeVec n)⟫_ℝ).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [smul_eq_mul]))
    rw [hph_fd.fderiv]
    have hinner_u : |⟪u.2, (σ : TimeVec n)⟫_ℝ| ≤ ‖u‖ := by
      calc |⟪u.2, (σ : TimeVec n)⟫_ℝ| ≤ ‖u.2‖ * ‖(σ : TimeVec n)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * 1 := by rw [norm_eq_of_mem_sphere]; gcongr
        _ = ‖u‖ := mul_one _
    have h1_norm : ‖(innerSL ℝ u.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ)‖ ≤ ‖u‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun z ↦ ?_
      have hz1 : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply]
      calc |⟪u.1, z.1⟫_ℝ| ≤ ‖u.1‖ * ‖z.1‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * ‖z‖ := by gcongr
    calc ‖((innerSL ℝ u.1).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ)) -
            ⟪u.2, (σ : TimeVec n)⟫_ℝ •
              fderiv ℝ (fun x : SpaceVec d × ℝ ↦ (1 - x.2) * energyFactor m x.1) w‖
        ≤ ‖u‖ + ‖u‖ * ((3 + |m|) * (1 + ‖w.1‖)) := by
          grw [norm_sub_le, norm_smul, Real.norm_eq_abs, h1_norm, hinner_u, hprod_b1]
      _ = (1 + (3 + |m|) * (1 + ‖w.1‖)) * ‖u‖ := by ring
      _ ≤ ((4 + 2 * |m|) * (1 + ‖w.1‖)) * ‖u‖ := by
          gcongr
          have hm_w : 0 ≤ |m| * ‖w.1‖ := mul_nonneg (abs_nonneg m) (norm_nonneg w.1)
          linarith [norm_nonneg w.1, abs_nonneg m]
      _ ≤ M * (1 + ‖w.1‖) * ‖u‖ := by gcongr
  obtain ⟨hP0, hP1_prod⟩ := norm_fderiv_finset_prod_le Finset.univ
    (fun i x ↦ Complex.I * ((ph₀ x (v i) : ℝ) : ℂ)) (fun i ↦ ‖v i‖)
    (show 1 ≤ M * (1 + ‖w.1‖) by nlinarith [le_max_right (4 + 2 * |m|) (1 : ℝ), norm_nonneg w.1])
    (fun i _ ↦ norm_nonneg _)
    (fun i _ ↦ (Complex.ofRealCLM.differentiableAt.comp w (hph_diff (v i))).const_mul Complex.I)
    (fun i _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hph_b0 _)
    (fun i _ ↦ by
      let φᵢ : SpaceVec d × ℝ → ℂ := fun x ↦ Complex.I * ((ph₀ x (v i) : ℝ) : ℂ)
      have hφᵢ : HasFDerivAt φᵢ
          (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ (fun x ↦ ph₀ x (v i)) w))) w :=
        (Complex.ofRealCLM.hasFDerivAt.comp w (hph_diff (v i)).hasFDerivAt).const_mul Complex.I
      change ‖fderiv ℝ φᵢ w‖ ≤ _
      rw [hφᵢ.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      calc ‖fderiv ℝ (fun x ↦ ph₀ x (v i)) w z‖ ≤ ‖fderiv ℝ (fun x ↦ ph₀ x (v i)) w‖ * ‖z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * (1 + ‖w.1‖) * ‖v i‖) * ‖z‖ := by gcongr; exact hph_b1 _)
  simp only [Finset.card_univ, Fintype.card_fin] at hP0 hP1_prod
  let φₚ : SpaceVec d × ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((ph₀ x p : ℝ) : ℂ))
  have hexp_hd : HasFDerivAt φₚ
      (Complex.exp (Complex.I * ((ph₀ w p : ℝ) : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ (fun x ↦ ph₀ x p) w)))) w :=
    ((Complex.ofRealCLM.hasFDerivAt.comp w (hph_diff p).hasFDerivAt).const_mul Complex.I).cexp
  have hexp_b1 : ‖fderiv ℝ φₚ w‖ ≤ M * (1 + ‖w.1‖) * ‖p‖ := by
    rw [hexp_hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      norm_mul, norm_cexp_I_mul_ofReal, one_mul, Complex.norm_I, Complex.norm_real]
    calc ‖fderiv ℝ (fun x ↦ ph₀ x p) w z‖ ≤ ‖fderiv ℝ (fun x ↦ ph₀ x p) w‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * (1 + ‖w.1‖) * ‖p‖) * ‖z‖ := by gcongr; exact hph_b1 p
  have hp_nn : 0 ≤ ∏ i : Fin k, ‖v i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hM1 : 1 ≤ M := le_max_right _ _
  have hw1 : 1 ≤ 1 + ‖w.1‖ := by linarith [norm_nonneg w.1]
  have hP_b0 : ‖P w‖ ≤ M ^ k * (1 + ‖w.1‖) ^ k * ∏ i, ‖v i‖ := by
    calc ‖P w‖ = ‖∏ i, Complex.I * ((ph₀ w (v i) : ℝ) : ℂ)‖ * 1 := by
          dsimp only [P]; rw [norm_mul, norm_cexp_I_mul_ofReal]
      _ ≤ (M * (1 + ‖w.1‖)) ^ k * ∏ i, ‖v i‖ := by simpa using hP0
      _ = M ^ k * (1 + ‖w.1‖) ^ k * ∏ i, ‖v i‖ := by rw [mul_pow]
  have hP_prod_diff : DifferentiableAt ℝ
      (fun x ↦ ∏ i : Fin k, Complex.I * ((ph₀ x (v i) : ℝ) : ℂ)) w := by
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        DifferentiableAt ℝ (fun x ↦ Complex.I * ((ph₀ x (v i) : ℝ) : ℂ)) w := fun i _ ↦
      (Complex.ofRealCLM.differentiableAt.comp w (hph_diff (v i))).const_mul Complex.I
    revert hall
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => intro _; exact differentiableAt_const 1
    | @insert a s ha ih =>
        intro hall
        have heq : (fun x ↦ ∏ i ∈ insert a s, Complex.I * ((ph₀ x (v i) : ℝ) : ℂ)) =
            fun x ↦ (Complex.I * ((ph₀ x (v a) : ℝ) : ℂ)) *
              ∏ i ∈ s, Complex.I * ((ph₀ x (v i) : ℝ) : ℂ) := by
          ext x; exact Finset.prod_insert ha
        rw [heq]
        exact (hall a (Finset.mem_insert_self a s)).fun_mul
          (ih fun i hi ↦ hall i (Finset.mem_insert_of_mem hi))
  have hP_diff : DifferentiableAt ℝ P w := hP_prod_diff.fun_mul hexp_hd.differentiableAt
  have hP_b1 : ‖fderiv ℝ P w‖ ≤ (k + 1 : ℝ) * M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1) *
      (1 + ‖p‖) * ∏ i, ‖v i‖ := by
    calc ‖fderiv ℝ P w‖
        ≤ ‖fderiv ℝ (fun x ↦ ∏ i : Fin k, Complex.I * ((ph₀ x (v i) : ℝ) : ℂ)) w‖ * 1 +
          ‖∏ i : Fin k, Complex.I * ((ph₀ w (v i) : ℝ) : ℂ)‖ * ‖fderiv ℝ φₚ w‖ := by
          simpa [P, φₚ, norm_cexp_I_mul_ofReal] using
            norm_fderiv_mul_le hP_prod_diff hexp_hd.differentiableAt
      _ ≤ ((k : ℝ) * (M * (1 + ‖w.1‖)) ^ k * ∏ i, ‖v i‖) * 1 +
            ((M * (1 + ‖w.1‖)) ^ k * ∏ i, ‖v i‖) * (M * (1 + ‖w.1‖) * ‖p‖) := by gcongr
      _ ≤ (k + 1 : ℝ) * M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1) * (1 + ‖p‖) * ∏ i, ‖v i‖ := by
          have hk1 : (k : ℝ) * (M * (1 + ‖w.1‖)) ^ k ≤
              (k : ℝ) * (M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1)) * (1 + ‖p‖) := by
            rw [mul_pow, ← mul_one ((k : ℝ) * (M ^ k * (1 + ‖w.1‖) ^ k))]
            have hM_le : M ^ k ≤ M ^ (k + 1) := pow_le_pow_right₀ hM1 (Nat.le_succ k)
            have hw_le : (1 + ‖w.1‖) ^ k ≤ (1 + ‖w.1‖) ^ (k + 1) :=
              pow_le_pow_right₀ hw1 (Nat.le_succ k)
            have hp_le : (1 : ℝ) ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
            gcongr
          have hk2 : (M * (1 + ‖w.1‖)) ^ k * (M * (1 + ‖w.1‖) * ‖p‖) ≤
              1 * (M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1)) * (1 + ‖p‖) := by
            rw [mul_pow, pow_succ M, pow_succ (1 + ‖w.1‖)]
            have hp_le : ‖p‖ ≤ 1 + ‖p‖ := by linarith
            calc M ^ k * (1 + ‖w.1‖) ^ k * (M * (1 + ‖w.1‖) * ‖p‖)
                = 1 * (M ^ k * M * ((1 + ‖w.1‖) ^ k * (1 + ‖w.1‖))) * ‖p‖ := by ring
              _ ≤ 1 * (M ^ k * M * ((1 + ‖w.1‖) ^ k * (1 + ‖w.1‖))) * (1 + ‖p‖) := by gcongr
          calc ((k : ℝ) * (M * (1 + ‖w.1‖)) ^ k * ∏ i, ‖v i‖) * 1 +
                ((M * (1 + ‖w.1‖)) ^ k * ∏ i, ‖v i‖) * (M * (1 + ‖w.1‖) * ‖p‖)
              = ((k : ℝ) * (M * (1 + ‖w.1‖)) ^ k +
                  (M * (1 + ‖w.1‖)) ^ k * (M * (1 + ‖w.1‖) * ‖p‖)) * ∏ i, ‖v i‖ := by ring
            _ ≤ ((k : ℝ) * (M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1)) * (1 + ‖p‖) +
                  1 * (M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1)) * (1 + ‖p‖)) * ∏ i, ‖v i‖ := by
                gcongr
            _ = (k + 1 : ℝ) * M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1) * (1 + ‖p‖) * ∏ i, ‖v i‖ := by
                ring
  have hg₀_hd : HasFDerivAt g₀
      ((ContinuousLinearMap.fst ℝ (SpaceVec d) ℝ).prod
        ((fderiv ℝ (fun x : SpaceVec d × ℝ ↦ (1 - x.2) * energyFactor m x.1) w).smulRight
          (σ : TimeVec n))) w :=
    hasFDerivAt_fst.prodMk (hprod_diff.hasFDerivAt.smul_const _)
  have hg₀_b1 : ‖fderiv ℝ g₀ w‖ ≤ M * (1 + ‖w.1‖) := by
    rw [hg₀_hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · have h1Mw : 1 ≤ M * (1 + ‖w.1‖) := one_le_mul_of_one_le_of_one_le hM1 hw1
      calc ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
        _ = 1 * ‖z‖ := (one_mul _).symm
        _ ≤ M * (1 + ‖w.1‖) * ‖z‖ := by gcongr
    · simp only [ContinuousLinearMap.smulRight_apply, norm_smul, norm_eq_of_mem_sphere, mul_one]
      have h3M : 3 + |m| ≤ M :=
        (by linarith [abs_nonneg m] : 3 + |m| ≤ 4 + 2 * |m|).trans (le_max_left _ _)
      calc ‖fderiv ℝ (fun x : SpaceVec d × ℝ ↦ (1 - x.2) * energyFactor m x.1) w z‖
          ≤ ‖fderiv ℝ (fun x : SpaceVec d × ℝ ↦ (1 - x.2) * energyFactor m x.1) w‖ * ‖z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((3 + |m|) * (1 + ‖w.1‖)) * ‖z‖ := by gcongr
        _ ≤ M * (1 + ‖w.1‖) * ‖z‖ := by gcongr
  have hf_b0 : ‖fHat (g₀ w)‖ ≤ S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)) := by
    have hsf_le : schwartzFunctional 0 (r + 2 * K) fHat ≤ S := by
      have h0 : schwartzFunctional 0 (r + 2 * K) fHat ≤ schwartzFunctional 1 (r + 2 * K) fHat := by
        change (⨆ (j : Fin 1) (x : SpacetimeVec d n), (1 + ‖x‖) ^ (r + 2 * K) *
          ‖iteratedFDeriv ℝ j.1 fHat x‖) ≤ schwartzFunctional 1 (r + 2 * K) fHat
        refine ciSup_le fun j ↦ ciSup_le fun x ↦ ?_
        exact norm_iteratedFDeriv_le_schwartzFunctional fHat (by omega) (r + 2 * K) x
      exact h0.trans (le_max_left _ _)
    rw [mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
      Real.rpow_natCast]
    exact (norm_apply_le_schwartzFunctional fHat 0 (r + 2 * K) (g₀ w)).trans (by gcongr)
  have hf_b1 : ‖fderiv ℝ (fHat ∘ g₀) w‖ ≤ S * M * (1 + ‖w.1‖) *
      (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)) := by
    rw [fderiv_comp w fHat.differentiableAt hg₀_hd.differentiableAt]
    have hfd_f : ‖fderiv ℝ fHat (g₀ w)‖ ≤ S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)) := by
      have hsf_le : schwartzFunctional 1 (r + 2 * K) fHat ≤ S := le_max_left _ _
      rw [mul_comm, Real.rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity),
        Real.rpow_natCast, ← norm_iteratedFDeriv_one]
      exact (norm_iteratedFDeriv_le_schwartzFunctional fHat le_rfl (r + 2 * K) (g₀ w)).trans
        (by gcongr)
    calc ‖(fderiv ℝ fHat (g₀ w)).comp (fderiv ℝ g₀ w)‖
        ≤ ‖fderiv ℝ fHat (g₀ w)‖ * ‖fderiv ℝ g₀ w‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ))) * (M * (1 + ‖w.1‖)) := by gcongr
      _ = S * M * (1 + ‖w.1‖) * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)) := by ring
  have hb_b0 : ‖nearBase w‖ ≤ Cb * 2 ^ K * (1 + ‖w.1‖) ^ K := by
    have h0 := hC₀ w; rw [norm_iteratedFDeriv_zero] at h0
    have hpow_le : (1 + ‖w‖) ^ k₀ ≤ (2 * (1 + ‖w.1‖)) ^ K :=
      (pow_le_pow_left₀ (by positivity) hw_norm k₀).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    calc ‖nearBase w‖ ≤ C₀ * (1 + ‖w‖) ^ k₀ := h0
      _ ≤ Cb * ((2 * (1 + ‖w.1‖)) ^ K) := by
          gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
      _ = Cb * 2 ^ K * (1 + ‖w.1‖) ^ K := by rw [mul_pow]; ring
  have hb_b1 : ‖fderiv ℝ nearBase w‖ ≤ Cb * 2 ^ K * (1 + ‖w.1‖) ^ K := by
    have h1 := hC₁ w; rw [norm_iteratedFDeriv_one] at h1
    have hpow_le : (1 + ‖w‖) ^ k₁ ≤ (2 * (1 + ‖w.1‖)) ^ K :=
      (pow_le_pow_left₀ (by positivity) hw_norm k₁).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    calc ‖fderiv ℝ nearBase w‖ ≤ C₁ * (1 + ‖w‖) ^ k₁ := h1
      _ ≤ Cb * ((2 * (1 + ‖w.1‖)) ^ K) := by
          gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
      _ = Cb * 2 ^ K * (1 + ‖w.1‖) ^ K := by rw [mul_pow]; ring
  have hmain_bound : ∀ u, 0 ≤ u →
      u ≤ Cb * 2 ^ K * (k + 3 : ℝ) * M ^ (k + 2) * (1 + ‖w.1‖) ^ (2 * K) * (1 + ‖p‖) *
        (∏ i, ‖v i‖) * (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ))) →
      (1 + ‖w‖) ^ r * u ≤ C * (1 + ‖p‖) * ∏ i, ‖v i‖ := by
    intro u hu0 hu
    have hr_le : (1 + ‖w‖) ^ r ≤ 2 ^ r * (1 + ‖w.1‖) ^ r := by
      calc (1 + ‖w‖) ^ r ≤ (2 * (1 + ‖w.1‖)) ^ r := by gcongr
        _ = 2 ^ r * (1 + ‖w.1‖) ^ r := mul_pow _ _ _
    have hcancel : (1 + ‖w.1‖) ^ r * (1 + ‖w.1‖) ^ (2 * K) *
        (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)) ≤ 1 := by
      have hp1 : (1 + ‖w.1‖) ^ (r + 2 * K) ≤ (1 + ‖g₀ w‖) ^ (r + 2 * K) := by gcongr
      rw [← pow_add, Real.rpow_neg (by positivity), Real.rpow_natCast,
        mul_inv_le_iff₀ (by positivity), one_mul]
      exact hp1
    have h2K : (2 : ℝ) ^ r * (Cb * 2 ^ K) ≤ 2 ^ (r + K + 2) * Cb := by
      have hpow2 : (2 : ℝ) ^ r * 2 ^ K ≤ 2 ^ (r + K + 2) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ r * (Cb * 2 ^ K) = Cb * ((2 : ℝ) ^ r * 2 ^ K) := by ring
        _ ≤ Cb * 2 ^ (r + K + 2) := by gcongr
        _ = 2 ^ (r + K + 2) * Cb := by ring
    calc (1 + ‖w‖) ^ r * u
        ≤ (2 ^ r * (1 + ‖w.1‖) ^ r) *
            (Cb * 2 ^ K * (k + 3 : ℝ) * M ^ (k + 2) * (1 + ‖w.1‖) ^ (2 * K) * (1 + ‖p‖) *
              (∏ i, ‖v i‖) * (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)))) := by gcongr
      _ = ((2 ^ r * (Cb * 2 ^ K)) * (k + 3 : ℝ) * M ^ (k + 2) * S * (1 + ‖p‖) * ∏ i, ‖v i‖) *
            ((1 + ‖w.1‖) ^ r * (1 + ‖w.1‖) ^ (2 * K) *
              (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ))) := by ring
      _ ≤ ((2 ^ (r + K + 2) * Cb) * (k + 3 : ℝ) * M ^ (k + 2) * S * (1 + ‖p‖) *
            ∏ i, ‖v i‖) * 1 := by gcongr
      _ = C * (1 + ‖p‖) * ∏ i, ‖v i‖ := by dsimp only [C]; ring
  have hk0_le : M ^ k * (1 + ‖w.1‖) ^ k ≤
      1 * (M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖)) := by
    have hMk : M ^ k ≤ M ^ (k + 2) := pow_le_pow_right₀ hM1 (by omega)
    have hwk : (1 + ‖w.1‖) ^ k ≤ (1 + ‖w.1‖) ^ K := pow_le_pow_right₀ hw1 (by omega)
    have hp1 : (1 : ℝ) ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
    rw [one_mul, ← mul_one (M ^ k * (1 + ‖w.1‖) ^ k)]
    gcongr
  have hk1_le : M ^ k * (1 + ‖w.1‖) ^ k * (M * (1 + ‖w.1‖)) ≤
      1 * (M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖)) := by
    have hMk : M ^ (k + 1) ≤ M ^ (k + 2) := pow_le_pow_right₀ hM1 (by omega)
    have hwk : (1 + ‖w.1‖) ^ (k + 1) ≤ (1 + ‖w.1‖) ^ K := pow_le_pow_right₀ hw1 (by omega)
    have hp1 : (1 : ℝ) ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
    calc M ^ k * (1 + ‖w.1‖) ^ k * (M * (1 + ‖w.1‖))
        = M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1) * 1 := by rw [pow_succ, pow_succ]; ring
      _ ≤ 1 * (M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖)) := by rw [one_mul]; gcongr
  have hmid_le : (k + 1 : ℝ) * M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1) * (1 + ‖p‖) ≤
      (k + 1 : ℝ) * (M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖)) := by
    have hMk : M ^ (k + 1) ≤ M ^ (k + 2) := pow_le_pow_right₀ hM1 (by omega)
    have hwk : (1 + ‖w.1‖) ^ (k + 1) ≤ (1 + ‖w.1‖) ^ K := pow_le_pow_right₀ hw1 (by omega)
    calc (k + 1 : ℝ) * M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1) * (1 + ‖p‖)
        = (k + 1 : ℝ) * (M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1) * (1 + ‖p‖)) := by ring
      _ ≤ (k + 1 : ℝ) * (M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖)) := by gcongr
  have hsum_coeff : M ^ k * (1 + ‖w.1‖) ^ k +
      (k + 1 : ℝ) * M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1) * (1 + ‖p‖) +
      M ^ k * (1 + ‖w.1‖) ^ k * (M * (1 + ‖w.1‖)) ≤
      (k + 3 : ℝ) * M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖) := by
    calc M ^ k * (1 + ‖w.1‖) ^ k +
          (k + 1 : ℝ) * M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1) * (1 + ‖p‖) +
          M ^ k * (1 + ‖w.1‖) ^ k * (M * (1 + ‖w.1‖))
        ≤ 1 * (M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖)) +
            (k + 1 : ℝ) * (M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖)) +
            1 * (M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖)) :=
          add_le_add (add_le_add hk0_le hmid_le) hk1_le
      _ = (k + 3 : ℝ) * M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖) := by ring
  fin_cases j
  · rw [norm_iteratedFDeriv_zero, hev_eq.eq_of_nhds, norm_mul, norm_mul (P w)]
    refine hmain_bound _ (by positivity) ?_
    have hk0_big : M ^ k * (1 + ‖w.1‖) ^ k ≤
        (k + 3 : ℝ) * M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖) :=
      hk0_le.trans (by
        have hk3 : (1 : ℝ) ≤ k + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        calc 1 * (M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖))
            ≤ (k + 3 : ℝ) * (M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖)) := by gcongr
          _ = (k + 3 : ℝ) * M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖) := by ring)
    calc ‖nearBase w‖ * (‖P w‖ * ‖fHat (g₀ w)‖)
        ≤ (Cb * 2 ^ K * (1 + ‖w.1‖) ^ K) *
            ((M ^ k * (1 + ‖w.1‖) ^ k * ∏ i, ‖v i‖) *
              (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)))) := by gcongr
      _ = (Cb * 2 ^ K * (1 + ‖w.1‖) ^ K) * (M ^ k * (1 + ‖w.1‖) ^ k) *
            ((∏ i, ‖v i‖) * (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)))) := by ring
      _ ≤ (Cb * 2 ^ K * (1 + ‖w.1‖) ^ K) *
            ((k + 3 : ℝ) * M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖)) *
            ((∏ i, ‖v i‖) * (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)))) := by gcongr
      _ = Cb * 2 ^ K * (k + 3 : ℝ) * M ^ (k + 2) * (1 + ‖w.1‖) ^ (2 * K) * (1 + ‖p‖) *
            (∏ i, ‖v i‖) * (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ))) := by
          rw [two_mul, pow_add]; ring
  · rw [norm_iteratedFDeriv_one, hev_eq.fderiv_eq]
    refine hmain_bound _ (norm_nonneg _) ?_
    have hb_diff : DifferentiableAt ℝ nearBase w := hbase_tg.1.differentiable (by decide) w
    have hf_diff : DifferentiableAt ℝ (fHat ∘ g₀) w :=
      fHat.differentiableAt.comp w hg₀_hd.differentiableAt
    calc ‖fderiv ℝ (fun x ↦ nearBase x * (P x * fHat (g₀ x))) w‖
        ≤ ‖fderiv ℝ nearBase w‖ * ‖P w * fHat (g₀ w)‖ +
            ‖nearBase w‖ * ‖fderiv ℝ (fun x ↦ P x * fHat (g₀ x)) w‖ :=
          norm_fderiv_mul_le hb_diff (hP_diff.fun_mul hf_diff)
      _ ≤ ‖fderiv ℝ nearBase w‖ * (‖P w‖ * ‖fHat (g₀ w)‖) +
            ‖nearBase w‖ * (‖fderiv ℝ P w‖ * ‖fHat (g₀ w)‖ +
              ‖P w‖ * ‖fderiv ℝ (fHat ∘ g₀) w‖) := by
          rw [norm_mul]
          gcongr
          exact norm_fderiv_mul_le hP_diff hf_diff
      _ ≤ (Cb * 2 ^ K * (1 + ‖w.1‖) ^ K) *
            ((M ^ k * (1 + ‖w.1‖) ^ k * ∏ i, ‖v i‖) *
              (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)))) +
            (Cb * 2 ^ K * (1 + ‖w.1‖) ^ K) *
              (((k + 1 : ℝ) * M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1) * (1 + ‖p‖) * ∏ i, ‖v i‖) *
                  (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ))) +
                (M ^ k * (1 + ‖w.1‖) ^ k * ∏ i, ‖v i‖) *
                  (S * M * (1 + ‖w.1‖) * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)))) := by
          gcongr
      _ = (Cb * 2 ^ K * (1 + ‖w.1‖) ^ K) *
            (M ^ k * (1 + ‖w.1‖) ^ k +
              (k + 1 : ℝ) * M ^ (k + 1) * (1 + ‖w.1‖) ^ (k + 1) * (1 + ‖p‖) +
              M ^ k * (1 + ‖w.1‖) ^ k * (M * (1 + ‖w.1‖))) *
            ((∏ i, ‖v i‖) * (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)))) := by ring
      _ ≤ (Cb * 2 ^ K * (1 + ‖w.1‖) ^ K) *
            ((k + 3 : ℝ) * M ^ (k + 2) * (1 + ‖w.1‖) ^ K * (1 + ‖p‖)) *
            ((∏ i, ‖v i‖) * (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ)))) := by gcongr
      _ = Cb * 2 ^ K * (k + 3 : ℝ) * M ^ (k + 2) * (1 + ‖w.1‖) ^ (2 * K) * (1 + ‖p‖) *
            (∏ i, ‖v i‖) * (S * (1 + ‖g₀ w‖) ^ (-((r + 2 * K : ℕ) : ℝ))) := by
          rw [two_mul, pow_add]; ring

end ParticularSolutionNear

end Papers.arxiv_2210_17413
