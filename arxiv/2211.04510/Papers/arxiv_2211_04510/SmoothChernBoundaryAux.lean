module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.SmoothChernLimit

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Auxiliary Cutoff and Exterior Decay Estimates for the Smooth Boundary Contour Limit

Provides the smooth compactly supported radial cutoff `radialCutoffSV`, Euclidean radius
utilities `rad`, homogeneous derivative decay bounds outside the asymptotic radius $R_0$,
the shifted matrix-element commutator identity, and the uniform exterior $O(\|u\|_2^{-3})$
exponential decay estimate `comm_exterior_decay_bound` for $[P f^{(L)} P, P g^{(L)} P]$
used by `SmoothChernBoundary.lean`.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace MeasureTheory
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Section 1: Smooth compactly supported radial cutoff -/

section RadialCutoff

private def radialBump (R₀ : ℝ) (hR₀ : 0 < R₀) : ContDiffBump (0 : ℝ) where
  rIn := (2 * R₀) ^ 2
  rOut := (3 * R₀) ^ 2
  rIn_pos := by positivity
  rIn_lt_rOut := by nlinarith

/-- Smooth radial cutoff on $\mathbb{R}^2$ equal to $1$ on $x^2 + y^2 \le (2 R_0)^2$ and
vanishing for $x^2 + y^2 \ge (3 R_0)^2$. -/
def radialCutoffFun (R₀ : ℝ) (hR₀ : 0 < R₀) (p : ℝ × ℝ) : ℝ :=
  radialBump R₀ hR₀ (p.1 ^ 2 + p.2 ^ 2)

private lemma contDiff_radialCutoffFun (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ContDiff ℝ 2 (radialCutoffFun R₀ hR₀) :=
  (radialBump R₀ hR₀).contDiff.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))

theorem radialCutoffFun_nonneg (R₀ : ℝ) (hR₀ : 0 < R₀) (p : ℝ × ℝ) :
    0 ≤ radialCutoffFun R₀ hR₀ p :=
  (radialBump R₀ hR₀).nonneg

theorem radialCutoffFun_le_one (R₀ : ℝ) (hR₀ : 0 < R₀) (p : ℝ × ℝ) :
    radialCutoffFun R₀ hR₀ p ≤ 1 :=
  (radialBump R₀ hR₀).le_one

theorem radialCutoffFun_eq_one {R₀ : ℝ} (hR₀ : 0 < R₀) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 ≤ (2 * R₀) ^ 2) : radialCutoffFun R₀ hR₀ p = 1 := by
  refine (radialBump R₀ hR₀).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hp

theorem radialCutoffFun_eq_zero {R₀ : ℝ} (hR₀ : 0 < R₀) {p : ℝ × ℝ}
    (hp : (3 * R₀) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) : radialCutoffFun R₀ hR₀ p = 0 := by
  refine (radialBump R₀ hR₀).zero_of_le_dist ?_
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hp

theorem radialCutoffFun_eq_zero_of_notMem {R₀ : ℝ} (hR₀ : 0 < R₀) {p : ℝ × ℝ}
    (hp : p ∉ Metric.closedBall (0 : ℝ × ℝ) (3 * R₀)) : radialCutoffFun R₀ hR₀ p = 0 := by
  apply radialCutoffFun_eq_zero hR₀
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs, max_le_iff, not_and_or] at hp
  rcases hp with h1 | h2
  · have hlt : 3 * R₀ < |p.1| := not_le.mp h1; nlinarith [sq_abs p.1, sq_nonneg p.2]
  · have hlt : 3 * R₀ < |p.2| := not_le.mp h2; nlinarith [sq_abs p.2, sq_nonneg p.1]

private lemma partialX_eq_zero_on_open {g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hg0 : ∀ p ∈ U, g p = 0) {p : ℝ × ℝ} (hp : p ∈ U) : partialX g p = 0 := by
  rw [partialX_def]
  have heq : (fun x ↦ g (x, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with x hx
    exact hg0 _ hx
  rw [heq.deriv_eq, deriv_const]

private lemma partialY_eq_zero_on_open {g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hg0 : ∀ p ∈ U, g p = 0) {p : ℝ × ℝ} (hp : p ∈ U) : partialY g p = 0 := by
  rw [partialY_def]
  have heq : (fun y ↦ g (p.1, y)) =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp] with y hy
    exact hg0 _ hy
  rw [heq.deriv_eq, deriv_const]

private lemma continuous_partialX_of_c1 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (partialX g) := by
  rw [show partialX g = fun p ↦ fderiv ℝ g p (1, 0) from
    funext (partialX_eq_fderiv (hg.differentiable one_ne_zero))]
  exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_partialY_of_c1 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (partialY g) := by
  rw [show partialY g = fun p ↦ fderiv ℝ g p (0, 1) from
    funext (partialY_eq_fderiv (hg.differentiable one_ne_zero))]
  exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma exists_bdd_of_compact_supp {g : ℝ × ℝ → ℝ} {R : ℝ} (hg : Continuous g)
    (hsupp : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) R → g p = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, |g p| ≤ M := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p ↦ ?_⟩
  by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
  · have h := hC p hp; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  · rw [hsupp p hp, abs_zero]; exact le_max_right _ _

/-- Smooth radial cutoff packaged as a unit-scale `SlowVaryingFn 1`. -/
def radialCutoffSV (R₀ : ℝ) (hR₀ : 0 < R₀) : SlowVaryingFn 1 :=
  let f := radialCutoffFun R₀ hR₀
  let hf := contDiff_radialCutoffFun R₀ hR₀
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | (3 * R₀) ^ 2 < q.1 ^ 2 + q.2 ^ 2}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hfU : ∀ q ∈ U, f q = 0 := fun _ hq ↦ radialCutoffFun_eq_zero hR₀ hq.le
  have hsub : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) (4 * R₀) → p ∈ U := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, max_le_iff, not_and_or] at hp
    change (3 * R₀) ^ 2 < p.1 ^ 2 + p.2 ^ 2
    rcases hp with h1 | h2
    · have hlt : 4 * R₀ < |p.1| := not_le.mp h1; nlinarith [sq_abs p.1, sq_nonneg p.2]
    · have hlt : 4 * R₀ < |p.2| := not_le.mp h2; nlinarith [sq_abs p.2, sq_nonneg p.1]
  have hpxU : ∀ q ∈ U, partialX f q = 0 := fun _ hq ↦ partialX_eq_zero_on_open hU hfU hq
  have hpyU : ∀ q ∈ U, partialY f q = 0 := fun _ hq ↦ partialY_eq_zero_on_open hU hfU hq
  let hx := exists_bdd_of_compact_supp (contDiff_partialX hf).continuous
    fun p hp ↦ hpxU p (hsub p hp)
  let hy := exists_bdd_of_compact_supp (contDiff_partialY hf).continuous
    fun p hp ↦ hpyU p (hsub p hp)
  let hxx := exists_bdd_of_compact_supp (continuous_partialX_of_c1 (contDiff_partialX hf))
    fun p hp ↦ partialX_eq_zero_on_open hU hpxU (hsub p hp)
  let hxy := exists_bdd_of_compact_supp (continuous_partialX_of_c1 (contDiff_partialY hf))
    fun p hp ↦ partialX_eq_zero_on_open hU hpyU (hsub p hp)
  let hyy := exists_bdd_of_compact_supp (continuous_partialY_of_c1 (contDiff_partialY hf))
    fun p hp ↦ partialY_eq_zero_on_open hU hpyU (hsub p hp)
  { toFun := f
    scale_pos := one_pos
    contDiff := hf
    bound₀ := 1
    bound₁ := max hx.choose hy.choose
    bound₂ := max hxx.choose (max hxy.choose hyy.choose)
    bound₀_nonneg := zero_le_one
    bound₁_nonneg := hx.choose_spec.1.trans (le_max_left _ _)
    bound₂_nonneg := hxx.choose_spec.1.trans (le_max_left _ _)
    norm_le := fun p ↦ abs_le.mpr
      ⟨by linarith [radialCutoffFun_nonneg R₀ hR₀ p], radialCutoffFun_le_one R₀ hR₀ p⟩
    partialX_le := fun p ↦ by rw [div_one]; exact (hx.choose_spec.2 p).trans (le_max_left _ _)
    partialY_le := fun p ↦ by rw [div_one]; exact (hy.choose_spec.2 p).trans (le_max_right _ _)
    partialXX_le := fun p ↦ by
      rw [one_pow, div_one]; exact (hxx.choose_spec.2 p).trans (le_max_left _ _)
    partialXY_le := fun p ↦ by
      rw [one_pow, div_one]
      exact (hxy.choose_spec.2 p).trans ((le_max_left _ _).trans (le_max_right _ _))
    partialYY_le := fun p ↦ by
      rw [one_pow, div_one]
      exact (hyy.choose_spec.2 p).trans ((le_max_right _ _).trans (le_max_right _ _)) }

@[simp]
theorem radialCutoffSV_apply (R₀ : ℝ) (hR₀ : 0 < R₀) (p : ℝ × ℝ) :
    (radialCutoffSV R₀ hR₀).toFun p = radialCutoffFun R₀ hR₀ p := by
  rw [radialCutoffSV]

end RadialCutoff

/-! ### Section 2: Euclidean radius and homogeneous exterior derivative bounds -/

section ExteriorDecay

/-- Euclidean norm $\sqrt{x^2 + y^2}$ on $\mathbb{R} \times \mathbb{R}$. -/
def euclidRad (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

theorem euclidRad_def (p : ℝ × ℝ) : euclidRad p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  rw [euclidRad]

private lemma continuous_euclidRad : Continuous euclidRad := by
  rw [show euclidRad = fun p ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) from funext euclidRad_def]
  fun_prop

theorem euclidRad_nonneg (p : ℝ × ℝ) : 0 ≤ euclidRad p := by
  rw [euclidRad_def]; exact Real.sqrt_nonneg _

theorem euclidRad_sq (p : ℝ × ℝ) : euclidRad p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [euclidRad_def]; exact Real.sq_sqrt (by positivity)

private lemma euclidRad_smul {s : ℝ} (hs : 0 < s) (p : ℝ × ℝ) :
    euclidRad (s * p.1, s * p.2) = s * euclidRad p := by
  rw [euclidRad_def, euclidRad_def,
    show (s * p.1) ^ 2 + (s * p.2) ^ 2 = s ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]

theorem euclidRad_div {L : ℝ} (hL : 0 < L) (p : ℝ × ℝ) :
    euclidRad (p.1 / L, p.2 / L) = euclidRad p / L := by
  simpa [div_eq_inv_mul] using euclidRad_smul (inv_pos.mpr hL) p

theorem abs_fst_le_euclidRad (p : ℝ × ℝ) : |p.1| ≤ euclidRad p := by
  rw [← Real.sqrt_sq_eq_abs, euclidRad_def]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2])

theorem abs_snd_le_euclidRad (p : ℝ × ℝ) : |p.2| ≤ euclidRad p := by
  rw [← Real.sqrt_sq_eq_abs, euclidRad_def]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1])

theorem euclidRad_le_l1 (p : ℝ × ℝ) : euclidRad p ≤ |p.1| + |p.2| := by
  rw [euclidRad_def, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]

theorem l1_le_two_euclidRad (p : ℝ × ℝ) : |p.1| + |p.2| ≤ 2 * euclidRad p := by
  linarith [abs_fst_le_euclidRad p, abs_snd_le_euclidRad p]

theorem euclidRad_sub_l1_le (p q : ℝ × ℝ) :
    euclidRad p - (|q.1 - p.1| + |q.2 - p.2|) ≤ euclidRad q := by
  set d : ℝ × ℝ := (p.1 - q.1, p.2 - q.2)
  have hcs : q.1 * d.1 + q.2 * d.2 ≤ euclidRad q * euclidRad d := by
    have hsq : (q.1 * d.1 + q.2 * d.2) ^ 2 ≤ (euclidRad q * euclidRad d) ^ 2 := by
      rw [mul_pow, euclidRad_sq, euclidRad_sq]; nlinarith [sq_nonneg (q.1 * d.2 - q.2 * d.1)]
    nlinarith [mul_nonneg (euclidRad_nonneg q) (euclidRad_nonneg d)]
  have htri : euclidRad p ≤ euclidRad q + euclidRad d := by
    rw [euclidRad_def, Real.sqrt_le_left (add_nonneg (euclidRad_nonneg q) (euclidRad_nonneg d))]
    have hexp : p.1 ^ 2 + p.2 ^ 2 =
        (q.1 ^ 2 + q.2 ^ 2) + (d.1 ^ 2 + d.2 ^ 2) + 2 * (q.1 * d.1 + q.2 * d.2) := by
      dsimp only [d]; ring
    rw [hexp, ← euclidRad_sq q, ← euclidRad_sq d]; nlinarith
  have hd : euclidRad d ≤ |q.1 - p.1| + |q.2 - p.2| :=
    (euclidRad_le_l1 d).trans_eq (by dsimp only [d]; rw [abs_sub_comm, abs_sub_comm p.2])
  linarith

private lemma exists_polar_of_rad_pos {p : ℝ × ℝ} (hp : 0 < euclidRad p) :
    ∃ θ : ℝ, p = (euclidRad p * Real.cos θ, euclidRad p * Real.sin θ) := by
  let z : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hzre : z.re = p.1 := by simp [z]
  have hzim : z.im = p.2 := by simp [z]
  have hznorm : ‖z‖ = euclidRad p := by
    rw [Complex.norm_def, Complex.normSq_apply, hzre, hzim, euclidRad_def, sq, sq]
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp (hznorm.symm ▸ hp.ne')
  refine ⟨Complex.arg z, Prod.ext ?_ ?_⟩
  · rw [Complex.cos_arg hzne, hzre, hznorm, mul_div_cancel₀ _ hp.ne']
  · rw [Complex.sin_arg, hzim, hznorm, mul_div_cancel₀ _ hp.ne']

private lemma stable_homog {f : ℝ × ℝ → ℝ} {R₀ : ℝ} {f_ang : ℝ → ℝ}
    (hR₀ : 0 < R₀) (hf : HasStableAngularAsymptotics f R₀ f_ang)
    {s : ℝ} {p : ℝ × ℝ} (hp : R₀ < euclidRad p) (hsp : R₀ < s * euclidRad p) :
    f (s * p.1, s * p.2) = f p := by
  obtain ⟨θ, hθ⟩ := exists_polar_of_rad_pos (hR₀.trans hp)
  have hsp_eq : (s * p.1, s * p.2) =
      ((s * euclidRad p) * Real.cos θ, (s * euclidRad p) * Real.sin θ) :=
    Prod.ext (by rw [congrArg Prod.fst hθ]; ring) (by rw [congrArg Prod.snd hθ]; ring)
  rw [hsp_eq, hf.apply hsp]
  conv_rhs => rw [hθ]
  exact (hf.apply hp).symm

private lemma partialX_scale_eq {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (s : ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ f (s * q.1, s * q.2)) p = s * partialX f (s * p.1, s * p.2) := by
  rw [partialX_def, partialX_eq_fderiv hf]
  have h1 : HasDerivAt (fun x : ℝ ↦ (s * x, s * p.2)) (s, (0 : ℝ)) p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul s).prodMk (hasDerivAt_const p.1 (s * p.2))
  have h2 : HasDerivAt (fun x ↦ f (s * x, s * p.2)) (fderiv ℝ f (s * p.1, s * p.2) (s, 0)) p.1 :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 h1
  rw [h2.deriv, show ((s : ℝ), (0 : ℝ)) = s • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul]

private lemma partialY_scale_eq {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (s : ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ f (s * q.1, s * q.2)) p = s * partialY f (s * p.1, s * p.2) := by
  rw [partialY_def, partialY_eq_fderiv hf]
  have h1 : HasDerivAt (fun y : ℝ ↦ (s * p.1, s * y)) ((0 : ℝ), s) p.2 := by
    simpa using (hasDerivAt_const p.2 (s * p.1)).prodMk ((hasDerivAt_id p.2).const_mul s)
  have h2 : HasDerivAt (fun y ↦ f (s * p.1, s * y)) (fderiv ℝ f (s * p.1, s * p.2) (0, s)) p.2 :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 h1
  rw [h2.deriv, show ((0 : ℝ), (s : ℝ)) = s • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul]

private lemma partialX_homog_on_open {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {s c : ℝ} (hs : 0 < s)
    (hhom : ∀ x ∈ U, g (s * x.1, s * x.2) = c * g x) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialX g (s * p.1, s * p.2) = s⁻¹ * c * partialX g p := by
  have heq : (fun x ↦ g (s * x, s * p.2)) =ᶠ[𝓝 p.1] fun x ↦ c * g (x, p.2) := by
    filter_upwards [(hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with x hx
    exact hhom _ hx
  have hdx : HasDerivAt (fun x ↦ g (x, p.2)) (partialX g p) p.1 := by
    rw [partialX_def]
    exact (hg.comp (differentiable_id.prodMk
      (differentiable_const p.2))).differentiableAt.hasDerivAt
  have hder : s * partialX g (s * p.1, s * p.2) = c * partialX g p := by
    rw [← partialX_scale_eq hg s p, partialX_def]; dsimp only
    rw [heq.deriv_eq, (hdx.const_mul c).deriv]
  calc partialX g (s * p.1, s * p.2)
      = s⁻¹ * (s * partialX g (s * p.1, s * p.2)) := (inv_mul_cancel_left₀ hs.ne' _).symm
    _ = s⁻¹ * c * partialX g p := by rw [hder]; ring

private lemma partialY_homog_on_open {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {s c : ℝ} (hs : 0 < s)
    (hhom : ∀ x ∈ U, g (s * x.1, s * x.2) = c * g x) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialY g (s * p.1, s * p.2) = s⁻¹ * c * partialY g p := by
  have heq : (fun y ↦ g (s * p.1, s * y)) =ᶠ[𝓝 p.2] fun y ↦ c * g (p.1, y) := by
    filter_upwards [(hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp] with y hy
    exact hhom _ hy
  have hdy : HasDerivAt (fun y ↦ g (p.1, y)) (partialY g p) p.2 := by
    rw [partialY_def]
    exact (hg.comp ((differentiable_const p.1).prodMk
      differentiable_id)).differentiableAt.hasDerivAt
  have hder : s * partialY g (s * p.1, s * p.2) = c * partialY g p := by
    rw [← partialY_scale_eq hg s p, partialY_def]; dsimp only
    rw [heq.deriv_eq, (hdy.const_mul c).deriv]
  calc partialY g (s * p.1, s * p.2)
      = s⁻¹ * (s * partialY g (s * p.1, s * p.2)) := (inv_mul_cancel_left₀ hs.ne' _).symm
    _ = s⁻¹ * c * partialY g p := by rw [hder]; ring

private lemma stable_radial_deriv_zero {f : ℝ × ℝ → ℝ} {R₀ : ℝ} {f_ang : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hR₀ : 0 < R₀) (hf_asymp : HasStableAngularAsymptotics f R₀ f_ang)
    {p : ℝ × ℝ} (hp : R₀ < euclidRad p) : p.1 * partialX f p + p.2 * partialY f p = 0 := by
  obtain ⟨θ, hθ⟩ := exists_polar_of_rad_pos (hR₀.trans hp)
  have h1 : HasDerivAt (fun ρ : ℝ ↦ (ρ * Real.cos θ, ρ * Real.sin θ))
      (Real.cos θ, Real.sin θ) (euclidRad p) := by
    simpa using ((hasDerivAt_id (euclidRad p)).mul_const (Real.cos θ)).prodMk
      ((hasDerivAt_id (euclidRad p)).mul_const (Real.sin θ))
  have h2 := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt (euclidRad p) h1
  have hconst : HasDerivAt (fun ρ : ℝ ↦ f (ρ * Real.cos θ, ρ * Real.sin θ)) 0 (euclidRad p) := by
    refine (hasDerivAt_const (euclidRad p) (f_ang θ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hp] with ρ hρ; exact hf_asymp.apply hρ
  have hzero : fderiv ℝ f (euclidRad p * Real.cos θ, euclidRad p * Real.sin θ)
      (Real.cos θ, Real.sin θ) = 0 := h2.unique hconst
  rw [← hθ, show (Real.cos θ, Real.sin θ) =
      Real.cos θ • ((1 : ℝ), (0 : ℝ)) + Real.sin θ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialX_eq_fderiv hf, ← partialY_eq_fderiv hf] at hzero
  rw [congrArg Prod.fst hθ, congrArg Prod.snd hθ]
  linear_combination euclidRad p * hzero

/-- Vanishing of the Jacobian determinant outside the asymptotic stability radius $R_0$. -/
theorem stable_det_zero {f g : ℝ × ℝ → ℝ} {R₀ : ℝ} {f_ang g_ang : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hR₀ : 0 < R₀)
    (hf_asymp : HasStableAngularAsymptotics f R₀ f_ang)
    (hg_asymp : HasStableAngularAsymptotics g R₀ g_ang)
    {p : ℝ × ℝ} (hp : R₀ < euclidRad p) :
    partialX f p * partialY g p - partialY f p * partialX g p = 0 := by
  have hpos : 0 < euclidRad p := hR₀.trans hp
  have hfr := stable_radial_deriv_zero hf hR₀ hf_asymp hp
  have hgr := stable_radial_deriv_zero hg hR₀ hg_asymp hp
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun hy ↦ by rw [euclidRad_def, hx, hy] at hpos; norm_num at hpos
    rw [hx, zero_mul, zero_add] at hfr hgr
    rw [(mul_eq_zero.mp hfr).resolve_left hy, (mul_eq_zero.mp hgr).resolve_left hy]; ring
  · apply mul_left_cancel₀ hx
    linear_combination partialY g p * hfr - partialY f p * hgr

private lemma stable_rescale_deriv_bounds (f : SlowVaryingFn 1) {R₀ : ℝ} {f_ang : ℝ → ℝ}
    (hR₀ : 0 < R₀) (hf_asymp : HasStableAngularAsymptotics f.toFun R₀ f_ang)
    {L : ℝ} (hL : 0 < L) {q : ℝ × ℝ} (hq : R₀ * L < euclidRad q) :
    |partialX (f.rescale hL).toFun q| ≤ (R₀ + 1) * f.bound₁ / euclidRad q ∧
    |partialY (f.rescale hL).toFun q| ≤ (R₀ + 1) * f.bound₁ / euclidRad q ∧
    |partialX (partialX (f.rescale hL).toFun) q| ≤ (R₀ + 1) ^ 2 * f.bound₂ / euclidRad q ^ 2 ∧
    |partialX (partialY (f.rescale hL).toFun) q| ≤ (R₀ + 1) ^ 2 * f.bound₂ / euclidRad q ^ 2 ∧
    |partialY (partialY (f.rescale hL).toFun) q| ≤ (R₀ + 1) ^ 2 * f.bound₂ / euclidRad q ^ 2 := by
  let fL := (f.rescale hL).toFun
  set R₁ : ℝ := R₀ + 1
  have hR₁ : 0 < R₁ := by dsimp only [R₁]; linarith
  have hf1 : Differentiable ℝ f.toFun := f.contDiff.differentiable (by decide)
  have hpx1 : Differentiable ℝ (partialX f.toFun) :=
    (contDiff_partialX f.contDiff).differentiable one_ne_zero
  have hpy1 : Differentiable ℝ (partialY f.toFun) :=
    (contDiff_partialY f.contDiff).differentiable one_ne_zero
  have hradq : 0 < euclidRad q := (mul_pos hR₀ hL).trans hq
  let p : ℝ × ℝ := (q.1 / L, q.2 / L)
  have hradp : R₀ < euclidRad p := by
    dsimp only [p]; rw [euclidRad_div hL, lt_div_iff₀ hL]; exact hq
  let s : ℝ := euclidRad p / R₁
  have hs : 0 < s := div_pos (hR₀.trans hradp) hR₁
  let w : ℝ × ℝ := (p.1 / s, p.2 / s)
  have hsw : (s * w.1, s * w.2) = p :=
    Prod.ext (mul_div_cancel₀ _ hs.ne') (mul_div_cancel₀ _ hs.ne')
  have hradw : euclidRad w = R₁ := by
    have h1 := euclidRad_smul hs w; rw [hsw] at h1
    exact mul_left_cancel₀ hs.ne'
      (by dsimp only [s] at h1 ⊢; linarith [mul_div_cancel₀ (euclidRad p) hR₁.ne'])
  let U : Set (ℝ × ℝ) := {x : ℝ × ℝ | R₀ < euclidRad x ∧ R₀ < s * euclidRad x}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_euclidRad).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_euclidRad))
  have hwU : w ∈ U := ⟨by rw [hradw]; dsimp only [R₁]; linarith,
    by rw [hradw]; dsimp only [s]; rw [div_mul_cancel₀ _ hR₁.ne']; exact hradp⟩
  have hhom0 : ∀ x ∈ U, f.toFun (s * x.1, s * x.2) = 1 * f.toFun x := fun x hx ↦ by
    rw [one_mul]; exact stable_homog hR₀ hf_asymp hx.1 hx.2
  have hhomX : ∀ x ∈ U, partialX f.toFun (s * x.1, s * x.2) = s⁻¹ * partialX f.toFun x :=
    fun x hx ↦ by simpa using partialX_homog_on_open hf1 hU hs hhom0 hx
  have hhomY : ∀ x ∈ U, partialY f.toFun (s * x.1, s * x.2) = s⁻¹ * partialY f.toFun x :=
    fun x hx ↦ by simpa using partialY_homog_on_open hf1 hU hs hhom0 hx
  have hLs : L⁻¹ * s⁻¹ = R₁ / euclidRad q := by
    dsimp only [s, p]; rw [euclidRad_div hL]; field_simp [hL.ne', hradq.ne', hR₁.ne']
  have hLs2 : L⁻¹ ^ 2 * s⁻¹ * s⁻¹ = R₁ ^ 2 / euclidRad q ^ 2 := by
    rw [mul_assoc, ← sq, ← mul_pow, hLs, div_pow]
  have hfL_eq : fL = fun x ↦ f.toFun (L⁻¹ * x.1, L⁻¹ * x.2) := funext fun x ↦ by
    dsimp only [fL]; rw [SlowVaryingFn.rescale_apply]; simp [div_eq_inv_mul]
  have hpx_fL : ∀ r, partialX fL r = L⁻¹ * partialX f.toFun (L⁻¹ * r.1, L⁻¹ * r.2) := fun r ↦ by
    rw [hfL_eq, partialX_scale_eq hf1 L⁻¹ r]
  have hpy_fL : ∀ r, partialY fL r = L⁻¹ * partialY f.toFun (L⁻¹ * r.1, L⁻¹ * r.2) := fun r ↦ by
    rw [hfL_eq, partialY_scale_eq hf1 L⁻¹ r]
  have hp_eq : (L⁻¹ * q.1, L⁻¹ * q.2) = p := by dsimp only [p]; simp [div_eq_inv_mul]
  have hpx_q : partialX fL q = (R₁ / euclidRad q) * partialX f.toFun w := by
    rw [hpx_fL q, hp_eq, ← hsw, hhomX w hwU, ← mul_assoc, hLs]
  have hpy_q : partialY fL q = (R₁ / euclidRad q) * partialY f.toFun w := by
    rw [hpy_fL q, hp_eq, ← hsw, hhomY w hwU, ← mul_assoc, hLs]
  have hcmulX : ∀ {h : ℝ × ℝ → ℝ}, Differentiable ℝ h →
      partialX (fun r ↦ L⁻¹ * h (L⁻¹ * r.1, L⁻¹ * r.2)) q = L⁻¹ ^ 2 * partialX h p := by
    intro h hh
    have hc : partialX (fun r ↦ L⁻¹ * h (L⁻¹ * r.1, L⁻¹ * r.2)) q =
        L⁻¹ * partialX (fun r ↦ h (L⁻¹ * r.1, L⁻¹ * r.2)) q := by
      rw [partialX_def, partialX_def, deriv_const_mul]
      exact (hh.comp ((differentiable_id.const_mul L⁻¹).prodMk
        (differentiable_const (L⁻¹ * q.2)))).differentiableAt
    rw [hc, partialX_scale_eq hh L⁻¹ q, hp_eq, ← mul_assoc, sq]
  have hcmulY : ∀ {h : ℝ × ℝ → ℝ}, Differentiable ℝ h →
      partialY (fun r ↦ L⁻¹ * h (L⁻¹ * r.1, L⁻¹ * r.2)) q = L⁻¹ ^ 2 * partialY h p := by
    intro h hh
    have hc : partialY (fun r ↦ L⁻¹ * h (L⁻¹ * r.1, L⁻¹ * r.2)) q =
        L⁻¹ * partialY (fun r ↦ h (L⁻¹ * r.1, L⁻¹ * r.2)) q := by
      rw [partialY_def, partialY_def, deriv_const_mul]
      exact (hh.comp ((differentiable_const (L⁻¹ * q.1)).prodMk
        (differentiable_id.const_mul L⁻¹))).differentiableAt
    rw [hc, partialY_scale_eq hh L⁻¹ q, hp_eq, ← mul_assoc, sq]
  have hpxx_q : partialX (partialX fL) q =
      (R₁ ^ 2 / euclidRad q ^ 2) * partialX (partialX f.toFun) w := by
    rw [funext hpx_fL, hcmulX hpx1, ← hsw, partialX_homog_on_open hpx1 hU hs hhomX hwU,
      ← mul_assoc, ← mul_assoc, hLs2]
  have hpxy_q : partialX (partialY fL) q =
      (R₁ ^ 2 / euclidRad q ^ 2) * partialX (partialY f.toFun) w := by
    rw [funext hpy_fL, hcmulX hpy1, ← hsw, partialX_homog_on_open hpy1 hU hs hhomY hwU,
      ← mul_assoc, ← mul_assoc, hLs2]
  have hpyy_q : partialY (partialY fL) q =
      (R₁ ^ 2 / euclidRad q ^ 2) * partialY (partialY f.toFun) w := by
    rw [funext hpy_fL, hcmulY hpy1, ← hsw, partialY_homog_on_open hpy1 hU hs hhomY hwU,
      ← mul_assoc, ← mul_assoc, hLs2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (f.rescale hL).toFun = fL from rfl, hpx_q, abs_mul, abs_of_pos (div_pos hR₁ hradq)]
    exact (mul_le_mul_of_nonneg_left (by simpa using f.partialX_le w) (by positivity)).trans_eq
      (by ring)
  · rw [show (f.rescale hL).toFun = fL from rfl, hpy_q, abs_mul, abs_of_pos (div_pos hR₁ hradq)]
    exact (mul_le_mul_of_nonneg_left (by simpa using f.partialY_le w) (by positivity)).trans_eq
      (by ring)
  · rw [show (f.rescale hL).toFun = fL from rfl, hpxx_q, abs_mul,
      abs_of_pos (div_pos (sq_pos_of_pos hR₁) (sq_pos_of_pos hradq))]
    exact (mul_le_mul_of_nonneg_left (by simpa using f.partialXX_le w) (by positivity)).trans_eq
      (by ring)
  · rw [show (f.rescale hL).toFun = fL from rfl, hpxy_q, abs_mul,
      abs_of_pos (div_pos (sq_pos_of_pos hR₁) (sq_pos_of_pos hradq))]
    exact (mul_le_mul_of_nonneg_left (by simpa using f.partialXY_le w) (by positivity)).trans_eq
      (by ring)
  · rw [show (f.rescale hL).toFun = fL from rfl, hpyy_q, abs_mul,
      abs_of_pos (div_pos (sq_pos_of_pos hR₁) (sq_pos_of_pos hradq))]
    exact (mul_le_mul_of_nonneg_left (by simpa using f.partialYY_le w) (by positivity)).trans_eq
      (by ring)

private lemma rect_abs_sub_le {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    {u a : ℝ × ℝ} {B : ℝ}
    (hBx : ∀ x ∈ segment ℝ u.1 a.1, |partialX g (x, a.2)| ≤ B)
    (hBy : ∀ y ∈ segment ℝ u.2 a.2, |partialY g (u.1, y)| ≤ B) :
    |g a - g u| ≤ B * (|a.1 - u.1| + |a.2 - u.2|) := by
  have hx : |g (a.1, a.2) - g (u.1, a.2)| ≤ B * |a.1 - u.1| := by
    have hd : ∀ t : ℝ, DifferentiableAt ℝ (fun x ↦ g (x, a.2)) t := fun t ↦
      (hg.comp (differentiable_id.prodMk (differentiable_const a.2))).differentiableAt
    have hbd : ∀ x ∈ segment ℝ u.1 a.1, ‖deriv (fun t ↦ g (t, a.2)) x‖ ≤ B := fun x hx ↦ by
      rw [Real.norm_eq_abs, ← partialX_def g (x, a.2)]
      exact hBx x hx
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun x _ ↦ hd x) hbd (convex_segment u.1 a.1)
      (left_mem_segment ℝ u.1 a.1) (right_mem_segment ℝ u.1 a.1)
  have hy : |g (u.1, a.2) - g (u.1, u.2)| ≤ B * |a.2 - u.2| := by
    have hd : ∀ t : ℝ, DifferentiableAt ℝ (fun y ↦ g (u.1, y)) t := fun t ↦
      (hg.comp ((differentiable_const u.1).prodMk differentiable_id)).differentiableAt
    have hbd : ∀ y ∈ segment ℝ u.2 a.2, ‖deriv (fun t ↦ g (u.1, t)) y‖ ≤ B := fun y hy ↦ by
      rw [Real.norm_eq_abs, ← partialY_def g (u.1, y)]
      exact hBy y hy
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun y _ ↦ hd y) hbd (convex_segment u.2 a.2)
      (left_mem_segment ℝ u.2 a.2) (right_mem_segment ℝ u.2 a.2)
  calc |g a - g u|
      = |(g (a.1, a.2) - g (u.1, a.2)) + (g (u.1, a.2) - g (u.1, u.2))| := by congr 1; ring
    _ ≤ |g (a.1, a.2) - g (u.1, a.2)| + |g (u.1, a.2) - g (u.1, u.2)| := abs_add_le _ _
    _ ≤ B * |a.1 - u.1| + B * |a.2 - u.2| := add_le_add hx hy
    _ = B * (|a.1 - u.1| + |a.2 - u.2|) := by ring

private lemma abs_sub_le_of_mem_segment {x u a : ℝ} (hx : x ∈ segment ℝ u a) :
    |x - u| ≤ |a - u| := by
  have hseg := segment_subset_uIcc u a hx
  rw [Set.mem_uIcc] at hseg
  rcases hseg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
    constructor <;> linarith [le_abs_self (a - u), neg_le_abs (a - u)]

private lemma exterior_taylor_bounds (f : SlowVaryingFn 1) {R₀ : ℝ} {f_ang : ℝ → ℝ}
    (hR₀ : 0 < R₀) (hf_asymp : HasStableAngularAsymptotics f.toFun R₀ f_ang)
    {L : ℝ} (hL : 0 < L) {u a : ℝ × ℝ}
    (hu : (3 / 2 : ℝ) * R₀ * L ≤ euclidRad u) (ha : |a.1 - u.1| + |a.2 - u.2| ≤ euclidRad u / 4) :
    let fL := (f.rescale hL).toFun
    |fL a - fL u| ≤
      (4 / 3 : ℝ) * ((R₀ + 1) * f.bound₁) / euclidRad u * (|a.1 - u.1| + |a.2 - u.2|) ∧
    |fL a - fL u - (partialX fL u * (a.1 - u.1) + partialY fL u * (a.2 - u.2))| ≤
      (16 / 9 : ℝ) * ((R₀ + 1) ^ 2 * f.bound₂) / euclidRad u ^ 2 *
        (|a.1 - u.1| + |a.2 - u.2|) ^ 2 := by
  intro fL
  have hrad_u : 0 < euclidRad u := by nlinarith [mul_pos hR₀ hL]
  have hfL_cd : ContDiff ℝ 2 fL := (f.rescale hL).contDiff
  have hfL1 : Differentiable ℝ fL := hfL_cd.differentiable (by decide)
  have hpx1 : Differentiable ℝ (partialX fL) :=
    (contDiff_partialX hfL_cd).differentiable one_ne_zero
  have hpy1 : Differentiable ℝ (partialY fL) :=
    (contDiff_partialY hfL_cd).differentiable one_ne_zero
  have hB1 : ∀ p : ℝ × ℝ, |p.1 - u.1| + |p.2 - u.2| ≤ euclidRad u / 4 →
      |partialX fL p| ≤ (4 / 3 : ℝ) * ((R₀ + 1) * f.bound₁) / euclidRad u ∧
      |partialY fL p| ≤ (4 / 3 : ℝ) * ((R₀ + 1) * f.bound₁) / euclidRad u := fun p hp ↦ by
    have h34 : (3 / 4 : ℝ) * euclidRad u ≤ euclidRad p := by linarith [euclidRad_sub_l1_le u p]
    have hgt : R₀ * L < euclidRad p := by nlinarith [mul_pos hR₀ hL]
    have hbd := stable_rescale_deriv_bounds f hR₀ hf_asymp hL hgt
    have hinv : 1 / euclidRad p ≤ (4 / 3 : ℝ) / euclidRad u := by
      rw [div_le_div_iff₀ ((mul_pos hR₀ hL).trans hgt) hrad_u]; linarith
    have hnum : 0 ≤ (R₀ + 1) * f.bound₁ := mul_nonneg (by linarith) f.bound₁_nonneg
    have hstep : (R₀ + 1) * f.bound₁ / euclidRad p ≤
        (4 / 3 : ℝ) * ((R₀ + 1) * f.bound₁) / euclidRad u := by
      calc (R₀ + 1) * f.bound₁ / euclidRad p = ((R₀ + 1) * f.bound₁) * (1 / euclidRad p) := by ring
        _ ≤ ((R₀ + 1) * f.bound₁) * ((4 / 3 : ℝ) / euclidRad u) :=
            mul_le_mul_of_nonneg_left hinv hnum
        _ = (4 / 3 : ℝ) * ((R₀ + 1) * f.bound₁) / euclidRad u := by ring
    exact ⟨hbd.1.trans hstep, hbd.2.1.trans hstep⟩
  set C2 : ℝ := (16 / 9 : ℝ) * ((R₀ + 1) ^ 2 * f.bound₂) / euclidRad u ^ 2
  have hC2_nn : 0 ≤ C2 := div_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg (sq_nonneg _) f.bound₂_nonneg)) (sq_nonneg _)
  have hB2 : ∀ p : ℝ × ℝ, |p.1 - u.1| + |p.2 - u.2| ≤ euclidRad u / 4 →
      |partialX (partialX fL) p| ≤ C2 ∧ |partialX (partialY fL) p| ≤ C2 ∧
      |partialY (partialX fL) p| ≤ C2 ∧ |partialY (partialY fL) p| ≤ C2 := fun p hp ↦ by
    have h34 : (3 / 4 : ℝ) * euclidRad u ≤ euclidRad p := by linarith [euclidRad_sub_l1_le u p]
    have hgt : R₀ * L < euclidRad p := by nlinarith [mul_pos hR₀ hL]
    have hbd := stable_rescale_deriv_bounds f hR₀ hf_asymp hL hgt
    have hradp : 0 < euclidRad p := (mul_pos hR₀ hL).trans hgt
    have hinv : 1 / euclidRad p ^ 2 ≤ (16 / 9 : ℝ) / euclidRad u ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hradp) (sq_pos_of_pos hrad_u)]; nlinarith
    have hnum : 0 ≤ (R₀ + 1) ^ 2 * f.bound₂ := mul_nonneg (sq_nonneg _) f.bound₂_nonneg
    have hstep : (R₀ + 1) ^ 2 * f.bound₂ / euclidRad p ^ 2 ≤ C2 := by
      calc (R₀ + 1) ^ 2 * f.bound₂ / euclidRad p ^ 2
          = ((R₀ + 1) ^ 2 * f.bound₂) * (1 / euclidRad p ^ 2) := by ring
        _ ≤ ((R₀ + 1) ^ 2 * f.bound₂) * ((16 / 9 : ℝ) / euclidRad u ^ 2) :=
            mul_le_mul_of_nonneg_left hinv hnum
        _ = C2 := by dsimp only [C2]; ring
    refine ⟨hbd.2.2.1.trans hstep, hbd.2.2.2.1.trans hstep, ?_, hbd.2.2.2.2.trans hstep⟩
    rw [← partialXY_eq_partialYX hfL_cd p]; exact hbd.2.2.2.1.trans hstep
  have hLip : |fL a - fL u| ≤
      (4 / 3 : ℝ) * ((R₀ + 1) * f.bound₁) / euclidRad u * (|a.1 - u.1| + |a.2 - u.2|) := by
    refine rect_abs_sub_le hfL1 (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · exact (hB1 (x, a.2) (by linarith [abs_sub_le_of_mem_segment hx])).1
    · exact (hB1 (u.1, y) (by
        simp only [sub_self, abs_zero, zero_add]
        linarith [abs_sub_le_of_mem_segment hy, abs_nonneg (a.1 - u.1)])).2
  let g : ℝ × ℝ → ℝ := fun p ↦ fL p - partialX fL u * p.1 - partialY fL u * p.2
  have hg : Differentiable ℝ g :=
    (hfL1.sub ((differentiable_const _).mul differentiable_fst)).sub
      ((differentiable_const _).mul differentiable_snd)
  have hgx : ∀ p : ℝ × ℝ, partialX g p = partialX fL p - partialX fL u := fun p ↦ by
    rw [partialX_def, partialX_def]
    have h1 : HasDerivAt (fun x ↦ fL (x, p.2)) (deriv (fun x ↦ fL (x, p.2)) p.1) p.1 :=
      (hfL1.comp (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun x ↦ partialX fL u * x) (partialX fL u) p.1 := by
      simpa using (hasDerivAt_id p.1).const_mul (partialX fL u)
    have hcomb := ((h1.sub h2).sub (hasDerivAt_const p.1 (partialY fL u * p.2))).deriv
    rw [sub_zero] at hcomb; exact hcomb
  have hgy : ∀ p : ℝ × ℝ, partialY g p = partialY fL p - partialY fL u := fun p ↦ by
    rw [partialY_def, partialY_def]
    have h1 : HasDerivAt (fun y ↦ fL (p.1, y)) (deriv (fun y ↦ fL (p.1, y)) p.2) p.2 :=
      (hfL1.comp ((differentiable_const p.1).prodMk differentiable_id)).differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun y ↦ partialY fL u * y) (partialY fL u) p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul (partialY fL u)
    have hcomb := ((h1.sub (hasDerivAt_const p.2 (partialX fL u * p.1))).sub h3).deriv
    rw [sub_zero] at hcomb; exact hcomb
  have hg_grad : ∀ p : ℝ × ℝ, |p.1 - u.1| + |p.2 - u.2| ≤ euclidRad u / 4 →
      |partialX g p| ≤ C2 * (|p.1 - u.1| + |p.2 - u.2|) ∧
      |partialY g p| ≤ C2 * (|p.1 - u.1| + |p.2 - u.2|) := fun p hp ↦ by
    refine ⟨?_, ?_⟩
    · rw [hgx]
      refine rect_abs_sub_le hpx1 (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · exact (hB2 (x, p.2) (by linarith [abs_sub_le_of_mem_segment hx])).1
      · exact (hB2 (u.1, y) (by
          simp only [sub_self, abs_zero, zero_add]
          linarith [abs_sub_le_of_mem_segment hy, abs_nonneg (p.1 - u.1)])).2.2.1
    · rw [hgy]
      refine rect_abs_sub_le hpy1 (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · exact (hB2 (x, p.2) (by linarith [abs_sub_le_of_mem_segment hx])).2.1
      · exact (hB2 (u.1, y) (by
          simp only [sub_self, abs_zero, zero_add]
          linarith [abs_sub_le_of_mem_segment hy, abs_nonneg (p.1 - u.1)])).2.2.2
  have hrem : |g a - g u| ≤ C2 * (|a.1 - u.1| + |a.2 - u.2|) ^ 2 := by
    have hrect := rect_abs_sub_le hg (u := u) (a := a)
      (B := C2 * (|a.1 - u.1| + |a.2 - u.2|)) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · exact hrect.trans_eq (by ring)
    · have hxle : |x - u.1| + |a.2 - u.2| ≤ |a.1 - u.1| + |a.2 - u.2| := by
        linarith [abs_sub_le_of_mem_segment hx]
      exact (hg_grad (x, a.2) (hxle.trans ha)).1.trans (mul_le_mul_of_nonneg_left hxle hC2_nn)
    · have hyle : |u.1 - u.1| + |y - u.2| ≤ |a.1 - u.1| + |a.2 - u.2| := by
        simp only [sub_self, abs_zero, zero_add]
        linarith [abs_sub_le_of_mem_segment hy, abs_nonneg (a.1 - u.1)]
      exact (hg_grad (u.1, y) (hyle.trans ha)).2.trans (mul_le_mul_of_nonneg_left hyle hC2_nn)
  refine ⟨hLip, ?_⟩
  rw [show fL a - fL u - (partialX fL u * (a.1 - u.1) + partialY fL u * (a.2 - u.2)) = g a - g u by
    dsimp only [g]; ring]
  exact hrem

private lemma inner_comm_P_diagMul_shifted {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {f g : ℝ × ℝ → ℝ} (hf : ∃ M, ∀ p, |f p| ≤ M) (hg : ∃ M, ∀ p, |g p| ≤ M)
    (u v : LatticeSite σ) :
    let uPt : ℝ × ℝ := ((u.1.1 : ℝ), (u.1.2 : ℝ))
    let X := P.op * diagMulOp (σ := σ) f * P.op
    let Y := P.op * diagMulOp (σ := σ) g * P.op
    ⟪siteBasis u, (X * Y - Y * X) (siteBasis v)⟫_ℂ =
      ∑' a : LatticeSite σ, ∑' b : LatticeSite σ,
        ⟪siteBasis u, P.op (siteBasis a)⟫_ℂ *
        ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
        ⟪siteBasis b, P.op (siteBasis v)⟫_ℂ *
        ((((f ((a.1.1 : ℝ), (a.1.2 : ℝ)) - f uPt) * (g ((b.1.1 : ℝ), (b.1.2 : ℝ)) - g uPt) -
           (g ((a.1.1 : ℝ), (a.1.2 : ℝ)) - g uPt) *
             (f ((b.1.1 : ℝ), (b.1.2 : ℝ)) - f uPt)) : ℝ) : ℂ) := by
  intro uPt X Y
  let f0 : ℝ × ℝ → ℝ := fun p ↦ f p - f uPt
  let g0 : ℝ × ℝ → ℝ := fun p ↦ g p - g uPt
  obtain ⟨Mf, hMf⟩ := hf; obtain ⟨Mg, hMg⟩ := hg
  have hf0 : ∃ M, ∀ p, |f0 p| ≤ M :=
    ⟨Mf + |f uPt|, fun p ↦ (abs_sub _ _).trans (by linarith [hMf p])⟩
  have hg0 : ∃ M, ∀ p, |g0 p| ≤ M :=
    ⟨Mg + |g uPt|, fun p ↦ (abs_sub _ _).trans (by linarith [hMg p])⟩
  have hX0 : P.op * diagMulOp (σ := σ) f0 * P.op = X - (f uPt : ℂ) • P.op := by
    have hsub : (diagMulOp (σ := σ) f0 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
        diagMulOp f - (f uPt : ℂ) • 1 := by
      rw [show f0 = fun p ↦ f p - (fun _ ↦ f uPt) p from rfl,
        diagMulOp_sub ⟨Mf, hMf⟩ ⟨|f uPt|, fun _ ↦ le_rfl⟩, diagMulOp_const]
    rw [hsub, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, P.isIdempotent]
  have hY0 : P.op * diagMulOp (σ := σ) g0 * P.op = Y - (g uPt : ℂ) • P.op := by
    have hsub : (diagMulOp (σ := σ) g0 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
        diagMulOp g - (g uPt : ℂ) • 1 := by
      rw [show g0 = fun p ↦ g p - (fun _ ↦ g uPt) p from rfl,
        diagMulOp_sub ⟨Mg, hMg⟩ ⟨|g uPt|, fun _ ↦ le_rfl⟩, diagMulOp_const]
    rw [hsub, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, P.isIdempotent]
  have hPX : P.op * X = X := by dsimp only [X]; rw [← mul_assoc, ← mul_assoc, P.isIdempotent]
  have hXP : X * P.op = X := by dsimp only [X]; rw [mul_assoc, P.isIdempotent]
  have hPY : P.op * Y = Y := by dsimp only [Y]; rw [← mul_assoc, ← mul_assoc, P.isIdempotent]
  have hYP : Y * P.op = Y := by dsimp only [Y]; rw [mul_assoc, P.isIdempotent]
  have hcomm_eq : X * Y - Y * X =
      (P.op * diagMulOp f0 * P.op) * (P.op * diagMulOp g0 * P.op) -
      (P.op * diagMulOp g0 * P.op) * (P.op * diagMulOp f0 * P.op) := by
    rw [hX0, hY0]
    simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      hPX, hXP, hPY, hYP, P.isIdempotent]
    rw [mul_comm (g uPt : ℂ) (f uPt : ℂ)]
    abel
  have hprod : ∀ {φ ψ : ℝ × ℝ → ℝ}, (∃ M, ∀ p, |φ p| ≤ M) → (∃ M, ∀ p, |ψ p| ≤ M) →
      ⟪siteBasis u, ((P.op * diagMulOp (σ := σ) φ * P.op) *
        (P.op * diagMulOp (σ := σ) ψ * P.op)) (siteBasis v)⟫_ℂ =
      ∑' a : LatticeSite σ, ∑' b : LatticeSite σ,
        ⟪siteBasis u, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
        ⟪siteBasis b, P.op (siteBasis v)⟫_ℂ *
        (((φ ((a.1.1 : ℝ), (a.1.2 : ℝ)) * ψ ((b.1.1 : ℝ), (b.1.2 : ℝ))) : ℝ) : ℂ) := by
    intro φ ψ hφ hψ
    have hsymψ : ∀ x y, ⟪diagMulOp (σ := σ) ψ x, y⟫_ℂ = ⟪x, diagMulOp (σ := σ) ψ y⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (diagMulOp_isSelfAdjoint ψ)
    have hred : (P.op * diagMulOp (σ := σ) φ * P.op) * (P.op * diagMulOp (σ := σ) ψ * P.op) =
        (P.op * diagMulOp φ) * (P.op * (diagMulOp ψ * P.op)) := by
      simp only [mul_assoc, ← mul_assoc P.op P.op, P.isIdempotent]
    rw [hred, inner_mul_siteBasis_eq]
    refine tsum_congr fun a ↦ ?_
    rw [mul_apply_eq_comp, diagMulOp_siteBasis hφ a, map_smul, inner_smul_right,
      inner_mul_siteBasis_eq, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    rw [mul_apply_eq_comp, ← hsymψ, diagMulOp_siteBasis hψ b, inner_smul_left,
      Complex.conj_ofReal]
    push_cast; ring
  have hsum_both : ∀ (φ ψ : ℝ × ℝ → ℝ), (∃ M, ∀ p, |φ p| ≤ M) → (∃ M, ∀ p, |ψ p| ≤ M) →
      (∀ a : LatticeSite σ, Summable fun b : LatticeSite σ ↦
        ⟪siteBasis u, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
        ⟪siteBasis b, P.op (siteBasis v)⟫_ℂ *
        (((φ ((a.1.1 : ℝ), (a.1.2 : ℝ)) * ψ ((b.1.1 : ℝ), (b.1.2 : ℝ))) : ℝ) : ℂ)) ∧
      Summable fun a : LatticeSite σ ↦ ∑' b : LatticeSite σ,
        ⟪siteBasis u, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
        ⟪siteBasis b, P.op (siteBasis v)⟫_ℂ *
        (((φ ((a.1.1 : ℝ), (a.1.2 : ℝ)) * ψ ((b.1.1 : ℝ), (b.1.2 : ℝ))) : ℝ) : ℂ) := by
    intro φ ψ ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
    have hr : 0 < 1 / P.corrLength := div_pos zero_lt_one P.corrLength_pos
    set C0 : ℝ := P.decayConst ^ 3 * (max M₁ 0 * max M₂ 0)
    have hterm : ∀ a b : LatticeSite σ,
        ‖⟪siteBasis u, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
          ⟪siteBasis b, P.op (siteBasis v)⟫_ℂ *
          (((φ ((a.1.1 : ℝ), (a.1.2 : ℝ)) * ψ ((b.1.1 : ℝ), (b.1.2 : ℝ))) : ℝ) : ℂ)‖ ≤
        (C0 * Real.exp (-(1 / P.corrLength) * latDist a.1 u.1)) *
          Real.exp (-(1 / P.corrLength) * latDist b.1 a.1) := fun a b ↦ by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hPdc := P.decayConst_pos.le
      have h1' : ‖⟪siteBasis u, P.op (siteBasis a)⟫_ℂ‖ ≤
          P.decayConst * Real.exp (-(1 / P.corrLength) * latDist a.1 u.1) := by
        rw [latDist_comm]; exact (P.decay u a).trans_eq (by ring_nf)
      have h2' : ‖⟪siteBasis a, P.op (siteBasis b)⟫_ℂ‖ ≤
          P.decayConst * Real.exp (-(1 / P.corrLength) * latDist b.1 a.1) := by
        rw [latDist_comm]; exact (P.decay a b).trans_eq (by ring_nf)
      have h3' : ‖⟪siteBasis b, P.op (siteBasis v)⟫_ℂ‖ ≤ P.decayConst :=
        (P.decay b v).trans (mul_le_of_le_one_right hPdc
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (latDist_nonneg _ _)) P.corrLength_pos.le)))
      have hφ' : |φ ((a.1.1 : ℝ), (a.1.2 : ℝ))| ≤ max M₁ 0 := (hM₁ _).trans (le_max_left _ _)
      have hψ' : |ψ ((b.1.1 : ℝ), (b.1.2 : ℝ))| ≤ max M₂ 0 := (hM₂ _).trans (le_max_left _ _)
      calc ‖⟪siteBasis u, P.op (siteBasis a)⟫_ℂ‖ * ‖⟪siteBasis a, P.op (siteBasis b)⟫_ℂ‖ *
            ‖⟪siteBasis b, P.op (siteBasis v)⟫_ℂ‖ *
            (|φ ((a.1.1 : ℝ), (a.1.2 : ℝ))| * |ψ ((b.1.1 : ℝ), (b.1.2 : ℝ))|)
          ≤ (P.decayConst * Real.exp (-(1 / P.corrLength) * latDist a.1 u.1)) *
            (P.decayConst * Real.exp (-(1 / P.corrLength) * latDist b.1 a.1)) *
            P.decayConst * (max M₁ 0 * max M₂ 0) := by gcongr
        _ = (C0 * Real.exp (-(1 / P.corrLength) * latDist a.1 u.1)) *
            Real.exp (-(1 / P.corrLength) * latDist b.1 a.1) := by dsimp only [C0]; ring
    have hin : ∀ a : LatticeSite σ, Summable fun b : LatticeSite σ ↦
        ‖⟪siteBasis u, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
          ⟪siteBasis b, P.op (siteBasis v)⟫_ℂ *
          (((φ ((a.1.1 : ℝ), (a.1.2 : ℝ)) * ψ ((b.1.1 : ℝ), (b.1.2 : ℝ))) : ℝ) : ℂ)‖ := fun a ↦
      ((summable_exp_neg_latDist_site (σ := σ) hr a).mul_left _).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (hterm a)
    refine ⟨fun a ↦ Summable.of_norm (hin a), ?_⟩
    set Z : ℝ := ∑' l : LatticeSite σ, Real.exp (-(1 / P.corrLength) * latNorm l.1)
    refine Summable.of_norm (((summable_exp_neg_latDist_site (σ := σ) hr u).mul_left (C0 * Z))
      |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ ?_)
    refine (norm_tsum_le_tsum_norm (hin a)).trans ?_
    refine ((hin a).tsum_le_tsum (hterm a)
      ((summable_exp_neg_latDist_site hr a).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_exp_neg_latDist_eq]; dsimp only [Z]; ring
  have hs1 := hsum_both f0 g0 hf0 hg0
  have hs2 := hsum_both g0 f0 hg0 hf0
  rw [hcomm_eq, sub_apply, inner_sub_right, hprod hf0 hg0, hprod hg0 hf0, ← hs1.2.tsum_sub hs2.2]
  refine tsum_congr fun a ↦ ?_
  rw [← (hs1.1 a).tsum_sub (hs2.1 a)]
  refine tsum_congr fun b ↦ ?_
  dsimp only [f0, g0]; push_cast; ring

/-- Exponential absorption of cubic polynomial growth: $t^3 e^{-r t} \le (3 / r)^3$. -/
theorem cube_mul_exp_neg_le {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    t ^ 3 * Real.exp (-r * t) ≤ (3 / r) ^ 3 := by
  have h1 : t * Real.exp (-(r / 3) * t) ≤ 3 / r := by
    have hle : (r / 3) * t ≤ Real.exp ((r / 3) * t) := by
      linarith [Real.add_one_le_exp ((r / 3) * t)]
    have h2 : (r / 3) * t * Real.exp (-(r / 3) * t) ≤ 1 := by
      rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]; exact hle
    calc t * Real.exp (-(r / 3) * t) = (3 / r) * ((r / 3) * t * Real.exp (-(r / 3) * t)) := by
          field_simp [hr.ne']
      _ ≤ (3 / r) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 / r := mul_one _
  have hcube := pow_le_pow_left₀ (mul_nonneg ht (Real.exp_nonneg _)) h1 3
  have hexp : Real.exp (-(r / 3) * t) ^ 3 = Real.exp (-r * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rwa [mul_pow, hexp] at hcube

private lemma comm_near_algebra {dfa dfb dga dgb Lfa Lfb Lga Lgb C1f C1g C2f C2g r da db : ℝ}
    (hr : 0 < r) (hda : 0 ≤ da) (hdb : 0 ≤ db)
    (hC1f : 0 ≤ C1f) (hC1g : 0 ≤ C1g) (hC2f : 0 ≤ C2f) (hC2g : 0 ≤ C2g)
    (hcancel : Lfa * Lgb - Lga * Lfb = 0)
    (hfb : |dfb| ≤ C1f / r * db) (hgb : |dgb| ≤ C1g / r * db)
    (hLfa : |Lfa| ≤ C1f / r * da) (hLga : |Lga| ≤ C1g / r * da)
    (hRfa : |dfa - Lfa| ≤ C2f / r ^ 2 * da ^ 2) (hRfb : |dfb - Lfb| ≤ C2f / r ^ 2 * db ^ 2)
    (hRga : |dga - Lga| ≤ C2g / r ^ 2 * da ^ 2) (hRgb : |dgb - Lgb| ≤ C2g / r ^ 2 * db ^ 2) :
    |dfa * dgb - dga * dfb| ≤ 2 * (C2f * C1g + C1f * C2g) * (da + db) ^ 3 / r ^ 3 := by
  have hdecomp : dfa * dgb - dga * dfb =
      (dfa - Lfa) * dgb + Lfa * (dgb - Lgb) - (dga - Lga) * dfb - Lga * (dfb - Lfb) := by
    linear_combination hcancel
  have h4 : |dfa * dgb - dga * dfb| ≤
      |dfa - Lfa| * |dgb| + |Lfa| * |dgb - Lgb| + |dga - Lga| * |dfb| + |Lga| * |dfb - Lfb| := by
    rw [hdecomp]
    calc |(dfa - Lfa) * dgb + Lfa * (dgb - Lgb) - (dga - Lga) * dfb - Lga * (dfb - Lfb)|
        ≤ |(dfa - Lfa) * dgb + Lfa * (dgb - Lgb) - (dga - Lga) * dfb| + |Lga * (dfb - Lfb)| :=
          abs_sub _ _
      _ ≤ (|(dfa - Lfa) * dgb + Lfa * (dgb - Lgb)| + |(dga - Lga) * dfb|) + |Lga * (dfb - Lfb)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ (|(dfa - Lfa) * dgb| + |Lfa * (dgb - Lgb)| + |(dga - Lga) * dfb|) + |Lga * (dfb - Lfb)| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ = _ := by simp only [abs_mul]
  have ht1 : |dfa - Lfa| * |dgb| ≤ (C2f * C1g) * (da ^ 2 * db) / r ^ 3 :=
    (mul_le_mul hRfa hgb (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2 : |Lfa| * |dgb - Lgb| ≤ (C1f * C2g) * (da * db ^ 2) / r ^ 3 :=
    (mul_le_mul hLfa hRgb (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht3 : |dga - Lga| * |dfb| ≤ (C1f * C2g) * (da ^ 2 * db) / r ^ 3 :=
    (mul_le_mul hRga hfb (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht4 : |Lga| * |dfb - Lfb| ≤ (C2f * C1g) * (da * db ^ 2) / r ^ 3 :=
    (mul_le_mul hLga hRfb (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h1 : da ^ 2 * db ≤ (da + db) ^ 3 := by nlinarith [sq_nonneg da, sq_nonneg db]
  have h2 : da * db ^ 2 ≤ (da + db) ^ 3 := by nlinarith [sq_nonneg da, sq_nonneg db]
  have hsum : (C2f * C1g) * (da ^ 2 * db) / r ^ 3 + (C1f * C2g) * (da * db ^ 2) / r ^ 3 +
      (C1f * C2g) * (da ^ 2 * db) / r ^ 3 + (C2f * C1g) * (da * db ^ 2) / r ^ 3 ≤
      2 * (C2f * C1g + C1f * C2g) * (da + db) ^ 3 / r ^ 3 := by
    have hA : (C2f * C1g) * (da ^ 2 * db) ≤ (C2f * C1g) * (da + db) ^ 3 :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hC2f hC1g)
    have hB : (C1f * C2g) * (da * db ^ 2) ≤ (C1f * C2g) * (da + db) ^ 3 :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hC1f hC2g)
    have hC : (C1f * C2g) * (da ^ 2 * db) ≤ (C1f * C2g) * (da + db) ^ 3 :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hC1f hC2g)
    have hD : (C2f * C1g) * (da * db ^ 2) ≤ (C2f * C1g) * (da + db) ^ 3 :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hC2f hC1g)
    have hr3 : 0 < r ^ 3 := pow_pos hr 3
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hr3.le
  exact h4.trans ((add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans hsum)

private lemma comm_pt_cube_bound (f g : SlowVaryingFn 1) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {f_ang g_ang : ℝ → ℝ}
    (hf_asymp : HasStableAngularAsymptotics f.toFun R₀ f_ang)
    (hg_asymp : HasStableAngularAsymptotics g.toFun R₀ g_ang)
    {L : ℝ} (hL : 0 < L) {uPt aPt bPt : ℝ × ℝ}
    (hu32 : (3 / 2 : ℝ) * R₀ * L ≤ euclidRad uPt) :
    let fL := (f.rescale hL).toFun
    let gL := (g.rescale hL).toFun
    let C1f := (4 / 3 : ℝ) * ((R₀ + 1) * f.bound₁)
    let C1g := (4 / 3 : ℝ) * ((R₀ + 1) * g.bound₁)
    let C2f := (16 / 9 : ℝ) * ((R₀ + 1) ^ 2 * f.bound₂)
    let C2g := (16 / 9 : ℝ) * ((R₀ + 1) ^ 2 * g.bound₂)
    let K := max (2 * (C2f * C1g + C1f * C2g)) (512 * f.bound₀ * g.bound₀)
    let da := |aPt.1 - uPt.1| + |aPt.2 - uPt.2|
    let db := |bPt.1 - uPt.1| + |bPt.2 - uPt.2|
    |(fL aPt - fL uPt) * (gL bPt - gL uPt) - (gL aPt - gL uPt) * (fL bPt - fL uPt)| ≤
      K * (da + db) ^ 3 / euclidRad uPt ^ 3 := by
  intro fL gL C1f C1g C2f C2g K da db
  have hrad_pos : 0 < euclidRad uPt := by nlinarith [mul_pos hR₀ hL]
  have hrad_gt : R₀ * L < euclidRad uPt := by nlinarith [mul_pos hR₀ hL]
  have hda_nn : 0 ≤ da := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hdb_nn : 0 ≤ db := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hC1f : 0 ≤ C1f := mul_nonneg (by norm_num) (mul_nonneg (by linarith) f.bound₁_nonneg)
  have hC1g : 0 ≤ C1g := mul_nonneg (by norm_num) (mul_nonneg (by linarith) g.bound₁_nonneg)
  have hC2f : 0 ≤ C2f := mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) f.bound₂_nonneg)
  have hC2g : 0 ≤ C2g := mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) g.bound₂_nonneg)
  by_cases hnear : da ≤ euclidRad uPt / 4 ∧ db ≤ euclidRad uPt / 4
  · have hdet : partialX fL uPt * partialY gL uPt - partialY fL uPt * partialX gL uPt = 0 :=
      stable_det_zero ((f.rescale hL).contDiff.differentiable (by decide))
        ((g.rescale hL).contDiff.differentiable (by decide)) (mul_pos hL hR₀)
        (hf_asymp.rescale hL) (hg_asymp.rescale hL) (by linarith)
    have hfa := exterior_taylor_bounds f hR₀ hf_asymp hL hu32 hnear.1
    have hfb := exterior_taylor_bounds f hR₀ hf_asymp hL hu32 hnear.2
    have hga := exterior_taylor_bounds g hR₀ hg_asymp hL hu32 hnear.1
    have hgb := exterior_taylor_bounds g hR₀ hg_asymp hL hu32 hnear.2
    have hL_bd : ∀ (h : SlowVaryingFn 1) {h_ang : ℝ → ℝ},
        HasStableAngularAsymptotics h.toFun R₀ h_ang →
        let hL_f := (h.rescale hL).toFun
        |partialX hL_f uPt * (aPt.1 - uPt.1) + partialY hL_f uPt * (aPt.2 - uPt.2)| ≤
          ((4 / 3 : ℝ) * ((R₀ + 1) * h.bound₁)) / euclidRad uPt * da := by
      intro h h_ang hh hL_f
      have hbd := stable_rescale_deriv_bounds h hR₀ hh hL hrad_gt
      have hnum : 0 ≤ (R₀ + 1) * h.bound₁ / euclidRad uPt :=
        div_nonneg (mul_nonneg (by linarith) h.bound₁_nonneg) hrad_pos.le
      have hscale : (R₀ + 1) * h.bound₁ / euclidRad uPt ≤
          ((4 / 3 : ℝ) * ((R₀ + 1) * h.bound₁)) / euclidRad uPt := by
        calc (R₀ + 1) * h.bound₁ / euclidRad uPt
            = 1 * ((R₀ + 1) * h.bound₁ / euclidRad uPt) := (one_mul _).symm
          _ ≤ (4 / 3 : ℝ) * ((R₀ + 1) * h.bound₁ / euclidRad uPt) :=
              mul_le_mul_of_nonneg_right (by norm_num) hnum
          _ = ((4 / 3 : ℝ) * ((R₀ + 1) * h.bound₁)) / euclidRad uPt := by ring
      have hx := hbd.1.trans hscale; have hy := hbd.2.1.trans hscale
      calc |partialX hL_f uPt * (aPt.1 - uPt.1) + partialY hL_f uPt * (aPt.2 - uPt.2)|
          ≤ |partialX hL_f uPt * (aPt.1 - uPt.1)| + |partialY hL_f uPt * (aPt.2 - uPt.2)| :=
            abs_add_le _ _
        _ = |partialX hL_f uPt| * |aPt.1 - uPt.1| + |partialY hL_f uPt| * |aPt.2 - uPt.2| := by
            simp only [abs_mul]
        _ ≤ (((4 / 3 : ℝ) * ((R₀ + 1) * h.bound₁)) / euclidRad uPt) * |aPt.1 - uPt.1| +
            (((4 / 3 : ℝ) * ((R₀ + 1) * h.bound₁)) / euclidRad uPt) * |aPt.2 - uPt.2| := by gcongr
        _ = ((4 / 3 : ℝ) * ((R₀ + 1) * h.bound₁)) / euclidRad uPt * da := by dsimp only [da]; ring
    have hcancel :
        (partialX fL uPt * (aPt.1 - uPt.1) + partialY fL uPt * (aPt.2 - uPt.2)) *
          (partialX gL uPt * (bPt.1 - uPt.1) + partialY gL uPt * (bPt.2 - uPt.2)) -
        (partialX gL uPt * (aPt.1 - uPt.1) + partialY gL uPt * (aPt.2 - uPt.2)) *
          (partialX fL uPt * (bPt.1 - uPt.1) + partialY fL uPt * (bPt.2 - uPt.2)) = 0 := by
      have hfac :
          (partialX fL uPt * (aPt.1 - uPt.1) + partialY fL uPt * (aPt.2 - uPt.2)) *
            (partialX gL uPt * (bPt.1 - uPt.1) + partialY gL uPt * (bPt.2 - uPt.2)) -
          (partialX gL uPt * (aPt.1 - uPt.1) + partialY gL uPt * (aPt.2 - uPt.2)) *
            (partialX fL uPt * (bPt.1 - uPt.1) + partialY fL uPt * (bPt.2 - uPt.2)) =
          ((aPt.1 - uPt.1) * (bPt.2 - uPt.2) - (aPt.2 - uPt.2) * (bPt.1 - uPt.1)) *
            (partialX fL uPt * partialY gL uPt - partialY fL uPt * partialX gL uPt) := by ring
      rw [hfac, hdet, mul_zero]
    have halg := comm_near_algebra hrad_pos hda_nn hdb_nn hC1f hC1g hC2f hC2g hcancel
      hfb.1 hgb.1 (hL_bd f hf_asymp) (hL_bd g hg_asymp) hfa.2 hfb.2 hga.2 hgb.2
    have hK_le : 2 * (C2f * C1g + C1f * C2g) ≤ K := le_max_left _ _
    exact halg.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK_le (pow_nonneg (add_nonneg hda_nn hdb_nn) 3))
      (pow_nonneg hrad_pos.le 3))
  · have hfar : euclidRad uPt / 4 < da + db := by
      rw [not_and_or, not_le, not_le] at hnear; rcases hnear with h | h <;> linarith
    have hratio : 1 ≤ (4 * (da + db) / euclidRad uPt) ^ 3 :=
      one_le_pow₀ ((le_div_iff₀ hrad_pos).mpr (by linarith))
    have hsub_le : ∀ (h : SlowVaryingFn 1) (p q : ℝ × ℝ),
        |(h.rescale hL).toFun p - (h.rescale hL).toFun q| ≤ 2 * h.bound₀ := fun h p q ↦ by
      rw [SlowVaryingFn.rescale_apply, SlowVaryingFn.rescale_apply]
      have hp := h.norm_le (p.1 / L, p.2 / L)
      have hq := h.norm_le (q.1 / L, q.2 / L)
      exact (abs_sub _ _).trans (by linarith)
    have hfb0 := f.bound₀_nonneg; have hgb0 := g.bound₀_nonneg
    have hfg_bd : |(fL aPt - fL uPt) * (gL bPt - gL uPt) -
        (gL aPt - gL uPt) * (fL bPt - fL uPt)| ≤ 8 * f.bound₀ * g.bound₀ := by
      have h1 := hsub_le f aPt uPt; have h2 := hsub_le f bPt uPt
      have h3 := hsub_le g aPt uPt; have h4 := hsub_le g bPt uPt
      calc |(fL aPt - fL uPt) * (gL bPt - gL uPt) - (gL aPt - gL uPt) * (fL bPt - fL uPt)|
          ≤ |(fL aPt - fL uPt) * (gL bPt - gL uPt)| + |(gL aPt - gL uPt) * (fL bPt - fL uPt)| :=
            abs_sub _ _
        _ = |fL aPt - fL uPt| * |gL bPt - gL uPt| + |gL aPt - gL uPt| * |fL bPt - fL uPt| := by
            simp only [abs_mul]
        _ ≤ (2 * f.bound₀) * (2 * g.bound₀) + (2 * g.bound₀) * (2 * f.bound₀) := by gcongr
        _ = 8 * f.bound₀ * g.bound₀ := by ring
    have hK_le : 512 * f.bound₀ * g.bound₀ ≤ K := le_max_right _ _
    calc |(fL aPt - fL uPt) * (gL bPt - gL uPt) - (gL aPt - gL uPt) * (fL bPt - fL uPt)|
        ≤ (8 * f.bound₀ * g.bound₀) * 1 := by linarith
      _ ≤ (8 * f.bound₀ * g.bound₀) * (4 * (da + db) / euclidRad uPt) ^ 3 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (512 * f.bound₀ * g.bound₀) * (da + db) ^ 3 / euclidRad uPt ^ 3 := by ring
      _ ≤ K * (da + db) ^ 3 / euclidRad uPt ^ 3 := by gcongr

/-- Uniform exterior $O(\|u\|_2^{-3})$ exponential off-diagonal decay estimate for
$[P f^{(L)} P, P g^{(L)} P]$ with constants independent of $L > 0$. -/
theorem comm_exterior_decay_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (f g : SlowVaryingFn 1) {R₀ : ℝ} (hR₀ : 0 < R₀) {f_ang g_ang : ℝ → ℝ}
    (hf_asymp : HasStableAngularAsymptotics f.toFun R₀ f_ang)
    (hg_asymp : HasStableAngularAsymptotics g.toFun R₀ g_ang) :
    ∃ C ≥ 0, ∃ r > 0, ∀ {L : ℝ} (hL : 0 < L) (u v : LatticeSite σ),
      max ((3 / 2 : ℝ) * R₀ * L) 4 ≤ euclidRad ((u.1.1 : ℝ), (u.1.2 : ℝ)) →
      let X := P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op
      let Y := P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op
      ‖⟪siteBasis u, (X * Y - Y * X) (siteBasis v)⟫_ℂ‖ ≤
        C / (1 + latNorm u.1) ^ 3 * Real.exp (-r * latDist u.1 v.1) := by
  set r₁ : ℝ := 1 / (4 * P.corrLength)
  have hr₁ : 0 < r₁ := div_pos zero_lt_one (mul_pos (by norm_num) P.corrLength_pos)
  set Z : ℝ := ∑' l : LatticeSite σ, Real.exp (-r₁ * latNorm l.1)
  have hZ_nn : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  set C1f : ℝ := (4 / 3 : ℝ) * ((R₀ + 1) * f.bound₁)
  set C1g : ℝ := (4 / 3 : ℝ) * ((R₀ + 1) * g.bound₁)
  set C2f : ℝ := (16 / 9 : ℝ) * ((R₀ + 1) ^ 2 * f.bound₂)
  set C2g : ℝ := (16 / 9 : ℝ) * ((R₀ + 1) ^ 2 * g.bound₂)
  set K_all : ℝ := max (2 * (C2f * C1g + C1f * C2g)) (512 * f.bound₀ * g.bound₀)
  have hfb0 := f.bound₀_nonneg; have hgb0 := g.bound₀_nonneg
  have hK_all : 0 ≤ K_all := le_trans (by positivity) (le_max_right _ _)
  have hPdc := P.decayConst_pos
  set C_tot : ℝ := 27 * P.decayConst ^ 3 * K_all * 8 * (3 / r₁) ^ 3 * Z ^ 2
  refine ⟨C_tot, by positivity, r₁, hr₁, fun {L} hL u v hu ↦ ?_⟩
  intro X Y
  let fL := (f.rescale hL).toFun
  let gL := (g.rescale hL).toFun
  let uPt : ℝ × ℝ := ((u.1.1 : ℝ), (u.1.2 : ℝ))
  have hu32 : (3 / 2 : ℝ) * R₀ * L ≤ euclidRad uPt := le_trans (le_max_left _ _) hu
  have hu4 : 4 ≤ euclidRad uPt := le_trans (le_max_right _ _) hu
  have hu_pos : 0 < euclidRad uPt := by linarith
  rw [inner_comm_P_diagMul_shifted P (f.rescale hL).bdd (g.rescale hL).bdd u v]
  set M_uv : ℝ := P.decayConst ^ 3 * K_all * 8 * (3 / r₁) ^ 3 / euclidRad uPt ^ 3 *
    Real.exp (-r₁ * latDist u.1 v.1)
  have hterm : ∀ a b : LatticeSite σ,
      ‖⟪siteBasis u, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
        ⟪siteBasis b, P.op (siteBasis v)⟫_ℂ *
        ((((fL ((a.1.1 : ℝ), (a.1.2 : ℝ)) - fL uPt) * (gL ((b.1.1 : ℝ), (b.1.2 : ℝ)) - gL uPt) -
           (gL ((a.1.1 : ℝ), (a.1.2 : ℝ)) - gL uPt) *
             (fL ((b.1.1 : ℝ), (b.1.2 : ℝ)) - fL uPt)) : ℝ) : ℂ)‖ ≤
      M_uv * Real.exp (-r₁ * latDist a.1 u.1) * Real.exp (-r₁ * latDist b.1 a.1) := fun a b ↦ by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpt := comm_pt_cube_bound f g hR₀ hf_asymp hg_asymp hL
      (aPt := ((a.1.1 : ℝ), (a.1.2 : ℝ))) (bPt := ((b.1.1 : ℝ), (b.1.2 : ℝ))) hu32
    have hda : |((a.1.1 : ℝ) - uPt.1)| + |((a.1.2 : ℝ) - uPt.2)| = latDist u.1 a.1 := by
      dsimp only [uPt]; rw [latDist_def, abs_sub_comm (u.1.1 : ℝ), abs_sub_comm (u.1.2 : ℝ)]
    have hdb : |((b.1.1 : ℝ) - uPt.1)| + |((b.1.2 : ℝ) - uPt.2)| = latDist u.1 b.1 := by
      dsimp only [uPt]; rw [latDist_def, abs_sub_comm (u.1.1 : ℝ), abs_sub_comm (u.1.2 : ℝ)]
    rw [hda, hdb] at hpt
    have h1 := P.decay u a; have h2 := P.decay a b; have h3 := P.decay b v
    have htri1 := latDist_triangle u.1 a.1 b.1
    have htri2 := latDist_triangle u.1 b.1 v.1
    have hsum_d : latDist u.1 a.1 + latDist u.1 b.1 ≤ 2 * (latDist u.1 a.1 + latDist a.1 b.1) := by
      linarith [latDist_nonneg u.1 a.1, latDist_nonneg a.1 b.1]
    have hd_nn : 0 ≤ latDist u.1 a.1 + latDist u.1 b.1 :=
      add_nonneg (latDist_nonneg _ _) (latDist_nonneg _ _)
    have hcube_d : (latDist u.1 a.1 + latDist u.1 b.1) ^ 3 ≤
        8 * (latDist u.1 a.1 + latDist a.1 b.1) ^ 3 :=
      (pow_le_pow_left₀ hd_nn hsum_d 3).trans_eq (by ring)
    have habs := cube_mul_exp_neg_le
      (add_nonneg (latDist_nonneg u.1 a.1) (latDist_nonneg a.1 b.1)) hr₁
    have hexp_split :
        Real.exp (-latDist u.1 a.1 / P.corrLength) * Real.exp (-latDist a.1 b.1 / P.corrLength) *
          Real.exp (-latDist b.1 v.1 / P.corrLength) ≤
        Real.exp (-r₁ * latDist u.1 v.1) *
          Real.exp (-r₁ * (latDist u.1 a.1 + latDist a.1 b.1)) *
          Real.exp (-r₁ * latDist a.1 u.1) * Real.exp (-r₁ * latDist b.1 a.1) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [latDist_comm a.1 u.1, latDist_comm b.1 a.1,
        show -latDist u.1 a.1 / P.corrLength + -latDist a.1 b.1 / P.corrLength +
          -latDist b.1 v.1 / P.corrLength =
          -(4 * r₁) * (latDist u.1 a.1 + latDist a.1 b.1 + latDist b.1 v.1) by
          dsimp only [r₁]; ring]
      nlinarith [latDist_nonneg u.1 a.1, latDist_nonneg a.1 b.1, latDist_nonneg b.1 v.1]
    calc ‖⟪siteBasis u, P.op (siteBasis a)⟫_ℂ‖ * ‖⟪siteBasis a, P.op (siteBasis b)⟫_ℂ‖ *
          ‖⟪siteBasis b, P.op (siteBasis v)⟫_ℂ‖ *
          |(fL ((a.1.1 : ℝ), (a.1.2 : ℝ)) - fL uPt) * (gL ((b.1.1 : ℝ), (b.1.2 : ℝ)) - gL uPt) -
           (gL ((a.1.1 : ℝ), (a.1.2 : ℝ)) - gL uPt) * (fL ((b.1.1 : ℝ), (b.1.2 : ℝ)) - fL uPt)|
        ≤ (P.decayConst * Real.exp (-latDist u.1 a.1 / P.corrLength)) *
          (P.decayConst * Real.exp (-latDist a.1 b.1 / P.corrLength)) *
          (P.decayConst * Real.exp (-latDist b.1 v.1 / P.corrLength)) *
          (K_all * (latDist u.1 a.1 + latDist u.1 b.1) ^ 3 / euclidRad uPt ^ 3) := by gcongr
      _ = P.decayConst ^ 3 * K_all / euclidRad uPt ^ 3 *
          (Real.exp (-latDist u.1 a.1 / P.corrLength) * Real.exp (-latDist a.1 b.1 / P.corrLength) *
            Real.exp (-latDist b.1 v.1 / P.corrLength)) *
          (latDist u.1 a.1 + latDist u.1 b.1) ^ 3 := by ring
      _ ≤ P.decayConst ^ 3 * K_all / euclidRad uPt ^ 3 *
          (Real.exp (-r₁ * latDist u.1 v.1) *
            Real.exp (-r₁ * (latDist u.1 a.1 + latDist a.1 b.1)) *
            Real.exp (-r₁ * latDist a.1 u.1) * Real.exp (-r₁ * latDist b.1 a.1)) *
          (8 * (latDist u.1 a.1 + latDist a.1 b.1) ^ 3) := by gcongr
      _ = P.decayConst ^ 3 * K_all * 8 / euclidRad uPt ^ 3 * Real.exp (-r₁ * latDist u.1 v.1) *
          ((latDist u.1 a.1 + latDist a.1 b.1) ^ 3 *
            Real.exp (-r₁ * (latDist u.1 a.1 + latDist a.1 b.1))) *
          Real.exp (-r₁ * latDist a.1 u.1) * Real.exp (-r₁ * latDist b.1 a.1) := by ring
      _ ≤ P.decayConst ^ 3 * K_all * 8 / euclidRad uPt ^ 3 * Real.exp (-r₁ * latDist u.1 v.1) *
          (3 / r₁) ^ 3 * Real.exp (-r₁ * latDist a.1 u.1) * Real.exp (-r₁ * latDist b.1 a.1) := by
          gcongr
      _ = M_uv * Real.exp (-r₁ * latDist a.1 u.1) * Real.exp (-r₁ * latDist b.1 a.1) := by
          dsimp only [M_uv]; ring
  have hinner_bd : ∀ a : LatticeSite σ,
      ‖∑' b : LatticeSite σ,
        ⟪siteBasis u, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
        ⟪siteBasis b, P.op (siteBasis v)⟫_ℂ *
        ((((fL ((a.1.1 : ℝ), (a.1.2 : ℝ)) - fL uPt) * (gL ((b.1.1 : ℝ), (b.1.2 : ℝ)) - gL uPt) -
           (gL ((a.1.1 : ℝ), (a.1.2 : ℝ)) - gL uPt) *
             (fL ((b.1.1 : ℝ), (b.1.2 : ℝ)) - fL uPt)) : ℝ) : ℂ)‖ ≤
      M_uv * Z * Real.exp (-r₁ * latDist a.1 u.1) := fun a ↦ by
    have hdom := (summable_exp_neg_latDist_site (σ := σ) hr₁ a).mul_left
      (M_uv * Real.exp (-r₁ * latDist a.1 u.1))
    have hsum_b := hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm a)
    refine (norm_tsum_le_tsum_norm hsum_b).trans ((hsum_b.tsum_le_tsum (hterm a) hdom).trans_eq ?_)
    rw [tsum_mul_left, tsum_exp_neg_latDist_eq]; dsimp only [Z]; ring
  have hdom_a := (summable_exp_neg_latDist_site (σ := σ) hr₁ u).mul_left (M_uv * Z)
  have hsum_a := hdom_a.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hinner_bd
  have htsum : ‖∑' a : LatticeSite σ, ∑' b : LatticeSite σ,
      ⟪siteBasis u, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
      ⟪siteBasis b, P.op (siteBasis v)⟫_ℂ *
      ((((fL ((a.1.1 : ℝ), (a.1.2 : ℝ)) - fL uPt) * (gL ((b.1.1 : ℝ), (b.1.2 : ℝ)) - gL uPt) -
         (gL ((a.1.1 : ℝ), (a.1.2 : ℝ)) - gL uPt) *
           (fL ((b.1.1 : ℝ), (b.1.2 : ℝ)) - fL uPt)) : ℝ) : ℂ)‖ ≤ M_uv * Z ^ 2 := by
    refine (norm_tsum_le_tsum_norm hsum_a).trans
      ((hsum_a.tsum_le_tsum hinner_bd hdom_a).trans_eq ?_)
    rw [tsum_mul_left, tsum_exp_neg_latDist_eq]; dsimp only [Z]; ring
  have hinv_cube : 1 / euclidRad uPt ^ 3 ≤ 27 / (1 + latNorm u.1) ^ 3 := by
    have hl1_pos : 0 < 1 + latNorm u.1 := by linarith [latNorm_nonneg u.1]
    have hrad_l1 : 1 + latNorm u.1 ≤ 3 * euclidRad uPt := by
      rw [latNorm_def]; linarith [l1_le_two_euclidRad uPt]
    rw [div_le_div_iff₀ (pow_pos hu_pos 3) (pow_pos hl1_pos 3)]
    linarith [pow_le_pow_left₀ hl1_pos.le hrad_l1 3,
      show (3 * euclidRad uPt) ^ 3 = 27 * euclidRad uPt ^ 3 by ring]
  refine htsum.trans ?_
  calc M_uv * Z ^ 2
      = (P.decayConst ^ 3 * K_all * 8 * (3 / r₁) ^ 3 * Z ^ 2 * Real.exp (-r₁ * latDist u.1 v.1)) *
          (1 / euclidRad uPt ^ 3) := by dsimp only [M_uv]; ring
    _ ≤ (P.decayConst ^ 3 * K_all * 8 * (3 / r₁) ^ 3 * Z ^ 2 * Real.exp (-r₁ * latDist u.1 v.1)) *
          (27 / (1 + latNorm u.1) ^ 3) := mul_le_mul_of_nonneg_left hinv_cube (by positivity)
    _ = C_tot / (1 + latNorm u.1) ^ 3 * Real.exp (-r₁ * latDist u.1 v.1) := by
        dsimp only [C_tot]; ring

end ExteriorDecay

end Papers.arxiv_2211_04510
