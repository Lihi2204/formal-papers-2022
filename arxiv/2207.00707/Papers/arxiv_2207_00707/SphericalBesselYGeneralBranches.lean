module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David R. Stoutemyer, "Inverse spherical
   Bessel functions generalize Lambert W and solve similar equations containing trigonometric or
   hyperbolic subexpressions or their inverses", arXiv:2207.00707 (v1),
   https://arxiv.org/abs/2207.00707. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00707.SphericalBesselYBranches

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# General-Order Infsupum Abscissas and Canonical Proposition 1 Branches for `y_n(x)`

General-`n` construction of the canonical infsupum abscissas `ynInfsupumAbscissa n m` (`m : ℤ`)
and maximally monotonic branch intervals `ynBranchInterval n b` (`b : ℤ`) for the real spherical
Bessel functions `y_n(x)` of all orders `n : ℕ` (Section 2 and Proposition 1 of
`arXiv:2207.00707v1`):

1. **Analytic numerator functions and isolated critical points**: `yNumFun n x` and
   `yDerivNumFun n x` satisfy `yNumFun n x = x ^ (n + 1) * y_n(x)` and
   `yDerivNumFun n x = x ^ (n + 2) * y_n'(x)` for `x ≠ 0`, with `yDerivNumFun n 0 > 0`, and are
   real-analytic everywhere on `ℝ`, yielding finiteness of critical points on compact sets and
   positivity of `y_n'(x)` just above `0`.
2. **Positive local extrema `ynPosExtremaSet n` and `ynExtremaPos n`**: unboundedness via
   large-`x` oscillations, strictly increasing enumeration `ynExtremaPos n : ℕ → ℝ`, verification
   that `ynExtremaPos n 0` is the least positive local maximum (Section 2, bullet 3), and exact
   coincidence `ynExtremaPos 0 k = y0ExtremaPos k` at `n = 0`.
3. **Signed abscissas `ynInfsupumAbscissa` and canonical Proposition 1 partition**: pairwise
   disjoint covering of `ℝ \ {0}` by `ynBranchInterval n b`, strict monotonicity or antitonicity
   on every branch via the general no-interior-extrema lemma, parity- and pole-aware image
   characterizations on `b = 1`, `b = 0`, and finite non-pole branches, and unconditional
   instantiation of Proposition 1 (`prop1_canonical_solutions`, `prop1_unique_branch`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2207_00707

/-! ### Analytic numerator functions and finiteness of critical points -/

/-- Real analytic numerator function `x ↦ Im (hankelPolyFactor n (x : ℂ))` satisfying
`yNumFun n x = x ^ (n + 1) * y_n(x)` for `x ≠ 0`. -/
def yNumFun (n : ℕ) (x : ℝ) : ℝ :=
  (Complex.hankelPolyFactor n (x : ℂ)).im

/-- Definitional unfolding of `yNumFun`. -/
theorem yNumFun_def (n : ℕ) (x : ℝ) :
    yNumFun n x = (Complex.hankelPolyFactor n (x : ℂ)).im := by
  unfold yNumFun
  rfl

/-- For `x ≠ 0`, `yNumFun n x = x ^ (n + 1) * y_n(x)`. -/
theorem yNumFun_eq_pow_mul (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    yNumFun n x = x ^ (n + 1) * realSphericalBesselY n x := by
  have hzx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hh := congr_arg Complex.im (Complex.mul_pow_sphericalHankel1_eq_hankelPolyFactor n hzx)
  rw [← Complex.ofReal_pow] at hh
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add,
    Complex.sphericalHankel1_def, Complex.add_im, Complex.I_re, Complex.I_im, one_mul,
    Complex.sphericalBesselJ_ofReal_im_eq_zero] at hh
  rw [yNumFun_def, realSphericalBesselY_def]
  exact hh.symm

/-- Value at `0`: `yNumFun n 0 = -(2n - 1)!!`. -/
theorem yNumFun_zero (n : ℕ) :
    yNumFun n 0 = -(Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  rw [yNumFun_def, Complex.ofReal_zero, Complex.hankelPolyFactor_zero]
  simp

private lemma analyticAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun t : ℝ ↦ ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | insert a s ha ih =>
      have hsum : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
          f a + fun t : ℝ ↦ ∑ i ∈ s, f i t := by
        ext t
        exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticAt_const_mul_fun {c : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun t : ℝ ↦ c * f t) x :=
  analyticAt_const.mul hf

/-- `yNumFun n` is real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_yNumFun (n : ℕ) : AnalyticOnNhd ℝ (yNumFun n) univ := by
  let A : ℂ := (-Complex.I) ^ (n + 1)
  let c : ℕ → ℂ := fun m ↦ ((Complex.hankelCoeff n m : ℂ) / (2 : ℂ) ^ m) * Complex.I ^ m
  have hexp : ∀ x : ℝ,
      yNumFun n x =
        (A.re * Real.cos x - A.im * Real.sin x) *
          (∑ m ∈ Finset.range (n + 1), (c m).im * x ^ (n - m)) +
        (A.im * Real.cos x + A.re * Real.sin x) *
          (∑ m ∈ Finset.range (n + 1), (c m).re * x ^ (n - m)) := by
    intro x
    rw [yNumFun_def, Complex.hankelPolyFactor_def]
    have hcos_sin : Complex.exp (Complex.I * (x : ℂ)) =
        (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    let B : ℂ := A * ((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I)
    let S : ℂ := ∑ m ∈ Finset.range (n + 1), c m * ((x ^ (n - m) : ℝ) : ℂ)
    have hBS : (-Complex.I) ^ (n + 1) * Complex.exp (Complex.I * (x : ℂ)) *
        ∑ m ∈ Finset.range (n + 1),
          ((Complex.hankelCoeff n m : ℂ) / (2 : ℂ) ^ m) * Complex.I ^ m * (x : ℂ) ^ (n - m) =
        B * S := by
      dsimp only [A, B, S, c]
      rw [hcos_sin]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Complex.ofReal_pow]
    have hBre : B.re = A.re * Real.cos x - A.im * Real.sin x := by
      dsimp only [B]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hBim : B.im = A.im * Real.cos x + A.re * Real.sin x := by
      dsimp only [B]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hSre : S.re = ∑ m ∈ Finset.range (n + 1), (c m).re * x ^ (n - m) := by
      dsimp only [S]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hSim : S.im = ∑ m ∈ Finset.range (n + 1), (c m).im * x ^ (n - m) := by
      dsimp only [S]
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [hBS, Complex.mul_im, hBre, hBim, hSre, hSim]
  intro x _
  have hfun : yNumFun n = fun t : ℝ ↦
      (A.re * Real.cos t - A.im * Real.sin t) *
        (∑ m ∈ Finset.range (n + 1), (c m).im * t ^ (n - m)) +
      (A.im * Real.cos t + A.re * Real.sin t) *
        (∑ m ∈ Finset.range (n + 1), (c m).re * t ^ (n - m)) :=
    funext hexp
  rw [hfun]
  have h1 : AnalyticAt ℝ (fun t : ℝ ↦ A.re * Real.cos t - A.im * Real.sin t) x :=
    (analyticAt_const_mul_fun Real.analyticAt_cos).sub
      (analyticAt_const_mul_fun Real.analyticAt_sin)
  have h2 : AnalyticAt ℝ (fun t : ℝ ↦ ∑ m ∈ Finset.range (n + 1), (c m).im * t ^ (n - m)) x :=
    analyticAt_finset_sum _ _ x fun m _ ↦ analyticAt_const_mul_fun (analyticAt_id.pow (n - m))
  have h3 : AnalyticAt ℝ (fun t : ℝ ↦ A.im * Real.cos t + A.re * Real.sin t) x :=
    (analyticAt_const_mul_fun Real.analyticAt_cos).add
      (analyticAt_const_mul_fun Real.analyticAt_sin)
  have h4 : AnalyticAt ℝ (fun t : ℝ ↦ ∑ m ∈ Finset.range (n + 1), (c m).re * t ^ (n - m)) x :=
    analyticAt_finset_sum _ _ x fun m _ ↦ analyticAt_const_mul_fun (analyticAt_id.pow (n - m))
  exact (h1.mul h2).add (h3.mul h4)

/-- Real analytic derivative numerator `yDerivNumFun n x = n * yNumFun n x - yNumFun (n + 1) x`
satisfying `yDerivNumFun n x = x ^ (n + 2) * y_n'(x)` for `x ≠ 0`. -/
def yDerivNumFun (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * yNumFun n x - yNumFun (n + 1) x

/-- Definitional unfolding of `yDerivNumFun`. -/
theorem yDerivNumFun_def (n : ℕ) (x : ℝ) :
    yDerivNumFun n x = (n : ℝ) * yNumFun n x - yNumFun (n + 1) x := by
  unfold yDerivNumFun
  rfl

/-- For `x ≠ 0`, `yDerivNumFun n x = x ^ (n + 2) * deriv (realSphericalBesselY n) x`. -/
theorem yDerivNumFun_eq_pow_mul_deriv (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    yDerivNumFun n x = x ^ (n + 2) * deriv (realSphericalBesselY n) x := by
  rw [yDerivNumFun_def, yNumFun_eq_pow_mul n hx, yNumFun_eq_pow_mul (n + 1) hx,
    deriv_realSphericalBesselY n hx]
  field_simp [hx]
  ring

/-- Value at `0`: `yDerivNumFun n 0 = (n + 1) * (2n - 1)!!`. -/
theorem yDerivNumFun_zero (n : ℕ) :
    yDerivNumFun n 0 = ((n + 1 : ℕ) : ℝ) * (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  rw [yDerivNumFun_def, yNumFun_zero, yNumFun_zero]
  rcases n with _ | m
  · simp
  · have h1 : 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 := by omega
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two]
    push_cast
    ring

/-- Strict positivity at the origin: `0 < yDerivNumFun n 0`. -/
theorem yDerivNumFun_zero_pos (n : ℕ) : 0 < yDerivNumFun n 0 := by
  rw [yDerivNumFun_zero]
  exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n))
    (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))

/-- `yDerivNumFun n` is real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_yDerivNumFun (n : ℕ) : AnalyticOnNhd ℝ (yDerivNumFun n) univ := by
  intro x hx
  have hfun : yDerivNumFun n = fun t : ℝ ↦ (n : ℝ) * yNumFun n t - yNumFun (n + 1) t :=
    funext (yDerivNumFun_def n)
  rw [hfun]
  exact (analyticAt_const_mul_fun (analyticOnNhd_yNumFun n x hx)).sub
    (analyticOnNhd_yNumFun (n + 1) x hx)

/-- `yDerivNumFun n` has only finitely many zeros in every compact interval `[a, b]`. -/
theorem finite_yDerivNumFun_eq_zero_Icc (n : ℕ) (a b : ℝ) :
    {x ∈ Icc a b | yDerivNumFun n x = 0}.Finite := by
  by_contra hinf
  have hinf' : {x ∈ Icc a b | yDerivNumFun n x = 0}.Infinite := hinf
  obtain ⟨z₀, _, hz₀⟩ := hinf'.exists_accPt_of_subset_isCompact isCompact_Icc fun _ hx ↦ hx.1
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, yDerivNumFun n z = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hz₀).mono fun _ hz ↦ hz.2
  have heq0 := (analyticOnNhd_yDerivNumFun n).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z₀) hfreq
  have h0 : yDerivNumFun n 0 = 0 := heq0 (mem_univ (0 : ℝ))
  linarith [yDerivNumFun_zero_pos n]

/-- Just above `0`, `y_n'(x) > 0` on `(0, δ)` for some `δ > 0`. -/
theorem exists_pos_deriv_pos_on_Ioo (n : ℕ) :
    ∃ δ > 0, ∀ x ∈ Ioo (0 : ℝ) δ, 0 < deriv (realSphericalBesselY n) x := by
  have hcont : ContinuousAt (yDerivNumFun n) 0 :=
    (analyticOnNhd_yDerivNumFun n 0 (mem_univ 0)).continuousAt
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < yDerivNumFun n x :=
    hcont.tendsto.eventually (eventually_gt_nhds (yDerivNumFun_zero_pos n))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hball : x ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2
  have hnum_pos : 0 < yDerivNumFun n x := hδ hball
  rw [yDerivNumFun_eq_pow_mul_deriv n hx.1.ne'] at hnum_pos
  exact pos_of_mul_pos_right hnum_pos (pow_pos hx.1 (n + 2)).le

/-! ### Positive local extrema and enumeration `ynExtremaPos` -/

/-- Set of positive strict/non-strict local extremum abscissas of `realSphericalBesselY n`. -/
def ynPosExtremaSet (n : ℕ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ (IsLocalMax (realSphericalBesselY n) x ∨ IsLocalMin (realSphericalBesselY n) x)}

/-- Definitional unfolding of `ynPosExtremaSet`. -/
theorem ynPosExtremaSet_def (n : ℕ) :
    ynPosExtremaSet n =
      {x : ℝ | 0 < x ∧
        (IsLocalMax (realSphericalBesselY n) x ∨ IsLocalMin (realSphericalBesselY n) x)} := by
  unfold ynPosExtremaSet
  rfl

/-- Every positive local extremum of `y_n` is a zero of `yDerivNumFun n`. -/
theorem ynPosExtremaSet_subset_yDerivNumFun_zero (n : ℕ) :
    ynPosExtremaSet n ⊆ {x : ℝ | 0 < x ∧ yDerivNumFun n x = 0} := by
  intro x hx
  rw [ynPosExtremaSet_def] at hx
  refine ⟨hx.1, ?_⟩
  rw [yDerivNumFun_eq_pow_mul_deriv n hx.1.ne']
  have hderiv : deriv (realSphericalBesselY n) x = 0 :=
    hx.2.elim IsLocalMax.deriv_eq_zero IsLocalMin.deriv_eq_zero
  rw [hderiv, mul_zero]

/-- For every `R : ℝ`, `ynPosExtremaSet n ∩ Iic R` is finite. -/
theorem finite_ynPosExtremaSet_inter_Iic (n : ℕ) (R : ℝ) :
    (ynPosExtremaSet n ∩ Iic R).Finite := by
  refine (finite_yDerivNumFun_eq_zero_Icc n 0 R).subset fun x hx ↦ ?_
  have hsub := ynPosExtremaSet_subset_yDerivNumFun_zero n hx.1
  exact ⟨⟨hsub.1.le, hx.2⟩, hsub.2⟩

private lemma continuousOn_yn_of_pos {n : ℕ} {s : Set ℝ} (hs : ∀ t ∈ s, 0 < t) :
    ContinuousOn (realSphericalBesselY n) s := fun t ht ↦
  (hasDerivAt_realSphericalBesselY n (hs t ht).ne').continuousAt.continuousWithinAt

private lemma exists_isLocalMax_of_neg_pos_neg {n : ℕ} {R a b c : ℝ}
    (hRa : R < a) (hapos : 0 < a) (hab : a < b) (hbc : b < c)
    (ha : realSphericalBesselY n a < 0) (hb : 0 < realSphericalBesselY n b)
    (hc : realSphericalBesselY n c < 0) :
    ∃ x > R, x ∈ ynPosExtremaSet n := by
  have hcont : ContinuousOn (realSphericalBesselY n) (Icc a c) :=
    continuousOn_yn_of_pos fun _ ht ↦ lt_of_lt_of_le hapos ht.1
  obtain ⟨x, hx_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨b, ⟨hab.le, hbc.le⟩⟩ hcont
  have hx_ge : realSphericalBesselY n b ≤ realSphericalBesselY n x :=
    hx_max ⟨hab.le, hbc.le⟩
  have hx_Ioo : x ∈ Ioo a c :=
    ⟨lt_of_le_of_ne hx_mem.1 fun h ↦ by rw [← h] at hx_ge; linarith,
     lt_of_le_of_ne hx_mem.2 fun h ↦ by rw [h] at hx_ge; linarith⟩
  refine ⟨x, lt_trans hRa hx_Ioo.1, ?_⟩
  rw [ynPosExtremaSet_def]
  exact ⟨lt_trans hapos hx_Ioo.1, Or.inl (hx_max.isLocalMax (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2))⟩

/-- `ynPosExtremaSet n` is unbounded above for every `n : ℕ`. -/
theorem exists_mem_ynPosExtremaSet_gt (n : ℕ) (R : ℝ) :
    ∃ x > R, x ∈ ynPosExtremaSet n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp (tendsto_mul_realSphericalBesselY_even_sub_cos m)
      (1 / 2) (by norm_num)
    let M : ℝ := max R (max B 1)
    let k : ℕ := Nat.ceil (M / (2 * Real.pi)) + 1
    let a : ℝ := (2 * (k : ℝ) + if Even (m + 1) then 1 else 0) * Real.pi
    let b : ℝ := a + Real.pi
    let c : ℝ := a + 2 * Real.pi
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have hM_lt_a : M < a := by
      have hceil : M / (2 * Real.pi) ≤ ((k - 1 : ℕ) : ℝ) := by
        simpa [k] using Nat.le_ceil (M / (2 * Real.pi))
      have hmul := (div_le_iff₀ hpi2).mp hceil
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have hkpos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
        rw [Nat.cast_sub hkpos, Nat.cast_one]
      rw [hk1] at hmul
      dsimp only [a]
      split_ifs <;> linarith [Real.pi_pos]
    have hRa : R < a := lt_of_le_of_lt (le_max_left _ _) hM_lt_a
    have hBa : B ≤ a := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hM_lt_a.le
    have hapos : 0 < a := lt_of_lt_of_le (by positivity)
      ((le_max_right B 1 |>.trans (le_max_right R _)).trans hM_lt_a.le)
    have hcos_a : (-1 : ℝ) ^ (m + 1) * Real.cos a = -1 := by
      dsimp only [a]
      split_ifs with he
      · have hpi : (2 * (k : ℝ) + 1) * Real.pi = (k : ℕ) * (2 * Real.pi) + Real.pi := by ring
        rw [he.neg_one_pow, one_mul, hpi, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
      · have hpi : (2 * (k : ℝ) + 0) * Real.pi = (k : ℕ) * (2 * Real.pi) := by ring
        rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, hpi, Real.cos_nat_mul_two_pi]; ring
    have hcos_b : (-1 : ℝ) ^ (m + 1) * Real.cos b = 1 := by
      dsimp only [b]; rw [Real.cos_add_pi]; linarith
    have hcos_c : (-1 : ℝ) ^ (m + 1) * Real.cos c = -1 := by
      have hc : c = b + Real.pi := by dsimp only [b, c]; ring
      rw [hc, Real.cos_add_pi]; linarith
    have h1 := hB a hBa
    have h2 := hB b (by linarith [Real.pi_pos])
    have h3 := hB c (by linarith [Real.pi_pos])
    rw [Real.dist_eq, sub_zero, abs_lt, hcos_a] at h1
    rw [Real.dist_eq, sub_zero, abs_lt, hcos_b] at h2
    rw [Real.dist_eq, sub_zero, abs_lt, hcos_c] at h3
    have hab : a < b := by dsimp only [b]; linarith [Real.pi_pos]
    have hbc : b < c := by dsimp only [b, c]; linarith [Real.pi_pos]
    have hbpos : 0 < b := hapos.trans hab
    have hcpos : 0 < c := hbpos.trans hbc
    have ha_neg : realSphericalBesselY (2 * m) a < 0 :=
      neg_of_mul_neg_right (show a * realSphericalBesselY (2 * m) a < 0 by linarith [h1.2])
        hapos.le
    have hb_pos : 0 < realSphericalBesselY (2 * m) b :=
      pos_of_mul_pos_right (show 0 < b * realSphericalBesselY (2 * m) b by linarith [h2.1])
        hbpos.le
    have hc_neg : realSphericalBesselY (2 * m) c < 0 :=
      neg_of_mul_neg_right (show c * realSphericalBesselY (2 * m) c < 0 by linarith [h3.2])
        hcpos.le
    exact exists_isLocalMax_of_neg_pos_neg hRa hapos hab hbc ha_neg hb_pos hc_neg
  · obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp (tendsto_mul_realSphericalBesselY_odd_sub_sin m)
      (1 / 2) (by norm_num)
    let M : ℝ := max R (max B 1)
    let k : ℕ := Nat.ceil (M / (2 * Real.pi)) + 1
    let a : ℝ := (2 * (k : ℝ) + if Even (m + 1) then 3 / 2 else 1 / 2) * Real.pi
    let b : ℝ := a + Real.pi
    let c : ℝ := a + 2 * Real.pi
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have hM_lt_a : M < a := by
      have hceil : M / (2 * Real.pi) ≤ ((k - 1 : ℕ) : ℝ) := by
        simpa [k] using Nat.le_ceil (M / (2 * Real.pi))
      have hmul := (div_le_iff₀ hpi2).mp hceil
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have hkpos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
        rw [Nat.cast_sub hkpos, Nat.cast_one]
      rw [hk1] at hmul
      dsimp only [a]
      split_ifs <;> linarith [Real.pi_pos]
    have hRa : R < a := lt_of_le_of_lt (le_max_left _ _) hM_lt_a
    have hBa : B ≤ a := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hM_lt_a.le
    have hapos : 0 < a := lt_of_lt_of_le (by positivity)
      ((le_max_right B 1 |>.trans (le_max_right R _)).trans hM_lt_a.le)
    have hsin_a : (-1 : ℝ) ^ (m + 1) * Real.sin a = -1 := by
      dsimp only [a]
      split_ifs with he
      · have hpi : (2 * (k : ℝ) + 3 / 2) * Real.pi =
            (Real.pi / 2 + (k : ℕ) * (2 * Real.pi)) + Real.pi := by ring
        rw [he.neg_one_pow, one_mul, hpi, Real.sin_add_pi, Real.sin_add_nat_mul_two_pi,
          Real.sin_pi_div_two]
      · have hpi : (2 * (k : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + (k : ℕ) * (2 * Real.pi) := by
          ring
        rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, hpi, Real.sin_add_nat_mul_two_pi,
          Real.sin_pi_div_two]; ring
    have hsin_b : (-1 : ℝ) ^ (m + 1) * Real.sin b = 1 := by
      dsimp only [b]; rw [Real.sin_add_pi]; linarith
    have hsin_c : (-1 : ℝ) ^ (m + 1) * Real.sin c = -1 := by
      have hc : c = b + Real.pi := by dsimp only [b, c]; ring
      rw [hc, Real.sin_add_pi]; linarith
    have h1 := hB a hBa
    have h2 := hB b (by linarith [Real.pi_pos])
    have h3 := hB c (by linarith [Real.pi_pos])
    rw [Real.dist_eq, sub_zero, abs_lt, hsin_a] at h1
    rw [Real.dist_eq, sub_zero, abs_lt, hsin_b] at h2
    rw [Real.dist_eq, sub_zero, abs_lt, hsin_c] at h3
    have hab : a < b := by dsimp only [b]; linarith [Real.pi_pos]
    have hbc : b < c := by dsimp only [b, c]; linarith [Real.pi_pos]
    have hbpos : 0 < b := hapos.trans hab
    have hcpos : 0 < c := hbpos.trans hbc
    have ha_neg : realSphericalBesselY (2 * m + 1) a < 0 :=
      neg_of_mul_neg_right (show a * realSphericalBesselY (2 * m + 1) a < 0 by linarith [h1.2])
        hapos.le
    have hb_pos : 0 < realSphericalBesselY (2 * m + 1) b :=
      pos_of_mul_pos_right (show 0 < b * realSphericalBesselY (2 * m + 1) b by linarith [h2.1])
        hbpos.le
    have hc_neg : realSphericalBesselY (2 * m + 1) c < 0 :=
      neg_of_mul_neg_right (show c * realSphericalBesselY (2 * m + 1) c < 0 by linarith [h3.2])
        hcpos.le
    exact exists_isLocalMax_of_neg_pos_neg hRa hapos hab hbc ha_neg hb_pos hc_neg

private noncomputable def nextPosExtremum (n : ℕ) (t : ℝ) : ℝ :=
  let h := exists_mem_ynPosExtremaSet_gt n t
  let x₀ := Classical.choose h
  let S : Set ℝ := ynPosExtremaSet n ∩ Ioc t x₀
  have hfin : S.Finite := (finite_ynPosExtremaSet_inter_Iic n x₀).subset fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  have hne : S.Nonempty := ⟨x₀, (Classical.choose_spec h).2, (Classical.choose_spec h).1, le_rfl⟩
  hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)

private lemma nextPosExtremum_mem_and_gt (n : ℕ) (t : ℝ) :
    nextPosExtremum n t ∈ ynPosExtremaSet n ∧ t < nextPosExtremum n t := by
  classical
  set h := exists_mem_ynPosExtremaSet_gt n t
  set x₀ := Classical.choose h
  set S : Set ℝ := ynPosExtremaSet n ∩ Ioc t x₀
  have hfin : S.Finite := (finite_ynPosExtremaSet_inter_Iic n x₀).subset fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  have hne : S.Nonempty := ⟨x₀, (Classical.choose_spec h).2, (Classical.choose_spec h).1, le_rfl⟩
  have hmem : nextPosExtremum n t ∈ S :=
    hfin.mem_toFinset.mp (Finset.min'_mem hfin.toFinset (hfin.toFinset_nonempty.mpr hne))
  exact ⟨hmem.1, hmem.2.1⟩

private lemma nextPosExtremum_le {n : ℕ} {t y : ℝ}
    (hy : y ∈ ynPosExtremaSet n) (hgt : t < y) : nextPosExtremum n t ≤ y := by
  classical
  set h := exists_mem_ynPosExtremaSet_gt n t
  set x₀ := Classical.choose h
  set S : Set ℝ := ynPosExtremaSet n ∩ Ioc t x₀
  have hfin : S.Finite := (finite_ynPosExtremaSet_inter_Iic n x₀).subset fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  rcases le_or_gt y x₀ with hyx₀ | hx₀y
  · exact Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨hy, hgt, hyx₀⟩)
  · have hx₀_mem : x₀ ∈ S := ⟨(Classical.choose_spec h).2, (Classical.choose_spec h).1, le_rfl⟩
    exact (Finset.min'_le _ _ (hfin.mem_toFinset.mpr hx₀_mem)).trans hx₀y.le

private lemma nextPosExtremum_eq_sInf (n : ℕ) (t : ℝ) :
    sInf {x ∈ ynPosExtremaSet n | t < x} = nextPosExtremum n t :=
  IsLeast.csInf_eq ⟨⟨(nextPosExtremum_mem_and_gt n t).1, (nextPosExtremum_mem_and_gt n t).2⟩,
    fun _ hy ↦ nextPosExtremum_le hy.1 hy.2⟩

private lemma sInf_ynPosExtremaSet_eq_next (n : ℕ) :
    sInf (ynPosExtremaSet n) = nextPosExtremum n 0 := by
  have hset : {x ∈ ynPosExtremaSet n | 0 < x} = ynPosExtremaSet n := by
    ext x
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩
  rw [← hset, nextPosExtremum_eq_sInf]

/-- Strictly increasing enumeration `ynExtremaPos n : ℕ → ℝ` of all positive local extremum
abscissas of `realSphericalBesselY n`. -/
def ynExtremaPos (n : ℕ) : ℕ → ℝ
  | 0 => sInf (ynPosExtremaSet n)
  | k + 1 => sInf {x ∈ ynPosExtremaSet n | ynExtremaPos n k < x}

/-- Definitional unfolding of `ynExtremaPos` at `0`. -/
theorem ynExtremaPos_zero_def (n : ℕ) :
    ynExtremaPos n 0 = sInf (ynPosExtremaSet n) := by
  rw [ynExtremaPos]

/-- Definitional unfolding of `ynExtremaPos` at `k + 1`. -/
theorem ynExtremaPos_succ_def (n k : ℕ) :
    ynExtremaPos n (k + 1) = sInf {x ∈ ynPosExtremaSet n | ynExtremaPos n k < x} := by
  rw [ynExtremaPos]

/-- Definitional unfolding of `ynExtremaPos`. -/
theorem ynExtremaPos_def (n : ℕ) :
    ∀ k : ℕ, ynExtremaPos n k = match k with
      | 0 => sInf (ynPosExtremaSet n)
      | m + 1 => sInf {x ∈ ynPosExtremaSet n | ynExtremaPos n m < x}
  | 0 => ynExtremaPos_zero_def n
  | m + 1 => ynExtremaPos_succ_def n m

private lemma ynExtremaPos_zero_eq_next (n : ℕ) :
    ynExtremaPos n 0 = nextPosExtremum n 0 := by
  rw [ynExtremaPos_zero_def, sInf_ynPosExtremaSet_eq_next]

private lemma ynExtremaPos_succ_eq_next (n k : ℕ) :
    ynExtremaPos n (k + 1) = nextPosExtremum n (ynExtremaPos n k) := by
  rw [ynExtremaPos_succ_def, nextPosExtremum_eq_sInf]

/-- Every `ynExtremaPos n k` is a positive local extremum of `realSphericalBesselY n`. -/
theorem ynExtremaPos_mem (n k : ℕ) : ynExtremaPos n k ∈ ynPosExtremaSet n := by
  cases k with
  | zero =>
      rw [ynExtremaPos_zero_eq_next]
      exact (nextPosExtremum_mem_and_gt n 0).1
  | succ m =>
      rw [ynExtremaPos_succ_eq_next]
      exact (nextPosExtremum_mem_and_gt n (ynExtremaPos n m)).1

/-- Every `ynExtremaPos n k` is strictly positive. -/
theorem ynExtremaPos_pos (n k : ℕ) : 0 < ynExtremaPos n k :=
  (ynExtremaPos_mem n k).1

private lemma ynExtremaPos_lt_succ (n k : ℕ) : ynExtremaPos n k < ynExtremaPos n (k + 1) := by
  rw [ynExtremaPos_succ_eq_next]
  exact (nextPosExtremum_mem_and_gt n (ynExtremaPos n k)).2

/-- The enumeration `k ↦ ynExtremaPos n k` is strictly increasing. -/
theorem strictMono_ynExtremaPos (n : ℕ) : StrictMono (ynExtremaPos n) :=
  strictMono_nat_of_lt_succ (ynExtremaPos_lt_succ n)

private lemma ynExtremaPos_zero_le {n : ℕ} {x : ℝ} (hx : x ∈ ynPosExtremaSet n) :
    ynExtremaPos n 0 ≤ x := by
  rw [ynExtremaPos_zero_eq_next]
  exact nextPosExtremum_le hx hx.1

private lemma ynExtremaPos_succ_le {n k : ℕ} {x : ℝ} (hx : x ∈ ynPosExtremaSet n)
    (hgt : ynExtremaPos n k < x) : ynExtremaPos n (k + 1) ≤ x := by
  rw [ynExtremaPos_succ_eq_next]
  exact nextPosExtremum_le hx hgt

/-- `ynExtremaPos n k → +∞` as `k → +∞`. -/
theorem tendsto_ynExtremaPos_atTop (n : ℕ) : Tendsto (ynExtremaPos n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  have hex : ∃ k : ℕ, B < ynExtremaPos n k := by
    by_contra hle
    push Not at hle
    have hsub : range (ynExtremaPos n) ⊆ ynPosExtremaSet n ∩ Iic B := by
      rintro _ ⟨k, rfl⟩
      exact ⟨ynExtremaPos_mem n k, hle k⟩
    have hfin := (finite_ynPosExtremaSet_inter_Iic n B).subset hsub
    exact (Set.infinite_range_of_injective (strictMono_ynExtremaPos n).injective) hfin
  obtain ⟨K, hK⟩ := hex
  exact ⟨K, fun k hk ↦ (hK.le).trans ((strictMono_ynExtremaPos n).monotone hk)⟩

/-- Exact classification of positive local extrema:
`x ∈ ynPosExtremaSet n ↔ ∃ k : ℕ, x = ynExtremaPos n k`. -/
theorem mem_ynPosExtremaSet_iff (n : ℕ) {x : ℝ} :
    x ∈ ynPosExtremaSet n ↔ ∃ k : ℕ, x = ynExtremaPos n k := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ ynExtremaPos_mem n k⟩
  classical
  have hex : ∃ k : ℕ, x ≤ ynExtremaPos n k :=
    (tendsto_atTop.mp (tendsto_ynExtremaPos_atTop n) x).exists
  rcases hk : Nat.find hex with _ | m
  · have hk_spec : x ≤ ynExtremaPos n 0 := hk ▸ Nat.find_spec hex
    exact ⟨0, le_antisymm hk_spec (ynExtremaPos_zero_le hx)⟩
  · have hk_spec : x ≤ ynExtremaPos n (m + 1) := hk ▸ Nat.find_spec hex
    have hm_lt : ynExtremaPos n m < x := by
      have hnot := Nat.find_min hex (show m < Nat.find hex by omega)
      push Not at hnot
      exact hnot
    exact ⟨m + 1, le_antisymm hk_spec (ynExtremaPos_succ_le hx hm_lt)⟩

/-! ### General no-interior-extrema monotonicity and least positive local maximum -/

private lemma strictMonoOn_or_strictAntiOn_of_continuous_injOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hinj : Set.InjOn f (Icc a b)) :
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · left; intro x hx y hy hxy
    simp only [mem_Icc] at hx hy; linarith
  · have hne : f a ≠ f b := fun h ↦ hlt.ne (hinj (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) h)
    rcases lt_or_gt_of_ne hne with hinc | hdec
    · left
      intro x hx y hy hxy
      by_contra hle
      push Not at hle
      have hne_xy : f y ≠ f x := fun h ↦ hxy.ne' (hinj hy hx h)
      have hyx : f y < f x := lt_of_le_of_ne hle hne_xy
      rcases le_or_gt (f y) (f a) with hya | hay
      · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hy.2
          (hcont.mono (Icc_subset_Icc hy.1 le_rfl)) ⟨hya, hinc.le⟩
        have hz_in : z ∈ Icc a b := ⟨hx.1.trans (hxy.le.trans hz.1), hz.2⟩
        have haz : a < z := hx.1.trans_lt (hxy.trans_le hz.1)
        exact haz.ne (hinj (left_mem_Icc.mpr hab) hz_in hfz.symm)
      · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hx.1
          (hcont.mono (Icc_subset_Icc le_rfl hx.2)) ⟨hay.le, hyx.le⟩
        have hz_in : z ∈ Icc a b := ⟨hz.1, hz.2.trans (hxy.le.trans hy.2)⟩
        have hzy : z < y := hz.2.trans_lt hxy
        exact hzy.ne (hinj hz_in hy hfz)
    · right
      intro x hx y hy hxy
      by_contra hle
      push Not at hle
      have hne_xy : f x ≠ f y := fun h ↦ hxy.ne (hinj hx hy h)
      have hxy' : f x < f y := lt_of_le_of_ne hle hne_xy
      rcases le_or_gt (f a) (f y) with hay | hya
      · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hy.2
          (hcont.mono (Icc_subset_Icc hy.1 le_rfl)) ⟨hdec.le, hay⟩
        have hz_in : z ∈ Icc a b := ⟨hx.1.trans (hxy.le.trans hz.1), hz.2⟩
        have haz : a < z := hx.1.trans_lt (hxy.trans_le hz.1)
        exact haz.ne (hinj (left_mem_Icc.mpr hab) hz_in hfz.symm)
      · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hx.1
          (hcont.mono (Icc_subset_Icc le_rfl hx.2)) ⟨hxy'.le, hya.le⟩
        have hz_in : z ∈ Icc a b := ⟨hz.1, hz.2.trans (hxy.le.trans hy.2)⟩
        have hzy : z < y := hz.2.trans_lt hxy
        exact hzy.ne (hinj hz_in hy hfz)

/-- **General no-interior-extrema monotonicity lemma**: if `f` is continuous on `[a, b]`,
nonconstant on every nondegenerate subinterval `[u, v] ⊆ [a, b]`, and has neither a local
maximum nor a local minimum on `(a, b)`, then `f` is strictly increasing or strictly decreasing on
`[a, b]`. -/
theorem strictMonoOn_or_strictAntiOn_of_no_localExtr {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hnonconst : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → ∃ w ∈ Icc u v, f w ≠ f u)
    (hno_max : ∀ x ∈ Ioo a b, ¬IsLocalMax f x)
    (hno_min : ∀ x ∈ Ioo a b, ¬IsLocalMin f x) :
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  have hinj : Set.InjOn f (Icc a b) := by
    have hno_eq : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → f u ≠ f v := by
      intro u v hau huv hvb hfeq
      obtain ⟨w, hw, hfw⟩ := hnonconst u v hau huv hvb
      rcases lt_or_gt_of_ne hfw with hlt | hgt
      · obtain ⟨x, hx_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn ⟨w, hw⟩
          (hcont.mono (Icc_subset_Icc hau hvb))
        have hx_le : f x ≤ f w := hx_min hw
        have hx_Ioo : x ∈ Ioo u v :=
          ⟨lt_of_le_of_ne hx_mem.1 fun h ↦ by rw [← h] at hx_le; linarith,
           lt_of_le_of_ne hx_mem.2 fun h ↦ by rw [h, ← hfeq] at hx_le; linarith⟩
        exact hno_min x ⟨hau.trans_lt hx_Ioo.1, hx_Ioo.2.trans_le hvb⟩
          (hx_min.isLocalMin (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2))
      · obtain ⟨x, hx_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨w, hw⟩
          (hcont.mono (Icc_subset_Icc hau hvb))
        have hx_ge : f w ≤ f x := hx_max hw
        have hx_Ioo : x ∈ Ioo u v :=
          ⟨lt_of_le_of_ne hx_mem.1 fun h ↦ by rw [← h] at hx_ge; linarith,
           lt_of_le_of_ne hx_mem.2 fun h ↦ by rw [h, ← hfeq] at hx_ge; linarith⟩
        exact hno_max x ⟨hau.trans_lt hx_Ioo.1, hx_Ioo.2.trans_le hvb⟩
          (hx_max.isLocalMax (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2))
    intro u hu v hv hfeq
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact absurd hfeq (hno_eq u v hu.1 huv hv.2)
    · rfl
    · exact absurd hfeq.symm (hno_eq v u hv.1 hvu hu.2)
  exact strictMonoOn_or_strictAntiOn_of_continuous_injOn hab hcont hinj

private lemma realSphericalBesselY_nonconst_on_Icc (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ w ∈ Icc a b, realSphericalBesselY n w ≠ realSphericalBesselY n a := by
  by_contra hconst
  push Not at hconst
  have hsub : Ioo a b ⊆ {w ∈ Icc a b | yDerivNumFun n w = 0} := fun w hw ↦ by
    refine ⟨⟨hw.1.le, hw.2.le⟩, ?_⟩
    have hev : realSphericalBesselY n =ᶠ[𝓝 w] fun _ ↦ realSphericalBesselY n a :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds hw.1 hw.2) fun t ht ↦ hconst t ht
    have hdw : deriv (realSphericalBesselY n) w = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [yDerivNumFun_eq_pow_mul_deriv n (ha.trans hw.1).ne', hdw, mul_zero]
  exact Set.Ioo_infinite hab ((finite_yDerivNumFun_eq_zero_Icc n a b).subset hsub)

private lemma strictMonoOn_or_anti_yn_pos_Icc {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hno : ∀ x ∈ Ioo a b, x ∉ ynPosExtremaSet n) :
    StrictMonoOn (realSphericalBesselY n) (Icc a b) ∨
      StrictAntiOn (realSphericalBesselY n) (Icc a b) :=
  strictMonoOn_or_strictAntiOn_of_no_localExtr hab
    (continuousOn_yn_of_pos fun _ ht ↦ lt_of_lt_of_le ha ht.1)
    (fun _ _ hau huv _ ↦ realSphericalBesselY_nonconst_on_Icc n (ha.trans_le hau) huv)
    (fun x hx hmax ↦ hno x hx ⟨ha.trans hx.1, Or.inl hmax⟩)
    (fun x hx hmin ↦ hno x hx ⟨ha.trans hx.1, Or.inr hmin⟩)

/-- `y_n(x)` is strictly increasing on `(0, ynExtremaPos n 0]`. -/
theorem strictMonoOn_realSphericalBesselY_Ioc_zero_ynExtremaPos_zero (n : ℕ) :
    StrictMonoOn (realSphericalBesselY n) (Ioc 0 (ynExtremaPos n 0)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_deriv_pos_on_Ioo n
  set x₀ := ynExtremaPos n 0
  have hx₀_pos : 0 < x₀ := ynExtremaPos_pos n 0
  let u : ℝ := min (δ / 2) (x₀ / 2)
  have hu_pos : 0 < u := lt_min (half_pos hδ_pos) (half_pos hx₀_pos)
  have hu_lt_x₀ : u < x₀ := (min_le_right _ _).trans_lt (half_lt_self hx₀_pos)
  have hu_lt_δ : u < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  intro x hx y hy hxy
  let a : ℝ := min x (u / 2)
  have ha_pos : 0 < a := lt_min hx.1 (half_pos hu_pos)
  have ha_lt_u : a < u := (min_le_right _ _).trans_lt (half_lt_self hu_pos)
  have ha_le_x₀ : a ≤ x₀ := ha_lt_u.le.trans hu_lt_x₀.le
  have hmono_or_anti := strictMonoOn_or_anti_yn_pos_Icc ha_pos ha_le_x₀ fun z hz hmem ↦
    not_lt_of_ge (ynExtremaPos_zero_le hmem) hz.2
  have hau_lt : realSphericalBesselY n a < realSphericalBesselY n u := by
    have hsm : StrictMonoOn (realSphericalBesselY n) (Icc a u) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a u)
        (continuousOn_yn_of_pos fun _ ht ↦ lt_of_lt_of_le ha_pos ht.1) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      exact hδ t ⟨ha_pos.trans ht.1, ht.2.trans hu_lt_δ⟩
    exact hsm (left_mem_Icc.mpr ha_lt_u.le) (right_mem_Icc.mpr ha_lt_u.le) ha_lt_u
  have hmono : StrictMonoOn (realSphericalBesselY n) (Icc a x₀) :=
    hmono_or_anti.resolve_right fun hanti ↦ by
      have h := hanti (left_mem_Icc.mpr ha_le_x₀) ⟨ha_lt_u.le, hu_lt_x₀.le⟩ ha_lt_u
      linarith
  exact hmono ⟨min_le_left _ _, hx.2⟩ ⟨(min_le_left _ _).trans hxy.le, hy.2⟩ hxy

/-- `ynExtremaPos n 0` is a local maximum of `realSphericalBesselY n`. -/
theorem isLocalMax_ynExtremaPos_zero (n : ℕ) :
    IsLocalMax (realSphericalBesselY n) (ynExtremaPos n 0) := by
  rcases (ynExtremaPos_mem n 0).2 with hmax | hmin
  · exact hmax
  · exfalso
    obtain ⟨x, hx_lt, hx_mem⟩ :=
      ((hmin.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (ynExtremaPos_pos n 0))).exists
    have hlt := strictMonoOn_realSphericalBesselY_Ioc_zero_ynExtremaPos_zero n
      ⟨hx_mem.1, hx_mem.2.le⟩ ⟨ynExtremaPos_pos n 0, le_rfl⟩ hx_mem.2
    linarith

/-- Every positive local maximum of `realSphericalBesselY n` is at least `ynExtremaPos n 0`. -/
theorem ynExtremaPos_zero_le_of_isLocalMax (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hmax : IsLocalMax (realSphericalBesselY n) x) : ynExtremaPos n 0 ≤ x :=
  ynExtremaPos_zero_le ⟨hx, Or.inl hmax⟩

/-! ### Compatibility at order `n = 0` (`ynExtremaPos 0 k = y0ExtremaPos k`) -/

private lemma y0ExtremaPos_mem_ynPosExtremaSet (k : ℕ) :
    y0ExtremaPos k ∈ ynPosExtremaSet 0 := by
  set x₀ := y0ExtremaPos k
  have hx₀_pos : 0 < x₀ := y0ExtremaPos_pos k
  have hcrit0 : y0CritNum x₀ = 0 := y0CritNum_y0ExtremaPos k
  have hcos_ne : Real.cos x₀ ≠ 0 := by
    intro hcos
    rw [y0CritNum_def, hcos, add_zero, mul_eq_zero] at hcrit0
    have hsin : Real.sin x₀ = 0 := hcrit0.resolve_left hx₀_pos.ne'
    have h1 := Real.sin_sq_add_cos_sq x₀
    rw [hsin, hcos] at h1
    norm_num at h1
  have hd_ne : x₀ * Real.cos x₀ ≠ 0 := mul_ne_zero hx₀_pos.ne' hcos_ne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_y0CritNum x₀).tendsto_slope_zero (|x₀ * Real.cos x₀| / 2)
    (half_pos (abs_pos.mpr hd_ne))
  set r : ℝ := min δ x₀
  have hr_pos : 0 < r := lt_min hδ_pos hx₀_pos
  have hslope : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), x ≠ x₀ →
      (x₀ * Real.cos x₀ < 0 → 0 < y0CritNum x / (x - x₀) → False) ∧
      (0 < x₀ * Real.cos x₀ → y0CritNum x / (x - x₀) < 0 → False) := by
    intro x hx hxne
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, min_le_left δ x₀], by linarith [hx.2, min_le_left δ x₀]⟩
    have hsl := hδ (sub_ne_zero.mpr hxne) (by simpa [Real.dist_eq] using hdist)
    rw [Real.dist_eq, smul_eq_mul, add_sub_cancel, hcrit0, sub_zero, ← div_eq_inv_mul,
      abs_lt] at hsl
    refine ⟨fun hneg hpos ↦ ?_, fun hpos hneg ↦ ?_⟩
    · rw [abs_of_neg hneg] at hsl; linarith
    · rw [abs_of_pos hpos] at hsl; linarith
  have hx_pos_of_mem : ∀ t ∈ Icc (x₀ - r / 2) (x₀ + r / 2), 0 < t := fun t ht ↦ by
    linarith [ht.1, min_le_right δ x₀]
  have hcont_r : ContinuousOn (realSphericalBesselY 0) (Icc (x₀ - r / 2) (x₀ + r / 2)) :=
    continuousOn_yn_of_pos hx_pos_of_mem
  rw [ynPosExtremaSet_def]
  refine ⟨hx₀_pos, ?_⟩
  rcases lt_or_gt_of_ne hd_ne with hneg | hpos
  · left
    have hmono : MonotoneOn (realSphericalBesselY 0) (Icc (x₀ - r / 2) x₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont_r.mono (Icc_subset_Icc le_rfl (by linarith)))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hasDerivAt_realSphericalBesselY 0
            (hx_pos_of_mem t ⟨ht.1.le,
              ht.2.le.trans (by linarith)⟩).ne').differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_in : t ∈ Ioo (x₀ - r) (x₀ + r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsl_neg : y0CritNum t / (t - x₀) ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact (hslope t ht_in ht.2.ne).1 hneg hgt
      have hcrit_nn : 0 ≤ y0CritNum t := by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge hsl_neg (div_pos_of_neg_of_neg hlt (sub_neg.mpr ht.2))
      rw [deriv_realSphericalBesselY_zero
        (hx_pos_of_mem t ⟨ht.1.le, ht.2.le.trans (by linarith)⟩).ne', ← y0CritNum_def]
      exact div_nonneg hcrit_nn (sq_nonneg t)
    have hanti : AntitoneOn (realSphericalBesselY 0) (Icc x₀ (x₀ + r / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont_r.mono (Icc_subset_Icc (by linarith) le_rfl))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hasDerivAt_realSphericalBesselY 0
            (hx_pos_of_mem t ⟨(by linarith : x₀ - r / 2 ≤
              x₀).trans ht.1.le, ht.2.le⟩).ne').differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_in : t ∈ Ioo (x₀ - r) (x₀ + r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsl_neg : y0CritNum t / (t - x₀) ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact (hslope t ht_in ht.1.ne').1 hneg hgt
      have hcrit_np : y0CritNum t ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hsl_neg (div_pos hgt (sub_pos.mpr ht.1))
      rw [deriv_realSphericalBesselY_zero
        (hx_pos_of_mem t ⟨(by linarith : x₀ - r / 2 ≤ x₀).trans ht.1.le, ht.2.le⟩).ne',
        ← y0CritNum_def]
      exact div_nonpos_of_nonpos_of_nonneg hcrit_np (sq_nonneg t)
    refine Eventually.mono (Icc_mem_nhds (by linarith : x₀ - r / 2 < x₀)
      (by linarith : x₀ < x₀ + r / 2)) fun y hy ↦ ?_
    rcases le_total y x₀ with hyx₀ | hx₀y
    · exact hmono ⟨hy.1, hyx₀⟩ ⟨by linarith, le_rfl⟩ hyx₀
    · exact hanti ⟨le_rfl, by linarith⟩ ⟨hx₀y, hy.2⟩ hx₀y
  · right
    have hanti : AntitoneOn (realSphericalBesselY 0) (Icc (x₀ - r / 2) x₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont_r.mono (Icc_subset_Icc le_rfl (by linarith)))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hasDerivAt_realSphericalBesselY 0
            (hx_pos_of_mem t ⟨ht.1.le,
              ht.2.le.trans (by linarith)⟩).ne').differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_in : t ∈ Ioo (x₀ - r) (x₀ + r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsl_pos : 0 ≤ y0CritNum t / (t - x₀) := by
        by_contra hlt; push Not at hlt
        exact (hslope t ht_in ht.2.ne).2 hpos hlt
      have hcrit_np : y0CritNum t ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hsl_pos (div_neg_of_pos_of_neg hgt (sub_neg.mpr ht.2))
      rw [deriv_realSphericalBesselY_zero
        (hx_pos_of_mem t ⟨ht.1.le, ht.2.le.trans (by linarith)⟩).ne', ← y0CritNum_def]
      exact div_nonpos_of_nonpos_of_nonneg hcrit_np (sq_nonneg t)
    have hmono : MonotoneOn (realSphericalBesselY 0) (Icc x₀ (x₀ + r / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont_r.mono (Icc_subset_Icc (by linarith) le_rfl))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hasDerivAt_realSphericalBesselY 0
            (hx_pos_of_mem t ⟨(by linarith : x₀ - r / 2 ≤
              x₀).trans ht.1.le, ht.2.le⟩).ne').differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_in : t ∈ Ioo (x₀ - r) (x₀ + r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsl_pos : 0 ≤ y0CritNum t / (t - x₀) := by
        by_contra hlt; push Not at hlt
        exact (hslope t ht_in ht.1.ne').2 hpos hlt
      have hcrit_nn : 0 ≤ y0CritNum t := by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge hsl_pos (div_neg_of_neg_of_pos hlt (sub_pos.mpr ht.1))
      rw [deriv_realSphericalBesselY_zero
        (hx_pos_of_mem t ⟨(by linarith : x₀ - r / 2 ≤ x₀).trans ht.1.le, ht.2.le⟩).ne',
        ← y0CritNum_def]
      exact div_nonneg hcrit_nn (sq_nonneg t)
    refine Eventually.mono (Icc_mem_nhds (by linarith : x₀ - r / 2 < x₀)
      (by linarith : x₀ < x₀ + r / 2)) fun y hy ↦ ?_
    rcases le_total y x₀ with hyx₀ | hx₀y
    · exact hanti ⟨hy.1, hyx₀⟩ ⟨by linarith, le_rfl⟩ hyx₀
    · exact hmono ⟨le_rfl, by linarith⟩ ⟨hx₀y, hy.2⟩ hx₀y

/-- Compatibility at order `n = 0`: `ynExtremaPos 0 k = y0ExtremaPos k` for every `k : ℕ`. -/
theorem ynExtremaPos_zero_order : ∀ k : ℕ, ynExtremaPos 0 k = y0ExtremaPos k
  | 0 => by
      have h1 : ynExtremaPos 0 0 ≤ y0ExtremaPos 0 :=
        ynExtremaPos_zero_le (y0ExtremaPos_mem_ynPosExtremaSet 0)
      have hmem := ynExtremaPos_mem 0 0
      have hderiv : deriv (realSphericalBesselY 0) (ynExtremaPos 0 0) = 0 :=
        hmem.2.elim IsLocalMax.deriv_eq_zero IsLocalMin.deriv_eq_zero
      obtain ⟨j, hj⟩ :=
        (deriv_realSphericalBesselY_zero_eq_zero_iff (ynExtremaPos_pos 0 0)).mp hderiv
      have h2 : y0ExtremaPos 0 ≤ ynExtremaPos 0 0 := by
        rw [hj]
        exact strictMono_y0ExtremaPos.monotone (Nat.zero_le j)
      exact le_antisymm h1 h2
  | k + 1 => by
      have hk := ynExtremaPos_zero_order k
      have hlt : ynExtremaPos 0 k < y0ExtremaPos (k + 1) := by
        rw [hk]
        exact strictMono_y0ExtremaPos (Nat.lt_succ_self k)
      have h1 : ynExtremaPos 0 (k + 1) ≤ y0ExtremaPos (k + 1) :=
        ynExtremaPos_succ_le (y0ExtremaPos_mem_ynPosExtremaSet (k + 1)) hlt
      have hmem := ynExtremaPos_mem 0 (k + 1)
      have hderiv : deriv (realSphericalBesselY 0) (ynExtremaPos 0 (k + 1)) = 0 :=
        hmem.2.elim IsLocalMax.deriv_eq_zero IsLocalMin.deriv_eq_zero
      obtain ⟨j, hj⟩ :=
        (deriv_realSphericalBesselY_zero_eq_zero_iff (ynExtremaPos_pos 0 (k + 1))).mp hderiv
      have hjk : k < j := by
        have hsucc := ynExtremaPos_lt_succ 0 k
        rw [hk, hj] at hsucc
        exact strictMono_y0ExtremaPos.lt_iff_lt.mp hsucc
      have h2 : y0ExtremaPos (k + 1) ≤ ynExtremaPos 0 (k + 1) := by
        rw [hj]
        exact strictMono_y0ExtremaPos.monotone hjk
      exact le_antisymm h1 h2

/-! ### Signed infsupum abscissas `x_{n,m}` and Bullet 3 least local maximum -/

/-- Signed infsupum abscissas `x_{n,m}` (`m : ℤ`) of `realSphericalBesselY n`: `0` at `0`,
`ynExtremaPos n (m.toNat - 1)` for `m > 0`, and `-ynExtremaPos n ((-m).toNat - 1)` for `m < 0`. -/
def ynInfsupumAbscissa (n : ℕ) (m : ℤ) : ℝ :=
  if m = 0 then 0 else if 0 < m then ynExtremaPos n (m.toNat - 1)
  else -ynExtremaPos n ((-m).toNat - 1)

/-- Definitional unfolding of `ynInfsupumAbscissa`. -/
theorem ynInfsupumAbscissa_def (n : ℕ) (m : ℤ) :
    ynInfsupumAbscissa n m = if m = 0 then 0
      else if 0 < m then ynExtremaPos n (m.toNat - 1) else -ynExtremaPos n ((-m).toNat - 1) := by
  unfold ynInfsupumAbscissa
  rfl

/-- `x_{n,0} = 0` for every `n : ℕ`. -/
@[simp]
theorem ynInfsupumAbscissa_zero (n : ℕ) : ynInfsupumAbscissa n 0 = 0 := by
  simp [ynInfsupumAbscissa_def]

private lemma ynInfsupumAbscissa_of_pos (n : ℕ) {m : ℤ} (hm : 0 < m) :
    ynInfsupumAbscissa n m = ynExtremaPos n (m.toNat - 1) := by
  rw [ynInfsupumAbscissa_def]; split_ifs <;> first | rfl | omega

private lemma ynInfsupumAbscissa_of_neg (n : ℕ) {m : ℤ} (hm : m < 0) :
    ynInfsupumAbscissa n m = -ynExtremaPos n ((-m).toNat - 1) := by
  rw [ynInfsupumAbscissa_def]; split_ifs <;> first | rfl | omega

private lemma ynInfsupumAbscissa_pos_of_pos (n : ℕ) {m : ℤ} (hm : 0 < m) :
    0 < ynInfsupumAbscissa n m := by
  rw [ynInfsupumAbscissa_of_pos n hm]
  exact ynExtremaPos_pos n _

private lemma ynInfsupumAbscissa_neg_of_neg (n : ℕ) {m : ℤ} (hm : m < 0) :
    ynInfsupumAbscissa n m < 0 := by
  rw [ynInfsupumAbscissa_of_neg n hm]
  exact neg_lt_zero.mpr (ynExtremaPos_pos n _)

/-- Odd symmetry of the general signed infsupum abscissas: `x_{n,-m} = -x_{n,m}`. -/
theorem ynInfsupumAbscissa_neg (n : ℕ) (m : ℤ) :
    ynInfsupumAbscissa n (-m) = -ynInfsupumAbscissa n m := by
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · rw [ynInfsupumAbscissa_of_pos n (neg_pos.mpr hlt), ynInfsupumAbscissa_of_neg n hlt, neg_neg]
  · simp
  · rw [ynInfsupumAbscissa_of_neg n (neg_lt_zero.mpr hgt), ynInfsupumAbscissa_of_pos n hgt, neg_neg]

/-- `m ↦ ynInfsupumAbscissa n m` is strictly increasing on `ℤ`. -/
theorem strictMono_ynInfsupumAbscissa (n : ℕ) : StrictMono (ynInfsupumAbscissa n) := by
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [ynInfsupumAbscissa_of_neg n ha, ynInfsupumAbscissa_of_neg n hb, neg_lt_neg_iff]
      exact strictMono_ynExtremaPos n (by omega)
    · rw [ynInfsupumAbscissa_zero]; exact ynInfsupumAbscissa_neg_of_neg n ha
    · exact (ynInfsupumAbscissa_neg_of_neg n ha).trans (ynInfsupumAbscissa_pos_of_pos n hb)
  · rw [ynInfsupumAbscissa_zero]; exact ynInfsupumAbscissa_pos_of_pos n hab
  · rw [ynInfsupumAbscissa_of_pos n ha, ynInfsupumAbscissa_of_pos n (ha.trans hab)]
    exact strictMono_ynExtremaPos n (by omega)

/-- `x_{n,m} → +∞` as `m → +∞`. -/
theorem tendsto_ynInfsupumAbscissa_atTop (n : ℕ) :
    Tendsto (ynInfsupumAbscissa n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp (tendsto_ynExtremaPos_atTop n) B
  refine ⟨(K : ℤ) + 1, fun m hm ↦ ?_⟩
  have hm_pos : 0 < m := by omega
  rw [ynInfsupumAbscissa_of_pos n hm_pos]
  exact hK (m.toNat - 1) (by omega)

/-- `x_{n,m} → -∞` as `m → -∞`. -/
theorem tendsto_ynInfsupumAbscissa_atBot (n : ℕ) :
    Tendsto (ynInfsupumAbscissa n) atBot atBot :=
  ((Filter.tendsto_neg_atTop_atBot.comp (tendsto_ynInfsupumAbscissa_atTop n)).comp
    tendsto_neg_atBot_atTop).congr fun m ↦ by simp [ynInfsupumAbscissa_neg]

/-- Compatibility at order `n = 0`: `ynInfsupumAbscissa 0 m = y0InfsupumAbscissa m`. -/
theorem ynInfsupumAbscissa_zero_order (m : ℤ) :
    ynInfsupumAbscissa 0 m = y0InfsupumAbscissa m := by
  rw [ynInfsupumAbscissa_def, y0InfsupumAbscissa_def]
  split_ifs <;> simp [ynExtremaPos_zero_order]

/-- **Section 2, bullet 3**: `x_{n,1} = ynInfsupumAbscissa n 1` is the least positive local
maximum of `realSphericalBesselY n`. -/
theorem ynInfsupumAbscissa_one_isLeast_pos_localMax (n : ℕ) :
    0 < ynInfsupumAbscissa n 1 ∧
      IsLocalMax (realSphericalBesselY n) (ynInfsupumAbscissa n 1) ∧
      ∀ x : ℝ, 0 < x → IsLocalMax (realSphericalBesselY n) x → ynInfsupumAbscissa n 1 ≤ x := by
  have hx1 : ynInfsupumAbscissa n 1 = ynExtremaPos n 0 := by
    rw [ynInfsupumAbscissa_of_pos n (by omega)]; rfl
  rw [hx1]
  exact ⟨ynExtremaPos_pos n 0, isLocalMax_ynExtremaPos_zero n,
    fun _ hx hmax ↦ ynExtremaPos_zero_le_of_isLocalMax n hx hmax⟩

/-- **Section 2, bullet 3 (two solutions below first local maximum for odd `n`)**: for odd `n`
and `c₀ ≤ y_n(x_{n,1})`, there exist `x₁' ∈ (0, x_{n,1}]` and `x₂' < 0` with `y_n(x₁') = c₀` and
`y_n(x₂') = c₀`. -/
theorem exists_two_realSphericalBesselY_eq_of_odd_le_first_localMax {n : ℕ} (hn : Odd n) {c₀ : ℝ}
    (hc : c₀ ≤ realSphericalBesselY n (ynInfsupumAbscissa n 1)) :
    ∃ x₁' x₂' : ℝ,
      0 < x₁' ∧ x₁' ≤ ynInfsupumAbscissa n 1 ∧ x₂' < 0 ∧
      realSphericalBesselY n x₁' = c₀ ∧ realSphericalBesselY n x₂' = c₀ :=
  exists_two_realSphericalBesselY_eq_of_odd hn (ynInfsupumAbscissa_pos_of_pos n (by omega)) hc

/-! ### Canonical Proposition 1 branch partition for general order `n` -/

/-- Canonical maximally monotonic branch intervals of `y_n(x)` on `ℝ \ {0}`: `b = 1` is
`(0, x_{n,1})`, `b = 0` is `[x_{n,-1}, 0)`, and otherwise `[x_{n,b-1}, x_{n,b})`. -/
def ynBranchInterval (n : ℕ) (b : ℤ) : Set ℝ :=
  if b = 1 then Ioo 0 (ynInfsupumAbscissa n 1)
  else if b = 0 then Ico (ynInfsupumAbscissa n (-1)) 0
  else Ico (ynInfsupumAbscissa n (b - 1)) (ynInfsupumAbscissa n b)

/-- Definitional unfolding of `ynBranchInterval`. -/
theorem ynBranchInterval_def (n : ℕ) (b : ℤ) :
    ynBranchInterval n b =
      if b = 1 then Ioo 0 (ynInfsupumAbscissa n 1)
      else if b = 0 then Ico (ynInfsupumAbscissa n (-1)) 0
      else Ico (ynInfsupumAbscissa n (b - 1)) (ynInfsupumAbscissa n b) := by
  unfold ynBranchInterval
  rfl

private lemma ynBranchInterval_of_ne (n : ℕ) {b : ℤ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    ynBranchInterval n b = Ico (ynInfsupumAbscissa n (b - 1)) (ynInfsupumAbscissa n b) := by
  rw [ynBranchInterval_def]; split_ifs <;> first | rfl | contradiction

private lemma ynBranchInterval_subset_Ico (n : ℕ) (b : ℤ) :
    ynBranchInterval n b ⊆ Ico (ynInfsupumAbscissa n (b - 1)) (ynInfsupumAbscissa n b) := by
  rw [ynBranchInterval_def]; split_ifs with h1 h0
  · subst h1; simp only [sub_self, ynInfsupumAbscissa_zero]; exact Ioo_subset_Ico_self
  · subst h0; simp only [zero_sub, ynInfsupumAbscissa_zero]; exact Subset.rfl
  · exact Subset.rfl

/-- The canonical branch intervals `ynBranchInterval n b` (`b : ℤ`) are pairwise disjoint. -/
theorem pairwise_disjoint_ynBranchInterval (n : ℕ) :
    ∀ ⦃b₁ b₂ : ℤ⦄, b₁ ≠ b₂ → Disjoint (ynBranchInterval n b₁) (ynBranchInterval n b₂) :=
  fun b₁ b₂ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    have h1 := ynBranchInterval_subset_Ico n b₁ hx₁
    have h2 := ynBranchInterval_subset_Ico n b₂ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(strictMono_ynInfsupumAbscissa n).monotone (show b₁ ≤ b₂ - 1 by omega), h1.2, h2.1]
    · linarith [(strictMono_ynInfsupumAbscissa n).monotone (show b₂ ≤ b₁ - 1 by omega), h2.2, h1.1]

/-- The canonical branch intervals `ynBranchInterval n b` cover `ℝ \ {0}`. -/
theorem iUnion_ynBranchInterval (n : ℕ) :
    ({0}ᶜ : Set ℝ) ⊆ ⋃ b : ℤ, ynBranchInterval n b := by
  intro x hx; have hx0 : x ≠ 0 := hx
  obtain ⟨M, hM⟩ := (tendsto_atBot.mp (tendsto_ynInfsupumAbscissa_atBot n) x).exists
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp (tendsto_ynInfsupumAbscissa_atTop n) (x + 1)).exists
  have hex : ∃ k : ℕ, x < ynInfsupumAbscissa n (M + k) :=
    ⟨(max N M - M).toNat, lt_of_lt_of_le (by linarith)
      ((strictMono_ynInfsupumAbscissa n).monotone (by omega))⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_spec : x < ynInfsupumAbscissa n (M + k) := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0; rw [show k = 0 by omega, Nat.cast_zero, add_zero] at hk_spec; linarith
  have hprev : ynInfsupumAbscissa n (M + (k : ℤ) - 1) ≤ x := by
    have hnot := Nat.find_min hex (show k - 1 < k by omega); push Not at hnot
    rwa [show M + ((k - 1 : ℕ) : ℤ) = M + (k : ℤ) - 1 by omega] at hnot
  refine mem_iUnion.mpr ⟨M + (k : ℤ), ?_⟩
  rw [ynBranchInterval_def]; split_ifs with h1 h0
  · rw [h1, sub_self, ynInfsupumAbscissa_zero] at hprev; rw [h1] at hk_spec
    exact ⟨lt_of_le_of_ne hprev hx0.symm, hk_spec⟩
  · rw [h0, zero_sub] at hprev; rw [h0, ynInfsupumAbscissa_zero] at hk_spec; exact ⟨hprev, hk_spec⟩
  · exact ⟨hprev, hk_spec⟩

private lemma continuousOn_yn_Icc_of_ne (n : ℕ) {b : ℤ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    ContinuousOn (realSphericalBesselY n)
      (Icc (ynInfsupumAbscissa n (b - 1)) (ynInfsupumAbscissa n b)) := fun _ ht ↦
  (hasDerivAt_realSphericalBesselY n fun h ↦ by
    subst h
    by_cases hb2 : 2 ≤ b
    · linarith [ynInfsupumAbscissa_pos_of_pos n (m := b - 1) (by omega), ht.1]
    · linarith [ynInfsupumAbscissa_neg_of_neg n (m :=
      b) (by omega), ht.2]).continuousAt.continuousWithinAt

private lemma strictMonoOn_yn_neg_reflect_of_even {n : ℕ} (hn : Even n) {s t : Set ℝ}
    (h : StrictMonoOn (realSphericalBesselY n) s) (hst : ∀ x ∈ t, -x ∈ s) :
    StrictMonoOn (realSphericalBesselY n) t := fun x hx y hy hxy ↦ by
  have hlt := h (hst y hy) (hst x hx) (neg_lt_neg hxy)
  simp only [realSphericalBesselY_neg_of_even hn] at hlt; linarith

private lemma strictAntiOn_yn_neg_reflect_of_even {n : ℕ} (hn : Even n) {s t : Set ℝ}
    (h : StrictAntiOn (realSphericalBesselY n) s) (hst : ∀ x ∈ t, -x ∈ s) :
    StrictAntiOn (realSphericalBesselY n) t := fun x hx y hy hxy ↦ by
  have hlt := h (hst y hy) (hst x hx) (neg_lt_neg hxy)
  simp only [realSphericalBesselY_neg_of_even hn] at hlt; linarith

private lemma strictAntiOn_yn_neg_reflect_of_odd {n : ℕ} (hn : Odd n) {s t : Set ℝ}
    (h : StrictMonoOn (realSphericalBesselY n) s) (hst : ∀ x ∈ t, -x ∈ s) :
    StrictAntiOn (realSphericalBesselY n) t := fun x hx y hy hxy ↦ by
  have hlt := h (hst y hy) (hst x hx) (neg_lt_neg hxy)
  simp only [realSphericalBesselY_neg_of_odd hn] at hlt; exact hlt

private lemma strictMonoOn_yn_neg_reflect_of_odd {n : ℕ} (hn : Odd n) {s t : Set ℝ}
    (h : StrictAntiOn (realSphericalBesselY n) s) (hst : ∀ x ∈ t, -x ∈ s) :
    StrictMonoOn (realSphericalBesselY n) t := fun x hx y hy hxy ↦ by
  have hlt := h (hst y hy) (hst x hx) (neg_lt_neg hxy)
  simp only [realSphericalBesselY_neg_of_odd hn] at hlt; exact hlt

private lemma strictMonoOn_or_anti_yn_extrema_Icc (n k : ℕ) :
    StrictMonoOn (realSphericalBesselY n) (Icc (ynExtremaPos n k) (ynExtremaPos n (k + 1))) ∨
      StrictAntiOn (realSphericalBesselY n) (Icc (ynExtremaPos n k) (ynExtremaPos n (k + 1))) :=
  strictMonoOn_or_anti_yn_pos_Icc (ynExtremaPos_pos n k) (ynExtremaPos_lt_succ n k).le
    fun _ hx hmem ↦ not_le_of_gt hx.2 (ynExtremaPos_succ_le hmem hx.1)

/-- Every canonical branch interval `ynBranchInterval n b` is strictly increasing or strictly
decreasing. -/
theorem strictMonoOn_or_strictAntiOn_ynBranchInterval (n : ℕ) (b : ℤ) :
    StrictMonoOn (realSphericalBesselY n) (ynBranchInterval n b) ∨
      StrictAntiOn (realSphericalBesselY n) (ynBranchInterval n b) := by
  by_cases h1 : b = 1
  · subst h1; left
    rw [ynBranchInterval_def]; simp only [↓reduceIte]
    rw [ynInfsupumAbscissa_of_pos n (by omega)]
    exact (strictMonoOn_realSphericalBesselY_Ioc_zero_ynExtremaPos_zero n).mono Ioo_subset_Ioc_self
  · by_cases h0 : b = 0
    · subst h0
      rw [ynBranchInterval_def]; simp only [zero_ne_one, ↓reduceIte]
      have hneg : ∀ x ∈ Ico (ynInfsupumAbscissa n (-1)) 0, -x ∈ Ioc 0 (ynExtremaPos n 0) := by
        intro x hx
        rw [ynInfsupumAbscissa_of_neg n (by omega)] at hx
        simp only [neg_neg, Int.toNat_one, Nat.sub_self] at hx
        exact ⟨neg_pos.mpr hx.2, by linarith [hx.1]⟩
      rcases Nat.even_or_odd n with he | ho
      · exact Or.inl (strictMonoOn_yn_neg_reflect_of_even he
          (strictMonoOn_realSphericalBesselY_Ioc_zero_ynExtremaPos_zero n) hneg)
      · exact Or.inr (strictAntiOn_yn_neg_reflect_of_odd ho
          (strictMonoOn_realSphericalBesselY_Ioc_zero_ynExtremaPos_zero n) hneg)
    · rw [ynBranchInterval_of_ne n h0 h1]
      by_cases hb2 : 2 ≤ b
      · let k : ℕ := (b - 2).toNat
        rw [show ynInfsupumAbscissa n (b - 1) = ynExtremaPos n k by
            rw [ynInfsupumAbscissa_of_pos n (by omega)]; congr 1; omega,
          show ynInfsupumAbscissa n b = ynExtremaPos n (k + 1) by
            rw [ynInfsupumAbscissa_of_pos n (by omega)]; congr 1; omega]
        exact (strictMonoOn_or_anti_yn_extrema_Icc n k).imp (·.mono Ico_subset_Icc_self)
          (·.mono Ico_subset_Icc_self)
      · let k : ℕ := (-b - 1).toNat
        rw [show ynInfsupumAbscissa n (b - 1) = -ynExtremaPos n (k + 1) by
            rw [ynInfsupumAbscissa_of_neg n (by omega)]; congr 2; omega,
          show ynInfsupumAbscissa n b = -ynExtremaPos n k by
            rw [ynInfsupumAbscissa_of_neg n (by omega)]; congr 2; omega]
        have hneg : ∀ x ∈ Ico (-ynExtremaPos n (k + 1)) (-ynExtremaPos n k),
            -x ∈ Icc (ynExtremaPos n k) (ynExtremaPos n (k + 1)) :=
          fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
        rcases Nat.even_or_odd n with he | ho
        · exact (strictMonoOn_or_anti_yn_extrema_Icc n k).imp
            (strictMonoOn_yn_neg_reflect_of_even he · hneg)
            (strictAntiOn_yn_neg_reflect_of_even he · hneg)
        · rcases strictMonoOn_or_anti_yn_extrema_Icc n k with hmono | hanti
          · exact Or.inr (strictAntiOn_yn_neg_reflect_of_odd ho hmono hneg)
          · exact Or.inl (strictMonoOn_yn_neg_reflect_of_odd ho hanti hneg)

/-- `realSphericalBesselY n` is injective on every canonical branch interval. -/
theorem injOn_ynBranchInterval (n : ℕ) (b : ℤ) :
    Set.InjOn (realSphericalBesselY n) (ynBranchInterval n b) :=
  (strictMonoOn_or_strictAntiOn_ynBranchInterval n b).elim StrictMonoOn.injOn StrictAntiOn.injOn

/-- Exact image characterization on branch `b = 1`:
`y_n '' (0, x_{n,1}) = (-∞, y_n(x_{n,1}))`. -/
theorem image_ynBranchInterval_one (n : ℕ) :
    realSphericalBesselY n '' ynBranchInterval n 1 =
      Iio (realSphericalBesselY n (ynInfsupumAbscissa n 1)) := by
  have hx1_pos : 0 < ynInfsupumAbscissa n 1 := ynInfsupumAbscissa_pos_of_pos n (by omega)
  have hmono : StrictMonoOn (realSphericalBesselY n) (Ioc 0 (ynInfsupumAbscissa n 1)) := by
    rw [ynInfsupumAbscissa_of_pos n (by omega)]
    exact strictMonoOn_realSphericalBesselY_Ioc_zero_ynExtremaPos_zero n
  ext c₀; simp only [ynBranchInterval_def, ↓reduceIte, mem_image, mem_Ioo, mem_Iio]
  refine ⟨?_, fun hc₀ ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hmono ⟨hx.1, hx.2.le⟩ ⟨hx1_pos, le_rfl⟩ hx.2
  · obtain ⟨a, ha_lt, ha_mem⟩ := ((tendsto_realSphericalBesselY_nhdsGT_zero n).eventually
      (eventually_lt_atBot c₀) |>.and (Ioo_mem_nhdsGT hx1_pos)).exists
    have hcont : ContinuousOn (realSphericalBesselY n) (Icc a (ynInfsupumAbscissa n 1)) :=
      continuousOn_yn_of_pos fun _ hz ↦ lt_of_lt_of_le ha_mem.1 hz.1
    obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc ha_mem.2.le hcont ⟨ha_lt.le, hc₀.le⟩
    exact ⟨x, ⟨lt_of_lt_of_le ha_mem.1 hx.1,
      lt_of_le_of_ne hx.2 fun h ↦ by subst h; linarith⟩, hxeq⟩

/-- Exact image characterization on branch `b = 0` for even `n`:
`y_n '' [x_{n,-1}, 0) = [y_n(x_{n,-1}), +∞)`. -/
theorem image_ynBranchInterval_zero_of_even {n : ℕ} (hn : Even n) :
    realSphericalBesselY n '' ynBranchInterval n 0 =
      Ici (realSphericalBesselY n (ynInfsupumAbscissa n (-1))) := by
  have hxm1_neg : ynInfsupumAbscissa n (-1) < 0 := ynInfsupumAbscissa_neg_of_neg n (by omega)
  have hmono : StrictMonoOn (realSphericalBesselY n) (ynBranchInterval n 0) := by
    rw [ynBranchInterval_def]; simp only [zero_ne_one, ↓reduceIte]
    refine strictMonoOn_yn_neg_reflect_of_even hn
      (strictMonoOn_realSphericalBesselY_Ioc_zero_ynExtremaPos_zero n) fun x hx ↦ ?_
    rw [ynInfsupumAbscissa_of_neg n (by omega)] at hx
    simp only [neg_neg, Int.toNat_one, Nat.sub_self] at hx
    exact ⟨neg_pos.mpr hx.2, by linarith [hx.1]⟩
  ext c₀; simp only [ynBranchInterval_def, zero_ne_one, ↓reduceIte, mem_image, mem_Ico, mem_Ici]
  refine ⟨?_, fun hc₀ ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hx_in : x ∈ ynBranchInterval n 0 := by
      simp only [ynBranchInterval_def, zero_ne_one, ↓reduceIte, mem_Ico]; exact hx
    have h0_in : ynInfsupumAbscissa n (-1) ∈ ynBranchInterval n 0 := by
      simp only [ynBranchInterval_def, zero_ne_one, ↓reduceIte, mem_Ico]
      exact ⟨le_rfl, hxm1_neg⟩
    exact hmono.monotoneOn h0_in hx_in hx.1
  · obtain ⟨b, hb_gt, hb_mem⟩ :=
    (tendsto_atTop.mp (tendsto_realSphericalBesselY_nhdsLT_zero_of_even hn)
      (c₀ + 1) |>.and (Ioo_mem_nhdsLT hxm1_neg)).exists
    have hcont : ContinuousOn (realSphericalBesselY n) (Icc (ynInfsupumAbscissa n (-1)) b) :=
      fun _ ht ↦
      (hasDerivAt_realSphericalBesselY n
        (lt_of_le_of_lt ht.2 hb_mem.2).ne).continuousAt.continuousWithinAt
    obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc hb_mem.1.le hcont ⟨hc₀, by linarith⟩
    exact ⟨x, ⟨hx.1, lt_of_le_of_lt hx.2 hb_mem.2⟩, hxeq⟩

/-- Exact image characterization on branch `b = 0` for odd `n`:
`y_n '' [x_{n,-1}, 0) = (-∞, y_n(x_{n,-1})]`. -/
theorem image_ynBranchInterval_zero_of_odd {n : ℕ} (hn : Odd n) :
    realSphericalBesselY n '' ynBranchInterval n 0 =
      Iic (realSphericalBesselY n (ynInfsupumAbscissa n (-1))) := by
  have hxm1_neg : ynInfsupumAbscissa n (-1) < 0 := ynInfsupumAbscissa_neg_of_neg n (by omega)
  have hanti : StrictAntiOn (realSphericalBesselY n) (ynBranchInterval n 0) := by
    rw [ynBranchInterval_def]; simp only [zero_ne_one, ↓reduceIte]
    refine strictAntiOn_yn_neg_reflect_of_odd hn
      (strictMonoOn_realSphericalBesselY_Ioc_zero_ynExtremaPos_zero n) fun x hx ↦ ?_
    rw [ynInfsupumAbscissa_of_neg n (by omega)] at hx
    simp only [neg_neg, Int.toNat_one, Nat.sub_self] at hx
    exact ⟨neg_pos.mpr hx.2, by linarith [hx.1]⟩
  ext c₀; simp only [ynBranchInterval_def, zero_ne_one, ↓reduceIte, mem_image, mem_Ico, mem_Iic]
  refine ⟨?_, fun hc₀ ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hx_in : x ∈ ynBranchInterval n 0 := by
      simp only [ynBranchInterval_def, zero_ne_one, ↓reduceIte, mem_Ico]; exact hx
    have h0_in : ynInfsupumAbscissa n (-1) ∈ ynBranchInterval n 0 := by
      simp only [ynBranchInterval_def, zero_ne_one, ↓reduceIte, mem_Ico]
      exact ⟨le_rfl, hxm1_neg⟩
    exact hanti.antitoneOn h0_in hx_in hx.1
  · obtain ⟨b, hb_lt, hb_mem⟩ :=
    (tendsto_atBot.mp (tendsto_realSphericalBesselY_nhdsLT_zero_of_odd hn)
      (c₀ - 1) |>.and (Ioo_mem_nhdsLT hxm1_neg)).exists
    have hcont : ContinuousOn (realSphericalBesselY n) (Icc (ynInfsupumAbscissa n (-1)) b) :=
      fun _ ht ↦
      (hasDerivAt_realSphericalBesselY n
        (lt_of_le_of_lt ht.2 hb_mem.2).ne).continuousAt.continuousWithinAt
    obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc' hb_mem.1.le hcont ⟨by linarith, hc₀⟩
    exact ⟨x, ⟨hx.1, lt_of_le_of_lt hx.2 hb_mem.2⟩, hxeq⟩

/-- Exact image characterization on any strictly increasing finite non-pole branch (`b ≠ 0, 1`). -/
theorem mem_image_ynBranchInterval_of_strictMonoOn (n : ℕ) {b : ℤ} (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hmono : StrictMonoOn (realSphericalBesselY n) (ynBranchInterval n b)) (c₀ : ℝ) :
    c₀ ∈ realSphericalBesselY n '' ynBranchInterval n b ↔
      c₀ ∈ Ico (realSphericalBesselY n (ynInfsupumAbscissa n (b - 1)))
        (realSphericalBesselY n (ynInfsupumAbscissa n b)) := by
  rw [ynBranchInterval_of_ne n hb0 hb1] at hmono ⊢
  exact mem_Ico_image_of_strictMonoOn
    ((strictMono_ynInfsupumAbscissa n) (by omega)).le (continuousOn_yn_Icc_of_ne n hb0 hb1) hmono

/-- Exact image characterization on any strictly decreasing finite non-pole branch (`b ≠ 0, 1`). -/
theorem mem_image_ynBranchInterval_of_strictAntiOn (n : ℕ) {b : ℤ} (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hanti : StrictAntiOn (realSphericalBesselY n) (ynBranchInterval n b)) (c₀ : ℝ) :
    c₀ ∈ realSphericalBesselY n '' ynBranchInterval n b ↔
      c₀ ∈ Ioc (realSphericalBesselY n (ynInfsupumAbscissa n b))
        (realSphericalBesselY n (ynInfsupumAbscissa n (b - 1))) := by
  rw [ynBranchInterval_of_ne n hb0 hb1] at hanti ⊢
  exact mem_Ioc_image_of_strictAntiOn
    ((strictMono_ynInfsupumAbscissa n) (by omega)).le (continuousOn_yn_Icc_of_ne n hb0 hb1) hanti

/-- **Proposition 1 (Unconditional General-`n` Canonical Instantiation)**: for every `n : ℕ`
and `x ≠ 0`, `P_n(x) cos x + Q_n(x) sin x = c₀` holds iff
`x = branchInverse (y_n) (ynBranchInterval n b) c₀` for some canonical branch `b : ℤ` with
`c₀ ∈ y_n '' ynBranchInterval n b`. -/
theorem prop1_canonical_solutions (n : ℕ) {x c₀ : ℝ} (hx : x ≠ 0) :
    evalLaurentReal (yLaurentCosPoly n) x * Real.cos x +
      evalLaurentReal (yLaurentSinPoly n) x * Real.sin x = c₀ ↔
    ∃ b : ℤ, c₀ ∈ realSphericalBesselY n '' ynBranchInterval n b ∧
      x = branchInverse (realSphericalBesselY n) (ynBranchInterval n b) c₀ :=
  laurent_cos_sin_eq_iff_exists_branch n (iUnion_ynBranchInterval n)
    (injOn_ynBranchInterval n) hx

/-- **Proposition 1 (Unconditional General-`n` Branch Uniqueness)**: any solution represented via
`branchInverse` on the canonical `y_n` branch partition arises from a unique branch `b : ℤ`. -/
theorem prop1_unique_branch (n : ℕ) {b₁ b₂ : ℤ} {c₀ : ℝ}
    (hc₁ : c₀ ∈ realSphericalBesselY n '' ynBranchInterval n b₁)
    (hc₂ : c₀ ∈ realSphericalBesselY n '' ynBranchInterval n b₂)
    (heq : branchInverse (realSphericalBesselY n) (ynBranchInterval n b₁) c₀ =
      branchInverse (realSphericalBesselY n) (ynBranchInterval n b₂) c₀) :
    b₁ = b₂ :=
  prop1_unique_branch_of_pairwise_disjoint n (pairwise_disjoint_ynBranchInterval n) hc₁ hc₂ heq

/-- Compatibility of canonical branch intervals at order `n = 0`:
`ynBranchInterval 0 b = y0BranchInterval b`. -/
theorem ynBranchInterval_zero_order (b : ℤ) :
    ynBranchInterval 0 b = y0BranchInterval b := by
  rw [ynBranchInterval_def, y0BranchInterval_def]
  simp only [ynInfsupumAbscissa_zero_order]

/-- Canonical branch-`1` characterization of the Dottie number:
`dottieNumber = branchInverse (realSphericalBesselY 0) (ynBranchInterval 0 1) (-1)`. -/
theorem dottieNumber_eq_canonical_branchInverse :
    dottieNumber = branchInverse (realSphericalBesselY 0) (ynBranchInterval 0 1) (-1) := by
  have hbr : ynBranchInterval 0 1 = Ioo (0 : ℝ) dottieExtrema1 := by
    rw [ynBranchInterval_def]
    simp only [↓reduceIte, ynInfsupumAbscissa_zero_order, y0InfsupumAbscissa_one]
  rw [hbr]
  exact dottieNumber_eq_branchInverse

/-- Canonical branch-`1` characterization of the degree-mode Dottie number:
`dottieNumberDeg = (180 / π) * branchInverse (realSphericalBesselY 0) (ynBranchInterval 0 1)
(-(180 / π))`. -/
theorem dottieNumberDeg_eq_canonical_branchInverse :
    dottieNumberDeg =
      (180 / Real.pi) *
        branchInverse (realSphericalBesselY 0) (ynBranchInterval 0 1) (-(180 / Real.pi)) := by
  have hbr : ynBranchInterval 0 1 = Ioo (0 : ℝ) dottieExtrema1 := by
    rw [ynBranchInterval_def]
    simp only [↓reduceIte, ynInfsupumAbscissa_zero_order, y0InfsupumAbscissa_one]
  rw [hbr]
  exact dottieNumberDeg_def

end Papers.arxiv_2207_00707
