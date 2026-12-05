module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2206_00986.ConvexJoin
public import Papers.arxiv_2206_00986.Subalgebras
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Papers.arxiv_2206_00986.BanachAlgebra
import Papers.arxiv_2206_00986.ConstantOnLines

/-!
# Differentiable Functions, `C^2` Inclusion, and Density in `AC(σ)`

Differentiable functions on compact planar sets (`arXiv:2206.00986v1`, Section 3.3):
the everywhere-differentiable function $x^2 \sin(x^{-2})$ failing to have bounded variation on
$[0, 1]$, smooth cutoff and partition-of-unity extensions from compact sets to $\mathbb{C}$,
the algebra $C^k(\sigma)$ (`MemCkExt`), inclusion $C^2(R) \subseteq AC(R)$ on planar rectangles
via bivariate polynomial antiderivatives and the convex Mean Value Theorem, inclusion
$C^2(\sigma) \subseteq AC(\sigma)$ and $C^\infty(\sigma) \subseteq AC(\sigma)$ on arbitrary compact
planar sets, and norm density of $C^2(\sigma)$ in $AC(\sigma)$.

## Main declarations

* `xSqSinInvSq`, `differentiable_xSqSinInvSq`, `contDiffOn_xSqSinInvSq_Ioo`,
  `not_boundedVariationOn_xSqSinInvSq_Icc`, `xSqSinInvSqPlanar`,
  `not_memPlanarBV_xSqSinInvSqPlanar`:
  the function $f(x) = x^2 \sin(x^{-2})$ ($x \neq 0$), $f(0) = 0$, which is differentiable on
  $\mathbb{R}$ and smooth on $(0, 1)$ yet not in $BV([0, 1])$.
* `exists_smooth_cutoff_nhds_of_isCompact_subset_isOpen`,
  `exists_smooth_cutoff_of_isCompact_subset_isOpen`,
  `exists_smooth_partitionOfUnity_of_isCompact`, `memCkExt_iff_exists_contDiff`:
  smooth compactly supported cutoffs, finite smooth partitions of unity, and global
  $C^k(\mathbb{C})$ extension characterization of `MemCkExt k f` for compact
  $\sigma \subseteq \mathbb{C}$.
* `unitSquare`, `exists_poly_lip_approx_unitSquare`, `memPlanarAC_unitSquare_of_contDiff_two`,
  `memPlanarAC_of_isClosedRectangle_of_memCkExt_two`, `IsPlanarRectangle.isCompact`,
  `IsPlanarRectangle.isBounded`, `IsPlanarRectangle.convex`,
  `memPlanarAC_of_isPlanarRectangle_of_memCkExt_two`:
  polynomial approximation on $[0, 1]^2$, compactness/convexity of planar rectangles, and
  $C^2(R) \subseteq AC(R)$ for every closed or rotated planar rectangle $R \subseteq \mathbb{C}$.
* `memPlanarAC_of_memCkExt_two`, `memPlanarAC_of_memCkExt_of_two_le`,
  `memPlanarAC_of_memCkExt_top`, `ckSubalgebra`, `ckPlanarACSubalgebra`,
  `ckSubalgebra_topologicalClosure_eq_planarAC`, `dense_memCkExt_two_in_planarAC`:
  inclusion $C^k(\sigma) \subseteq AC(\sigma)$ ($k \ge 2$) and density of $C^2(\sigma)$ in
  $AC(\sigma)$ for every compact planar set $\sigma \subseteq \mathbb{C}$.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`, Section 3.3):
  * `diff-fns` ($x^2 \sin(x^{-2})$ example and $C^1 \subseteq \mathrm{Lip}$):
    `xSqSinInvSq`, `differentiable_xSqSinInvSq`, `not_boundedVariationOn_xSqSinInvSq_Icc`,
    `not_memPlanarBV_xSqSinInvSqPlanar`, `memPlanarLip_of_memCkExt_one_of_convex`.
  * Definition of $C^k(\sigma)$ and global extension to $\mathbb{R}^2$:
    `exists_smooth_cutoff_of_isCompact_subset_isOpen`, `memCkExt_iff_exists_contDiff`,
    `ckExtSubalgebra`.
  * `C2-rect` and `sup-dif`: `unitSquare`, `exists_poly_lip_approx_unitSquare`,
    `memPlanarAC_unitSquare_of_contDiff_two`, `memPlanarAC_of_isClosedRectangle_of_memCkExt_two`,
    `memPlanarAC_of_isPlanarRectangle_of_memCkExt_two`.
  * $C^2(\sigma) \subseteq AC(\sigma)$ and density corollary:
    `memPlanarAC_of_memCkExt_two`, `memPlanarAC_of_memCkExt_top`,
    `ckSubalgebra_topologicalClosure_eq_planarAC`, `dense_memCkExt_two_in_planarAC`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Differentiable non-BV example `x^2 sin(x^{-2})` -/

/-- The real function `f(x) = x^2 sin(x^{-2})` for `x ≠ 0` and `f(0) = 0`. -/
def xSqSinInvSq (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 2 * Real.sin (x⁻¹ ^ 2)

theorem xSqSinInvSq_def :
    xSqSinInvSq = fun x : ℝ ↦ if x = 0 then 0 else x ^ 2 * Real.sin (x⁻¹ ^ 2) := by rfl

@[simp, grind =]
theorem xSqSinInvSq_apply (x : ℝ) :
    xSqSinInvSq x = if x = 0 then 0 else x ^ 2 * Real.sin (x⁻¹ ^ 2) := by rfl

theorem xSqSinInvSq_zero : xSqSinInvSq 0 = 0 := by simp

theorem xSqSinInvSq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    xSqSinInvSq x = x ^ 2 * Real.sin (x⁻¹ ^ 2) := by simp [hx]

/-- `xSqSinInvSq` has derivative `0` at `0`. -/
theorem hasDerivAt_xSqSinInvSq_zero : HasDerivAt xSqSinInvSq 0 0 := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_)
    (continuous_abs.tendsto' 0 0 abs_zero)
  simp only [sub_zero, smul_zero, Real.norm_eq_abs, xSqSinInvSq_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [xSqSinInvSq_of_ne_zero hx, abs_mul, abs_pow, sq, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (abs_ne_zero.mpr hx), one_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)

/-- `xSqSinInvSq` is differentiable everywhere on `ℝ` (hence on every open neighbourhood of
`[0, 1]`). -/
theorem differentiable_xSqSinInvSq : Differentiable ℝ xSqSinInvSq := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact hasDerivAt_xSqSinInvSq_zero.differentiableAt
  · refine (((differentiableAt_id.pow 2).mul
      (Real.differentiable_sin.differentiableAt.comp x
        ((differentiableAt_inv hx).pow 2)))).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ xSqSinInvSq_of_ne_zero hy

/-- `xSqSinInvSq` is infinitely differentiable on `(0, 1)`. -/
theorem contDiffOn_xSqSinInvSq_Ioo : ContDiffOn ℝ (⊤ : ℕ∞) xSqSinInvSq (Set.Ioo 0 1) :=
  ((contDiffOn_id.pow 2).mul
    (Real.contDiff_sin.comp_contDiffOn
      (((contDiffOn_id : ContDiffOn ℝ (⊤ : ℕ∞) id (Set.Ioo (0 : ℝ) 1)).inv
        fun _ hx ↦ hx.1.ne').pow 2))).congr
    fun _ hx ↦ xSqSinInvSq_of_ne_zero hx.1.ne'

private lemma sin_pi_div_two_add_nat_mul_pi (m : ℕ) :
    Real.sin (Real.pi / 2 + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [show Real.pi / 2 + ((m : ℝ) + 1) * Real.pi =
      (Real.pi / 2 + (m : ℝ) * Real.pi) + Real.pi by ring, Real.sin_add_pi, ih, pow_succ]
    ring

/-- `xSqSinInvSq` does not have bounded variation on `[0, 1]`. -/
theorem not_boundedVariationOn_xSqSinInvSq_Icc :
    ¬ BoundedVariationOn xSqSinInvSq (Set.Icc 0 1) := by
  intro hbv
  let t : ℕ → ℝ := fun m ↦ Real.pi / 2 + (m : ℝ) * Real.pi
  let x : ℕ → ℝ := fun m ↦ (Real.sqrt (t m))⁻¹
  have ht_ge_one : ∀ m, 1 ≤ t m := fun m ↦ by
    have h1 : (1 : ℝ) ≤ Real.pi / 2 := Real.one_le_pi_div_two
    have hm : 0 ≤ (m : ℝ) * Real.pi := by positivity
    dsimp [t]; linarith
  have ht_pos : ∀ m, 0 < t m := fun m ↦ lt_of_lt_of_le zero_lt_one (ht_ge_one m)
  have hx_mem : ∀ m, x m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
    have hsqrt_ge : 1 ≤ Real.sqrt (t m) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (ht_ge_one m)
    exact ⟨by positivity, inv_le_one_of_one_le₀ hsqrt_ge⟩
  have hx_anti : Antitone x := fun i j hij ↦ by
    refine inv_anti₀ (Real.sqrt_pos.mpr (ht_pos i)) (Real.sqrt_le_sqrt ?_)
    dsimp [t]; nlinarith [Real.pi_pos.le, show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij]
  have hval : ∀ m : ℕ, xSqSinInvSq (x m) = (t m)⁻¹ * (-1 : ℝ) ^ m := fun m ↦ by
    have hxm : x m ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (ht_pos m)).ne'
    rw [xSqSinInvSq_of_ne_zero hxm]; dsimp [x]
    rw [inv_pow, inv_inv, Real.sq_sqrt (ht_pos m).le, sin_pi_div_two_add_nat_mul_pi]
  have hstep : ∀ m : ℕ, Real.pi⁻¹ * (((m : ℝ) + 1)⁻¹) ≤
      dist (xSqSinInvSq (x m)) (xSqSinInvSq (x (m + 1))) := fun m ↦ by
    rw [Real.dist_eq, hval m, hval (m + 1), pow_succ,
      show (t m)⁻¹ * (-1 : ℝ) ^ m - (t (m + 1))⁻¹ * ((-1 : ℝ) ^ m * -1) =
        ((t m)⁻¹ + (t (m + 1))⁻¹) * (-1 : ℝ) ^ m by ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos (add_pos (inv_pos.mpr (ht_pos m)) (inv_pos.mpr (ht_pos (m + 1))))]
    have hinv_le : (((m : ℝ) + 1) * Real.pi)⁻¹ ≤ (t m)⁻¹ :=
      inv_anti₀ (ht_pos m) (by dsimp [t]; linarith [Real.pi_pos])
    rw [mul_inv, mul_comm] at hinv_le
    linarith [inv_pos.mpr (ht_pos (m + 1))]
  let V : ℝ := (eVariationOn xSqSinInvSq (Set.Icc 0 1)).toReal
  have hsum_bound : ∀ N : ℕ, ∑ m ∈ Finset.range N, (((m : ℝ) + 1)⁻¹) ≤ Real.pi * V := by
    intro N
    let u : ℕ → ℝ := fun i ↦ x (N - min i N)
    have hu_mono : Monotone u := fun i j hij ↦
      hx_anti (Nat.sub_le_sub_left (min_le_min hij le_rfl) N)
    have hvar_le := eVariationOn.sum_le (f := xSqSinInvSq) (n := N) hu_mono fun _ ↦ hx_mem _
    have hed : ∑ i ∈ Finset.range N, edist (xSqSinInvSq (u (i + 1))) (xSqSinInvSq (u i)) =
        ENNReal.ofReal (∑ i ∈ Finset.range N,
          dist (xSqSinInvSq (u (i + 1))) (xSqSinInvSq (u i))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
      exact Finset.sum_congr rfl fun _ _ ↦ edist_dist _ _
    rw [hed] at hvar_le
    have hreal_le := (ENNReal.ofReal_le_iff_le_toReal hbv).mp hvar_le
    have hreflect : ∑ m ∈ Finset.range N, Real.pi⁻¹ * (((m : ℝ) + 1)⁻¹) ≤
        ∑ i ∈ Finset.range N, dist (xSqSinInvSq (u (i + 1))) (xSqSinInvSq (u i)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hu1 : u (i + 1) = x (N - 1 - i) := by
        dsimp [u]; rw [min_eq_left (by omega)]; congr 1; omega
      have hu0 : u i = x (N - 1 - i + 1) := by
        dsimp [u]; rw [min_eq_left (by omega)]; congr 1; omega
      rw [hu1, hu0]; exact hstep (N - 1 - i)
    rw [← Finset.mul_sum] at hreflect
    have hmul := mul_le_mul_of_nonneg_left (hreflect.trans hreal_le) Real.pi_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at hmul
  refine Real.not_summable_natCast_inv
    (summable_of_sum_range_le (c := max (Real.pi * V) 0) (fun _ ↦ by positivity) fun k ↦ ?_)
  rcases k with _ | n
  · simp [le_max_right (Real.pi * V) 0]
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, inv_zero, add_zero, Nat.cast_add, Nat.cast_one]
    exact (hsum_bound n).trans (le_max_left (Real.pi * V) 0)

/-- Embedded unit interval `[0, 1] ⊆ ℂ` on the real axis. -/
def unitIntervalComplex : Set ℂ :=
  Complex.ofReal '' Set.Icc 0 1

theorem unitIntervalComplex_def : unitIntervalComplex = Complex.ofReal '' Set.Icc 0 1 := by rfl

theorem isCompact_unitIntervalComplex : IsCompact unitIntervalComplex :=
  (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image Complex.continuous_ofReal

/-- Complexified restriction of `xSqSinInvSq` to `unitIntervalComplex`. -/
def xSqSinInvSqPlanar (z : unitIntervalComplex) : ℂ :=
  (xSqSinInvSq z.1.re : ℂ)

theorem xSqSinInvSqPlanar_def :
    xSqSinInvSqPlanar = fun z : unitIntervalComplex ↦ (xSqSinInvSq z.1.re : ℂ) := by rfl

@[simp, grind =]
theorem xSqSinInvSqPlanar_apply (z : unitIntervalComplex) :
    xSqSinInvSqPlanar z = (xSqSinInvSq z.1.re : ℂ) := by rfl

/-- The ambient extension `z ↦ (xSqSinInvSq z.re : ℂ)` is real-differentiable everywhere on
`ℂ`. -/
theorem differentiable_xSqSinInvSq_complex :
    Differentiable ℝ (fun z : ℂ ↦ (xSqSinInvSq z.re : ℂ)) :=
  Complex.ofRealCLM.differentiable.comp
    (differentiable_xSqSinInvSq.comp Complex.reCLM.differentiable)

/-- `xSqSinInvSqPlanar` does not belong to `BV([0, 1])`. -/
theorem not_memPlanarBV_xSqSinInvSqPlanar : ¬ MemPlanarBV xSqSinInvSqPlanar := by
  intro hbv
  have hvar : ePlanarVar xSqSinInvSqPlanar =
      eVariationOn xSqSinInvSq (Set.Icc 0 1) :=
    (ePlanarVar_ofReal_image_re_eq_eVariationOn (Set.Icc 0 1)
      (fun x : ℝ ↦ (xSqSinInvSq x : ℂ))).trans
      (by simp only [eVariationOn, Complex.isometry_ofReal.edist_eq])
  exact not_boundedVariationOn_xSqSinInvSq_Icc
    (hvar ▸ (memPlanarBV_iff_lt_top.mp hbv).2).ne

/-- `xSqSinInvSqPlanar` does not belong to `AC([0, 1])`. -/
theorem not_memPlanarAC_xSqSinInvSqPlanar :
    ¬ MemPlanarAC isCompact_unitIntervalComplex.isBounded xSqSinInvSqPlanar :=
  fun ⟨hbv, _⟩ ↦ not_memPlanarBV_xSqSinInvSqPlanar hbv

/-! ### Smooth cutoffs, partitions of unity, and global `C^k` extensions -/

private lemma contDiff_finset_prod {α : Type*} (s : Finset α) {f : α → ℂ → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f a)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∏ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℂ ↦ (1 : ℝ))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma prod_one_sub_mem_Icc {α : Type*} (s : Finset α) {g : α → ℝ}
    (hg : ∀ a ∈ s, g a ∈ Set.Icc (0 : ℝ) 1) :
    (∏ a ∈ s, (1 - g a)) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨ha0, ha1⟩ := hg a (Finset.mem_insert_self a s)
    obtain ⟨hs0, hs1⟩ := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    exact ⟨by nlinarith, by nlinarith⟩

/-- For any compact `K ⊆ ℂ` and open `U ⊆ ℂ` with `K ⊆ U`, there exists a smooth compactly
supported function `χ : ℂ → ℝ` taking values in `[0, 1]`, equal to `1` on an open neighbourhood of
`K`, and with `tsupport χ ⊆ U`. -/
theorem exists_smooth_cutoff_nhds_of_isCompact_subset_isOpen {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ z, χ z ∈ Set.Icc 0 1) ∧
      (∃ W : Set ℂ, IsOpen W ∧ K ⊆ W ∧ ∀ z ∈ W, χ z = 1) ∧
      tsupport χ ⊆ U := by
  classical
  have hball : ∀ x ∈ K, ∃ d : ℝ, 0 < d ∧ Metric.closedBall x d ⊆ U := fun x hx ↦
    Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hKU hx))
  let d : ℂ → ℝ := fun x ↦ if hx : x ∈ K then (hball x hx).choose else 1
  have hd_pos : ∀ x, 0 < d x := fun x ↦ by
    dsimp [d]; split_ifs with hx
    · exact (hball x hx).choose_spec.1
    · exact zero_lt_one
  have hd_sub : ∀ x ∈ K, Metric.closedBall x (d x) ⊆ U := fun x hx ↦ by
    simpa [d, hx] using (hball x hx).choose_spec.2
  let b : ∀ x : ℂ, ContDiffBump x := fun x ↦
    { rIn := d x / 2, rOut := d x,
      rIn_pos := half_pos (hd_pos x), rIn_lt_rOut := half_lt_self (hd_pos x) }
  obtain ⟨F, hFK, hcov⟩ := hK.elim_nhds_subcover (fun x ↦ Metric.ball x (d x / 2))
    (fun x _ ↦ Metric.ball_mem_nhds x (half_pos (hd_pos x)))
  let χ : ℂ → ℝ := fun z ↦ 1 - ∏ x ∈ F, (1 - b x z)
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
    contDiff_const.sub (contDiff_finset_prod F fun x _ ↦ contDiff_const.sub (b x).contDiff)
  have hχ_Icc : ∀ z, χ z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ by
    obtain ⟨h0, h1⟩ := prod_one_sub_mem_Icc F (g := fun x ↦ b x z)
      fun x _ ↦ ⟨(b x).nonneg, (b x).le_one⟩
    exact ⟨by dsimp [χ]; linarith, by dsimp [χ]; linarith⟩
  let W : Set ℂ := ⋃ x ∈ F, Metric.ball x (d x / 2)
  have hχ_one : ∀ z ∈ W, χ z = 1 := fun z hz ↦ by
    obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp hz
    have hbx : b x z = 1 := (b x).one_of_mem_closedBall (Metric.ball_subset_closedBall hzx)
    have hp : ∏ y ∈ F, (1 - b y z) = 0 := Finset.prod_eq_zero hxF (by rw [hbx, sub_self])
    dsimp [χ]; rw [hp, sub_zero]
  let C : Set ℂ := ⋃ x ∈ F, Metric.closedBall x (d x)
  have hC_comp : IsCompact C :=
    F.finite_toSet.isCompact_biUnion fun x _ ↦ isCompact_closedBall x (d x)
  have hsupp_C : Function.support χ ⊆ C := fun z hz ↦ by
    by_contra hzC
    have hzero : ∀ x ∈ F, b x z = 0 := fun x hxF ↦
      Function.notMem_support.mp ((b x).support_eq.symm ▸ fun hzb ↦
        hzC (Set.mem_iUnion₂.mpr ⟨x, hxF, Metric.ball_subset_closedBall hzb⟩))
    have hp : ∏ x ∈ F, (1 - b x z) = 1 :=
      Finset.prod_eq_one fun x hxF ↦ by rw [hzero x hxF, sub_zero]
    exact hz (by dsimp [χ]; rw [hp, sub_self])
  have htsupp_C : tsupport χ ⊆ C := closure_minimal hsupp_C hC_comp.isClosed
  exact ⟨χ, hχ_smooth, hC_comp.of_isClosed_subset (isClosed_tsupport χ) htsupp_C, hχ_Icc,
    ⟨W, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, hcov, hχ_one⟩,
    htsupp_C.trans (Set.iUnion₂_subset fun x hxF ↦ hd_sub x (hFK x hxF))⟩

/-- Smooth cutoff between a compact planar set `K` and an open superset `U`: `χ ∈ C^∞(ℂ)` takes
values in `[0, 1]`, equals `1` on `K`, and has compact topological support contained in `U`. -/
theorem exists_smooth_cutoff_of_isCompact_subset_isOpen {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ z, χ z ∈ Set.Icc 0 1) ∧ (∀ z ∈ K, χ z = 1) ∧ tsupport χ ⊆ U := by
  obtain ⟨χ, hsm, hcs, hIcc, ⟨_, _, hKW, h1⟩, hsub⟩ :=
    exists_smooth_cutoff_nhds_of_isCompact_subset_isOpen hK hU hKU
  exact ⟨χ, hsm, hcs, hIcc, fun z hz ↦ h1 z (hKW hz), hsub⟩

private lemma sum_mul_prod_one_sub {n : ℕ} (a : Fin n → ℝ) :
    (∑ i : Fin n, a i * ∏ j ∈ Finset.univ.filter (· < i), (1 - a j)) =
      1 - ∏ i : Fin n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hcast : ∀ i : Fin m,
        ∏ j ∈ Finset.univ.filter (· < i.castSucc), (1 - a j) =
          ∏ j ∈ Finset.univ.filter (· < i), (1 - a j.castSucc) := fun i ↦
      Finset.prod_bij (fun j _ ↦ ⟨j.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; omega⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k hk ↦ ⟨k.castSucc, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk, rfl⟩)
        (fun _ _ ↦ rfl)
    have hlast : ∏ j ∈ Finset.univ.filter (· < Fin.last m), (1 - a j) =
        ∏ j : Fin m, (1 - a j.castSucc) :=
      Finset.prod_bij (fun j hj ↦ ⟨j.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨k.castSucc, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact k.isLt, rfl⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hcast, hlast]
    rw [ih fun j ↦ a j.castSucc]; ring

/-- Finite smooth partition of unity subordinate to an open cover `W : Fin n → Set ℂ` of a compact
planar set `σ`. -/
theorem exists_smooth_partitionOfUnity_of_isCompact {σ : Set ℂ} (hσ : IsCompact σ)
    {n : ℕ} {W : Fin n → Set ℂ} (hW : ∀ i, IsOpen (W i)) (hcov : σ ⊆ ⋃ i, W i) :
    ∃ φ : Fin n → ℂ → ℝ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i)) ∧ (∀ i, HasCompactSupport (φ i)) ∧
      (∀ i z, φ i z ∈ Set.Icc 0 1) ∧ (∀ i, tsupport (φ i) ⊆ W i) ∧
      (∃ O : Set ℂ, IsOpen O ∧ σ ⊆ O ∧ ∀ z ∈ O, ∑ i, φ i z = 1) := by
  classical
  rcases σ.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ _ ↦ 0, fun _ ↦ contDiff_const, fun _ ↦ HasCompactSupport.zero,
      fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp,
      ⟨∅, isOpen_empty, Subset.rfl, fun _ h ↦ False.elim h⟩⟩
  have hmem : ∀ x ∈ σ, ∃ i : Fin n, ∃ d : ℝ, 0 < d ∧ Metric.closedBall x d ⊆ W i := fun x hx ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov hx)
    obtain ⟨d, hd_pos, hd_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp ((hW i).mem_nhds hxi)
    exact ⟨i, d, hd_pos, hd_sub⟩
  let idx : ℂ → Fin n := fun x ↦ if hx : x ∈ σ then (hmem x hx).choose else (hmem z₀ hz₀).choose
  let d : ℂ → ℝ := fun x ↦ if hx : x ∈ σ then (hmem x hx).choose_spec.choose else 1
  have hd_pos : ∀ x, 0 < d x := fun x ↦ by
    dsimp [d]; split_ifs with hx
    · exact (hmem x hx).choose_spec.choose_spec.1
    · exact zero_lt_one
  have hd_sub : ∀ x ∈ σ, Metric.closedBall x (d x) ⊆ W (idx x) := fun x hx ↦ by
    simpa [d, idx, hx] using (hmem x hx).choose_spec.choose_spec.2
  let b : ∀ x : ℂ, ContDiffBump x := fun x ↦
    { rIn := d x / 2, rOut := d x,
      rIn_pos := half_pos (hd_pos x), rIn_lt_rOut := half_lt_self (hd_pos x) }
  obtain ⟨F, hFσ, hFcov⟩ := hσ.elim_nhds_subcover (fun x ↦ Metric.ball x (d x / 2))
    (fun x _ ↦ Metric.ball_mem_nhds x (half_pos (hd_pos x)))
  let χ : Fin n → ℂ → ℝ := fun i z ↦ 1 - ∏ x ∈ F.filter (fun x ↦ idx x = i), (1 - b x z)
  have hχ_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (χ i) := fun i ↦
    contDiff_const.sub (contDiff_finset_prod _ fun x _ ↦ contDiff_const.sub (b x).contDiff)
  have hχ_Icc : ∀ i z, χ i z ∈ Set.Icc (0 : ℝ) 1 := fun i z ↦ by
    obtain ⟨h0, h1⟩ := prod_one_sub_mem_Icc (F.filter (fun x ↦ idx x = i)) (g := fun x ↦ b x z)
      fun x _ ↦ ⟨(b x).nonneg, (b x).le_one⟩
    exact ⟨by dsimp [χ]; linarith, by dsimp [χ]; linarith⟩
  have hχ_supp : ∀ i, HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ W i := fun i ↦ by
    let C : Set ℂ := ⋃ x ∈ F.filter (fun x ↦ idx x = i), Metric.closedBall x (d x)
    have hC_comp : IsCompact C :=
      (F.filter _).finite_toSet.isCompact_biUnion fun x _ ↦ isCompact_closedBall x (d x)
    have hsupp_C : Function.support (χ i) ⊆ C := fun z hz ↦ by
      by_contra hzC
      have hzero : ∀ x ∈ F.filter (fun x ↦ idx x = i), b x z = 0 := fun x hx ↦
        Function.notMem_support.mp ((b x).support_eq.symm ▸ fun hzb ↦
          hzC (Set.mem_iUnion₂.mpr ⟨x, hx, Metric.ball_subset_closedBall hzb⟩))
      have hp : ∏ x ∈ F.filter (fun x ↦ idx x = i), (1 - b x z) = 1 :=
        Finset.prod_eq_one fun x hx ↦ by rw [hzero x hx, sub_zero]
      exact hz (by dsimp [χ]; rw [hp, sub_self])
    have htsupp_C : tsupport (χ i) ⊆ C := closure_minimal hsupp_C hC_comp.isClosed
    exact ⟨hC_comp.of_isClosed_subset (isClosed_tsupport _) htsupp_C,
      htsupp_C.trans (Set.iUnion₂_subset fun x hx ↦ by
        rw [Finset.mem_filter] at hx; exact hx.2 ▸ hd_sub x (hFσ x hx.1))⟩
  let φ : Fin n → ℂ → ℝ := fun i z ↦ χ i z * ∏ j ∈ Finset.univ.filter (· < i), (1 - χ j z)
  have htsupp_φ : ∀ i, tsupport (φ i) ⊆ tsupport (χ i) := fun i ↦
    closure_mono fun _ hz ↦ left_ne_zero_of_mul hz
  refine ⟨φ, fun i ↦ (hχ_smooth i).mul
      (contDiff_finset_prod _ fun j _ ↦ contDiff_const.sub (hχ_smooth j)),
    fun i ↦ (hχ_supp i).1.of_isClosed_subset (isClosed_tsupport _) (htsupp_φ i),
    fun i z ↦ by
      obtain ⟨h0, h1⟩ := prod_one_sub_mem_Icc (Finset.univ.filter (· < i)) (g := fun j ↦ χ j z)
        fun j _ ↦ hχ_Icc j z
      obtain ⟨hc0, hc1⟩ := hχ_Icc i z
      exact ⟨by nlinarith, by nlinarith⟩,
    fun i ↦ (htsupp_φ i).trans (hχ_supp i).2,
    ⟨⋃ x ∈ F, Metric.ball x (d x / 2), isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, hFcov,
      fun z hz ↦ ?_⟩⟩
  obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp hz
  have hbx : b x z = 1 := (b x).one_of_mem_closedBall (Metric.ball_subset_closedBall hzx)
  have hχ_one : χ (idx x) z = 1 := by
    have hp : ∏ y ∈ F.filter (fun y ↦ idx y = idx x), (1 - b y z) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hxF, rfl⟩) (by rw [hbx, sub_self])
    dsimp [χ]; rw [hp, sub_zero]
  rw [show (∑ i, φ i z) = ∑ i : Fin n, χ i z *
      ∏ j ∈ Finset.univ.filter (· < i), (1 - χ j z) from rfl, sum_mul_prod_one_sub]
  have hp : ∏ i : Fin n, (1 - χ i z) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (idx x)) (by rw [hχ_one, sub_self])
  linarith

/-! ### Algebra and global-extension API for `MemCkExt` -/

@[simp, grind =]
theorem memCkExt_iff {k : ℕ∞} {σ : Set ℂ} {f : σ → ℂ} :
    MemCkExt k f ↔
      ∃ (U : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ σ ⊆ U ∧ ContDiffOn ℝ k g U ∧
        ∀ z : σ, f z = g z := Iff.rfl

/-- Restriction of a globally `C^k` function `F : ℂ → ℂ` to `σ` satisfies `MemCkExt k`. -/
theorem MemCkExt.of_contDiff {k : ℕ∞} {σ : Set ℂ} {F : ℂ → ℂ} (hF : ContDiff ℝ k F) :
    MemCkExt k (fun z : σ ↦ F z) :=
  ⟨Set.univ, F, isOpen_univ, Set.subset_univ σ, hF.contDiffOn, fun _ ↦ rfl⟩

/-- On a compact planar set `σ`, `f : σ → ℂ` belongs to `C^k(σ)` if and only if `f` admits a global
`C^k` extension `F : ℂ → ℂ` to the entire plane. -/
theorem memCkExt_iff_exists_contDiff {k : ℕ∞} {σ : Set ℂ} (hσ : IsCompact σ) {f : σ → ℂ} :
    MemCkExt k f ↔ ∃ F : ℂ → ℂ, ContDiff ℝ k F ∧ ∀ z : σ, f z = F z := by
  classical
  refine ⟨fun ⟨U, g, hU, hσU, hg, hfg⟩ ↦ ?_,
    fun ⟨F, hF, hFf⟩ ↦ ⟨Set.univ, F, isOpen_univ, Set.subset_univ σ, hF.contDiffOn, hFf⟩⟩
  obtain ⟨χ, hχ_smooth, _, _, hχ_one, hχ_supp⟩ :=
    exists_smooth_cutoff_of_isCompact_subset_isOpen hσ hU hσU
  let F : ℂ → ℂ := fun z ↦ if z ∈ U then (χ z : ℂ) * g z else 0
  have hχ_k : ContDiff ℝ k (fun z : ℂ ↦ (χ z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hχ_smooth.of_le (WithTop.coe_le_coe.mpr le_top))
  have hF_smooth : ContDiff ℝ k F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzU : z ∈ U
    · exact ((hχ_k.contDiffOn.mul hg).congr fun w hw ↦ by simp [F, hw]).contDiffAt
        (hU.mem_nhds hzU)
    · have hz_not : z ∉ tsupport χ := fun hzt ↦ hzU (hχ_supp hzt)
      have h_eq : F =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hz_not) fun w hw ↦ by
          simp [F, Function.notMem_support.mp fun hws ↦ hw (subset_tsupport χ hws)]
      exact contDiffAt_const.congr_of_eventuallyEq h_eq
  exact ⟨F, hF_smooth, fun z ↦ by simp [F, hσU z.2, hχ_one z.1 z.2, hfg z]⟩

theorem MemCkExt.mono {k₁ k₂ : ℕ∞} (hk : k₁ ≤ k₂) {σ : Set ℂ} {f : σ → ℂ}
    (hf : MemCkExt k₂ f) : MemCkExt k₁ f :=
  let ⟨U, g, hU, hσU, hg, hfg⟩ := hf
  ⟨U, g, hU, hσU, hg.of_le (WithTop.coe_le_coe.mpr hk), hfg⟩

theorem MemCkExt.const (k : ℕ∞) {σ : Set ℂ} (c : ℂ) : MemCkExt k (fun _ : σ ↦ c) :=
  MemCkExt.of_contDiff contDiff_const

theorem MemCkExt.zero (k : ℕ∞) (σ : Set ℂ) : MemCkExt k (0 : σ → ℂ) := MemCkExt.const k 0
theorem MemCkExt.one (k : ℕ∞) (σ : Set ℂ) : MemCkExt k (1 : σ → ℂ) := MemCkExt.const k 1

theorem MemCkExt.add {k : ℕ∞} {σ : Set ℂ} {f g : σ → ℂ}
    (hf : MemCkExt k f) (hg : MemCkExt k g) : MemCkExt k (f + g) := by
  obtain ⟨U₁, g₁, hU₁, hσ₁, hg₁, hf₁⟩ := hf
  obtain ⟨U₂, g₂, hU₂, hσ₂, hg₂, hf₂⟩ := hg
  exact ⟨U₁ ∩ U₂, g₁ + g₂, hU₁.inter hU₂, Set.subset_inter hσ₁ hσ₂,
    (hg₁.mono Set.inter_subset_left).add (hg₂.mono Set.inter_subset_right),
    fun z ↦ by simp [hf₁ z, hf₂ z]⟩

theorem MemCkExt.neg {k : ℕ∞} {σ : Set ℂ} {f : σ → ℂ} (hf : MemCkExt k f) :
    MemCkExt k (-f) :=
  let ⟨U, g, hU, hσU, hg, hfg⟩ := hf
  ⟨U, -g, hU, hσU, hg.neg, fun z ↦ by simp [hfg z]⟩

theorem MemCkExt.sub {k : ℕ∞} {σ : Set ℂ} {f g : σ → ℂ}
    (hf : MemCkExt k f) (hg : MemCkExt k g) : MemCkExt k (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem MemCkExt.mul {k : ℕ∞} {σ : Set ℂ} {f g : σ → ℂ}
    (hf : MemCkExt k f) (hg : MemCkExt k g) : MemCkExt k (f * g) := by
  obtain ⟨U₁, g₁, hU₁, hσ₁, hg₁, hf₁⟩ := hf
  obtain ⟨U₂, g₂, hU₂, hσ₂, hg₂, hf₂⟩ := hg
  exact ⟨U₁ ∩ U₂, g₁ * g₂, hU₁.inter hU₂, Set.subset_inter hσ₁ hσ₂,
    (hg₁.mono Set.inter_subset_left).mul (hg₂.mono Set.inter_subset_right),
    fun z ↦ by simp [hf₁ z, hf₂ z]⟩

theorem MemCkExt.smul {k : ℕ∞} {σ : Set ℂ} (α : ℂ) {f : σ → ℂ} (hf : MemCkExt k f) :
    MemCkExt k (α • f) := by
  simpa [smul_eq_mul] using (MemCkExt.const k α).mul hf

theorem MemCkExt.star {k : ℕ∞} {σ : Set ℂ} {f : σ → ℂ} (hf : MemCkExt k f) :
    MemCkExt k (star f) :=
  let ⟨U, g, hU, hσU, hg, hfg⟩ := hf
  ⟨U, fun z ↦ starRingEnd ℂ (g z), hU, hσU, Complex.conjCLE.contDiff.comp_contDiffOn hg,
    fun z ↦ by simp [Pi.star_apply, hfg z]⟩

theorem memCkExt_iff_re_and_im {k : ℕ∞} {σ : Set ℂ} {f : σ → ℂ} :
    MemCkExt k f ↔
      MemCkExt k (fun z : σ ↦ ((f z).re : ℂ)) ∧ MemCkExt k (fun z : σ ↦ ((f z).im : ℂ)) := by
  refine ⟨fun ⟨U, g, hU, hσU, hg, hfg⟩ ↦ ⟨⟨U, fun z ↦ ((g z).re : ℂ), hU, hσU,
      (Complex.ofRealCLM.comp Complex.reCLM).contDiff.comp_contDiffOn hg, fun z ↦ by simp [hfg z]⟩,
    ⟨U, fun z ↦ ((g z).im : ℂ), hU, hσU,
      (Complex.ofRealCLM.comp Complex.imCLM).contDiff.comp_contDiffOn hg,
      fun z ↦ by simp [hfg z]⟩⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  have hsum : f = (fun z : σ ↦ ((f z).re : ℂ)) + Complex.I • (fun z : σ ↦ ((f z).im : ℂ)) := by
    ext z; simp [Pi.add_apply, Pi.smul_apply, mul_comm Complex.I, Complex.re_add_im]
  exact hsum ▸ hre.add (him.smul Complex.I)

theorem MemCkExt.restrict {k : ℕ∞} {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) {f : σ → ℂ}
    (hf : MemCkExt k f) : MemCkExt k (fun z : σ₁ ↦ f ⟨z.1, hsub z.2⟩) :=
  let ⟨U, g, hU, hσU, hg, hfg⟩ := hf
  ⟨U, g, hU, hsub.trans hσU, hg, fun z ↦ hfg ⟨z.1, hsub z.2⟩⟩

private lemma contDiff_affineMap (ψ : ℂ →ᵃ[ℝ] ℂ) {k : ℕ∞} : ContDiff ℝ k ψ := by
  have h_eq : (ψ : ℂ → ℂ) = fun z ↦ ψ 0 + ψ.linear z := funext fun z ↦ by
    have h := ψ.map_vadd 0 z; rw [vadd_eq_add, add_zero, vadd_eq_add, add_comm] at h; exact h
  rw [h_eq]; exact contDiff_const.add ψ.linear.toContinuousLinearMap.contDiff

theorem MemCkExt.comp_affineEquiv {k : ℕ∞} (ϕ : ℂ ≃ᵃ[ℝ] ℂ) {σ : Set ℂ} {f : σ → ℂ}
    (hf : MemCkExt k f) :
    MemCkExt k (fun w : ϕ '' σ ↦
      f ⟨ϕ.symm w.1, by obtain ⟨z, hz, hzw⟩ := w.2; rw [← hzw]; simpa using hz⟩) := by
  obtain ⟨U, g, hU, hσU, hg, hfg⟩ := hf
  refine ⟨ϕ.symm ⁻¹' U, g ∘ ϕ.symm,
    hU.preimage (contDiff_affineMap ϕ.symm.toAffineMap (k := 0)).continuous,
    fun w hw ↦ by obtain ⟨z, hz, rfl⟩ := hw; simpa using hσU hz,
    hg.comp (contDiff_affineMap ϕ.symm.toAffineMap).contDiffOn fun _ h ↦ h, fun w ↦ ?_⟩
  exact hfg ⟨ϕ.symm w.1, by obtain ⟨z, hz, hzw⟩ := w.2; rw [← hzw]; simpa using hz⟩

/-- Every bivariate polynomial in `polySubalgebra σ hσ` is smooth (`MemCkExt ⊤`). -/
theorem memCkExt_of_mem_polySubalgebra {σ : Set ℂ} {hσ : Bornology.IsBounded σ}
    {f : PlanarBV σ} (hf : f ∈ polySubalgebra σ hσ) : MemCkExt (⊤ : ℕ∞) (f : σ → ℂ) := by
  change f ∈ Algebra.adjoin ℂ {coordRe σ hσ, coordIm σ hσ} at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact MemCkExt.of_contDiff (Complex.ofRealCLM.comp Complex.reCLM).contDiff
    · exact MemCkExt.of_contDiff (Complex.ofRealCLM.comp Complex.imCLM).contDiff
  | algebraMap r => exact MemCkExt.const (⊤ : ℕ∞) r
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy

private lemma coe_nnnorm_eq_ofReal_norm (w : ℂ) : (‖w‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖w‖ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg w)]; rfl

/-- On any compact convex planar set `σ`, every `C^1` function is Lipschitz (`C^1(σ) ⊆ Lip(σ)`). -/
theorem memPlanarLip_of_memCkExt_one_of_convex {σ : Set ℂ} (hσ_comp : IsCompact σ)
    (hσ_conv : Convex ℝ σ) {f : σ → ℂ} (hf : MemCkExt 1 f) : MemPlanarLip f := by
  obtain ⟨F, hF, hFf⟩ := (memCkExt_iff_exists_contDiff hσ_comp).mp hf
  rcases σ.eq_empty_or_nonempty with rfl | hσ_ne
  · exact ⟨(eSupNorm_le_iff.mpr fun z ↦ isEmptyElim z).trans_lt ENNReal.zero_lt_top,
      by simp [ePlanarLipConst_def]⟩
  · obtain ⟨z₀, _, hmax_F⟩ :=
      hσ_comp.exists_isMaxOn hσ_ne (continuous_norm.comp hF.continuous).continuousOn
    have hsup : eSupNorm f ≤ ENNReal.ofReal ‖F z₀‖ := eSupNorm_le_iff.mpr fun z ↦ by
      rw [coe_nnnorm_eq_ofReal_norm, hFf z]; exact ENNReal.ofReal_le_ofReal (hmax_F z.2)
    have hfd : ContDiff ℝ (0 : ℕ∞) (fun z : ℂ ↦ fderiv ℝ F z) :=
      hF.fderiv_right (le_rfl : (0 : WithTop ℕ∞) + 1 ≤ (1 : ℕ∞))
    obtain ⟨w₀, _, hmax_df⟩ :=
      hσ_comp.exists_isMaxOn hσ_ne (continuous_norm.comp hfd.continuous).continuousOn
    have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
    have hlip : ePlanarLipConst f ≤ ENNReal.ofReal ‖fderiv ℝ F w₀‖ :=
      ePlanarLipConst_le_iff.mpr fun z w ↦ by
        have hmv := hσ_conv.norm_image_sub_le_of_norm_fderiv_le
          (fun u _ ↦ hdiff u) (fun _ hu ↦ hmax_df hu) w.2 z.2
        rw [edist_dist, dist_eq_norm, hFf z, hFf w, show edist z w = ENNReal.ofReal ‖(z : ℂ) - w‖
          from by change edist (z : ℂ) (w : ℂ) = _; rw [edist_dist, dist_eq_norm],
          ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hmv
    exact ⟨hsup.trans_lt ENNReal.ofReal_lt_top, hlip.trans_lt ENNReal.ofReal_lt_top⟩

/-! ### Closed rectangles, `unitSquare`, and inclusion `C^2(R) ⊆ AC(R)` -/

@[simp, grind =]
theorem isClosedRectangle_iff {R : Set ℂ} :
    IsClosedRectangle R ↔
      ∃ a b c d : ℝ, a ≤ b ∧ c ≤ d ∧
        R = {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d} := Iff.rfl

private def mkComplex (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

@[simp] private lemma mkComplex_re (x y : ℝ) : (mkComplex x y).re = x := by simp [mkComplex]
@[simp] private lemma mkComplex_im (x y : ℝ) : (mkComplex x y).im = y := by simp [mkComplex]
@[simp] private lemma mkComplex_re_im (z : ℂ) : mkComplex z.re z.im = z := by
  apply Complex.ext <;> simp [mkComplex]
@[simp] private lemma mkComplex_zero_zero : mkComplex 0 0 = 0 := by simp [mkComplex]

theorem IsClosedRectangle.isCompact {R : Set ℂ} (hR : IsClosedRectangle R) : IsCompact R := by
  obtain ⟨a, b, c, d, _, _, rfl⟩ := hR
  have himg : (fun p : ℝ × ℝ ↦ mkComplex p.1 p.2) '' (Set.Icc a b ×ˢ Set.Icc c d) =
      {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d} := by
    ext z
    refine ⟨fun ⟨⟨x, y⟩, hxy, h⟩ ↦ ?_, fun hz ↦ ⟨(z.re, z.im), hz, mkComplex_re_im z⟩⟩
    rw [← h]; exact ⟨by simpa using hxy.1, by simpa using hxy.2⟩
  rw [← himg]
  exact (isCompact_Icc.prod isCompact_Icc).image
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))

theorem IsClosedRectangle.isBounded {R : Set ℂ} (hR : IsClosedRectangle R) :
    Bornology.IsBounded R := hR.isCompact.isBounded

theorem IsClosedRectangle.convex {R : Set ℂ} (hR : IsClosedRectangle R) : Convex ℝ R := by
  obtain ⟨a, b, c, d, _, _, rfl⟩ := hR
  change Convex ℝ (Complex.reCLM ⁻¹' Set.Icc a b ∩ Complex.imCLM ⁻¹' Set.Icc c d)
  exact ((convex_Icc a b).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc c d).linear_preimage Complex.imCLM.toLinearMap)

theorem IsPlanarRectangle.isCompact {R : Set ℂ} (hR : IsPlanarRectangle R) : IsCompact R :=
  let ⟨_, _, hR₀, he, h⟩ := isPlanarRectangle_iff.mp hR; h ▸ hR₀.isCompact.image he.continuous
theorem IsPlanarRectangle.isBounded {R : Set ℂ} (hR : IsPlanarRectangle R) :
    Bornology.IsBounded R := hR.isCompact.isBounded
theorem IsPlanarRectangle.convex {R : Set ℂ} (hR : IsPlanarRectangle R) : Convex ℝ R :=
  let ⟨e, _, hR₀, _, h⟩ := isPlanarRectangle_iff.mp hR; h ▸ hR₀.convex.affine_image e.toAffineMap

/-- The closed unit square `[0, 1] × [0, 1]` in `ℂ`. -/
def unitSquare : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Icc 0 1 ∧ z.im ∈ Set.Icc 0 1}

theorem unitSquare_def : unitSquare = {z : ℂ | z.re ∈ Set.Icc 0 1 ∧ z.im ∈ Set.Icc 0 1} := by rfl

@[simp, grind =]
theorem mem_unitSquare_iff {z : ℂ} :
    z ∈ unitSquare ↔ z.re ∈ Set.Icc 0 1 ∧ z.im ∈ Set.Icc 0 1 := by rfl

theorem isClosedRectangle_unitSquare : IsClosedRectangle unitSquare :=
  ⟨0, 1, 0, 1, zero_le_one, zero_le_one, rfl⟩

theorem isCompact_unitSquare : IsCompact unitSquare := isClosedRectangle_unitSquare.isCompact
theorem convex_unitSquare : Convex ℝ unitSquare := isClosedRectangle_unitSquare.convex
theorem zero_mem_unitSquare : (0 : ℂ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩

section UnitSquareApproximation

private def partialX (G : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ G z 1
private def partialY (G : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ G z Complex.I

private lemma hasDerivAt_line_x {G : ℂ → ℝ} (hG : Differentiable ℝ G) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ G (mkComplex t y)) (partialX G (mkComplex x y)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ mkComplex t y) 1 x := by
    rw [show (fun t : ℝ ↦ mkComplex t y) = fun t : ℝ ↦ t • (1 : ℂ) + (y : ℂ) * Complex.I from
      funext fun t ↦ by simp [mkComplex, Complex.real_smul]]
    simpa using ((hasDerivAt_id x).smul_const (1 : ℂ)).add_const ((y : ℂ) * Complex.I)
  exact (hG (mkComplex x y)).hasFDerivAt.comp_hasDerivAt x hd

private lemma hasDerivAt_line_y {G : ℂ → ℝ} (hG : Differentiable ℝ G) (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ G (mkComplex x s)) (partialY G (mkComplex x y)) y := by
  have hd : HasDerivAt (fun s : ℝ ↦ mkComplex x s) Complex.I y := by
    rw [show (fun s : ℝ ↦ mkComplex x s) = fun s : ℝ ↦ (x : ℂ) + s • Complex.I from
      funext fun s ↦ by simp [mkComplex, Complex.real_smul]]
    simpa using ((hasDerivAt_id y).smul_const Complex.I).const_add (x : ℂ)
  exact (hG (mkComplex x y)).hasFDerivAt.comp_hasDerivAt y hd

private lemma contDiff_partialX (m n : ℕ∞) {G : ℂ → ℝ} (hG : ContDiff ℝ n G)
    (hmn : (m : WithTop ℕ∞) + 1 ≤ n) : ContDiff ℝ m (partialX G) :=
  (hG.contDiff_fderiv_apply hmn).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_partialY (m n : ℕ∞) {G : ℂ → ℝ} (hG : ContDiff ℝ n G)
    (hmn : (m : WithTop ℕ∞) + 1 ≤ n) : ContDiff ℝ m (partialY G) :=
  (hG.contDiff_fderiv_apply hmn).comp (contDiff_id.prodMk contDiff_const)

private lemma partialX_partialY_eq_partialY_partialX {F : ℂ → ℝ} (hF : ContDiff ℝ (2 : ℕ∞) F)
    (z : ℂ) : partialX (partialY F) z = partialY (partialX F) z := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := (1 : ℕ∞))
      (le_rfl : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ∞))).differentiable one_ne_zero z
  have hd_px : HasFDerivAt (partialX F)
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ F) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z hdf.hasFDerivAt
  have hd_py : HasFDerivAt (partialY F)
      ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp (fderiv ℝ (fderiv ℝ F) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp z hdf.hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ F z := hF.contDiffAt.isSymmSndFDerivAt (by simp)
  calc partialX (partialY F) z
      = fderiv ℝ (fderiv ℝ F) z 1 Complex.I := by
          simpa [partialX] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) hd_py.fderiv
    _ = fderiv ℝ (fderiv ℝ F) z Complex.I 1 := hsymm.eq 1 Complex.I
    _ = partialY (partialX F) z := by
          simpa [partialY] using (congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L Complex.I) hd_px.fderiv).symm

private def evalRealPoly (P : MvPolynomial (Fin 2) ℝ) (z : ℂ) : ℝ :=
  MvPolynomial.eval ![z.re, z.im] P

@[simp] private lemma evalRealPoly_C (a : ℝ) (z : ℂ) : evalRealPoly (MvPolynomial.C a) z = a := by
  simp [evalRealPoly]
@[simp] private lemma evalRealPoly_zero (z : ℂ) : evalRealPoly 0 z = 0 := by simp [evalRealPoly]
@[simp] private lemma evalRealPoly_add (P Q : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    evalRealPoly (P + Q) z = evalRealPoly P z + evalRealPoly Q z := by simp [evalRealPoly]
@[simp] private lemma evalRealPoly_mul (P Q : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    evalRealPoly (P * Q) z = evalRealPoly P z * evalRealPoly Q z := by simp [evalRealPoly]
@[simp] private lemma evalRealPoly_X_zero (z : ℂ) :
    evalRealPoly (MvPolynomial.X 0) z = z.re := by simp [evalRealPoly]
@[simp] private lemma evalRealPoly_X_one (z : ℂ) :
    evalRealPoly (MvPolynomial.X 1) z = z.im := by simp [evalRealPoly]

private lemma hasFDerivAt_evalRealPoly (P : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    HasFDerivAt (evalRealPoly P)
      (evalRealPoly (MvPolynomial.pderiv 0 P) z • Complex.reCLM +
        evalRealPoly (MvPolynomial.pderiv 1 P) z • Complex.imCLM) z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.pderiv_C, evalRealPoly_zero, zero_smul, add_zero]
    rw [show evalRealPoly (MvPolynomial.C a) = fun _ ↦ a from funext (evalRealPoly_C a)]
    exact hasFDerivAt_const (𝕜 := ℝ) a z
  | add P Q hP hQ =>
    rw [show evalRealPoly (P + Q) = fun w ↦ evalRealPoly P w + evalRealPoly Q w from
      funext (evalRealPoly_add P Q)]
    convert hP.add hQ using 1; ext w; simp [add_mul]; ring
  | mul_X P i hP =>
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [show evalRealPoly (P * MvPolynomial.X 0) =
          fun w ↦ evalRealPoly P w * Complex.reCLM w from funext fun w ↦ by simp]
      convert hP.mul (Complex.reCLM.hasFDerivAt (x := z)) using 1; ext w; simp; ring
    · simp only [Fin.mk_one]
      rw [show evalRealPoly (P * MvPolynomial.X 1) =
          fun w ↦ evalRealPoly P w * Complex.imCLM w from funext fun w ↦ by simp]
      convert hP.mul (Complex.imCLM.hasFDerivAt (x := z)) using 1; ext w; simp; ring

private lemma differentiable_evalRealPoly (P : MvPolynomial (Fin 2) ℝ) :
    Differentiable ℝ (evalRealPoly P) := fun z ↦ (hasFDerivAt_evalRealPoly P z).differentiableAt

private lemma continuous_evalRealPoly (P : MvPolynomial (Fin 2) ℝ) :
    Continuous (evalRealPoly P) := (differentiable_evalRealPoly P).continuous

private lemma partialX_evalRealPoly (P : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    partialX (evalRealPoly P) z = evalRealPoly (MvPolynomial.pderiv 0 P) z := by
  simpa [partialX] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) (hasFDerivAt_evalRealPoly P z).fderiv

private lemma partialY_evalRealPoly (P : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    partialY (evalRealPoly P) z = evalRealPoly (MvPolynomial.pderiv 1 P) z := by
  simpa [partialY] using
    congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L Complex.I) (hasFDerivAt_evalRealPoly P z).fderiv

private def intPoly (i : Fin 2) (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  P.coeff.sum fun s a ↦ MvPolynomial.monomial (s + Finsupp.single i 1) (a / (s i + 1 : ℝ))

@[simp] private lemma intPoly_zero (i : Fin 2) : intPoly i 0 = 0 := by simp [intPoly]

private lemma intPoly_add (i : Fin 2) (P Q : MvPolynomial (Fin 2) ℝ) :
    intPoly i (P + Q) = intPoly i P + intPoly i Q := by
  change (P.coeff + Q.coeff).sum _ = _
  exact Finsupp.sum_add_index' (fun _ ↦ by rw [zero_div, map_zero])
    (fun _ _ _ ↦ by rw [add_div, map_add])

private lemma intPoly_monomial (i : Fin 2) (s : Fin 2 →₀ ℕ) (a : ℝ) :
    intPoly i (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s + Finsupp.single i 1) (a / (s i + 1 : ℝ)) :=
  MvPolynomial.sum_monomial_eq (by rw [zero_div, map_zero])

private lemma pderiv_intPoly_self (i : Fin 2) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv i (intPoly i P) = P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [intPoly_add, map_add, hP, hQ]
  | monomial s a =>
    rw [intPoly_monomial, MvPolynomial.pderiv_monomial, add_tsub_cancel_right]
    have hsi : ((s + Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℝ) = (s i : ℝ) + 1 := by simp
    rw [hsi, div_mul_cancel₀ a (by positivity)]

private lemma pderiv_intPoly_ne {i j : Fin 2} (hij : j ≠ i) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv j (intPoly i P) = intPoly i (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [intPoly_add, map_add, map_add, intPoly_add, hP, hQ]
  | monomial s a =>
    rw [intPoly_monomial, MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
      intPoly_monomial]
    have hsj : (s + Finsupp.single i 1 : Fin 2 →₀ ℕ) j = s j := by simp [hij.symm]
    have hsi : (s - Finsupp.single j 1 : Fin 2 →₀ ℕ) i = s i := by simp [hij]
    rw [hsj, hsi]
    rcases eq_or_ne (s j) 0 with h0 | hne
    · simp [h0]
    · have hexp : (s + Finsupp.single i 1 - Finsupp.single j 1 : Fin 2 →₀ ℕ) =
          s - Finsupp.single j 1 + Finsupp.single i 1 := by
        ext k; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hkj : j = k
        · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
        · simp [hkj]
      rw [hexp, div_mul_eq_mul_div]

private lemma evalRealPoly_intPoly_zero (P : MvPolynomial (Fin 2) ℝ) (y : ℝ) :
    evalRealPoly (intPoly 0 P) (mkComplex 0 y) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [intPoly_add, evalRealPoly_add, hP, hQ, add_zero]
  | monomial s a =>
    rw [intPoly_monomial]
    simp only [evalRealPoly, MvPolynomial.eval_monomial, mkComplex_re, mkComplex_im,
      Finsupp.prod_pow, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finsupp.add_apply, Finsupp.single_eq_same, zero_pow (Nat.succ_ne_zero (s 0)),
      zero_mul, mul_zero]

private lemma evalRealPoly_intPoly_one (P : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    evalRealPoly (intPoly 1 P) (mkComplex x 0) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [intPoly_add, evalRealPoly_add, hP, hQ, add_zero]
  | monomial s a =>
    rw [intPoly_monomial]
    simp only [evalRealPoly, MvPolynomial.eval_monomial, mkComplex_re, mkComplex_im,
      Finsupp.prod_pow, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finsupp.add_apply, Finsupp.single_eq_same, zero_pow (Nat.succ_ne_zero (s 1)), mul_zero]

private lemma evalRealPoly_intPoly_zero_eq_integral (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    evalRealPoly (intPoly 0 P) (mkComplex x y) =
      ∫ t in (0 : ℝ)..x, evalRealPoly P (mkComplex t y) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ evalRealPoly (intPoly 0 P) (mkComplex u y))
        (evalRealPoly P (mkComplex t y)) t := fun t _ ↦ by
    simpa [partialX_evalRealPoly, pderiv_intPoly_self] using
      hasDerivAt_line_x (differentiable_evalRealPoly (intPoly 0 P)) t y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_evalRealPoly P).comp
      (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable 0 x),
    evalRealPoly_intPoly_zero, sub_zero]

private lemma evalRealPoly_intPoly_one_eq_integral (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    evalRealPoly (intPoly 1 P) (mkComplex x y) =
      ∫ s in (0 : ℝ)..y, evalRealPoly P (mkComplex x s) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun u : ℝ ↦ evalRealPoly (intPoly 1 P) (mkComplex x u))
        (evalRealPoly P (mkComplex x s)) s := fun s _ ↦ by
    simpa [partialY_evalRealPoly, pderiv_intPoly_self] using
      hasDerivAt_line_y (differentiable_evalRealPoly (intPoly 1 P)) x s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_evalRealPoly P).comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 y),
    evalRealPoly_intPoly_one, sub_zero]

private def setYZero : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, 0]

private def setXZero : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![0, MvPolynomial.X 1]

private lemma evalRealPoly_setYZero (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    evalRealPoly (setYZero P) (mkComplex x y) = evalRealPoly P (mkComplex x 0) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [setYZero]
  | add P Q hP hQ => rw [map_add, evalRealPoly_add, evalRealPoly_add, hP, hQ]
  | mul_X P i hP =>
    fin_cases i
    · change evalRealPoly (setYZero (P * MvPolynomial.X 0)) (mkComplex x y) =
        evalRealPoly (P * MvPolynomial.X 0) (mkComplex x 0)
      rw [map_mul, evalRealPoly_mul, evalRealPoly_mul, hP]; simp [setYZero]
    · change evalRealPoly (setYZero (P * MvPolynomial.X 1)) (mkComplex x y) =
        evalRealPoly (P * MvPolynomial.X 1) (mkComplex x 0)
      rw [map_mul, evalRealPoly_mul, evalRealPoly_mul]; simp [setYZero]

private lemma evalRealPoly_setXZero (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    evalRealPoly (setXZero P) (mkComplex x y) = evalRealPoly P (mkComplex 0 y) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [setXZero]
  | add P Q hP hQ => rw [map_add, evalRealPoly_add, evalRealPoly_add, hP, hQ]
  | mul_X P i hP =>
    fin_cases i
    · change evalRealPoly (setXZero (P * MvPolynomial.X 0)) (mkComplex x y) =
        evalRealPoly (P * MvPolynomial.X 0) (mkComplex 0 y)
      rw [map_mul, evalRealPoly_mul, evalRealPoly_mul]; simp [setXZero]
    · change evalRealPoly (setXZero (P * MvPolynomial.X 1)) (mkComplex x y) =
        evalRealPoly (P * MvPolynomial.X 1) (mkComplex 0 y)
      rw [map_mul, evalRealPoly_mul, evalRealPoly_mul, hP]; simp [setXZero]

private lemma pderiv_one_setYZero (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv 1 (setYZero P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [setYZero]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, add_zero]
  | mul_X P i hP =>
    fin_cases i <;> dsimp only <;> rw [map_mul, MvPolynomial.pderiv_mul, hP, zero_mul, zero_add] <;>
      simp [setYZero]

private lemma pderiv_zero_setXZero (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv 0 (setXZero P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [setXZero]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, add_zero]
  | mul_X P i hP =>
    fin_cases i <;> dsimp only <;> rw [map_mul, MvPolynomial.pderiv_mul, hP, zero_mul, zero_add] <;>
      simp [setXZero]

private lemma exists_mvPolynomial_approx_unitSquare {f : ℂ → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, ∀ z ∈ unitSquare, |evalRealPoly Q z - f z| ≤ ε := by
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] C(unitSquare, ℝ) :=
    { toFun := fun Q ↦ ⟨fun z ↦ evalRealPoly Q z.1,
        (continuous_evalRealPoly Q).comp continuous_subtype_val⟩
      map_one' := by ext z; simp [evalRealPoly]
      map_mul' := fun _ _ ↦ by ext z; simp [evalRealPoly]
      map_zero' := by ext z; simp [evalRealPoly]
      map_add' := fun _ _ ↦ by ext z; simp [evalRealPoly]
      commutes' := fun r ↦ by ext z; simp [evalRealPoly] }
  let X0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  have hsep : φ.range.SeparatesPoints := fun z w hzw ↦ by
    rcases not_and_or.mp (Complex.ext_iff.not.mp (Subtype.coe_ne_coe.mpr hzw)) with hre | him
    · exact ⟨(φ X0 : unitSquare → ℝ), ⟨φ X0, ⟨X0, rfl⟩, rfl⟩, by simpa [φ, X0] using hre⟩
    · exact ⟨(φ X1 : unitSquare → ℝ), ⟨φ X1, ⟨X1, rfl⟩, rfl⟩, by simpa [φ, X1] using him⟩
  have hcomp : CompactSpace unitSquare := isCompact_iff_compactSpace.mp isCompact_unitSquare
  obtain ⟨⟨_, Q, rfl⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints φ.range hsep
      (fun z : unitSquare ↦ f z.1) (hf.comp continuous_subtype_val) ε hε
  exact ⟨Q, fun z hz ↦ (hg ⟨z, hz⟩).le⟩

private lemma ftc_line_x {G : ℂ → ℝ} (hG : ContDiff ℝ (1 : ℕ∞) G) (x y : ℝ) :
    G (mkComplex x y) - G (mkComplex 0 y) = ∫ t in (0 : ℝ)..x, partialX G (mkComplex t y) := by
  have hcont := (contDiff_partialX 0 1 hG (le_rfl : (0 : WithTop ℕ∞) + 1 ≤ (1 : ℕ∞))).continuous
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_line_x (hG.differentiable one_ne_zero) t y)
    ((hcont.comp (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable 0 x)).symm

private lemma ftc_line_y {G : ℂ → ℝ} (hG : ContDiff ℝ (1 : ℕ∞) G) (x y : ℝ) :
    G (mkComplex x y) - G (mkComplex x 0) = ∫ s in (0 : ℝ)..y, partialY G (mkComplex x s) := by
  have hcont := (contDiff_partialY 0 1 hG (le_rfl : (0 : WithTop ℕ∞) + 1 ≤ (1 : ℕ∞))).continuous
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_line_y (hG.differentiable one_ne_zero) x s)
    ((hcont.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 y)).symm

private lemma abs_integral_sub_le {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    {x C : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |u t - v t| ≤ C) :
    |(∫ t in (0 : ℝ)..x, u t) - (∫ t in (0 : ℝ)..x, v t)| ≤ C := by
  rw [← intervalIntegral.integral_sub (hu.intervalIntegrable 0 x) (hv.intervalIntegrable 0 x)]
  have huIoc : ∀ t ∈ Set.uIoc 0 x, ‖u t - v t‖ ≤ C := fun t ht ↦ by
    rw [Set.uIoc_of_le hx.1] at ht; rw [Real.norm_eq_abs]; exact hb t ⟨ht.1.le, ht.2.trans hx.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const huIoc
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at h
  exact h.trans (mul_le_of_le_one_right hC hx.2)

private lemma abs_add_three_sub_le (a b₁ c₁ b₂ c₂ d₁ d₂ : ℝ)
    (hb : |b₁ - b₂| ≤ d₁) (hc : |c₁ - c₂| ≤ d₂) :
    |a + b₁ + c₁ - (a + b₂ + c₂)| ≤ d₁ + d₂ := by
  rw [show a + b₁ + c₁ - (a + b₂ + c₂) = (b₁ - b₂) + (c₁ - c₂) by ring]
  exact (abs_add_le _ _).trans (add_le_add hb hc)

private lemma real_poly_approx_c1_unitSquare {F : ℂ → ℝ} (hF : ContDiff ℝ (2 : ℕ∞) F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MvPolynomial (Fin 2) ℝ,
      (∀ z ∈ unitSquare, |F z - evalRealPoly P z| ≤ 4 * δ) ∧
      (∀ z w : unitSquare,
        |(F z.1 - evalRealPoly P z.1) - (F w.1 - evalRealPoly P w.1)| ≤
          Real.sqrt 13 * δ * ‖(z : ℂ) - w‖) := by
  have hFx_c1 := contDiff_partialX 1 2 hF (le_rfl : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ∞))
  have hFy_c1 := contDiff_partialY 1 2 hF (le_rfl : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ∞))
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ (1 : ℕ∞) := le_rfl
  have hFxx_c := (contDiff_partialX 0 1 hFx_c1 h01).continuous
  have hFxy_c := (contDiff_partialY 0 1 hFx_c1 h01).continuous
  have hFyy_c := (contDiff_partialY 0 1 hFy_c1 h01).continuous
  obtain ⟨g_xx, hg_xx⟩ := exists_mvPolynomial_approx_unitSquare hFxx_c hδ
  obtain ⟨g_xy, hg_xy⟩ := exists_mvPolynomial_approx_unitSquare hFxy_c hδ
  obtain ⟨g_yy, hg_yy⟩ := exists_mvPolynomial_approx_unitSquare hFyy_c hδ
  let H_x : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (partialX F 0) + intPoly 0 (setYZero g_xx) + intPoly 1 g_xy
  let H_y : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (partialY F 0) + intPoly 0 g_xy + intPoly 1 (setXZero g_yy)
  let P : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (F 0) + intPoly 0 (setYZero H_x) + intPoly 1 H_y
  have hcx : ∀ y : ℝ, Continuous fun t : ℝ ↦ mkComplex t y :=
    fun _ ↦ Complex.continuous_ofReal.add continuous_const
  have hcy : ∀ x : ℝ, Continuous fun s : ℝ ↦ mkComplex x s :=
    fun _ ↦ continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hFx_approx : ∀ z ∈ unitSquare, |partialX F z - evalRealPoly H_x z| ≤ 2 * δ := by
    intro z ⟨hx, hy⟩; rw [← mkComplex_re_im z]
    have hdec : partialX F (mkComplex z.re z.im) = partialX F 0 +
        (∫ t in (0 : ℝ)..z.re, partialX (partialX F) (mkComplex t 0)) +
        (∫ s in (0 : ℝ)..z.im, partialY (partialX F) (mkComplex z.re s)) := by
      have h1 := ftc_line_x hFx_c1 z.re 0; rw [mkComplex_zero_zero] at h1
      linarith [ftc_line_y hFx_c1 z.re z.im]
    have hval : evalRealPoly H_x (mkComplex z.re z.im) = partialX F 0 +
        (∫ t in (0 : ℝ)..z.re, evalRealPoly g_xx (mkComplex t 0)) +
        (∫ s in (0 : ℝ)..z.im, evalRealPoly g_xy (mkComplex z.re s)) := by
      simp only [H_x, evalRealPoly_add, evalRealPoly_C, evalRealPoly_intPoly_zero_eq_integral,
        evalRealPoly_intPoly_one_eq_integral]
      congr 2; exact intervalIntegral.integral_congr fun t _ ↦ evalRealPoly_setYZero g_xx t z.im
    rw [hdec, hval, two_mul]
    exact abs_add_three_sub_le _ _ _ _ _ _ _
      (abs_integral_sub_le (hFxx_c.comp (hcx 0)) ((continuous_evalRealPoly g_xx).comp (hcx 0))
        hx hδ.le fun t ht ↦ by
          rw [abs_sub_comm]; exact hg_xx (mkComplex t 0) ⟨by simpa using ht, by simp⟩)
      (abs_integral_sub_le (hFxy_c.comp (hcy z.re))
        ((continuous_evalRealPoly g_xy).comp (hcy z.re)) hy hδ.le fun s hs ↦ by
          rw [abs_sub_comm]; exact hg_xy (mkComplex z.re s) ⟨by simpa using hx, by simpa using hs⟩)
  have hFy_approx : ∀ z ∈ unitSquare, |partialY F z - evalRealPoly H_y z| ≤ 2 * δ := by
    intro z ⟨hx, hy⟩; rw [← mkComplex_re_im z]
    have hdec : partialY F (mkComplex z.re z.im) = partialY F 0 +
        (∫ t in (0 : ℝ)..z.re, partialY (partialX F) (mkComplex t z.im)) +
        (∫ s in (0 : ℝ)..z.im, partialY (partialY F) (mkComplex 0 s)) := by
      have h1 := ftc_line_y hFy_c1 0 z.im; rw [mkComplex_zero_zero] at h1
      have h2 := ftc_line_x hFy_c1 z.re z.im
      rw [intervalIntegral.integral_congr fun t _ ↦
        partialX_partialY_eq_partialY_partialX hF (mkComplex t z.im)] at h2
      linarith
    have hval : evalRealPoly H_y (mkComplex z.re z.im) = partialY F 0 +
        (∫ t in (0 : ℝ)..z.re, evalRealPoly g_xy (mkComplex t z.im)) +
        (∫ s in (0 : ℝ)..z.im, evalRealPoly g_yy (mkComplex 0 s)) := by
      simp only [H_y, evalRealPoly_add, evalRealPoly_C, evalRealPoly_intPoly_zero_eq_integral,
        evalRealPoly_intPoly_one_eq_integral]
      congr 1; exact intervalIntegral.integral_congr fun s _ ↦ evalRealPoly_setXZero g_yy z.re s
    rw [hdec, hval, two_mul]
    exact abs_add_three_sub_le _ _ _ _ _ _ _
      (abs_integral_sub_le (hFxy_c.comp (hcx z.im))
        ((continuous_evalRealPoly g_xy).comp (hcx z.im)) hx hδ.le fun t ht ↦ by
          rw [abs_sub_comm]; exact hg_xy (mkComplex t z.im) ⟨by simpa using ht, by simpa using hy⟩)
      (abs_integral_sub_le (hFyy_c.comp (hcy 0)) ((continuous_evalRealPoly g_yy).comp (hcy 0))
        hy hδ.le fun s hs ↦ by
          rw [abs_sub_comm]; exact hg_yy (mkComplex 0 s) ⟨by simp, by simpa using hs⟩)
  have hF_c1 : ContDiff ℝ (1 : ℕ∞) F := hF.of_le (WithTop.coe_le_coe.mpr (by decide))
  have hF_approx : ∀ z ∈ unitSquare, |F z - evalRealPoly P z| ≤ 4 * δ := by
    intro z ⟨hx, hy⟩; rw [← mkComplex_re_im z]
    have hdec : F (mkComplex z.re z.im) = F 0 +
        (∫ t in (0 : ℝ)..z.re, partialX F (mkComplex t 0)) +
        (∫ s in (0 : ℝ)..z.im, partialY F (mkComplex z.re s)) := by
      have h1 := ftc_line_x hF_c1 z.re 0; rw [mkComplex_zero_zero] at h1
      linarith [ftc_line_y hF_c1 z.re z.im]
    have hval : evalRealPoly P (mkComplex z.re z.im) = F 0 +
        (∫ t in (0 : ℝ)..z.re, evalRealPoly H_x (mkComplex t 0)) +
        (∫ s in (0 : ℝ)..z.im, evalRealPoly H_y (mkComplex z.re s)) := by
      simp only [P, evalRealPoly_add, evalRealPoly_C, evalRealPoly_intPoly_zero_eq_integral,
        evalRealPoly_intPoly_one_eq_integral]
      congr 2; exact intervalIntegral.integral_congr fun t _ ↦ evalRealPoly_setYZero H_x t z.im
    rw [hdec, hval, show 4 * δ = 2 * δ + 2 * δ by ring]
    exact abs_add_three_sub_le _ _ _ _ _ _ _
      (abs_integral_sub_le (hFx_c1.continuous.comp (hcx 0))
        ((continuous_evalRealPoly H_x).comp (hcx 0)) hx (by positivity) fun t ht ↦
          hFx_approx (mkComplex t 0) ⟨by simpa using ht, by simp⟩)
      (abs_integral_sub_le (hFy_c1.continuous.comp (hcy z.re))
        ((continuous_evalRealPoly H_y).comp (hcy z.re)) hy (by positivity) fun s hs ↦
          hFy_approx (mkComplex z.re s) ⟨by simpa using hx, by simpa using hs⟩)
  have hpderiv_Hy : MvPolynomial.pderiv 0 H_y = g_xy := by
    simp only [H_y, map_add, MvPolynomial.pderiv_C, zero_add, pderiv_intPoly_self]
    rw [pderiv_intPoly_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_zero_setXZero, intPoly_zero,
      add_zero]
  have hpderiv_Px : MvPolynomial.pderiv 0 P = setYZero H_x + intPoly 1 g_xy := by
    simp only [P, map_add, MvPolynomial.pderiv_C, zero_add, pderiv_intPoly_self]
    rw [pderiv_intPoly_ne (by decide : (0 : Fin 2) ≠ 1), hpderiv_Hy]
  have hpderiv_Py : MvPolynomial.pderiv 1 P = H_y := by
    simp only [P, map_add, MvPolynomial.pderiv_C, zero_add, pderiv_intPoly_self]
    rw [pderiv_intPoly_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_one_setYZero, intPoly_zero,
      zero_add]
  have hPx_approx : ∀ z ∈ unitSquare,
      |partialX F z - partialX (evalRealPoly P) z| ≤ 3 * δ := by
    intro z ⟨hx, hy⟩
    rw [partialX_evalRealPoly, hpderiv_Px, ← mkComplex_re_im z, evalRealPoly_add,
      evalRealPoly_setYZero, evalRealPoly_intPoly_one_eq_integral]
    have hFx_line := ftc_line_y hFx_c1 z.re z.im
    have hb1 := hFx_approx (mkComplex z.re 0) ⟨by simpa using hx, by simp⟩
    have hb2 : |(∫ s in (0 : ℝ)..z.im, partialY (partialX F) (mkComplex z.re s)) -
        (∫ s in (0 : ℝ)..z.im, evalRealPoly g_xy (mkComplex z.re s))| ≤ δ :=
      abs_integral_sub_le (hFxy_c.comp (hcy z.re))
        ((continuous_evalRealPoly g_xy).comp (hcy z.re)) hy hδ.le fun s hs ↦ by
          rw [abs_sub_comm]; exact hg_xy (mkComplex z.re s) ⟨by simpa using hx, by simpa using hs⟩
    rw [show partialX F (mkComplex z.re z.im) -
          (evalRealPoly H_x (mkComplex z.re 0) +
            ∫ s in (0 : ℝ)..z.im, evalRealPoly g_xy (mkComplex z.re s)) =
        (partialX F (mkComplex z.re 0) - evalRealPoly H_x (mkComplex z.re 0)) +
        ((∫ s in (0 : ℝ)..z.im, partialY (partialX F) (mkComplex z.re s)) -
          (∫ s in (0 : ℝ)..z.im, evalRealPoly g_xy (mkComplex z.re s))) by linarith]
    exact (abs_add_le _ _).trans (by linarith)
  have hPy_approx : ∀ z ∈ unitSquare,
      |partialY F z - partialY (evalRealPoly P) z| ≤ 2 * δ := fun z hz ↦ by
    rw [partialY_evalRealPoly, hpderiv_Py]; exact hFy_approx z hz
  let D : ℂ → ℝ := F - evalRealPoly P
  have hD_diff : Differentiable ℝ D :=
    (hF_c1.differentiable one_ne_zero).sub (differentiable_evalRealPoly P)
  have hD_fderiv : ∀ z ∈ unitSquare, ‖fderiv ℝ D z‖ ≤ Real.sqrt 13 * δ := fun z hz ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hw_eq : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    have hval : fderiv ℝ D z w =
        w.re * (partialX F z - partialX (evalRealPoly P) z) +
        w.im * (partialY F z - partialY (evalRealPoly P) z) := by
      have hfd_sub : fderiv ℝ D z = fderiv ℝ F z - fderiv ℝ (evalRealPoly P) z :=
        fderiv_sub (hF_c1.differentiable one_ne_zero z) (differentiable_evalRealPoly P z)
      conv_lhs => rw [hw_eq]
      rw [map_add, map_smul, map_smul, hfd_sub]; simp [partialX, partialY, smul_eq_mul]
    rw [Real.norm_eq_abs, hval]
    set ax : ℝ := partialX F z - partialX (evalRealPoly P) z
    set ay : ℝ := partialY F z - partialY (evalRealPoly P) z
    have hax : ax ^ 2 ≤ 9 * δ ^ 2 := by have h := abs_le.mp (hPx_approx z hz); nlinarith
    have hay : ay ^ 2 ≤ 4 * δ ^ 2 := by have h := abs_le.mp (hPy_approx z hz); nlinarith
    have hcs : (w.re * ax + w.im * ay) ^ 2 ≤ (ax ^ 2 + ay ^ 2) * ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg (w.re * ay - w.im * ax)]
    have hsq : (w.re * ax + w.im * ay) ^ 2 ≤ (Real.sqrt 13 * δ * ‖w‖) ^ 2 :=
      calc (w.re * ax + w.im * ay) ^ 2 ≤ (ax ^ 2 + ay ^ 2) * ‖w‖ ^ 2 := hcs
        _ ≤ (13 * δ ^ 2) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (Real.sqrt 13 * δ * ‖w‖) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
  exact ⟨P, hF_approx, fun z w ↦ by
    simpa [D, Pi.sub_apply, Real.norm_eq_abs] using
      convex_unitSquare.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hD_diff u) hD_fderiv
        w.2 z.2⟩

private lemma polyEval_map_ofReal_apply (P : MvPolynomial (Fin 2) ℝ) (z : unitSquare) :
    polyEvalAlgHom unitSquare isCompact_unitSquare.isBounded
      (MvPolynomial.map (algebraMap ℝ ℂ) P) z = (evalRealPoly P z.1 : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, polyEvalAlgHom_apply, MvPolynomial.eval_C, evalRealPoly_C]; rfl
  | add P Q hP hQ =>
    rw [map_add, map_add, PlanarBV.add_apply, evalRealPoly_add, Complex.ofReal_add, hP, hQ]
  | mul_X P i hP =>
    fin_cases i
    · simp only [Fin.zero_eta, map_mul, MvPolynomial.map_X, PlanarBV.mul_apply,
        polyEvalAlgHom_X_zero, coordRe_apply, evalRealPoly_mul, evalRealPoly_X_zero,
        Complex.ofReal_mul, hP]
    · simp only [Fin.mk_one, map_mul, MvPolynomial.map_X, PlanarBV.mul_apply,
        polyEvalAlgHom_X_one, coordIm_apply, evalRealPoly_mul, evalRealPoly_X_one,
        Complex.ofReal_mul, hP]

/-- Quantitative polynomial approximation in `PlanarLip unitSquare` for real-valued `F ∈ C^2(ℂ)`:
for every `ε > 0`, there exists a bivariate polynomial `p ∈ polySubalgebra unitSquare _` such that
`‖F|_{unitSquare} - p‖_{Lip([0, 1]^2)} < (4 + √13) ε`. -/
theorem exists_poly_lip_approx_unitSquare {F : ℂ → ℝ} (hF : ContDiff ℝ (2 : ℕ∞) F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : PlanarBV unitSquare)
      (hd : MemPlanarLip (fun z : unitSquare ↦ (F z.1 : ℂ) - p z)),
      p ∈ polySubalgebra unitSquare isCompact_unitSquare.isBounded ∧
      ‖(⟨fun z : unitSquare ↦ (F z.1 : ℂ) - p z, hd⟩ : PlanarLip unitSquare)‖ <
        (4 + Real.sqrt 13) * ε := by
  obtain ⟨P, hsup_P, hlip_P⟩ := real_poly_approx_c1_unitSquare hF (half_pos hε)
  let p : PlanarBV unitSquare :=
    polyEvalAlgHom unitSquare isCompact_unitSquare.isBounded
      (MvPolynomial.map (algebraMap ℝ ℂ) P)
  let d : unitSquare → ℂ := fun z ↦ (F z.1 : ℂ) - p z
  have hd_eq : ∀ z : unitSquare, d z = ((F z.1 - evalRealPoly P z.1 : ℝ) : ℂ) := fun z ↦ by
    dsimp [d, p]; rw [polyEval_map_ofReal_apply, Complex.ofReal_sub]
  have hesup : eSupNorm d ≤ ENNReal.ofReal (4 * (ε / 2)) := eSupNorm_le_iff.mpr fun z ↦ by
    rw [coe_nnnorm_eq_ofReal_norm, hd_eq z, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hsup_P z.1 z.2)
  have helip : ePlanarLipConst d ≤ ENNReal.ofReal (Real.sqrt 13 * (ε / 2)) :=
    ePlanarLipConst_le_iff.mpr fun z w ↦ by
      rw [edist_dist, dist_eq_norm, hd_eq z, hd_eq w, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show edist z w = ENNReal.ofReal ‖(z : ℂ) - w‖ from by
          change edist (z : ℂ) (w : ℂ) = _; rw [edist_dist, dist_eq_norm],
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hlip_P z w)
  have hd_mem : MemPlanarLip d :=
    ⟨hesup.trans_lt ENNReal.ofReal_lt_top, helip.trans_lt ENNReal.ofReal_lt_top⟩
  let dLip : PlanarLip unitSquare := ⟨d, hd_mem⟩
  have hsup_le : dLip.supNorm ≤ 4 * (ε / 2) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hesup).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hlip_le : dLip.lipConst ≤ Real.sqrt 13 * (ε / 2) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top helip).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine ⟨p, hd_mem, polyEvalAlgHom_range unitSquare isCompact_unitSquare.isBounded ▸
    ⟨MvPolynomial.map (algebraMap ℝ ℂ) P, rfl⟩, ?_⟩
  rw [PlanarLip.norm_def]
  nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 13 by norm_num)]

private lemma memPlanarAC_unitSquare_of_real_contDiff_two {F : ℂ → ℝ}
    (hF : ContDiff ℝ (2 : ℕ∞) F) :
    MemPlanarAC isCompact_unitSquare.isBounded (fun z : unitSquare ↦ (F z.1 : ℂ)) := by
  let h_bdd := isCompact_unitSquare.isBounded
  let f : unitSquare → ℂ := fun z ↦ (F z.1 : ℂ)
  have hf_c1 : MemCkExt 1 f := MemCkExt.of_contDiff
    (Complex.ofRealCLM.contDiff.comp (hF.of_le (WithTop.coe_le_coe.mpr (by decide))))
  let fBV : PlanarBV unitSquare :=
    (⟨f, memPlanarLip_of_memCkExt_one_of_convex isCompact_unitSquare convex_unitSquare hf_c1⟩ :
      PlanarLip unitSquare).toPlanarBV h_bdd
  refine (PlanarBV.memPlanarAC_iff (hσ := h_bdd) (f := fBV)).mpr
    (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  let M : ℝ := max 1 (coordId unitSquare h_bdd).variation
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hden_pos : 0 < M * (4 + Real.sqrt 13) :=
    mul_pos hM_pos (by linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 13 by norm_num)])
  obtain ⟨pBV, hd, hp_mem, hd_norm⟩ := exists_poly_lip_approx_unitSquare hF (div_pos hε hden_pos)
  let dLip : PlanarLip unitSquare := ⟨fun z ↦ (F z.1 : ℂ) - pBV z, hd⟩
  have hsub_eq : fBV - pBV = dLip.toPlanarBV h_bdd := by ext z; rfl
  refine ⟨pBV, hp_mem, ?_⟩
  rw [dist_eq_norm, hsub_eq]
  calc ‖dLip.toPlanarBV h_bdd‖
      ≤ M * ‖dLip‖ := dLip.norm_toPlanarBV_le h_bdd
    _ < M * ((4 + Real.sqrt 13) * (ε / (M * (4 + Real.sqrt 13)))) :=
        mul_lt_mul_of_pos_left hd_norm hM_pos
    _ = ε := by rw [← mul_assoc, mul_div_cancel₀ _ hden_pos.ne']

end UnitSquareApproximation

/-- For every globally `C^2` function `F : ℂ → ℂ`, its restriction to `unitSquare` belongs to
`AC([0, 1]^2)`. -/
theorem memPlanarAC_unitSquare_of_contDiff_two {F : ℂ → ℂ} (hF : ContDiff ℝ (2 : ℕ∞) F) :
    MemPlanarAC isCompact_unitSquare.isBounded (fun z : unitSquare ↦ F z.1) := by
  rw [memPlanarAC_iff_re_and_im]
  exact ⟨memPlanarAC_unitSquare_of_real_contDiff_two (Complex.reCLM.contDiff.comp hF),
    memPlanarAC_unitSquare_of_real_contDiff_two (Complex.imCLM.contDiff.comp hF)⟩

/-- Inclusion `C^2([0, 1]^2) ⊆ AC([0, 1]^2)` on the closed unit square. -/
theorem memPlanarAC_unitSquare_of_memCkExt_two {f : unitSquare → ℂ} (hf : MemCkExt 2 f) :
    MemPlanarAC isCompact_unitSquare.isBounded f := by
  obtain ⟨F, hF, hFf⟩ := (memCkExt_iff_exists_contDiff isCompact_unitSquare).mp hf
  simpa [show f = fun z : unitSquare ↦ F z.1 from funext hFf] using
    memPlanarAC_unitSquare_of_contDiff_two hF

private def rectAffineEquiv {a b c d : ℝ} (hab : a < b) (hcd : c < d) : ℂ ≃ᵃ[ℝ] ℂ :=
  let sx : ℝ := b - a
  let sy : ℝ := d - c
  have hsx : sx ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hsy : sy ≠ 0 := sub_ne_zero.mpr hcd.ne'
  { toFun := fun z ↦ mkComplex (a + sx * z.re) (c + sy * z.im)
    invFun := fun w ↦ mkComplex ((w.re - a) / sx) ((w.im - c) / sy)
    left_inv := fun z ↦ by
      apply Complex.ext <;> simp [mkComplex, mul_div_cancel_left₀ _ hsx,
        mul_div_cancel_left₀ _ hsy]
    right_inv := fun w ↦ by
      apply Complex.ext <;> simp [mkComplex, mul_div_cancel₀ _ hsx, mul_div_cancel₀ _ hsy]
    linear :=
      { toFun := fun z ↦ mkComplex (sx * z.re) (sy * z.im)
        map_add' := fun z w ↦ by apply Complex.ext <;> simp [mkComplex] <;> ring
        map_smul' := fun r z ↦ by apply Complex.ext <;> simp [mkComplex] <;> ring
        invFun := fun w ↦ mkComplex (sx⁻¹ * w.re) (sy⁻¹ * w.im)
        left_inv := fun z ↦ by
          apply Complex.ext <;> simp [mkComplex, inv_mul_cancel_left₀ hsx, inv_mul_cancel_left₀ hsy]
        right_inv := fun w ↦ by
          apply Complex.ext <;> simp [mkComplex, mul_inv_cancel_left₀ hsx,
            mul_inv_cancel_left₀ hsy] }
    map_vadd' := fun p v ↦ by apply Complex.ext <;> simp [mkComplex] <;> ring }

private lemma rectAffineEquiv_apply {a b c d : ℝ} (hab : a < b) (hcd : c < d) (z : ℂ) :
    rectAffineEquiv hab hcd z = mkComplex (a + (b - a) * z.re) (c + (d - c) * z.im) := rfl

private lemma rectAffineEquiv_symm_apply {a b c d : ℝ} (hab : a < b) (hcd : c < d) (w : ℂ) :
    (rectAffineEquiv hab hcd).symm w =
      mkComplex ((w.re - a) / (b - a)) ((w.im - c) / (d - c)) := rfl

private lemma rectAffineEquiv_image_unitSquare {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    rectAffineEquiv hab hcd '' unitSquare =
      {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d} := by
  have hsx : 0 < b - a := sub_pos.mpr hab
  have hsy : 0 < d - c := sub_pos.mpr hcd
  ext w
  simp only [Set.mem_image, mem_unitSquare_iff, Set.mem_ofPred, Set.mem_Icc]
  refine ⟨fun ⟨z, ⟨hzx, hzy⟩, hzw⟩ ↦ ?_, fun ⟨hwx, hwy⟩ ↦ ?_⟩
  · rw [← hzw, rectAffineEquiv_apply, mkComplex_re, mkComplex_im]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · refine ⟨(rectAffineEquiv hab hcd).symm w, ?_, (rectAffineEquiv hab hcd).apply_symm_apply w⟩
    rw [rectAffineEquiv_symm_apply, mkComplex_re, mkComplex_im]
    exact ⟨⟨div_nonneg (by linarith) hsx.le, (div_le_one hsx).mpr (by linarith)⟩,
      ⟨div_nonneg (by linarith) hsy.le, (div_le_one hsy).mpr (by linarith)⟩⟩

/-- For every closed rectangle `R` in the plane (both nondegenerate and degenerate), every function
in `C^2(R)` belongs to `AC(R)`: `C^2(R) ⊆ AC(R)`. -/
theorem memPlanarAC_of_isClosedRectangle_of_memCkExt_two {R : Set ℂ}
    (hR : IsClosedRectangle R) {hR_bdd : Bornology.IsBounded R} {f : R → ℂ}
    (hf : MemCkExt 2 f) : MemPlanarAC hR_bdd f := by
  obtain ⟨F, hF, hFf⟩ := (memCkExt_iff_exists_contDiff hR.isCompact).mp hf
  obtain ⟨a, b, c, d, hab, hcd, rfl⟩ := hR
  have hab' : a < b + 1 := by linarith
  have hcd' : c < d + 1 := by linarith
  let ϕ : ℂ ≃ᵃ[ℝ] ℂ := rectAffineEquiv hab' hcd'
  obtain ⟨hg_bv, hg_ac⟩ :=
    memPlanarAC_unitSquare_of_contDiff_two (hF.comp (contDiff_affineMap ϕ.toAffineMap))
  let gAC : planarAC unitSquare isCompact_unitSquare.isBounded := ⟨⟨_, hg_bv⟩, hg_ac⟩
  let fImg := planarACAffineCongr ϕ unitSquare isCompact_unitSquare.isBounded gAC
  have hsub : {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d} ⊆ ϕ '' unitSquare := by
    rw [rectAffineEquiv_image_unitSquare hab' hcd']
    exact fun _ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ↦ ⟨⟨hx1, by linarith⟩, ⟨hy1, by linarith⟩⟩
  have hMem_img : MemPlanarAC (isBounded_image_affineEquiv ϕ isCompact_unitSquare.isBounded)
      (fImg.1 : ↥(ϕ '' unitSquare) → ℂ) := ⟨fImg.1.memPlanarBV, fImg.2⟩
  have hfn_eq : (fun z : {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d} ↦
      fImg.1 ⟨z.1, hsub z.2⟩) = f := by
    ext z
    change PlanarBV.affineCongr ϕ unitSquare gAC.1 ⟨z.1, hsub z.2⟩ = f z
    rw [PlanarBV.affineCongr_apply]
    change F (ϕ (ϕ.symm z.1)) = f z
    rw [ϕ.apply_symm_apply, hFf z]
  exact hfn_eq ▸ hMem_img.restrict hsub

theorem memPlanarAC_of_isPlanarRectangle_of_memCkExt_two {R : Set ℂ} (hR : IsPlanarRectangle R)
    {hR_bdd : Bornology.IsBounded R} {f : R → ℂ} (hf : MemCkExt 2 f) : MemPlanarAC hR_bdd f := by
  obtain ⟨e, R₀, hR₀, _, rfl⟩ := isPlanarRectangle_iff.mp hR
  obtain ⟨hbv, hac⟩ := memPlanarAC_of_isClosedRectangle_of_memCkExt_two hR₀
    (hR_bdd := hR₀.isBounded) ((hf.comp_affineEquiv e.symm).restrict (σ := e.symm '' (e '' R₀))
      fun z hz ↦ ⟨e z, ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩)
  let g := planarACAffineCongr e R₀ hR₀.isBounded ⟨⟨_, hbv⟩, hac⟩
  exact (funext fun w ↦ (PlanarBV.affineCongr_apply e R₀ ⟨_, hbv⟩ w).trans
    (congrArg f (Subtype.ext (e.apply_symm_apply w.1))) : (g.1 : ↥(e '' R₀) → ℂ) = f) ▸
    ⟨g.1.memPlanarBV, g.2⟩

/-! ### General compact planar sets: `C^2(σ) ⊆ AC(σ)` and density in `AC(σ)` -/

/-- For every compact subset `σ ⊆ ℂ`, `C^2(σ) ⊆ AC(σ)`: every function `f : σ → ℂ` admitting a
`C^2` extension on an open neighbourhood of `σ` is absolutely continuous on `σ`. -/
theorem memPlanarAC_of_memCkExt_two {σ : Set ℂ} (hσ : IsCompact σ) {f : σ → ℂ}
    (hf : MemCkExt 2 f) : MemPlanarAC hσ.isBounded f := by
  obtain ⟨F, hF, hFf⟩ := (memCkExt_iff_exists_contDiff hσ).mp hf
  obtain ⟨r, hr⟩ := hσ.isBounded.subset_closedBall (0 : ℂ)
  let M : ℝ := max r 1
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_right r 1)
  let R : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (-M) M ∧ z.im ∈ Set.Icc (-M) M}
  have hR : IsClosedRectangle R := ⟨-M, M, -M, M, by linarith, by linarith, rfl⟩
  have hsub : σ ⊆ R := fun z hz ↦ by
    have hnorm : ‖z‖ ≤ M := (by simpa using hr hz : ‖z‖ ≤ r).trans (le_max_left r 1)
    exact ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hnorm),
      abs_le.mp ((Complex.abs_im_le_norm z).trans hnorm)⟩
  have hFR : MemPlanarAC hR.isBounded (fun z : R ↦ F z.1) :=
    memPlanarAC_of_isClosedRectangle_of_memCkExt_two hR (MemCkExt.of_contDiff hF)
  exact (funext fun z : σ ↦ (hFf z).symm : (fun z : σ ↦ F z.1) = f) ▸ hFR.restrict hsub

/-- Inclusion `C^k(σ) ⊆ AC(σ)` for every smoothness order `2 ≤ k` (`k : ℕ∞`) on any compact
planar set `σ`. -/
theorem memPlanarAC_of_memCkExt_of_two_le {k : ℕ∞} (hk : 2 ≤ k) {σ : Set ℂ}
    (hσ : IsCompact σ) {f : σ → ℂ} (hf : MemCkExt k f) : MemPlanarAC hσ.isBounded f :=
  memPlanarAC_of_memCkExt_two hσ (hf.mono hk)

/-- Inclusion `C^∞(σ) ⊆ AC(σ)` on any compact planar set `σ`. -/
theorem memPlanarAC_of_memCkExt_top {σ : Set ℂ} (hσ : IsCompact σ) {f : σ → ℂ}
    (hf : MemCkExt (⊤ : ℕ∞) f) : MemPlanarAC hσ.isBounded f :=
  memPlanarAC_of_memCkExt_of_two_le le_top hσ hf

/-- Bundled `PlanarBV σ` membership in `planarAC σ hσ.isBounded` for `C^2` functions on compact
`σ`. -/
theorem PlanarBV.mem_planarAC_of_memCkExt_two {σ : Set ℂ} (hσ : IsCompact σ)
    {f : PlanarBV σ} (hf : MemCkExt 2 (f : σ → ℂ)) : f ∈ planarAC σ hσ.isBounded :=
  (PlanarBV.memPlanarAC_iff (hσ := hσ.isBounded)).mp (memPlanarAC_of_memCkExt_two hσ hf)

/-- Bundled `PlanarBV σ` membership in `planarAC σ hσ.isBounded` for `C^k` (`2 ≤ k`) functions on
compact `σ`. -/
theorem PlanarBV.mem_planarAC_of_memCkExt_of_two_le {k : ℕ∞} (hk : 2 ≤ k) {σ : Set ℂ}
    (hσ : IsCompact σ) {f : PlanarBV σ} (hf : MemCkExt k (f : σ → ℂ)) :
    f ∈ planarAC σ hσ.isBounded :=
  PlanarBV.mem_planarAC_of_memCkExt_two hσ (hf.mono hk)

/-- Bundled `PlanarBV σ` membership in `planarAC σ hσ.isBounded` for `C^∞` functions on compact
`σ`. -/
theorem PlanarBV.mem_planarAC_of_memCkExt_top {σ : Set ℂ} (hσ : IsCompact σ)
    {f : PlanarBV σ} (hf : MemCkExt (⊤ : ℕ∞) (f : σ → ℂ)) : f ∈ planarAC σ hσ.isBounded :=
  PlanarBV.mem_planarAC_of_memCkExt_of_two_le le_top hσ hf

/-- Unbundled `ℂ`-subalgebra `C^k(σ)` inside `σ → ℂ`. -/
def ckExtSubalgebra (k : ℕ∞) (σ : Set ℂ) : Subalgebra ℂ (σ → ℂ) where
  carrier := {f : σ → ℂ | MemCkExt k f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := MemCkExt.one k σ
  add_mem' hf hg := hf.add hg
  zero_mem' := MemCkExt.zero k σ
  algebraMap_mem' c := MemCkExt.const k c

@[simp, grind =]
theorem mem_ckExtSubalgebra_iff {k : ℕ∞} {σ : Set ℂ} {f : σ → ℂ} :
    f ∈ ckExtSubalgebra k σ ↔ MemCkExt k f := by rfl

/-- Bundled `ℂ`-subalgebra `C^k(σ) ∩ BV(σ)` inside `PlanarBV σ`. -/
def ckSubalgebra (k : ℕ∞) (σ : Set ℂ) : Subalgebra ℂ (PlanarBV σ) where
  carrier := {f : PlanarBV σ | MemCkExt k (f : σ → ℂ)}
  mul_mem' hf hg := hf.mul hg
  one_mem' := MemCkExt.one k σ
  add_mem' hf hg := hf.add hg
  zero_mem' := MemCkExt.zero k σ
  algebraMap_mem' c := MemCkExt.const k c

@[simp, grind =]
theorem mem_ckSubalgebra_iff {k : ℕ∞} {σ : Set ℂ} {f : PlanarBV σ} :
    f ∈ ckSubalgebra k σ ↔ MemCkExt k (f : σ → ℂ) := by rfl

/-- Canonical `ℂ`-algebra inclusion `C^k(σ) →ₐ[ℂ] AC(σ)` for `2 ≤ k` and compact `σ`. -/
def ckToPlanarACAlgHom {k : ℕ∞} (hk : 2 ≤ k) (σ : Set ℂ) (hσ : IsCompact σ) :
    ckExtSubalgebra k σ →ₐ[ℂ] planarAC σ hσ.isBounded where
  toFun f :=
    let hAC := memPlanarAC_of_memCkExt_of_two_le hk hσ f.2
    ⟨⟨f.1, hAC.1⟩, (PlanarBV.memPlanarAC_iff (hσ := hσ.isBounded) (f := ⟨f.1, hAC.1⟩)).mp hAC⟩
  map_one' := by ext z; rfl
  map_mul' _ _ := by ext z; rfl
  map_zero' := by ext z; rfl
  map_add' _ _ := by ext z; rfl
  commutes' _ := by ext z; rfl

@[simp, grind =]
theorem ckToPlanarACAlgHom_apply_coe {k : ℕ∞} (hk : 2 ≤ k) (σ : Set ℂ) (hσ : IsCompact σ)
    (f : ckExtSubalgebra k σ) (z : σ) :
    ((ckToPlanarACAlgHom hk σ hσ f).1 : PlanarBV σ) z = f.1 z := by rfl

/-- Bundled `ℂ`-subalgebra `C^k(σ)` inside `planarAC σ hσ.isBounded` for `2 ≤ k` and compact
`σ`. -/
def ckPlanarACSubalgebra (k : ℕ∞) (hk : 2 ≤ k) (σ : Set ℂ) (hσ : IsCompact σ) :
    Subalgebra ℂ (planarAC σ hσ.isBounded) :=
  (ckToPlanarACAlgHom hk σ hσ).range

@[simp, grind =]
theorem mem_ckPlanarACSubalgebra_iff {k : ℕ∞} {hk : 2 ≤ k} {σ : Set ℂ} {hσ : IsCompact σ}
    {f : planarAC σ hσ.isBounded} :
    f ∈ ckPlanarACSubalgebra k hk σ hσ ↔ MemCkExt k (f.1 : σ → ℂ) := by
  change f ∈ (ckToPlanarACAlgHom hk σ hσ).range ↔ _
  rw [AlgHom.mem_range]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hf ↦ ⟨⟨f.1, hf⟩, by ext z; rfl⟩⟩
  have h : (g.1 : σ → ℂ) = (f.1 : σ → ℂ) :=
    funext fun z ↦ by rw [← ckToPlanarACAlgHom_apply_coe hk σ hσ g z, hg]
  exact h ▸ g.2

theorem polySubalgebra_le_ckSubalgebra (k : ℕ∞) (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    polySubalgebra σ hσ ≤ ckSubalgebra k σ :=
  fun _ hf ↦ (memCkExt_of_mem_polySubalgebra hf).mono le_top

theorem ckSubalgebra_le_planarAC {k : ℕ∞} (hk : 2 ≤ k) {σ : Set ℂ} (hσ : IsCompact σ) :
    ckSubalgebra k σ ≤ planarAC σ hσ.isBounded :=
  fun _ hf ↦ PlanarBV.mem_planarAC_of_memCkExt_of_two_le hk hσ hf

/-- For every `2 ≤ k` (including `k = 2` and `k = ⊤`) and every compact `σ ⊆ ℂ`, the `BV(σ)`-norm
closure of `C^k(σ)` equals `AC(σ)`. -/
theorem ckSubalgebra_topologicalClosure_eq_planarAC {k : ℕ∞} (hk : 2 ≤ k) {σ : Set ℂ}
    (hσ : IsCompact σ) :
    (ckSubalgebra k σ).topologicalClosure = planarAC σ hσ.isBounded :=
  le_antisymm
    ((ckSubalgebra k σ).topologicalClosure_minimal (ckSubalgebra_le_planarAC hk hσ)
      (isClosed_planarAC σ hσ.isBounded))
    (Subalgebra.topologicalClosure_mono (polySubalgebra_le_ckSubalgebra k σ hσ.isBounded))

/-- The `BV(σ)`-norm closure of `C^2(σ)` equals `AC(σ)` for every compact `σ ⊆ ℂ`. -/
theorem ckSubalgebra_two_topologicalClosure_eq_planarAC {σ : Set ℂ} (hσ : IsCompact σ) :
    (ckSubalgebra 2 σ).topologicalClosure = planarAC σ hσ.isBounded :=
  ckSubalgebra_topologicalClosure_eq_planarAC le_rfl hσ

/-- For every `2 ≤ k` and compact `σ ⊆ ℂ`, `C^k(σ)` is norm-dense in `AC(σ)`. -/
theorem dense_ckPlanarACSubalgebra {k : ℕ∞} (hk : 2 ≤ k) {σ : Set ℂ} (hσ : IsCompact σ) :
    Dense (ckPlanarACSubalgebra k hk σ hσ : Set (planarAC σ hσ.isBounded)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨p, hp, hdist⟩ :=
    Metric.mem_closure_iff.mp (f.2 : f.1 ∈ closure (polySubalgebra σ hσ.isBounded : Set _)) ε hε
  let pAC : planarAC σ hσ.isBounded := ⟨p, polySubalgebra_le_planarAC σ hσ.isBounded hp⟩
  exact ⟨pAC, Metric.mem_ball.mpr (by rwa [Subtype.dist_eq, dist_comm]),
    mem_ckPlanarACSubalgebra_iff.mpr ((memCkExt_of_mem_polySubalgebra hp).mono le_top)⟩

/-- `C^2(σ)` is norm-dense in `AC(σ)` for every compact `σ ⊆ ℂ`. -/
theorem dense_memCkExt_two_in_planarAC {σ : Set ℂ} (hσ : IsCompact σ) :
    Dense {f : planarAC σ hσ.isBounded | MemCkExt 2 (f.1 : σ → ℂ)} := by
  have hset : (ckPlanarACSubalgebra 2 le_rfl σ hσ : Set (planarAC σ hσ.isBounded)) =
      {f | MemCkExt 2 (f.1 : σ → ℂ)} :=
    Set.ext fun _ ↦ mem_ckPlanarACSubalgebra_iff
  exact hset ▸ dense_ckPlanarACSubalgebra le_rfl hσ

end

end Papers.arxiv_2206_00986
