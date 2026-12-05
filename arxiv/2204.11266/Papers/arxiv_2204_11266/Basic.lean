module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "On differential
   inclusions arising from some discontinuous systems", arXiv:2204.11266v2,
   https://arxiv.org/abs/2204.11266. Copyright © 2022–2023 Alexander Fominyh, licensed under CC
   BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Basic Spaces and Superdifferentials for Discontinuous Systems with Sliding Modes

Foundational definitions, function spaces, and nonsmooth superdifferential calculus for
Alexander Fominyh, *"On differential inclusions arising from some discontinuous systems"*
(`arXiv:2204.11266v2`, `sl_m.tex`).

## Main declarations

* **Vector $\ell^1$ norm and 1D support functions**: `l1Norm`, `l1Norm_def`, `l1Norm_zero`,
  `l1Norm_neg`, `l1Norm_nonneg`, `l1Norm_add_le`, `l1Norm_smul`, `abs_l1Norm_sub_l1Norm_le`,
  `l1Norm_le_sqrt_mul_norm`, `lipschitzWith_l1Norm`, `continuous_l1Norm`, `supportFun1D`,
  `supportFun1D_def`, `supportFun1D_singleton`, `supportFun1D_Icc`, `le_supportFun1D`,
  `mem_Icc_iff_forall_mul_le_supportFun1D`, `mem_Icc_iff_forall_unit_mul_le_supportFun1D`,
  `mem_sphere_fin_one_iff`.
* **Function spaces on $[0, T]$**: `IsContOnInterval`, `isContOnInterval_iff`,
  `PiecewiseContOn`, `PiecewiseContOn.ext`, `PiecewiseContOn.exists_norm_le`,
  `PiecewiseContOn.intervalIntegrable`, `PiecewiseContOn.intervalIntegrable_norm_sq`,
  `PiecewiseContOn.intervalIntegrable_inner`, `PiecewiseContOn.l2Inner`,
  `PiecewiseContOn.l2Inner_def`, `PiecewiseContOn.norm_def`, `PiecewiseContOn.norm_sq_eq`,
  `PiecewiseContOn.abs_l2Inner_le`, `PiecewiseContOn.eq_zero_of_norm_eq_zero`,
  `PiecewiseContOn.eq_zero_of_forall_l2Inner_eq_zero`, `PiecewiseContOn.ofContinuousOn`,
  `PiecewiseContOn.ofContinuousOn_apply`, `PiecewiseContOn.toDualCLM`,
  `PiecewiseContOn.toDualCLM_apply`, `PiecewiseContOn.toDualCLM_eq_zero_iff`.
* **Finite-dimensional Demyanov--Rubinov superdifferentials**: `HasSuperdiffAt`, `IsSuperdiffAt`,
  `superdiff`, `IsUniformlySuperdiffAt`, `HasSuperdiffAt.unique`, `HasSuperdiffAt.superdiff_eq`,
  `IsSuperdiffAt.hasSuperdiffAt`, `HasSuperdiffAt.exists_min_inner`,
  `HasSuperdiffAt.isUniformlySuperdiffAt_of_lipschitzOn`,
  `HasSuperdiffAt.isUniformlySuperdiffAt_of_locallyLipschitz`, `hasSuperdiffAt_of_hasGradientAt`,
  `HasSuperdiffAt.add`, `HasSuperdiffAt.finset_sum`, `HasSuperdiffAt.const_smul_of_nonneg`,
  `HasSuperdiffAt.sq_of_nonneg`, `hasSuperdiffAt_neg_abs_inner`.
* **Sobolev space $W^{1,2}_n[0, T]$ and functional superdifferentiability**: `SobolevH1On`,
  `SobolevH1On.ext`, `SobolevH1On.weakDeriv`, `SobolevH1On.weakDeriv_spec`,
  `SobolevH1On.weakDeriv_ae_unique`, `SobolevH1On.sobolevInner`, `SobolevH1On.norm_def`,
  `SobolevH1On.norm_sq_eq`, `SobolevH1On.eq_zero_of_norm_eq_zero`,
  `PiecewiseContOn.toSobolevH1On`, `PiecewiseContOn.toSobolevH1On_apply`,
  `PiecewiseContOn.weakDeriv_toSobolevH1On_ae`, `HasL2SuperdiffAt`, `HasSobolevSuperdiffAt`.

## Source correspondence

* Section 2 (`arXiv:2204.11266v2`): $C_n[0, T]$ (`IsContOnInterval`), $P_n[0, T]$
  (`PiecewiseContOn`), $|x|$ (`l1Norm`), $c(F, \psi)$ (`supportFun1D`), finite-dimensional
  superdifferentiability (`HasSuperdiffAt`, `IsUniformlySuperdiffAt`), and `HasL2SuperdiffAt`
  (Definition 2.2, eq. `(5)`).
* Section 6 (`arXiv:2204.11266v2`): $W^{1,2}_n[0, T]$ (`SobolevH1On`), `HasSobolevSuperdiffAt`
  (repairing the ambient dual space of Theorem 6.1 from $(C_n[0, T], \|\cdot\|_{L^2_n[0, T]})^*$
  to $(W^{1,2}_n[0, T])^*$), `HasSuperdiffAt.sq_of_nonneg`, and `hasSuperdiffAt_neg_abs_inner`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2204_11266

/-! ### Vector $\ell^1$ Norm and 1D Support Functions -/

section VectorAndSupport

/-- Vector $\ell^1$ norm $|x| = \sum_{i=1}^n |x_i|$ on $\mathbb{R}^n$. -/
noncomputable def l1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin n, |x i|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : l1Norm x = ∑ i : Fin n, |x i| := rfl

/-- The $\ell^1$ norm of `0` is `0`. -/
@[simp] theorem l1Norm_zero {n : ℕ} : l1Norm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [l1Norm]

/-- The $\ell^1$ norm is invariant under negation. -/
@[simp] theorem l1Norm_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm, abs_neg]

/-- The $\ell^1$ norm is everywhere nonnegative. -/
theorem l1Norm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for the vector $\ell^1$ norm. -/
theorem l1Norm_add_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simpa only [l1Norm_def, PiLp.add_apply, ← Finset.sum_add_distrib] using
    Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- Positive homogeneity of the vector $\ell^1$ norm. -/
theorem l1Norm_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

/-- Reverse triangle inequality for the vector $\ell^1$ norm. -/
theorem abs_l1Norm_sub_l1Norm_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    |l1Norm x - l1Norm y| ≤ l1Norm (x - y) := by
  have h₁ := l1Norm_add_le (x - y) y; rw [sub_add_cancel] at h₁
  have h₂ := l1Norm_add_le (y - x) x; rw [sub_add_cancel, ← neg_sub x y, l1Norm_neg] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Cauchy--Schwarz bound comparing the $\ell^1$ norm with the Euclidean $\ell^2$ norm. -/
theorem l1Norm_le_sqrt_mul_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm x ≤ Real.sqrt n * ‖x‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  simpa only [l1Norm_def, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using hcs

/-- The $\ell^1$ norm on $\mathbb{R}^n$ is $\sqrt{n}$-Lipschitz in the Euclidean metric. -/
theorem lipschitzWith_l1Norm {n : ℕ} :
    LipschitzWith ⟨Real.sqrt n, Real.sqrt_nonneg n⟩ (l1Norm (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [Real.dist_eq, dist_eq_norm]
  exact (abs_l1Norm_sub_l1Norm_le x y).trans (l1Norm_le_sqrt_mul_norm (x - y))

/-- The $\ell^1$ norm on $\mathbb{R}^n$ is continuous. -/
theorem continuous_l1Norm {n : ℕ} : Continuous (l1Norm (n := n)) := lipschitzWith_l1Norm.continuous

/-- Support function $c(S, \psi) = \sup_{f \in S} f \psi$ of a 1D set $S \subset \mathbb{R}$. -/
noncomputable def supportFun1D (S : Set ℝ) (ψ : ℝ) : ℝ := sSup ((fun f : ℝ ↦ f * ψ) '' S)

/-- Definitional unfolding of `supportFun1D`. -/
theorem supportFun1D_def (S : Set ℝ) (ψ : ℝ) :
    supportFun1D S ψ = sSup ((fun f : ℝ ↦ f * ψ) '' S) := rfl

/-- Support function of a singleton $\{f\}$ in $\mathbb{R}$. -/
@[simp] theorem supportFun1D_singleton (f ψ : ℝ) : supportFun1D {f} ψ = f * ψ := by
  simp [supportFun1D_def]

/-- Closed-form formula for the support function of a nonempty closed interval $[a, b]$. -/
theorem supportFun1D_Icc {a b : ℝ} (hab : a ≤ b) (ψ : ℝ) :
    supportFun1D (Set.Icc a b) ψ = ((a + b) / 2) * ψ + ((b - a) / 2) * |ψ| := by
  rw [supportFun1D_def]
  rcases le_total 0 ψ with hψ | hψ
  · have hmax : IsGreatest ((fun f : ℝ ↦ f * ψ) '' Set.Icc a b) (b * ψ) :=
      ⟨⟨b, Set.right_mem_Icc.mpr hab, rfl⟩,
        fun _ ⟨_, hf, hfeq⟩ ↦ hfeq ▸ mul_le_mul_of_nonneg_right hf.2 hψ⟩
    rw [hmax.csSup_eq, abs_of_nonneg hψ]; ring
  · have hmax : IsGreatest ((fun f : ℝ ↦ f * ψ) '' Set.Icc a b) (a * ψ) :=
      ⟨⟨a, Set.left_mem_Icc.mpr hab, rfl⟩,
        fun _ ⟨_, hf, hfeq⟩ ↦ hfeq ▸ mul_le_mul_of_nonpos_right hf.1 hψ⟩
    rw [hmax.csSup_eq, abs_of_nonpos hψ]; ring

/-- Upper bound for $f \psi$ by the support function $c(S, \psi)$ when $f \in S$. -/
theorem le_supportFun1D {S : Set ℝ} {ψ : ℝ}
    (hS : BddAbove ((fun f : ℝ ↦ f * ψ) '' S)) {f : ℝ} (hf : f ∈ S) :
    f * ψ ≤ supportFun1D S ψ := le_csSup hS ⟨f, hf, rfl⟩

/-- Characterization of membership in $[a, b]$ via the 1D support function. -/
theorem mem_Icc_iff_forall_mul_le_supportFun1D {a b x : ℝ} (hab : a ≤ b) :
    x ∈ Set.Icc a b ↔ ∀ ψ : ℝ, x * ψ ≤ supportFun1D (Set.Icc a b) ψ := by
  refine ⟨fun hx ψ ↦
    le_supportFun1D ((isCompact_Icc.image (continuous_id.mul continuous_const)).bddAbove) hx,
    fun h ↦ ?_⟩
  have h1 := h 1; have hm1 := h (-1)
  rw [supportFun1D_Icc hab 1] at h1; rw [supportFun1D_Icc hab (-1)] at hm1
  norm_num at h1 hm1; exact ⟨by linarith, by linarith⟩

/-- Characterization of membership in $[a, b]$ via unit directions $|\psi| = 1$. -/
theorem mem_Icc_iff_forall_unit_mul_le_supportFun1D {a b x : ℝ} (hab : a ≤ b) :
    x ∈ Set.Icc a b ↔ ∀ ψ : ℝ, |ψ| = 1 → x * ψ ≤ supportFun1D (Set.Icc a b) ψ := by
  refine ⟨fun hx ψ _ ↦ (mem_Icc_iff_forall_mul_le_supportFun1D hab).mp hx ψ, fun h ↦ ?_⟩
  have h1 := h 1 (by simp); have hm1 := h (-1) (by simp)
  rw [supportFun1D_Icc hab 1] at h1; rw [supportFun1D_Icc hab (-1)] at hm1
  norm_num at h1 hm1; exact ⟨by linarith, by linarith⟩

/-- A vector $\psi \in \mathbb{R}^1$ lies on the unit sphere $S_1$ iff $|\psi_0| = 1$. -/
theorem mem_sphere_fin_one_iff {ψ : EuclideanSpace ℝ (Fin 1)} :
    ψ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔ |ψ 0| = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

end VectorAndSupport

/-! ### Shared Bilinear and Measure-Theoretic Helpers -/

section Helpers

private lemma abs_bilinear_le_sqrt_mul_sqrt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E → E → ℝ) (hB_symm : ∀ x y, B x y = B y x)
    (hB_add : ∀ x y z, B (x + y) z = B x z + B y z)
    (hB_smul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hB_nonneg : ∀ x, 0 ≤ B x x) (x y : E) :
    |B x y| ≤ Real.sqrt (B x x) * Real.sqrt (B y y) := by
  have hB_add_r : ∀ u v w, B u (v + w) = B u v + B u w :=
    fun u v w ↦ by rw [hB_symm, hB_add, hB_symm v u, hB_symm w u]
  have hB_smul_r : ∀ (c : ℝ) u v, B u (c • v) = c * B u v :=
    fun c u v ↦ by rw [hB_symm, hB_smul, hB_symm v u]
  have hquad : ∀ r : ℝ, 0 ≤ B y y * r ^ 2 + 2 * B x y * r + B x x := fun r ↦ by
    have h0 := hB_nonneg (r • y + x)
    rw [hB_add, hB_add_r, hB_add_r, hB_smul r y (r • y), hB_smul r y x,
      hB_smul_r r y y, hB_smul_r r x y, hB_symm y x] at h0; linarith
  rcases eq_or_lt_of_le (hB_nonneg y) with hy0 | hy_pos
  · have hxy0 : B x y = 0 := by
      by_contra hne
      have h1 := hquad (-(B x x + 1) / (2 * B x y)); rw [← hy0, zero_mul, zero_add] at h1
      have h2 : 2 * B x y * (-(B x x + 1) / (2 * B x y)) = -(B x x + 1) := by field_simp [hne]
      linarith
    rw [hxy0, abs_zero]; positivity
  · have h1 := hquad (-B x y / B y y)
    have h2 : B y y * (-B x y / B y y) ^ 2 + 2 * B x y * (-B x y / B y y) + B x x =
        (B x x * B y y - B x y ^ 2) / B y y := by field_simp [hy_pos.ne']; ring
    rw [h2, le_div_iff₀ hy_pos, zero_mul, sub_nonneg] at h1
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hB_nonneg x)]; exact Real.sqrt_le_sqrt h1

private lemma norm_add_le_of_bilinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E → E → ℝ) (hB_symm : ∀ x y, B x y = B y x)
    (hB_add : ∀ x y z, B (x + y) z = B x z + B y z)
    (hB_smul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hB_nonneg : ∀ x, 0 ≤ B x x) (x y : E) :
    Real.sqrt (B (x + y) (x + y)) ≤ Real.sqrt (B x x) + Real.sqrt (B y y) := by
  have hcs := (le_abs_self (B x y)).trans
    (abs_bilinear_le_sqrt_mul_sqrt B hB_symm hB_add hB_smul hB_nonneg x y)
  have hexp : B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
    rw [hB_add, hB_symm x (x + y), hB_add, hB_symm y (x + y), hB_add, hB_symm y x]; ring
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (B x x) + Real.sqrt (B y y))]
  exact Real.sqrt_le_sqrt
    (by rw [hexp, add_sq, Real.sq_sqrt (hB_nonneg x), Real.sq_sqrt (hB_nonneg y)]; linarith)

private lemma norm_smul_of_bilinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E → E → ℝ) (hB_symm : ∀ x y, B x y = B y x)
    (hB_smul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y) (c : ℝ) (x : E) :
    Real.sqrt (B (c • x) (c • x)) = |c| * Real.sqrt (B x x) := by
  rw [hB_smul, hB_symm x (c • x), hB_smul, hB_symm x x, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma intervalIntegrable_of_aestronglyMeasurable_of_bound {F : Type*}
    [NormedAddCommGroup F] {T : ℝ} (f : ℝ → F) (hf_zero : ∀ t ∉ Set.Icc 0 T, f t = 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_bdd : ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ C) : IntervalIntegrable f volume 0 T := by
  rcases lt_trichotomy 0 T with hT | rfl | hT
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]; rcases hf_bdd with ⟨C, hC⟩
    exact IntegrableOn.of_bound isCompact_Icc.measure_lt_top hf_meas C
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hC))
  · exact IntervalIntegrable.refl (f := f) (a := 0)
  · have hzero : f = 0 := by
      funext t; exact hf_zero t (Set.Icc_eq_empty (not_le_of_gt hT) ▸ Set.notMem_empty t)
    simpa [hzero] using (IntervalIntegrable.zero : IntervalIntegrable (0 : ℝ → F) volume 0 T)

private lemma intervalIntegrable_mono_norm {F : Type*} [NormedAddCommGroup F] {T : ℝ}
    {f : ℝ → F} {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 T)
    (hm1 : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 T)))
    (hm2 : AEStronglyMeasurable f (volume.restrict (Set.Ioc T 0)))
    (hle : ∀ t : ℝ, ‖f t‖ ≤ g t) : IntervalIntegrable f volume 0 T :=
  ⟨hg.1.mono' hm1 (Eventually.of_forall hle), hg.2.mono' hm2 (Eventually.of_forall hle)⟩

private lemma intervalIntegrable_inner_of_l2 {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {T : ℝ} {u v : ℝ → F}
    (hu : IntervalIntegrable u volume 0 T) (hv : IntervalIntegrable v volume 0 T)
    (hu2 : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume 0 T)
    (hv2 : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T) :
    IntervalIntegrable (fun t ↦ inner ℝ (u t) (v t)) volume 0 T := by
  refine intervalIntegrable_mono_norm ((hu2.add hv2).div_const 2)
    (hu.1.aestronglyMeasurable.inner hv.1.aestronglyMeasurable)
    (hu.2.aestronglyMeasurable.inner hv.2.aestronglyMeasurable) fun t ↦ ?_
  rw [Real.norm_eq_abs]
  linarith [abs_real_inner_le_norm (u t) (v t), two_mul_le_add_sq (‖u t‖) (‖v t‖)]

private lemma intervalIntegrable_norm_sq_linear {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : ℝ} {u v : ℝ → F}
    (hu : IntervalIntegrable u volume 0 T) (hv : IntervalIntegrable v volume 0 T)
    (hu2 : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume 0 T)
    (hv2 : IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T) (s : ℝ) :
    IntervalIntegrable (fun t ↦ ‖u t + s • v t‖ ^ 2) volume 0 T := by
  refine intervalIntegrable_mono_norm ((hu2.const_mul 2).add (hv2.const_mul (2 * s ^ 2)))
    ((hu.1.aestronglyMeasurable.add (hv.1.aestronglyMeasurable.const_smul s)).norm.pow 2)
    ((hu.2.aestronglyMeasurable.add (hv.2.aestronglyMeasurable.const_smul s)).norm.pow 2)
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htri : ‖u t + s • v t‖ ≤ ‖u t‖ + |s| * ‖v t‖ := by
    simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (u t) (s • v t)
  have hsq : (‖u t‖ + |s| * ‖v t‖) ^ 2 ≤ 2 * ‖u t‖ ^ 2 + 2 * s ^ 2 * ‖v t‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u t‖ - |s| * ‖v t‖), sq_abs s]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq

end Helpers

/-! ### Function Spaces on $[0, T]$ -/

section FunctionSpaces

/-- Predicate stating that $x : \mathbb{R} \to E$ is continuous on $[0, T]$, representing
$C_n[0, T]$ when $E = \mathbb{R}^n$. -/
def IsContOnInterval (T : ℝ) {E : Type*} [TopologicalSpace E] (x : ℝ → E) : Prop :=
  ContinuousOn x (Set.Icc 0 T)

/-- Unfolding characterization of `IsContOnInterval`. -/
@[simp, grind =]
theorem isContOnInterval_iff (T : ℝ) {E : Type*} [TopologicalSpace E] (x : ℝ → E) :
    IsContOnInterval T x ↔ ContinuousOn x (Set.Icc 0 T) := Iff.rfl

/-- Space $P_n[0, T]$ of piecewise continuous and bounded $\mathbb{R}^n$-valued functions on
$[0, T]$, right-continuous on $[0, T)$ and left-continuous at $T$, extended by `0` outside
$[0, T]$. -/
structure PiecewiseContOn (n : ℕ) (T : ℝ) where
  /-- Underlying function $\mathbb{R} \to \mathbb{R}^n$. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Functions in $P_n[0, T]$ vanish outside $[0, T]$. -/
  eq_zero_of_notMem : ∀ t ∉ Set.Icc 0 T, toFun t = 0
  /-- Boundedness on $[0, T]$. -/
  isBounded_image : Bornology.IsBounded (toFun '' Set.Icc 0 T)
  /-- Continuity on $[0, T]$ away from a finite set of discontinuity points. -/
  exists_finset_continuousOn : ∃ D : Finset ℝ, ContinuousOn toFun (Set.Icc 0 T \ (D : Set ℝ))
  /-- Right-continuity at every point of $[0, T)$. -/
  continuousWithinAt_right : ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt toFun (Set.Ico t T) t
  /-- Left-continuity at $T$. -/
  continuousWithinAt_left : ContinuousWithinAt toFun (Set.Ioc 0 T) T

namespace PiecewiseContOn

variable {n : ℕ} {T : ℝ}

instance : FunLike (PiecewiseContOn n T) ℝ (EuclideanSpace ℝ (Fin n)) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for `PiecewiseContOn n T`. -/
@[ext]
theorem ext {f g : PiecewiseContOn n T} (h : ∀ t : ℝ, f t = g t) : f = g := DFunLike.ext f g h

/-- Pointwise bound on `PiecewiseContOn n T` across all $t \in \mathbb{R}$. -/
theorem exists_norm_le (f : PiecewiseContOn n T) : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.isBounded_image.exists_norm_le
  refine ⟨max C 0, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc 0 T
  · exact (hC (f t) ⟨t, ht, rfl⟩).trans (le_max_left C 0)
  · change ‖f.toFun t‖ ≤ max C 0; rw [f.eq_zero_of_notMem t ht, norm_zero]; exact le_max_right C 0

private lemma isBounded_image_linear (f g : PiecewiseContOn n T) (a b : ℝ) :
    Bornology.IsBounded ((fun t ↦ a • f t + b • g t) '' Set.Icc 0 T) := by
  obtain ⟨Cf, hCf⟩ := f.exists_norm_le; obtain ⟨Cg, hCg⟩ := g.exists_norm_le
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
    (r := |a| * Cf + |b| * Cg)).subset fun _ ⟨t, _, hteq⟩ ↦ ?_
  rw [← hteq, Metric.mem_closedBall, dist_zero_right]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hCf t) (abs_nonneg a)
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hCg t) (abs_nonneg b)

private lemma exists_finset_continuousOn_linear (f g : PiecewiseContOn n T) (a b : ℝ) :
    ∃ D : Finset ℝ,
      ContinuousOn (fun t ↦ a • f t + b • g t) (Set.Icc 0 T \ (D : Set ℝ)) := by
  obtain ⟨Df, hDf⟩ := f.exists_finset_continuousOn; obtain ⟨Dg, hDg⟩ := g.exists_finset_continuousOn
  have h1 : Set.Icc 0 T \ ((Df ∪ Dg : Finset ℝ) : Set ℝ) ⊆ Set.Icc 0 T \ (Df : Set ℝ) :=
    fun t ht ↦ ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left Dg h))⟩
  have h2 : Set.Icc 0 T \ ((Df ∪ Dg : Finset ℝ) : Set ℝ) ⊆ Set.Icc 0 T \ (Dg : Set ℝ) :=
    fun t ht ↦ ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right Df h))⟩
  exact ⟨Df ∪ Dg,
    ((continuousOn_const (c := a)).smul (hDf.mono h1)).add
      ((continuousOn_const (c := b)).smul (hDg.mono h2))⟩

instance : Zero (PiecewiseContOn n T) where
  zero :=
    { toFun := fun _ ↦ 0
      eq_zero_of_notMem := fun _ _ ↦ rfl
      isBounded_image := (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
        (r := 0)).subset (by rintro _ ⟨_, _, rfl⟩; simp)
      exists_finset_continuousOn := ⟨∅, continuousOn_const⟩
      continuousWithinAt_right := fun _ _ ↦ continuousWithinAt_const
      continuousWithinAt_left := continuousWithinAt_const }

instance : Add (PiecewiseContOn n T) where
  add f g :=
    { toFun := fun t ↦ f t + g t
      eq_zero_of_notMem t ht := by
        change f.toFun t + g.toFun t = 0
        rw [f.eq_zero_of_notMem t ht, g.eq_zero_of_notMem t ht, add_zero]
      isBounded_image := by simpa only [one_smul] using isBounded_image_linear f g 1 1
      exists_finset_continuousOn := by
        simpa only [one_smul] using exists_finset_continuousOn_linear f g 1 1
      continuousWithinAt_right t ht :=
        (f.continuousWithinAt_right t ht).add (g.continuousWithinAt_right t ht)
      continuousWithinAt_left := f.continuousWithinAt_left.add g.continuousWithinAt_left }

instance : Neg (PiecewiseContOn n T) where
  neg f :=
    { toFun := fun t ↦ -f t
      eq_zero_of_notMem t ht := by
        change -f.toFun t = 0; rw [f.eq_zero_of_notMem t ht, neg_zero]
      isBounded_image := by
        simpa only [neg_smul, one_smul, zero_smul, add_zero] using isBounded_image_linear f f (-1) 0
      exists_finset_continuousOn :=
        let ⟨Df, hDf⟩ := f.exists_finset_continuousOn; ⟨Df, hDf.neg⟩
      continuousWithinAt_right t ht := (f.continuousWithinAt_right t ht).neg
      continuousWithinAt_left := f.continuousWithinAt_left.neg }

instance : Sub (PiecewiseContOn n T) where
  sub f g :=
    { toFun := fun t ↦ f t - g t
      eq_zero_of_notMem t ht := by
        change f.toFun t - g.toFun t = 0
        rw [f.eq_zero_of_notMem t ht, g.eq_zero_of_notMem t ht, sub_zero]
      isBounded_image := by
        simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using isBounded_image_linear f g 1 (-1)
      exists_finset_continuousOn := by
        simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using
          exists_finset_continuousOn_linear f g 1 (-1)
      continuousWithinAt_right t ht :=
        (f.continuousWithinAt_right t ht).sub (g.continuousWithinAt_right t ht)
      continuousWithinAt_left := f.continuousWithinAt_left.sub g.continuousWithinAt_left }

instance : SMul ℝ (PiecewiseContOn n T) where
  smul c f :=
    { toFun := fun t ↦ c • f t
      eq_zero_of_notMem t ht := by
        change c • f.toFun t = 0; rw [f.eq_zero_of_notMem t ht, smul_zero]
      isBounded_image := by simpa only [zero_smul, add_zero] using isBounded_image_linear f f c 0
      exists_finset_continuousOn :=
        let ⟨Df, hDf⟩ := f.exists_finset_continuousOn; ⟨Df, (continuousOn_const (c := c)).smul hDf⟩
      continuousWithinAt_right t ht :=
        (continuousWithinAt_const (b := c)).smul (f.continuousWithinAt_right t ht)
      continuousWithinAt_left :=
        (continuousWithinAt_const (b := c)).smul f.continuousWithinAt_left }

@[simp] theorem zero_apply (t : ℝ) : (0 : PiecewiseContOn n T) t = 0 := rfl
@[simp] theorem add_apply (f g : PiecewiseContOn n T) (t : ℝ) : (f + g) t = f t + g t := rfl
@[simp] theorem neg_apply (f : PiecewiseContOn n T) (t : ℝ) : (-f) t = -f t := rfl
@[simp] theorem sub_apply (f g : PiecewiseContOn n T) (t : ℝ) : (f - g) t = f t - g t := rfl
@[simp] theorem smul_apply (c : ℝ) (f : PiecewiseContOn n T) (t : ℝ) : (c • f) t = c • f t := rfl

instance : AddCommGroup (PiecewiseContOn n T) where
  add_assoc f g h := by ext1 t; simp [add_assoc]
  zero_add f := by ext1 t; simp
  add_zero f := by ext1 t; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext1 t; simp
  add_comm f g := by ext1 t; simp [add_comm]
  sub_eq_add_neg f g := by ext1 t; simp [sub_eq_add_neg]

instance : Module ℝ (PiecewiseContOn n T) where
  one_smul f := by ext1 t; simp
  mul_smul a b f := by ext1 t; simp [mul_smul]
  smul_zero a := by ext1 t; simp
  smul_add a f g := by ext1 t; simp [smul_add]
  add_smul a b f := by ext1 t; simp [add_smul]
  zero_smul f := by ext1 t; simp

private lemma aestronglyMeasurable_Icc (f : PiecewiseContOn n T) :
    AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)) := by
  obtain ⟨D, hD⟩ := f.exists_finset_continuousOn
  have h_ae : (Set.Icc 0 T \ (D : Set ℝ)) =ᵐ[volume] Set.Icc 0 T := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, measure_mono_null (fun t ht ↦ by simp_all)
      (D.finite_toSet.countable.measure_zero volume)⟩
    have hemp : (Set.Icc 0 T \ (D : Set ℝ)) \ Set.Icc 0 T = ∅ := by
      ext t; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun ht ↦ ht.1
    simp [hemp]
  rw [← Measure.restrict_congr_set h_ae]
  exact hD.aestronglyMeasurable (measurableSet_Icc.diff D.finite_toSet.measurableSet)

/-- Any $f \in P_n[0, T]$ is interval-integrable on $[0, T]$. -/
theorem intervalIntegrable (f : PiecewiseContOn n T) : IntervalIntegrable f volume 0 T :=
  let ⟨C, hC⟩ := f.exists_norm_le
  intervalIntegrable_of_aestronglyMeasurable_of_bound f f.eq_zero_of_notMem
    f.aestronglyMeasurable_Icc ⟨C, fun t _ ↦ hC t⟩

/-- The squared norm $t \mapsto \|f(t)\|^2$ of any $f \in P_n[0, T]$ is interval-integrable on
$[0, T]$. -/
theorem intervalIntegrable_norm_sq (f : PiecewiseContOn n T) :
    IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 T := by
  obtain ⟨C, hC⟩ := f.exists_norm_le
  refine intervalIntegrable_of_aestronglyMeasurable_of_bound (fun t ↦ ‖f t‖ ^ 2)
    (fun t ht ↦ by
      change ‖f.toFun t‖ ^ 2 = 0; rw [f.eq_zero_of_notMem t ht, norm_zero, sq, mul_zero])
    (f.aestronglyMeasurable_Icc.norm.pow 2) ⟨C ^ 2, fun t _ ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC t) 2

/-- The pointwise inner product $t \mapsto \langle f(t), g(t) \rangle$ is interval-integrable on
$[0, T]$ for all $f, g \in P_n[0, T]$. -/
theorem intervalIntegrable_inner (f g : PiecewiseContOn n T) :
    IntervalIntegrable (fun t ↦ inner ℝ (f t) (g t)) volume 0 T :=
  intervalIntegrable_inner_of_l2 f.intervalIntegrable g.intervalIntegrable
    f.intervalIntegrable_norm_sq g.intervalIntegrable_norm_sq

/-- $L^2$ inner product $\langle f, g \rangle_{L^2} = \int_0^T \langle f(t), g(t) \rangle\,dt$
on $P_n[0, T]$. -/
noncomputable def l2Inner (f g : PiecewiseContOn n T) : ℝ :=
  ∫ t in (0 : ℝ)..T, inner ℝ (f t) (g t)

/-- Definitional unfolding of `PiecewiseContOn.l2Inner`. -/
theorem l2Inner_def (f g : PiecewiseContOn n T) :
    f.l2Inner g = ∫ t in (0 : ℝ)..T, inner ℝ (f t) (g t) := rfl

private lemma l2Inner_symm (f g : PiecewiseContOn n T) : l2Inner f g = l2Inner g f :=
  intervalIntegral.integral_congr fun t _ ↦ real_inner_comm (g t) (f t)

private lemma l2Inner_add_left (f₁ f₂ g : PiecewiseContOn n T) :
    l2Inner (f₁ + f₂) g = l2Inner f₁ g + l2Inner f₂ g := by
  simp only [l2Inner, add_apply, inner_add_left]
  exact intervalIntegral.integral_add
    (f₁.intervalIntegrable_inner g) (f₂.intervalIntegrable_inner g)

private lemma l2Inner_smul_left (c : ℝ) (f g : PiecewiseContOn n T) :
    l2Inner (c • f) g = c * l2Inner f g := by
  simp only [l2Inner, smul_apply, real_inner_smul_left, intervalIntegral.integral_const_mul]

private lemma l2Inner_self_nonneg (f : PiecewiseContOn n T) : 0 ≤ l2Inner f f := by
  rcases lt_or_ge T 0 with hT | hT
  · have hf0 : f = 0 := by ext1 t; exact f.eq_zero_of_notMem t (fun ht ↦ by linarith [ht.1, ht.2])
    simp_rw [hf0, l2Inner, zero_apply, inner_zero_left, intervalIntegral.integral_zero, le_rfl]
  · exact intervalIntegral.integral_nonneg hT fun t _ ↦ real_inner_self_nonneg

noncomputable instance : SeminormedAddCommGroup (PiecewiseContOn n T) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := fun f ↦ Real.sqrt (l2Inner f f)
      map_zero' := by
        simp_rw [l2Inner, zero_apply, inner_zero_left, intervalIntegral.integral_zero,
          Real.sqrt_zero]
      add_le' := by
        exact norm_add_le_of_bilinear l2Inner l2Inner_symm l2Inner_add_left
          l2Inner_smul_left l2Inner_self_nonneg
      neg' := fun f ↦ by
        have hneg : (-f : PiecewiseContOn n T) = (-1 : ℝ) • f := by ext1 t; simp
        rw [hneg, norm_smul_of_bilinear l2Inner l2Inner_symm l2Inner_smul_left,
          abs_neg, abs_one, one_mul] }

noncomputable instance : NormedSpace ℝ (PiecewiseContOn n T) where
  norm_smul_le c f := by
    change Real.sqrt (l2Inner (c • f) (c • f)) ≤ ‖c‖ * Real.sqrt (l2Inner f f)
    rw [norm_smul_of_bilinear l2Inner l2Inner_symm l2Inner_smul_left, Real.norm_eq_abs]

/-- Explicit $L^2[0, T]$ norm formula on $P_n[0, T]$. -/
theorem norm_def (f : PiecewiseContOn n T) :
    ‖f‖ = Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
  change Real.sqrt (l2Inner f f) = Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2)
  simp only [l2Inner, real_inner_self_eq_norm_sq]

/-- Squared $L^2[0, T]$ norm formula on $P_n[0, T]$. -/
theorem norm_sq_eq (f : PiecewiseContOn n T) :
    ‖f‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
  rw [norm_def, Real.sq_sqrt]
  simpa only [l2Inner, real_inner_self_eq_norm_sq] using l2Inner_self_nonneg f

/-- Cauchy--Schwarz inequality for `PiecewiseContOn.l2Inner`. -/
theorem abs_l2Inner_le (f g : PiecewiseContOn n T) : |l2Inner f g| ≤ ‖f‖ * ‖g‖ :=
  abs_bilinear_le_sqrt_mul_sqrt l2Inner l2Inner_symm l2Inner_add_left l2Inner_smul_left
    l2Inner_self_nonneg f g

/-- Definiteness of the $L^2$ norm on $P_n[0, T]$ when $0 < T$, using right-continuity on
$[0, T)$ and left-continuity at $T$. -/
theorem eq_zero_of_norm_eq_zero (hT : 0 < T) {f : PiecewiseContOn n T} (hf : ‖f‖ = 0) :
    f = 0 := by
  have hint0 : ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 = 0 := by rw [← norm_sq_eq f, hf, sq, mul_zero]
  have hae : (fun t ↦ ‖f t‖ ^ 2) =ᵐ[volume.restrict (Set.Icc 0 T)] 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (Eventually.of_forall fun t ↦ sq_nonneg (‖f t‖)) f.intervalIntegrable_norm_sq).mp hint0
  have hae_zero : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), f t = 0 := by
    filter_upwards [hae] with t ht; simpa [Pi.zero_apply] using ht
  have hex_zero : ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ Set.Icc 0 T → ∃ τ ∈ Set.Ioo a b, f τ = 0 := by
    intro a b hab hsub; by_contra hnone; push Not at hnone
    have hle := measure_mono (s := Set.Ioo a b) (t := {t | f t ≠ 0})
      (μ := volume.restrict (Set.Icc 0 T)) fun τ hτ ↦ hnone τ hτ
    rw [ae_iff.mp hae_zero, nonpos_iff_eq_zero, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left hsub] at hle
    exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hle
  ext1 t; rw [zero_apply]
  by_cases ht : t ∈ Set.Icc 0 T
  · by_contra hne
    rcases eq_or_lt_of_le ht.2 with htT | htlt
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
        f.continuousWithinAt_left (‖f T‖) (norm_pos_iff.mpr (htT ▸ hne))
      obtain ⟨τ, hτ, hfτ⟩ := hex_zero (max 0 (T - δ)) T (max_lt hT (sub_lt_self T hδ))
        (fun τ hτ ↦ ⟨(le_max_left 0 _).trans hτ.1.le, hτ.2.le⟩)
      have hlt := hball ⟨lt_of_le_of_lt (le_max_left 0 _) hτ.1, hτ.2.le⟩
        (abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [le_max_right 0 (T - δ), hτ.1]⟩)
      change f.toFun τ = 0 at hfτ; rw [hfτ, dist_zero_left] at hlt; exact lt_irrefl _ hlt
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
        (f.continuousWithinAt_right t ⟨ht.1, htlt⟩) (‖f t‖) (norm_pos_iff.mpr hne)
      obtain ⟨τ, hτ, hfτ⟩ := hex_zero t (min T (t + δ)) (lt_min htlt (lt_add_of_pos_right t hδ))
        (fun τ hτ ↦ ⟨ht.1.trans hτ.1.le, hτ.2.le.trans (min_le_left T _)⟩)
      have hlt := hball ⟨hτ.1.le, lt_of_lt_of_le hτ.2 (min_le_left T _)⟩
        (abs_sub_lt_iff.mpr ⟨by linarith [hτ.2, min_le_right T (t + δ)], by linarith [hτ.1]⟩)
      change f.toFun τ = 0 at hfτ; rw [hfτ, dist_zero_left] at hlt; exact lt_irrefl _ hlt
  · exact f.eq_zero_of_notMem t ht

/-- If $0 < T$ and $\langle f, g \rangle_{L^2} = 0$ for all $g \in P_n[0, T]$, then $f = 0$. -/
theorem eq_zero_of_forall_l2Inner_eq_zero (hT : 0 < T) {f : PiecewiseContOn n T}
    (hf : ∀ g : PiecewiseContOn n T, l2Inner f g = 0) : f = 0 := by
  refine eq_zero_of_norm_eq_zero hT ?_; rw [norm_def]
  simpa only [l2Inner, real_inner_self_eq_norm_sq, Real.sqrt_zero] using congrArg Real.sqrt (hf f)

/-- Canonical inclusion of a function continuous on $[0, T]$ into $P_n[0, T]$ (extended by `0`
outside $[0, T]$). -/
noncomputable def ofContinuousOn (f : ℝ → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (Set.Icc 0 T)) : PiecewiseContOn n T where
  toFun := Set.indicator (Set.Icc 0 T) f
  eq_zero_of_notMem _ ht := Set.indicator_of_notMem ht f
  isBounded_image := by
    have himg : Set.indicator (Set.Icc 0 T) f '' Set.Icc 0 T = f '' Set.Icc 0 T :=
      Set.image_congr fun _ ht ↦ Set.indicator_of_mem ht f
    rw [himg]; exact (isCompact_Icc.image_of_continuousOn hf).isBounded
  exists_finset_continuousOn := ⟨∅, by
    rw [Finset.coe_empty, Set.sdiff_empty]; exact hf.congr fun _ ht ↦ Set.indicator_of_mem ht f⟩
  continuousWithinAt_right t ht := by
    have hsub : Set.Ico t T ⊆ Set.Icc 0 T :=
      Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_left ht.1)
    have ht_icc : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
    exact ((hf t ht_icc).mono hsub).congr (fun _ hτ ↦ Set.indicator_of_mem (hsub hτ) f)
      (Set.indicator_of_mem ht_icc f)
  continuousWithinAt_left := by
    rcases le_or_gt T 0 with hT | hT
    · simp [ContinuousWithinAt, Set.Ioc_eq_empty (not_lt.mpr hT)]
    · have hT_icc : T ∈ Set.Icc 0 T := Set.right_mem_Icc.mpr hT.le
      exact ((hf T hT_icc).mono Set.Ioc_subset_Icc_self).congr
        (fun _ hτ ↦ Set.indicator_of_mem (Set.Ioc_subset_Icc_self hτ) f)
        (Set.indicator_of_mem hT_icc f)

/-- Evaluation of `PiecewiseContOn.ofContinuousOn` on $[0, T]$. -/
@[simp] theorem ofContinuousOn_apply (f : ℝ → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ofContinuousOn f hf t = f t := Set.indicator_of_mem ht f

/-- Continuous linear functional on $P_n[0, T]$ induced by $f \in P_n[0, T]$ via $L^2[0, T]$. -/
noncomputable def toDualCLM (f : PiecewiseContOn n T) : PiecewiseContOn n T →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ l2Inner f g
      map_add' := fun g₁ g₂ ↦ by
        rw [l2Inner_symm, l2Inner_add_left, l2Inner_symm g₁ f, l2Inner_symm g₂ f]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, l2Inner_symm, l2Inner_smul_left, l2Inner_symm g f, smul_eq_mul] }
    ‖f‖ (fun g ↦ by rw [Real.norm_eq_abs]; exact abs_l2Inner_le f g)

/-- Evaluation of `PiecewiseContOn.toDualCLM`. -/
@[simp] theorem toDualCLM_apply (f g : PiecewiseContOn n T) : toDualCLM f g = l2Inner f g := rfl

/-- Injectivity of `PiecewiseContOn.toDualCLM` when $0 < T$. -/
theorem toDualCLM_eq_zero_iff (hT : 0 < T) (f : PiecewiseContOn n T) :
    toDualCLM f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ eq_zero_of_forall_l2Inner_eq_zero hT fun g ↦ ?_,
    by rintro rfl; ext g; simp [toDualCLM_apply, l2Inner]⟩
  simpa [toDualCLM_apply] using DFunLike.congr_fun h g

end PiecewiseContOn

end FunctionSpaces

/-! ### Finite-Dimensional Demyanov--Rubinov Superdifferentiability -/

section FiniteDimSuperdiff

/-- Demyanov--Rubinov superdifferentiability of $h : H \to \mathbb{R}$ at $p \in H$ with
superdifferential $S \subset H$: $S$ is nonempty, convex, and compact, and for every direction
$d \in H$, the right-hand directional derivative $\lim_{\alpha \downarrow 0}
\frac{h(p + \alpha d) - h(p)}{\alpha}$ exists and equals $\min_{w \in S} \langle w, d \rangle$. -/
def HasSuperdiffAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : H → ℝ) (S : Set H) (p : H) : Prop :=
  S.Nonempty ∧ Convex ℝ S ∧ IsCompact S ∧
    ∀ d : H, Tendsto (fun α : ℝ ↦ (h (p + α • d) - h p) / α) (𝓝[>] 0)
      (𝓝 (sInf ((fun w ↦ inner ℝ w d) '' S)))

/-- Predicate stating that $h : H \to \mathbb{R}$ is superdifferentiable at $p \in H$. -/
def IsSuperdiffAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : H → ℝ) (p : H) : Prop := ∃ S : Set H, HasSuperdiffAt h S p

/-- Chosen superdifferential $\overline{\partial} h(p) \subset H$ of $h$ at $p$ (or $\emptyset$
if $h$ is not superdifferentiable at $p$). -/
noncomputable def superdiff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : H → ℝ) (p : H) : Set H := by
  classical
  exact if hsup : IsSuperdiffAt h p then hsup.choose else ∅

/-- Uniform superdifferentiability of $h : H \to \mathbb{R}$ at $p \in H$: the directional
first-order remainder vanishes uniformly for $\overline{d}$ near each $d \in H$ as
$\alpha \downarrow 0$. -/
def IsUniformlySuperdiffAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : H → ℝ) (p : H) : Prop :=
  ∃ S : Set H, HasSuperdiffAt h S p ∧
    ∀ d : H, ∀ ε > 0, ∃ δ > 0, ∃ α₀ > 0,
      ∀ d' ∈ Metric.ball d δ, ∀ α ∈ Set.Ioo 0 α₀,
        |(h (p + α • d') - h p) / α - sInf ((fun w ↦ inner ℝ w d') '' S)| < ε

section SuperdiffAPI

private lemma continuous_inner_const_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (d : H) : Continuous (fun w : H ↦ inner ℝ w d) :=
  (continuous_id : Continuous (fun w : H ↦ w)).inner
    (continuous_const : Continuous (fun _ : H ↦ d))

private lemma sInf_inner_image_bddBelow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hS : IsCompact S) (d : H) :
    BddBelow ((fun w ↦ inner ℝ w d) '' S) :=
  (hS.image (continuous_inner_const_right d)).bddBelow

/-- Attainment of the minimum inner product over a superdifferential $S$. -/
theorem HasSuperdiffAt.exists_min_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {h : H → ℝ} {S : Set H} {p : H}
    (hS : HasSuperdiffAt h S p) (d : H) :
    ∃ w ∈ S, inner ℝ w d = sInf ((fun u ↦ inner ℝ u d) '' S) := by
  obtain ⟨w, hwS, hw_min⟩ :=
    hS.2.2.1.exists_isMinOn hS.1 (continuous_inner_const_right d).continuousOn
  have hleast : IsLeast ((fun u ↦ inner ℝ u d) '' S) (inner ℝ w d) :=
    ⟨⟨w, hwS, rfl⟩, fun _ ⟨_, huS, hueq⟩ ↦ hueq ▸ hw_min huS⟩
  exact ⟨w, hwS, hleast.csInf_eq.symm⟩

/-- Uniqueness of the superdifferential in finite-dimensional inner product spaces. -/
theorem HasSuperdiffAt.unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {h : H → ℝ} {S₁ S₂ : Set H} {p : H}
    (h₁ : HasSuperdiffAt h S₁ p) (h₂ : HasSuperdiffAt h S₂ p) : S₁ = S₂ := by
  have hsInf_eq : ∀ d : H,
      sInf ((fun w ↦ inner ℝ w d) '' S₁) = sInf ((fun w ↦ inner ℝ w d) '' S₂) :=
    fun d ↦ tendsto_nhds_unique (h₁.2.2.2 d) (h₂.2.2.2 d)
  have hsub : ∀ {A B : Set H}, HasSuperdiffAt h A p → HasSuperdiffAt h B p →
      (∀ d : H, sInf ((fun w ↦ inner ℝ w d) '' A) = sInf ((fun w ↦ inner ℝ w d) '' B)) →
      A ⊆ B := by
    intro A B hA hB hAB x₀ hx₀A; by_contra hx₀B
    obtain ⟨f, u, hfx₀, huB⟩ := geometric_hahn_banach_point_closed hB.2.1 hB.2.2.1.isClosed hx₀B
    have hcomp : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
    let d : H := (InnerProductSpace.toDual ℝ H).symm f
    have hd_apply : ∀ w : H, inner ℝ w d = f w := fun w ↦ by rw [real_inner_comm]; simp [d]
    have hle_A : sInf ((fun w ↦ inner ℝ w d) '' A) ≤ f x₀ := by
      rw [← hd_apply x₀]; exact csInf_le (sInf_inner_image_bddBelow hA.2.2.1 d) ⟨x₀, hx₀A, rfl⟩
    have hu_le_B : u ≤ sInf ((fun w ↦ inner ℝ w d) '' B) := by
      refine le_csInf (hB.1.image _) ?_
      rintro _ ⟨y, hyB, rfl⟩; dsimp only; rw [hd_apply y]; exact (huB y hyB).le
    rw [← hAB d] at hu_le_B; linarith
  exact Set.Subset.antisymm (hsub h₁ h₂ hsInf_eq) (hsub h₂ h₁ fun d ↦ (hsInf_eq d).symm)

/-- Equality between `superdiff h p` and any witness `S` of `HasSuperdiffAt h S p`. -/
theorem HasSuperdiffAt.superdiff_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {h : H → ℝ} {S : Set H} {p : H}
    (hS : HasSuperdiffAt h S p) : superdiff h p = S := by
  have hp : IsSuperdiffAt h p := ⟨S, hS⟩; classical
  have hspec : HasSuperdiffAt h (if hsup : IsSuperdiffAt h p then hsup.choose else ∅) p := by
    rw [dite_eq_left hp]; exact hp.choose_spec
  exact hspec.unique hS

/-- Canonical witness theorem for `IsSuperdiffAt`. -/
theorem IsSuperdiffAt.hasSuperdiffAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h : H → ℝ} {p : H} (hp : IsSuperdiffAt h p) : HasSuperdiffAt h (superdiff h p) p := by
  classical
  rw [superdiff, dite_eq_left hp]; exact hp.choose_spec

/-- Superdifferentiability together with local Lipschitz continuity on a neighborhood of $p$
implies uniform superdifferentiability at $p$. -/
theorem HasSuperdiffAt.isUniformlySuperdiffAt_of_lipschitzOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {h : H → ℝ} {S : Set H} {p : H} {K : ℝ≥0} {U : Set H}
    (hS : HasSuperdiffAt h S p) (hU : U ∈ 𝓝 p) (hlip : LipschitzOnWith K h U) :
    IsUniformlySuperdiffAt h p := by
  refine ⟨S, hS, fun d ε hε ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨M, hM⟩ := hS.2.2.1.isBounded.exists_norm_le
  have hM0 : 0 ≤ M := let ⟨w₀, hw₀⟩ := hS.1; (norm_nonneg w₀).trans (hM w₀ hw₀)
  let L : ℝ := (K : ℝ); have hL0 : 0 ≤ L := K.2
  let δ : ℝ := min (ε / (3 * (L + M + 1))) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_bound : (L + M) * δ ≤ ε / 3 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (ε / (3 * (L + M + 1))) 1)
      (add_nonneg hL0 hM0)
    have h2 : (L + M) * (ε / (3 * (L + M + 1))) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact h1.trans h2
  obtain ⟨α₁, hα₁_pos, hα₁⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp (hS.2.2.2 d)) (ε / 3) (by positivity)
  let α₀ : ℝ := min α₁ (r / (‖d‖ + 2))
  refine ⟨δ, hδ_pos, α₀, lt_min hα₁_pos (by positivity), fun d' hd' α hα ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hd'
  have hα_pos : 0 < α := hα.1
  have hα_lt_α₁ : α < α₁ := lt_of_lt_of_le hα.2 (min_le_left _ _)
  have hα_lt_r : α < r / (‖d‖ + 2) := lt_of_lt_of_le hα.2 (min_le_right _ _)
  have hd'_norm : ‖d'‖ < ‖d‖ + 2 := by
    have htri : ‖d'‖ ≤ ‖d‖ + ‖d' - d‖ := by
      simpa [sub_eq_add_neg, add_comm] using norm_add_le d (d' - d)
    linarith [min_le_right (ε / (3 * (L + M + 1))) 1]
  have hball : ∀ v : H, ‖v‖ < ‖d‖ + 2 → p + α • v ∈ U := fun v hv ↦ by
    apply hr_sub; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hα_pos]
    calc α * ‖v‖ ≤ α * (‖d‖ + 2) := mul_le_mul_of_nonneg_left hv.le hα_pos.le
      _ < (r / (‖d‖ + 2)) * (‖d‖ + 2) := mul_lt_mul_of_pos_right hα_lt_r (by positivity)
      _ = r := div_mul_cancel₀ r (by positivity)
  have hterm1 : |(h (p + α • d') - h p) / α - (h (p + α • d) - h p) / α| ≤ L * δ := by
    have hdiff_eq : (h (p + α • d') - h p) / α - (h (p + α • d) - h p) / α =
        (h (p + α • d') - h (p + α • d)) / α := by ring
    rw [hdiff_eq, abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hlip)
      (p + α • d') (hball d' hd'_norm) (p + α • d) (hball d (by linarith))
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hα_pos] at hdist
    calc |h (p + α • d') - h (p + α • d)| ≤ L * (α * ‖d' - d‖) := hdist
      _ = (L * ‖d' - d‖) * α := by ring
      _ ≤ (L * δ) * α := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd'.le hL0) hα_pos.le
  have hterm2 : |(h (p + α • d) - h p) / α - sInf ((fun w ↦ inner ℝ w d) '' S)| < ε / 3 := by
    simpa [Real.dist_eq] using hα₁ hα_pos
      (by simpa [Real.dist_eq, abs_of_pos hα_pos] using hα_lt_α₁)
  have hterm3 : |sInf ((fun w ↦ inner ℝ w d) '' S) - sInf ((fun w ↦ inner ℝ w d') '' S)| ≤
      M * δ := by
    have h_upper : ∀ u v : H, sInf ((fun w ↦ inner ℝ w u) '' S) -
        sInf ((fun w ↦ inner ℝ w v) '' S) ≤ M * ‖u - v‖ := fun u v ↦ by
      obtain ⟨w, hwS, hweq⟩ := hS.exists_min_inner v
      have hle := csInf_le (sInf_inner_image_bddBelow hS.2.2.1 u) ⟨w, hwS, rfl⟩
      have hinner : inner ℝ w u - inner ℝ w v ≤ M * ‖u - v‖ := by
        rw [← inner_sub_right]
        exact (real_inner_le_norm w (u - v)).trans
          (mul_le_mul_of_nonneg_right (hM w hwS) (norm_nonneg _))
      linarith
    have h1 : M * ‖d - d'‖ ≤ M * δ := by
      rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hd'.le hM0
    have h2 : M * ‖d' - d‖ ≤ M * δ := mul_le_mul_of_nonneg_left hd'.le hM0
    exact abs_le.mpr ⟨by linarith [h_upper d' d, h2], by linarith [h_upper d d', h1]⟩
  have htri1 := abs_sub_le ((h (p + α • d') - h p) / α) ((h (p + α • d) - h p) / α)
    (sInf ((fun w ↦ inner ℝ w d') '' S))
  have htri2 := abs_sub_le ((h (p + α • d) - h p) / α)
    (sInf ((fun w ↦ inner ℝ w d) '' S)) (sInf ((fun w ↦ inner ℝ w d') '' S))
  linarith

/-- Superdifferentiability together with local Lipschitz continuity implies uniform
superdifferentiability. -/
theorem HasSuperdiffAt.isUniformlySuperdiffAt_of_locallyLipschitz {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {h : H → ℝ} {S : Set H}
    {p : H} (hS : HasSuperdiffAt h S p) (hlip : LocallyLipschitz h) :
    IsUniformlySuperdiffAt h p :=
  let ⟨_, _, hU, hKU⟩ := hlip p; hS.isUniformlySuperdiffAt_of_lipschitzOn hU hKU

/-- A function differentiable at $p$ with gradient $g$ has singleton superdifferential $\{g\}$. -/
theorem hasSuperdiffAt_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {h : H → ℝ} {g p : H}
    (hg : HasGradientAt h g p) : HasSuperdiffAt h {g} p := by
  refine ⟨Set.singleton_nonempty g, convex_singleton g, isCompact_singleton, fun d ↦ ?_⟩
  rw [show sInf ((fun w ↦ inner ℝ w d) '' ({g} : Set H)) = inner ℝ g d by simp]
  have hline : HasDerivAt (fun α : ℝ ↦ p + α • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) d)).const_add p
  have hg' : HasFDerivAt h (InnerProductSpace.toDual ℝ H g) (p + (0 : ℝ) • d) := by
    simpa using hg.hasFDerivAt
  have hcomp : HasDerivAt (fun α : ℝ ↦ h (p + α • d))
      ((InnerProductSpace.toDual ℝ H g) d) 0 := hg'.comp_hasDerivAt 0 hline
  rw [InnerProductSpace.toDual_apply_apply] at hcomp
  simpa [div_eq_inv_mul, smul_eq_mul] using hcomp.tendsto_slope_zero_right

/-- Finite sum (Minkowski sum) rule for superdifferentials of two functions. -/
theorem HasSuperdiffAt.add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h₁ h₂ : H → ℝ} {S₁ S₂ : Set H} {p : H}
    (hS₁ : HasSuperdiffAt h₁ S₁ p) (hS₂ : HasSuperdiffAt h₂ S₂ p) :
    HasSuperdiffAt (fun q ↦ h₁ q + h₂ q) (S₁ + S₂) p := by
  refine ⟨hS₁.1.add hS₂.1, hS₁.2.1.add hS₂.2.1, hS₁.2.2.1.add hS₂.2.2.1, fun d ↦ ?_⟩
  have hsInf_add : sInf ((fun w ↦ inner ℝ w d) '' (S₁ + S₂)) =
      sInf ((fun w ↦ inner ℝ w d) '' S₁) + sInf ((fun w ↦ inner ℝ w d) '' S₂) := by
    apply le_antisymm
    · obtain ⟨w₁, hw₁, hweq₁⟩ := hS₁.exists_min_inner d
      obtain ⟨w₂, hw₂, hweq₂⟩ := hS₂.exists_min_inner d
      have hle := csInf_le (sInf_inner_image_bddBelow (hS₁.2.2.1.add hS₂.2.2.1) d)
        ⟨w₁ + w₂, Set.add_mem_add hw₁ hw₂, rfl⟩
      dsimp only at hle; rw [inner_add_left, hweq₁, hweq₂] at hle; exact hle
    · refine le_csInf ((hS₁.1.add hS₂.1).image _) ?_
      rintro _ ⟨_, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, rfl⟩; dsimp only; rw [inner_add_left]
      exact add_le_add (csInf_le (sInf_inner_image_bddBelow hS₁.2.2.1 d) ⟨w₁, hw₁, rfl⟩)
        (csInf_le (sInf_inner_image_bddBelow hS₂.2.2.1 d) ⟨w₂, hw₂, rfl⟩)
  rw [hsInf_add]; refine ((hS₁.2.2.2 d).add (hS₂.2.2.2 d)).congr fun α ↦ ?_; dsimp only; ring

/-- Finite `Finset` sum rule for superdifferentials. -/
theorem HasSuperdiffAt.finset_sum {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s : Finset ι} {h : ι → H → ℝ} {S : ι → Set H} {p : H}
    (hS : ∀ i ∈ s, HasSuperdiffAt (h i) (S i) p) :
    HasSuperdiffAt (fun q ↦ ∑ i ∈ s, h i q) (∑ i ∈ s, S i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Set.singleton_nonempty 0, convex_singleton 0, isCompact_singleton, fun d ↦ by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, show (fun q ↦ ∑ i ∈ insert a s, h i q) =
      fun q ↦ h a q + ∑ i ∈ s, h i q by ext q; exact Finset.sum_insert ha]
    exact (hS a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

private lemma sInf_inner_smul_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {h : H → ℝ} {S : Set H} {p : H}
    (hS : HasSuperdiffAt h S p) {c : ℝ} (hc : 0 ≤ c) (d : H) :
    sInf ((fun w ↦ inner ℝ w d) '' (c • S)) = c * sInf ((fun w ↦ inner ℝ w d) '' S) := by
  obtain ⟨w₀, hw₀S, hw₀_eq⟩ := hS.exists_min_inner d
  have hleast : IsLeast ((fun w ↦ inner ℝ w d) '' (c • S)) (c * inner ℝ w₀ d) := by
    refine ⟨⟨c • w₀, Set.smul_mem_smul_set hw₀S, real_inner_smul_left w₀ d c⟩, ?_⟩
    rintro _ ⟨_, ⟨w, hwS, rfl⟩, rfl⟩; dsimp only; rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left
      (hw₀_eq ▸ csInf_le (sInf_inner_image_bddBelow hS.2.2.1 d) ⟨w, hwS, rfl⟩) hc
  rw [hleast.csInf_eq, hw₀_eq]

/-- Nonnegative scalar multiplication rule for superdifferentials. -/
theorem HasSuperdiffAt.const_smul_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {h : H → ℝ} {S : Set H} {p : H} {c : ℝ}
    (hc : 0 ≤ c) (hS : HasSuperdiffAt h S p) :
    HasSuperdiffAt (fun q ↦ c * h q) (c • S) p := by
  refine ⟨hS.1.smul_set, hS.2.1.smul c, hS.2.2.1.smul c, fun d ↦ ?_⟩
  rw [sInf_inner_smul_of_nonneg hS hc d]
  refine ((tendsto_const_nhds (x := c)).mul (hS.2.2.2 d)).congr fun α ↦ ?_; dsimp only; ring

/-- Square rule for superdifferentials of nonnegative functions: $\overline{\partial}(h^2)(p) =
2 h(p) \overline{\partial} h(p)$. -/
theorem HasSuperdiffAt.sq_of_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h : H → ℝ} {S : Set H} {p : H} (hS : HasSuperdiffAt h S p) (hp : 0 ≤ h p) :
    HasSuperdiffAt (fun q ↦ h q ^ 2) ((2 * h p) • S) p := by
  refine ⟨hS.1.smul_set, hS.2.1.smul (2 * h p), hS.2.2.1.smul (2 * h p), fun d ↦ ?_⟩
  rw [sInf_inner_smul_of_nonneg hS (by positivity) d]
  have h_cont : Tendsto (fun α : ℝ ↦ h (p + α • d)) (𝓝[>] 0) (𝓝 (h p)) := by
    have hmul : Tendsto (fun α : ℝ ↦ α * ((h (p + α • d) - h p) / α))
        (𝓝[>] 0) (𝓝 (0 * sInf ((fun w ↦ inner ℝ w d) '' S))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul (hS.2.2.2 d)
    rw [zero_mul] at hmul
    have hadd := (tendsto_const_nhds (x := h p)).add hmul; rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α); field_simp [hα.ne']; ring
  have h_sum : Tendsto (fun α : ℝ ↦ h (p + α • d) + h p) (𝓝[>] 0) (𝓝 (2 * h p)) := by
    simpa [two_mul] using h_cont.add (tendsto_const_nhds (x := h p))
  refine (h_sum.mul (hS.2.2.2 d)).congr fun α ↦ ?_; dsimp only; ring

private lemma hasSuperdiffAt_neg_abs_inner_of_sign {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c s : ℝ} (hs : s ^ 2 = 1) (u : H) {p : H}
    (hp : 0 < s * inner ℝ u p) :
    HasSuperdiffAt (fun q ↦ -c * |inner ℝ u q|) {(-c * s) • u} p := by
  refine ⟨Set.singleton_nonempty _, convex_singleton _, isCompact_singleton, fun d ↦ ?_⟩
  rw [show sInf ((fun w ↦ inner ℝ w d) '' ({(-c * s) • u} : Set H)) =
    -c * (s * inner ℝ u d) by simp [real_inner_smul_left, mul_assoc]]
  have hcont : Continuous (fun α : ℝ ↦ s * inner ℝ u (p + α • d)) :=
    continuous_const.mul
      (continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const)))
  have hev : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < s * inner ℝ u (p + α • d) :=
    nhdsWithin_le_nhds (hcont.tendsto 0 |>.eventually (lt_mem_nhds (by simpa using hp)))
  have habs_s : |s| = 1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with α hα_pos (hα0 : 0 < α)
  have habs1 : |inner ℝ u (p + α • d)| = s * inner ℝ u (p + α • d) := by
    rw [← one_mul |inner ℝ u (p + α • d)|, ← habs_s, ← abs_mul, abs_of_pos hα_pos]
  have habs2 : |inner ℝ u p| = s * inner ℝ u p := by
    rw [← one_mul |inner ℝ u p|, ← habs_s, ← abs_mul, abs_of_pos hp]
  rw [habs1, habs2, inner_add_right, real_inner_smul_right]; field_simp [hα0.ne']; ring

private lemma hasSuperdiffAt_neg_abs_inner_of_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 ≤ c) (u : H) {p : H}
    (hp : inner ℝ u p = 0) :
    HasSuperdiffAt (fun q ↦ -c * |inner ℝ u q|) (convexHull ℝ {-c • u, c • u}) p := by
  have hseg : convexHull ℝ ({-c • u, c • u} : Set H) = segment ℝ (-c • u) (c • u) :=
    convexHull_pair (-c • u) (c • u)
  refine ⟨⟨-c • u, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩, convex_convexHull ℝ _, ?_,
    fun d ↦ ?_⟩
  · rw [hseg, segment_eq_image ℝ (-c • u) (c • u)]; exact isCompact_Icc.image (by fun_prop)
  · have hleast : IsLeast ((fun w ↦ inner ℝ w d) '' convexHull ℝ {-c • u, c • u})
        (-c * |inner ℝ u d|) := by
      refine ⟨?_, ?_⟩
      · rcases le_total 0 (inner ℝ u d) with hd | hd
        · exact ⟨-c • u, subset_convexHull ℝ _ (Set.mem_insert _ _),
            by dsimp only; rw [real_inner_smul_left, abs_of_nonneg hd]⟩
        · exact ⟨c • u, subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
            by dsimp only; rw [real_inner_smul_left, abs_of_nonpos hd]; ring⟩
      · rintro _ ⟨w, hw, rfl⟩
        rw [hseg, segment_eq_image] at hw; rcases hw with ⟨t, ht, rfl⟩; dsimp only
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left]
        have h1 : -c * |inner ℝ u d| ≤ -c * inner ℝ u d :=
          mul_le_mul_of_nonpos_left (le_abs_self _) (neg_nonpos.mpr hc)
        have h2 : -c * |inner ℝ u d| ≤ c * inner ℝ u d := by
          have := mul_le_mul_of_nonneg_left (neg_le_abs (inner ℝ u d)) hc; linarith
        nlinarith [ht.1, ht.2]
    rw [hleast.csInf_eq]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [inner_add_right, hp, zero_add, real_inner_smul_right, abs_mul, abs_of_pos hα]
    field_simp [hα.ne']; ring

/-- Superdifferential of $q \mapsto -c |\langle u, q \rangle|$ ($c \ge 0$) at $p$: equal to
$\{-c u\}$, $\{c u\}$, or $\mathrm{co}\{-c u, c u\}$ according to the sign of
$\langle u, p \rangle$. -/
theorem hasSuperdiffAt_neg_abs_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ} (hc : 0 ≤ c) (u p : H) :
    HasSuperdiffAt (fun q ↦ -c * |inner ℝ u q|)
      (if 0 < inner ℝ u p then {-c • u}
       else if inner ℝ u p < 0 then {c • u}
       else convexHull ℝ {-c • u, c • u}) p := by
  split_ifs with hpos hneg
  · simpa using hasSuperdiffAt_neg_abs_inner_of_sign (c := c) (s := 1) (by norm_num) u (by simpa)
  · simpa using hasSuperdiffAt_neg_abs_inner_of_sign (c := c) (s := -1) (by norm_num) u
      (by simpa using hneg)
  · exact hasSuperdiffAt_neg_abs_inner_of_zero hc u
      (le_antisymm (not_lt.mp hpos) (not_lt.mp hneg))

end SuperdiffAPI

end FiniteDimSuperdiff

/-! ### Sobolev Space $W^{1,2}_n[0, T]$ and Functional Superdifferentiability -/

section SobolevAndFunctional

/-- Sobolev space $W^{1,2}_n[0, T]$ of continuous $\mathbb{R}^n$-valued functions on $[0, T]$
(extended by `0` outside $[0, T]$) admitting $v \in L^2_n[0, T]$ with
$g(t) = g(0) + \int_0^t v(\tau)\,d\tau$ on $[0, T]$. -/
structure SobolevH1On (n : ℕ) (T : ℝ) where
  /-- Underlying function $\mathbb{R} \to \mathbb{R}^n$. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Functions in $W^{1,2}_n[0, T]$ vanish outside $[0, T]$. -/
  eq_zero_of_notMem : ∀ t ∉ Set.Icc 0 T, toFun t = 0
  /-- Continuity on $[0, T]$. -/
  continuousOn_Icc : ContinuousOn toFun (Set.Icc 0 T)
  /-- Existence of a square-integrable weak derivative representing $g(t) - g(0)$. -/
  exists_deriv : ∃ v : ℝ → EuclideanSpace ℝ (Fin n),
    IntervalIntegrable v volume 0 T ∧
    IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T ∧
    ∀ t ∈ Set.Icc 0 T, toFun t = toFun 0 + ∫ τ in (0 : ℝ)..t, v τ

namespace SobolevH1On

variable {n : ℕ} {T : ℝ}

instance : FunLike (SobolevH1On n T) ℝ (EuclideanSpace ℝ (Fin n)) where
  coe g := g.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for `SobolevH1On n T`. -/
@[ext]
theorem ext {f g : SobolevH1On n T} (h : ∀ t : ℝ, f t = g t) : f = g := DFunLike.ext f g h

private lemma exists_deriv_linear (f g : SobolevH1On n T) (a b : ℝ) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin n),
      IntervalIntegrable v volume 0 T ∧
      IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T, a • f t + b • g t = (a • f 0 + b • g 0) + ∫ τ in (0 : ℝ)..t, v τ := by
  obtain ⟨vf, hvf1, hvf2, hvf3⟩ := f.exists_deriv; obtain ⟨vg, hvg1, hvg2, hvg3⟩ := g.exists_deriv
  have ha : IntervalIntegrable (fun t ↦ a • vf t) volume 0 T := ⟨hvf1.1.smul a, hvf1.2.smul a⟩
  have hb : IntervalIntegrable (fun t ↦ b • vg t) volume 0 T := ⟨hvg1.1.smul b, hvg1.2.smul b⟩
  have ha2 : IntervalIntegrable (fun t ↦ ‖a • vf t‖ ^ 2) volume 0 T := by
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hvf2.const_mul (a ^ 2)
  have hb2 : IntervalIntegrable (fun t ↦ ‖b • vg t‖ ^ 2) volume 0 T := by
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hvg2.const_mul (b ^ 2)
  refine ⟨fun t ↦ a • vf t + b • vg t, ha.add hb,
    by simpa only [one_smul] using intervalIntegrable_norm_sq_linear ha hb ha2 hb2 1,
    fun t ht ↦ ?_⟩
  have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (ht.1.trans ht.2)]
    exact Set.Icc_subset_Icc_right ht.2
  change a • f.toFun t + b • g.toFun t =
    a • f.toFun 0 + b • g.toFun 0 + ∫ τ in (0 : ℝ)..t, (a • vf τ + b • vg τ)
  rw [hvf3 t ht, hvg3 t ht,
    intervalIntegral.integral_add (ha.mono_set hsub) (hb.mono_set hsub),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul, smul_add, smul_add]
  abel

instance : Zero (SobolevH1On n T) where
  zero :=
    { toFun := fun _ ↦ 0
      eq_zero_of_notMem := fun _ _ ↦ rfl
      continuousOn_Icc := continuousOn_const
      exists_deriv := ⟨0, IntervalIntegrable.zero, by simp, fun t _ ↦ by simp⟩ }

instance : Add (SobolevH1On n T) where
  add f g :=
    { toFun := fun t ↦ f t + g t
      eq_zero_of_notMem t ht := by
        change f.toFun t + g.toFun t = 0
        rw [f.eq_zero_of_notMem t ht, g.eq_zero_of_notMem t ht, add_zero]
      continuousOn_Icc := f.continuousOn_Icc.add g.continuousOn_Icc
      exists_deriv := by simpa only [one_smul] using exists_deriv_linear f g 1 1 }

instance : Neg (SobolevH1On n T) where
  neg f :=
    { toFun := fun t ↦ -f t
      eq_zero_of_notMem t ht := by
        change -f.toFun t = 0; rw [f.eq_zero_of_notMem t ht, neg_zero]
      continuousOn_Icc := f.continuousOn_Icc.neg
      exists_deriv := by
        simpa only [neg_smul, one_smul, zero_smul, add_zero] using exists_deriv_linear f f (-1) 0 }

instance : Sub (SobolevH1On n T) where
  sub f g :=
    { toFun := fun t ↦ f t - g t
      eq_zero_of_notMem t ht := by
        change f.toFun t - g.toFun t = 0
        rw [f.eq_zero_of_notMem t ht, g.eq_zero_of_notMem t ht, sub_zero]
      continuousOn_Icc := f.continuousOn_Icc.sub g.continuousOn_Icc
      exists_deriv := by
        simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using exists_deriv_linear f g 1 (-1) }

instance : SMul ℝ (SobolevH1On n T) where
  smul c f :=
    { toFun := fun t ↦ c • f t
      eq_zero_of_notMem t ht := by
        change c • f.toFun t = 0; rw [f.eq_zero_of_notMem t ht, smul_zero]
      continuousOn_Icc := (continuousOn_const (c := c)).smul f.continuousOn_Icc
      exists_deriv := by simpa only [zero_smul, add_zero] using exists_deriv_linear f f c 0 }

@[simp] theorem zero_apply (t : ℝ) : (0 : SobolevH1On n T) t = 0 := rfl
@[simp] theorem add_apply (f g : SobolevH1On n T) (t : ℝ) : (f + g) t = f t + g t := rfl
@[simp] theorem neg_apply (f : SobolevH1On n T) (t : ℝ) : (-f) t = -f t := rfl
@[simp] theorem sub_apply (f g : SobolevH1On n T) (t : ℝ) : (f - g) t = f t - g t := rfl
@[simp] theorem smul_apply (c : ℝ) (f : SobolevH1On n T) (t : ℝ) : (c • f) t = c • f t := rfl

instance : AddCommGroup (SobolevH1On n T) where
  add_assoc f g h := by ext1 t; simp [add_assoc]
  zero_add f := by ext1 t; simp
  add_zero f := by ext1 t; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext1 t; simp
  add_comm f g := by ext1 t; simp [add_comm]
  sub_eq_add_neg f g := by ext1 t; simp [sub_eq_add_neg]

instance : Module ℝ (SobolevH1On n T) where
  one_smul f := by ext1 t; simp
  mul_smul a b f := by ext1 t; simp [mul_smul]
  smul_zero a := by ext1 t; simp
  smul_add a f g := by ext1 t; simp [smul_add]
  add_smul a b f := by ext1 t; simp [add_smul]
  zero_smul f := by ext1 t; simp

/-- Chosen weak derivative $\dot g$ of $g \in W^{1,2}_n[0, T]$, normalized to vanish outside
$[0, T]$. -/
noncomputable def weakDeriv (g : SobolevH1On n T) : ℝ → EuclideanSpace ℝ (Fin n) :=
  Set.indicator (Set.Icc 0 T) g.exists_deriv.choose

/-- Fundamental specification of `SobolevH1On.weakDeriv` ($L^2$ integrability and FTC). -/
theorem weakDeriv_spec (g : SobolevH1On n T) :
    IntervalIntegrable (weakDeriv g) volume 0 T ∧
    IntervalIntegrable (fun t ↦ ‖weakDeriv g t‖ ^ 2) volume 0 T ∧
    ∀ t ∈ Set.Icc 0 T, g t = g 0 + ∫ τ in (0 : ℝ)..t, weakDeriv g τ := by
  obtain ⟨hv1, hv2, hv3⟩ := g.exists_deriv.choose_spec
  rcases lt_trichotomy 0 T with hT | rfl | hT
  · have hcongr : Set.EqOn g.exists_deriv.choose (weakDeriv g) (Set.uIoc 0 T) := by
      intro t ht; rw [Set.uIoc_of_le hT.le] at ht
      exact (Set.indicator_of_mem (Set.Ioc_subset_Icc_self ht) _).symm
    have hcongr2 : Set.EqOn (fun t ↦ ‖g.exists_deriv.choose t‖ ^ 2)
        (fun t ↦ ‖weakDeriv g t‖ ^ 2) (Set.uIoc 0 T) := fun t ht ↦ by dsimp only; rw [hcongr ht]
    refine ⟨hv1.congr hcongr, hv2.congr hcongr2, fun t ht ↦ ?_⟩
    change g.toFun t = g.toFun 0 + ∫ τ in (0 : ℝ)..t, weakDeriv g τ
    rw [hv3 t ht]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hτ
    exact (Set.indicator_of_mem (s := Set.Icc 0 T) ⟨hτ.1, hτ.2.trans ht.2⟩ _).symm
  · refine ⟨IntervalIntegrable.refl (f := weakDeriv g) (a := 0),
      IntervalIntegrable.refl (f := fun t ↦ ‖weakDeriv g t‖ ^ 2) (a := 0), fun t ht ↦ ?_⟩
    simp only [Set.Icc_self, Set.mem_singleton_iff] at ht; subst ht; simp
  · have hzero : weakDeriv g = 0 := by
      funext t
      exact Set.indicator_of_notMem (Set.Icc_eq_empty (not_le_of_gt hT) ▸ Set.notMem_empty t) _
    rw [hzero]
    refine ⟨IntervalIntegrable.zero, by simp, fun t ht ↦ ?_⟩
    exact absurd ht (Set.Icc_eq_empty (not_le_of_gt hT) ▸ Set.notMem_empty t)

/-- Almost-everywhere uniqueness of the weak derivative on $[0, T]$. -/
theorem weakDeriv_ae_unique (g : SobolevH1On n T) {v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv_int : IntervalIntegrable v volume 0 T)
    (hv_eq : ∀ t ∈ Set.Icc 0 T, g t = g 0 + ∫ τ in (0 : ℝ)..t, v τ) :
    ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → v t = weakDeriv g t := by
  rcases le_or_gt T 0 with hT | hT
  · have hae : ∀ᵐ t ∂volume, t ∉ Set.Icc 0 T := by
      rcases eq_or_lt_of_le hT with rfl | hlt
      · simp [ae_iff]
      · simp [ae_iff, Set.Icc_eq_empty (not_le_of_gt hlt)]
    filter_upwards [hae] with t ht_not ht; exact absurd ht ht_not
  · obtain ⟨hw1, _, hw3⟩ := g.weakDeriv_spec
    let w : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ v t - weakDeriv g t
    have hw_int : IntervalIntegrable w volume 0 T := hv_int.sub hw1
    have hw_zero_int : ∀ t ∈ Set.Icc 0 T, ∫ τ in (0 : ℝ)..t, w τ = 0 := fun t ht ↦ by
      have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2
      rw [intervalIntegral.integral_sub (hv_int.mono_set hsub) (hw1.mono_set hsub),
        eq_sub_of_add_eq' (hv_eq t ht).symm, eq_sub_of_add_eq' (hw3 t ht).symm, sub_self]
    let w₀ : ℝ → EuclideanSpace ℝ (Fin n) := Set.indicator (Set.Ioc 0 T) w
    have hw₀_int : Integrable w₀ volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hw_int
    have hdiff :=
      (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average
        hw₀_int.locallyIntegrable
    have h_ioo : ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 T → w t = 0 := by
      filter_upwards [hdiff] with t ht ht_ioo
      have htend : Tendsto (fun y ↦ ⨍ τ in Set.Icc t y, w₀ τ ∂volume) (𝓝[>] t) (𝓝 (w₀ t)) :=
        ht.comp (Real.tendsto_Icc_vitaliFamily_right t)
      have hev_zero : ∀ᶠ y in 𝓝[>] t, ⨍ τ in Set.Icc t y, w₀ τ ∂volume = 0 := by
        filter_upwards [Ioo_mem_nhdsGT ht_ioo.2] with y hy
        have hsub_ioc : Set.Icc t y ⊆ Set.Ioc 0 T := fun τ hτ ↦
          ⟨lt_of_lt_of_le ht_ioo.1 hτ.1, hτ.2.trans hy.2.le⟩
        have hcongr : ⨍ τ in Set.Icc t y, w₀ τ ∂volume = ⨍ τ in Set.Icc t y, w τ ∂volume :=
          setAverage_congr_fun measurableSet_Icc
            (Eventually.of_forall fun τ hτ ↦ Set.indicator_of_mem (hsub_ioc hτ) w)
        rw [hcongr, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← Set.uIoc_of_le hy.1.le]
        change ⨍ τ in t..y, w τ = 0; rw [interval_average_eq]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hw_int.mono_set (by
            rw [Set.uIcc_of_le ht_ioo.1.le, Set.uIcc_of_le hT.le]
            exact Set.Icc_subset_Icc_right ht_ioo.2.le))
          (hw_int.mono_set (by
            rw [Set.uIcc_of_le hy.1.le, Set.uIcc_of_le hT.le]
            exact Set.Icc_subset_Icc ht_ioo.1.le hy.2.le))
        rw [hw_zero_int t ⟨ht_ioo.1.le, ht_ioo.2.le⟩, zero_add,
          hw_zero_int y ⟨ht_ioo.1.le.trans hy.1.le, hy.2.le⟩] at hadd
        simp [hadd]
      have hw₀_eq : w₀ t = 0 :=
        tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
      have hw₀_val : w₀ t = w t := Set.indicator_of_mem (Set.Ioo_subset_Ioc_self ht_ioo) w
      rwa [hw₀_val] at hw₀_eq
    have h_end : ∀ᵐ t ∂volume, t ∉ ({0, T} : Set ℝ) := Set.Countable.ae_notMem (by simp) volume
    filter_upwards [h_ioo, h_end] with t ht_ioo ht_end ht_icc
    exact sub_eq_zero.mp (ht_ioo ⟨lt_of_le_of_ne ht_icc.1 (fun h0 ↦ ht_end (by simp [h0])),
      lt_of_le_of_ne ht_icc.2 (fun hT' ↦ ht_end (by simp [hT']))⟩)

private lemma intervalIntegrable_fun (g : SobolevH1On n T) :
    IntervalIntegrable g volume 0 T := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.image_of_continuousOn g.continuousOn_Icc).isBounded.exists_norm_le
  exact intervalIntegrable_of_aestronglyMeasurable_of_bound g g.eq_zero_of_notMem
    (g.continuousOn_Icc.aestronglyMeasurable measurableSet_Icc)
    ⟨C, fun t ht ↦ hC (g t) ⟨t, ht, rfl⟩⟩

private lemma intervalIntegrable_fun_norm_sq (g : SobolevH1On n T) :
    IntervalIntegrable (fun t ↦ ‖g t‖ ^ 2) volume 0 T := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.image_of_continuousOn g.continuousOn_Icc).isBounded.exists_norm_le
  refine intervalIntegrable_of_aestronglyMeasurable_of_bound (fun t ↦ ‖g t‖ ^ 2)
    (fun t ht ↦ by
      change ‖g.toFun t‖ ^ 2 = 0; rw [g.eq_zero_of_notMem t ht, norm_zero, sq, mul_zero])
    ((g.continuousOn_Icc.norm.pow 2).aestronglyMeasurable measurableSet_Icc)
    ⟨C ^ 2, fun t ht ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC (g t) ⟨t, ht, rfl⟩) 2

/-- Sobolev $W^{1,2}[0, T]$ inner product
$\langle g_1, g_2 \rangle_{W^{1,2}} = \int_0^T \langle g_1(t), g_2(t) \rangle\,dt +
\int_0^T \langle \dot g_1(t), \dot g_2(t) \rangle\,dt$. -/
noncomputable def sobolevInner (g₁ g₂ : SobolevH1On n T) : ℝ :=
  (∫ t in (0 : ℝ)..T, inner ℝ (g₁ t) (g₂ t)) +
    (∫ t in (0 : ℝ)..T, inner ℝ (weakDeriv g₁ t) (weakDeriv g₂ t))

private lemma sobolevInner_symm (g₁ g₂ : SobolevH1On n T) :
    sobolevInner g₁ g₂ = sobolevInner g₂ g₁ := by
  simp only [sobolevInner]
  rw [intervalIntegral.integral_congr (fun t _ ↦ real_inner_comm (g₂ t) (g₁ t)),
    intervalIntegral.integral_congr (fun t _ ↦ real_inner_comm (weakDeriv g₂ t) (weakDeriv g₁ t))]

private lemma weakDeriv_eq_zero_of_notMem (g : SobolevH1On n T) {t : ℝ}
    (ht : t ∉ Set.Icc 0 T) : weakDeriv g t = 0 := Set.indicator_of_notMem ht _

private lemma integral_uIoc_congr_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {φ₁ φ₂ : ℝ → F}
    (h1 : ∀ t ∉ Set.Icc 0 T, φ₁ t = 0) (h2 : ∀ t ∉ Set.Icc 0 T, φ₂ t = 0)
    (h : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → φ₁ t = φ₂ t) :
    ∫ t in (0 : ℝ)..T, φ₁ t = ∫ t in (0 : ℝ)..T, φ₂ t := by
  rcases le_total 0 T with hT | hT
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h] with t ht hmem
    rw [Set.uIoc_of_le hT] at hmem; exact ht (Set.Ioc_subset_Icc_self hmem)
  · rcases eq_or_lt_of_le hT with rfl | hlt
    · simp
    · have hemp : Set.Icc 0 T = ∅ := Set.Icc_eq_empty (not_le_of_gt hlt)
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have ht : t ∉ Set.Icc 0 T := hemp ▸ Set.notMem_empty t; rw [h1 t ht, h2 t ht]

private lemma integral_weakDeriv_inner_eq (g h : SobolevH1On n T)
    (v : ℝ → EuclideanSpace ℝ (Fin n)) (hv : IntervalIntegrable v volume 0 T)
    (hv_zero : ∀ t ∉ Set.Icc 0 T, v t = 0)
    (hv_eq : ∀ t ∈ Set.Icc 0 T, g t = g 0 + ∫ τ in (0 : ℝ)..t, v τ) :
    ∫ t in (0 : ℝ)..T, inner ℝ (weakDeriv g t) (weakDeriv h t) =
      ∫ t in (0 : ℝ)..T, inner ℝ (v t) (weakDeriv h t) := by
  refine integral_uIoc_congr_Icc
    (fun t ht ↦ by simp [weakDeriv_eq_zero_of_notMem _ ht])
    (fun t ht ↦ by simp [hv_zero t ht]) ?_
  filter_upwards [g.weakDeriv_ae_unique hv hv_eq] with t ht hmem; rw [← ht hmem]

private lemma sobolevInner_add_left (g₁ g₂ h : SobolevH1On n T) :
    sobolevInner (g₁ + g₂) h = sobolevInner g₁ h + sobolevInner g₂ h := by
  have hi := fun a b : SobolevH1On n T ↦ intervalIntegrable_inner_of_l2
    (intervalIntegrable_fun a) (intervalIntegrable_fun b)
    (intervalIntegrable_fun_norm_sq a) (intervalIntegrable_fun_norm_sq b)
  have hd := fun a b : SobolevH1On n T ↦ intervalIntegrable_inner_of_l2
    a.weakDeriv_spec.1 b.weakDeriv_spec.1 a.weakDeriv_spec.2.1 b.weakDeriv_spec.2.1
  have hfun : ∫ t in (0 : ℝ)..T, inner ℝ ((g₁ + g₂) t) (h t) =
      (∫ t in (0 : ℝ)..T, inner ℝ (g₁ t) (h t)) + (∫ t in (0 : ℝ)..T, inner ℝ (g₂ t) (h t)) := by
    simp only [add_apply, inner_add_left]; exact intervalIntegral.integral_add (hi g₁ h) (hi g₂ h)
  have hderiv : ∫ t in (0 : ℝ)..T, inner ℝ (weakDeriv (g₁ + g₂) t) (weakDeriv h t) =
      (∫ t in (0 : ℝ)..T, inner ℝ (weakDeriv g₁ t) (weakDeriv h t)) +
        (∫ t in (0 : ℝ)..T, inner ℝ (weakDeriv g₂ t) (weakDeriv h t)) := by
    rw [integral_weakDeriv_inner_eq (g₁ + g₂) h (fun t ↦ weakDeriv g₁ t + weakDeriv g₂ t)
      (g₁.weakDeriv_spec.1.add g₂.weakDeriv_spec.1)
      (fun t ht ↦ by
        rw [weakDeriv_eq_zero_of_notMem _ ht, weakDeriv_eq_zero_of_notMem _ ht, add_zero])
      fun t ht ↦ ?_]
    · simp only [inner_add_left]; exact intervalIntegral.integral_add (hd g₁ h) (hd g₂ h)
    · have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (ht.1.trans ht.2)]
        exact Set.Icc_subset_Icc_right ht.2
      simp only [add_apply]
      rw [g₁.weakDeriv_spec.2.2 t ht, g₂.weakDeriv_spec.2.2 t ht,
        intervalIntegral.integral_add (g₁.weakDeriv_spec.1.mono_set hsub)
          (g₂.weakDeriv_spec.1.mono_set hsub)]
      abel
  simp only [sobolevInner, hfun, hderiv]; ring

private lemma sobolevInner_smul_left (c : ℝ) (g h : SobolevH1On n T) :
    sobolevInner (c • g) h = c * sobolevInner g h := by
  have hfun : ∫ t in (0 : ℝ)..T, inner ℝ ((c • g) t) (h t) =
      c * ∫ t in (0 : ℝ)..T, inner ℝ (g t) (h t) := by
    simp only [smul_apply, real_inner_smul_left, intervalIntegral.integral_const_mul]
  have hderiv : ∫ t in (0 : ℝ)..T, inner ℝ (weakDeriv (c • g) t) (weakDeriv h t) =
      c * ∫ t in (0 : ℝ)..T, inner ℝ (weakDeriv g t) (weakDeriv h t) := by
    rw [integral_weakDeriv_inner_eq (c • g) h (fun t ↦ c • weakDeriv g t)
      ⟨g.weakDeriv_spec.1.1.smul c, g.weakDeriv_spec.1.2.smul c⟩
      (fun t ht ↦ by rw [weakDeriv_eq_zero_of_notMem _ ht, smul_zero])
      fun t ht ↦ by simp only [smul_apply]; rw [g.weakDeriv_spec.2.2 t ht, smul_add,
        intervalIntegral.integral_smul]]
    simp only [real_inner_smul_left, intervalIntegral.integral_const_mul]
  simp only [sobolevInner, hfun, hderiv]; ring

private lemma sobolevInner_self_nonneg (g : SobolevH1On n T) : 0 ≤ sobolevInner g g := by
  rcases lt_or_ge T 0 with hT | hT
  · have hg0 : g = 0 := by
      ext1 t; exact g.eq_zero_of_notMem t (fun ht ↦ by linarith [ht.1, ht.2])
    have hw0 : weakDeriv g = 0 := by
      funext t; exact weakDeriv_eq_zero_of_notMem g (fun ht ↦ by linarith [ht.1, ht.2])
    rw [sobolevInner, hw0, hg0]; simp
  · exact add_nonneg (intervalIntegral.integral_nonneg hT fun t _ ↦ real_inner_self_nonneg)
      (intervalIntegral.integral_nonneg hT fun t _ ↦ real_inner_self_nonneg)

noncomputable instance : SeminormedAddCommGroup (SobolevH1On n T) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := fun g ↦ Real.sqrt (sobolevInner g g)
      map_zero' := by
        have hae : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
            (0 : EuclideanSpace ℝ (Fin n)) = weakDeriv (0 : SobolevH1On n T) t :=
          (0 : SobolevH1On n T).weakDeriv_ae_unique IntervalIntegrable.zero (fun t _ ↦ by simp)
        have hderiv0 : ∫ t in (0 : ℝ)..T,
            inner ℝ (weakDeriv (0 : SobolevH1On n T) t)
              (weakDeriv (0 : SobolevH1On n T) t) = 0 := by
          have hcongr : ∫ t in (0 : ℝ)..T, inner ℝ (weakDeriv (0 : SobolevH1On n T) t)
              (weakDeriv (0 : SobolevH1On n T) t) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
            refine integral_uIoc_congr_Icc
              (fun t ht ↦ by simp [weakDeriv_eq_zero_of_notMem _ ht]) (fun _ _ ↦ rfl) ?_
            filter_upwards [hae] with t ht hmem; rw [← ht hmem, inner_zero_left]
          rw [hcongr, intervalIntegral.integral_zero]
        simp only [sobolevInner, zero_apply, inner_zero_left, intervalIntegral.integral_zero,
          hderiv0, add_zero, Real.sqrt_zero]
      add_le' := by
        exact norm_add_le_of_bilinear sobolevInner sobolevInner_symm
          sobolevInner_add_left sobolevInner_smul_left sobolevInner_self_nonneg
      neg' := fun g ↦ by
        have hneg : (-g : SobolevH1On n T) = (-1 : ℝ) • g := by ext1 t; simp
        rw [hneg, norm_smul_of_bilinear sobolevInner sobolevInner_symm sobolevInner_smul_left,
          abs_neg, abs_one, one_mul] }

noncomputable instance : NormedSpace ℝ (SobolevH1On n T) where
  norm_smul_le c g := by
    change Real.sqrt (sobolevInner (c • g) (c • g)) ≤ ‖c‖ * Real.sqrt (sobolevInner g g)
    rw [norm_smul_of_bilinear sobolevInner sobolevInner_symm sobolevInner_smul_left,
      Real.norm_eq_abs]

/-- Explicit Sobolev $W^{1,2}[0, T]$ norm formula on `SobolevH1On n T`. -/
theorem norm_def (g : SobolevH1On n T) :
    ‖g‖ = Real.sqrt ((∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) +
      (∫ t in (0 : ℝ)..T, ‖weakDeriv g t‖ ^ 2)) := by
  change Real.sqrt (sobolevInner g g) = _; simp only [sobolevInner, real_inner_self_eq_norm_sq]

/-- Squared Sobolev $W^{1,2}[0, T]$ norm formula on `SobolevH1On n T`. -/
theorem norm_sq_eq (g : SobolevH1On n T) :
    ‖g‖ ^ 2 = (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) +
      (∫ t in (0 : ℝ)..T, ‖weakDeriv g t‖ ^ 2) := by
  rw [norm_def, Real.sq_sqrt]
  simpa only [sobolevInner, real_inner_self_eq_norm_sq] using sobolevInner_self_nonneg g

/-- Definiteness of the Sobolev $W^{1,2}[0, T]$ norm when $0 < T$. -/
theorem eq_zero_of_norm_eq_zero (hT : 0 < T) {g : SobolevH1On n T} (hg : ‖g‖ = 0) :
    g = 0 := by
  have hsum0 : (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) +
      (∫ t in (0 : ℝ)..T, ‖weakDeriv g t‖ ^ 2) = 0 := by rw [← norm_sq_eq g, hg, sq, mul_zero]
  have h1_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg (‖g t‖)
  have h2_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ‖weakDeriv g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg (‖weakDeriv g t‖)
  have hint0 : ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 = 0 := by linarith
  have hae : (fun t ↦ ‖g t‖ ^ 2) =ᵐ[volume.restrict (Set.Icc 0 T)] 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (Eventually.of_forall fun t ↦ sq_nonneg (‖g t‖)) (intervalIntegrable_fun_norm_sq g)).mp hint0
  have heq_on : Set.EqOn g (0 : ℝ → EuclideanSpace ℝ (Fin n)) (Set.Icc 0 T) :=
    Measure.eqOn_Icc_of_ae_eq volume hT.ne
      (hae.mono fun t ht ↦ by simpa [Pi.zero_apply] using ht) g.continuousOn_Icc continuousOn_const
  ext1 t; rw [zero_apply]
  by_cases ht : t ∈ Set.Icc 0 T
  · exact heq_on ht
  · exact g.eq_zero_of_notMem t ht

end SobolevH1On

namespace PiecewiseContOn

variable {n : ℕ} {T : ℝ}

/-- Integration operator mapping $z \in P_n[0, T]$ and $x_0 \in \mathbb{R}^n$ to
$x(t) = x_0 + \int_0^t z(\tau)\,d\tau$ in $W^{1,2}_n[0, T]$. -/
noncomputable def toSobolevH1On (z : PiecewiseContOn n T)
    (x₀ : EuclideanSpace ℝ (Fin n) := 0) : SobolevH1On n T where
  toFun := Set.indicator (Set.Icc 0 T) (fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, z τ)
  eq_zero_of_notMem _ ht := Set.indicator_of_notMem ht _
  continuousOn_Icc := by
    obtain ⟨C, hC⟩ := z.exists_norm_le
    have hC0 : 0 ≤ C := (norm_nonneg (z 0)).trans (hC 0)
    have hz_meas : AEStronglyMeasurable z volume := by
      have hind : Set.indicator (Set.Icc 0 T) z = z := by
        funext t; by_cases ht : t ∈ Set.Icc 0 T
        · exact Set.indicator_of_mem ht _
        · rw [Set.indicator_of_notMem ht]; exact (z.eq_zero_of_notMem t ht).symm
      rw [← hind]
      exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr z.aestronglyMeasurable_Icc
    have hz_int : ∀ a b : ℝ, IntegrableOn z (Set.Ioc a b) volume := fun _ _ ↦
      IntegrableOn.of_bound measure_Ioc_lt_top hz_meas.restrict C
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t _ ↦ hC t))
    have hlip : LipschitzWith ⟨C, hC0⟩ (fun t : ℝ ↦ x₀ + ∫ τ in (0 : ℝ)..t, z τ) := by
      refine LipschitzWith.of_dist_le_mul (K := ⟨C, hC0⟩) fun t₁ t₂ ↦ ?_
      rw [dist_eq_norm, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        ⟨hz_int 0 t₁, hz_int t₁ 0⟩ ⟨hz_int 0 t₂, hz_int t₂ 0⟩, Real.dist_eq]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hC τ
    exact hlip.continuous.continuousOn.congr fun _ ht ↦ Set.indicator_of_mem ht _
  exists_deriv := by
    refine ⟨z, z.intervalIntegrable, z.intervalIntegrable_norm_sq, fun t ht ↦ ?_⟩
    rw [Set.indicator_of_mem ht,
      Set.indicator_of_mem (s := Set.Icc 0 T) ⟨le_rfl, ht.1.trans ht.2⟩]; simp

/-- Evaluation of `PiecewiseContOn.toSobolevH1On` on $[0, T]$. -/
@[simp] theorem toSobolevH1On_apply (z : PiecewiseContOn n T) (x₀ : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    z.toSobolevH1On x₀ t = x₀ + ∫ τ in (0 : ℝ)..t, z τ :=
  Set.indicator_of_mem ht (fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, z τ)

/-- Almost-everywhere identification of the weak derivative of `z.toSobolevH1On x₀` with `z`. -/
theorem weakDeriv_toSobolevH1On_ae (z : PiecewiseContOn n T) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → SobolevH1On.weakDeriv (z.toSobolevH1On x₀) t = z t := by
  have h := (z.toSobolevH1On x₀).weakDeriv_ae_unique z.intervalIntegrable (fun t ht ↦ ?_)
  · filter_upwards [h] with t ht hmem; exact (ht hmem).symm
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
    rw [toSobolevH1On_apply z x₀ ht, toSobolevH1On_apply z x₀ h0]; simp

end PiecewiseContOn

/-- Literal functional superdifferentiability on $P_n[0, T]$ in
`WeakDual ℝ (PiecewiseContOn n T)`. -/
def HasL2SuperdiffAt {n : ℕ} {T : ℝ} (φ : PiecewiseContOn n T → ℝ)
    (S : Set (WeakDual ℝ (PiecewiseContOn n T))) (z : PiecewiseContOn n T) : Prop :=
  S.Nonempty ∧ Convex ℝ S ∧ IsCompact S ∧
    ∀ g : PiecewiseContOn n T,
      Tendsto (fun α : ℝ ↦ (φ (z + α • g) - φ z) / α) (𝓝[>] 0)
        (𝓝 (sInf ((fun w : WeakDual ℝ (PiecewiseContOn n T) ↦ w g) '' S)))

/-- Repaired functional superdifferentiability on $W^{1,2}_n[0, T]$ in
`WeakDual ℝ (SobolevH1On n T)`. -/
def HasSobolevSuperdiffAt {n : ℕ} {T : ℝ} (φ : SobolevH1On n T → ℝ)
    (S : Set (WeakDual ℝ (SobolevH1On n T))) (x : SobolevH1On n T) : Prop :=
  S.Nonempty ∧ Convex ℝ S ∧ IsCompact S ∧
    ∀ g : SobolevH1On n T,
      Tendsto (fun α : ℝ ↦ (φ (x + α • g) - φ x) / α) (𝓝[>] 0)
        (𝓝 (sInf ((fun w : WeakDual ℝ (SobolevH1On n T) ↦ w g) '' S)))

end SobolevAndFunctional

end Papers.arxiv_2204_11266
