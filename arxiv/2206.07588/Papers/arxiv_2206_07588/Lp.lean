module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Ziegel, David Ginsbourger, Lutz
   Dümbgen, "Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures",
   arXiv:2206.07588 (v1), https://arxiv.org/abs/2206.07588. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07588.Basic
public import Papers.arxiv_2206_07588.Hilbert
public import Papers.arxiv_2206_07588.NegativeType
public import Papers.arxiv_2206_07588.Measures
public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Probability.Distributions.Stable.Basic
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Covariance-Induced Kernels and $L^p$-Norm Conditional Negative Definiteness

This module formalizes Section 4.2 (`\label{cor:Lpkernel}` and the conditional negative
definiteness step of `\label{cor:LpLaplace}`) of Ziegel, Ginsbourger, and Dümbgen
(arXiv:2206.07588v1):

- **Covariance-induced integrally strictly positive definite kernels on separable $L^p(\lambda)$**
  (`\label{cor:Lpkernel}`, Corollary 4.3): `lpIntegralKernel` and
  `lpIntegralKernel_isIntegrallyStrictlyPosDef`, showing that for $1 < p < \infty$,
  $1/p + 1/q = 1$, a measurable symmetric positive semidefinite kernel $k_1$ satisfying
  $\int_X k_1(x, x)^{q/2}\,d\lambda(x) < \infty$ and
  $\int_X \int_X k_1(x, y) g(x) g(y)\,d\lambda(y)\,d\lambda(x) > 0$ for all
  $g \in L^p(\lambda) \setminus \{0\}$, and any $\varphi \in \Phi_\infty^+$,
  the kernel
  $$k_2(f, g) := \varphi\Big(\int_X \int_X k_1(x, y)(f(x) - g(x))(f(y) - g(y))\,d\lambda(y)\,
  d\lambda(x)\Big)$$
  is integrally strictly positive definite with respect to $\mathcal{M}(L^p(\lambda))$.
- **Conditional negative definiteness of $\|f - g\|_{L^p}^p$** (`\label{cor:LpLaplace}`,
  Corollary 4.4): `lp_rpow_isConditionallyNegDef`, proving $(f, g) \mapsto \|f - g\|_{L^p}^p$ is
  conditionally negative definite for $1 \le p \le 2$ via symmetric $p$-stable laws and
  simple-function density. See `Papers.arxiv_2206_07588.LpLaplace` for negative type, strong
  negative type, and radial Laplace kernels on $L^p(\lambda)$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ComplexOrder ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2206_07588

/-! ### Corollary 4.3: Covariance-induced kernels on separable $L^p(\lambda)$ -/

section LpIntegralKernel

/-- Kernel $k_2(f, g) := \varphi\big(\int_X \int_X k_1(x, y)(f(x) - g(x))(f(y) - g(y))\,
d\lambda(y)\,d\lambda(x)\big)$ on $L^p(\lambda)$. -/
noncomputable def lpIntegralKernel {X : Type*} [MeasurableSpace X]
    (k₁ : X → X → ℝ) (lam : Measure X) (p : ℝ) (φ : ℝ → ℝ)
    (f g : Lp ℝ (ENNReal.ofReal p) lam) : ℝ :=
  φ (∫ x : X, ∫ y : X, k₁ x y * (f x - g x) * (f y - g y) ∂lam ∂lam)

private lemma psd_kernel_abs_le_sqrt_mul_sqrt {X : Type*} {k₁ : X → X → ℝ}
    (hk₁_psd : Matrix.PosSemidef k₁) (x y : X) :
    0 ≤ k₁ x x ∧ |k₁ x y| ≤ Real.sqrt (k₁ x x) * Real.sqrt (k₁ y y) := by
  have h1 := TauCeti.posSemidef_iff_finite_sum.mp hk₁_psd
  have hsymm : k₁ x y = k₁ y x := by simpa using h1.1 x y
  have hquad := h1.2 (fun i : Fin 2 ↦ if i = 0 then x else y)
  have hxx : 0 ≤ k₁ x x := by
    have h0 := hquad (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    simpa [Fin.sum_univ_two] using h0
  have hyy : 0 ≤ k₁ y y := by
    have h0 := hquad (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
    simpa [Fin.sum_univ_two] using h0
  refine ⟨hxx, ?_⟩
  have hdisc : k₁ x y ^ 2 ≤ k₁ x x * k₁ y y := by
    by_cases hxx0 : k₁ x x = 0
    · have h0 (t : ℝ) : 0 ≤ 2 * t * k₁ x y + t ^ 2 * k₁ y y := by
        have hq := hquad (fun i : Fin 2 ↦ if i = 0 then 1 else t)
        simp only [Fin.sum_univ_two, ↓reduceIte, one_ne_zero, star_trivial,
          hxx0, hsymm.symm] at hq
        linarith
      by_contra hne
      rw [hxx0, zero_mul] at hne
      push Not at hne
      have hxy0 : k₁ x y ≠ 0 := fun h0' ↦ by simp [h0'] at hne
      let t : ℝ := -k₁ x y / (k₁ y y + 1)
      have ht := h0 t
      have hval : 2 * t * k₁ x y + t ^ 2 * k₁ y y =
          -(k₁ x y ^ 2 * (k₁ y y + 2)) / (k₁ y y + 1) ^ 2 := by
        dsimp only [t]
        field_simp
        ring
      rw [hval] at ht
      have hnum_pos : 0 < k₁ x y ^ 2 * (k₁ y y + 2) :=
        mul_pos (sq_pos_of_ne_zero hxy0) (by linarith)
      have hden_pos : 0 < (k₁ y y + 1) ^ 2 := by positivity
      have hneg : -(k₁ x y ^ 2 * (k₁ y y + 2)) / (k₁ y y + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos
      linarith
    · have hxx_pos : 0 < k₁ x x := lt_of_le_of_ne hxx (Ne.symm hxx0)
      have h0 := hquad (fun i : Fin 2 ↦ if i = 0 then -k₁ x y else k₁ x x)
      simp only [Fin.sum_univ_two, ↓reduceIte, one_ne_zero, star_trivial, hsymm.symm] at h0
      have hfac : 0 ≤ k₁ x x * (k₁ x x * k₁ y y - k₁ x y ^ 2) := by linarith
      have hdiff_nn : 0 ≤ k₁ x x * k₁ y y - k₁ x y ^ 2 :=
        nonneg_of_mul_nonneg_right hfac hxx_pos
      linarith
  calc |k₁ x y|
    _ = Real.sqrt (k₁ x y ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (k₁ x x * k₁ y y) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt (k₁ x x) * Real.sqrt (k₁ y y) := Real.sqrt_mul hxx _

private lemma sqrt_diag_memLp {X : Type*} [MeasurableSpace X]
    {lam : Measure X} {p : ℝ} (hp : 1 < p)
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_meas : Measurable (Function.uncurry k₁))
    (hk₁_diag_q : Integrable (fun x : X ↦ (k₁ x x) ^ (Real.conjExponent p / 2)) lam) :
    MemLp (fun x : X ↦ Real.sqrt (k₁ x x)) (ENNReal.ofReal (Real.conjExponent p)) lam := by
  let q : ℝ := Real.conjExponent p
  have hq_conj : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < q := hq_conj.symm.pos
  let eq : ℝ≥0∞ := ENNReal.ofReal q
  have heq_toReal : eq.toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have heq_ne_top : eq ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq_ne_zero : eq ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have h_rpow_int : Integrable (fun x : X ↦ ‖Real.sqrt (k₁ x x)‖ ^ q) lam := by
    refine hk₁_diag_q.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hnn := (psd_kernel_abs_le_sqrt_mul_sqrt hk₁_psd x x).1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
    congr 1
    ring
  have haesm : AEStronglyMeasurable (fun x : X ↦ Real.sqrt (k₁ x x)) lam :=
    (Real.continuous_sqrt.measurable.comp
      (hk₁_meas.comp (measurable_id.prodMk measurable_id))).aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top heq_ne_zero heq_ne_top haesm,
    heq_toReal]
  have h_enorm_eq : (∫⁻ x : X, ‖Real.sqrt (k₁ x x)‖ₑ ^ q ∂lam) =
      ∫⁻ x : X, ‖‖Real.sqrt (k₁ x x)‖ ^ q‖ₑ ∂lam := by
    refine lintegral_congr fun x ↦ ?_
    have hn_nn : 0 ≤ ‖Real.sqrt (k₁ x x)‖ := norm_nonneg (Real.sqrt (k₁ x x))
    rw [← ofReal_norm (Real.sqrt (k₁ x x)),
      ENNReal.ofReal_rpow_of_nonneg hn_nn hq_pos.le,
      ← ofReal_norm (‖Real.sqrt (k₁ x x)‖ ^ q),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_nn _)]
  rw [h_enorm_eq]
  exact h_rpow_int.hasFiniteIntegral

private lemma holderTriple_conjExponent {p : ℝ} (hp : 1 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (Real.conjExponent p)) (ENNReal.ofReal p) 1 := by
  have hq_conj : Real.HolderConjugate p (Real.conjExponent p) :=
    Real.HolderConjugate.conjExponent hp
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < Real.conjExponent p := hq_conj.symm.pos
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos hp_pos,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    hq_conj.symm.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

private lemma integrable_kernel_mul_Lp {X : Type*} [MeasurableSpace X]
    {lam : Measure X}
    {p : ℝ} (hp : 1 < p)
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_meas : Measurable (Function.uncurry k₁))
    (hk₁_diag_q : Integrable (fun x : X ↦ (k₁ x x) ^ (Real.conjExponent p / 2)) lam)
    (f g : Lp ℝ (ENNReal.ofReal p) lam) :
    Integrable (fun z : X × X ↦ k₁ z.1 z.2 * f z.1 * g z.2) (lam.prod lam) := by
  let ep : ℝ≥0∞ := ENNReal.ofReal p
  have hdiag_memLp := sqrt_diag_memLp hp hk₁_psd hk₁_meas hk₁_diag_q
  have : ENNReal.HolderTriple (ENNReal.ofReal (Real.conjExponent p)) ep 1 :=
    holderTriple_conjExponent hp
  have hf_memLp : MemLp (f : X → ℝ) ep lam := Lp.memLp f
  have hg_memLp : MemLp (g : X → ℝ) ep lam := Lp.memLp g
  have h_prod1 : Integrable (fun x : X ↦ Real.sqrt (k₁ x x) * |f x|) lam :=
    (hdiag_memLp.integrable_mul hf_memLp.norm).congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
  have h_prod2 : Integrable (fun y : X ↦ Real.sqrt (k₁ y y) * |g y|) lam :=
    (hdiag_memLp.integrable_mul hg_memLp.norm).congr
      (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])
  have h_dom : Integrable
      (fun z : X × X ↦ (Real.sqrt (k₁ z.1 z.1) * |f z.1|) * (Real.sqrt (k₁ z.2 z.2) * |g z.2|))
      (lam.prod lam) :=
    h_prod1.mul_prod h_prod2
  have h_aem : AEStronglyMeasurable (fun z : X × X ↦ k₁ z.1 z.2 * f z.1 * g z.2) (lam.prod lam) :=
    (hk₁_meas.aestronglyMeasurable.mul
      (hf_memLp.aestronglyMeasurable.comp_fst)).mul
      (hg_memLp.aestronglyMeasurable.comp_snd)
  refine h_dom.mono' h_aem (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hk_bd := (psd_kernel_abs_le_sqrt_mul_sqrt hk₁_psd z.1 z.2).2
  calc |k₁ z.1 z.2| * |f z.1| * |g z.2|
    _ ≤ (Real.sqrt (k₁ z.1 z.1) * Real.sqrt (k₁ z.2 z.2)) * |f z.1| * |g z.2| := by gcongr
    _ = (Real.sqrt (k₁ z.1 z.1) * |f z.1|) * (Real.sqrt (k₁ z.2 z.2) * |g z.2|) := by ring

private lemma separableSpace_of_dense_span {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D : Set H} (hD_count : D.Countable)
    (hD_span : (Submodule.span ℝ D).topologicalClosure = ⊤) :
    TopologicalSpace.SeparableSpace H := by
  have : Countable D := hD_count.to_subtype
  let Q : Set H := Set.range fun l : List (ℚ × D) ↦ (l.map fun p ↦ (p.1 : ℝ) • p.2.1).sum
  refine ⟨⟨Q, Set.countable_range _, fun x ↦ ?_⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx_mem : x ∈ (Submodule.span ℝ D).topologicalClosure := by
    rw [hD_span]
    exact Submodule.mem_top
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hx_mem (ε / 2) (half_pos hε)
  have hy_approx : ∀ ε' > 0, ∃ q ∈ Q, dist y q < ε' := by
    clear hy_dist
    induction hy_span using Submodule.span_induction with
    | mem z hz =>
      intro ε' hε'
      refine ⟨(1 : ℝ) • z, ⟨[(1, ⟨z, hz⟩)], by simp⟩, ?_⟩
      simpa using hε'
    | zero =>
      intro ε' hε'
      refine ⟨0, ⟨[], by simp⟩, ?_⟩
      simpa using hε'
    | add u v _ _ ihu ihv =>
      intro ε' hε'
      obtain ⟨qu, ⟨lu, rfl⟩, hdu⟩ := ihu (ε' / 2) (half_pos hε')
      obtain ⟨qv, ⟨lv, rfl⟩, hdv⟩ := ihv (ε' / 2) (half_pos hε')
      refine ⟨((lu ++ lv).map fun p ↦ (p.1 : ℝ) • p.2.1).sum, ⟨lu ++ lv, rfl⟩, ?_⟩
      rw [List.map_append, List.sum_append]
      calc dist (u + v) ((lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum +
            (lv.map fun p ↦ (p.1 : ℝ) • p.2.1).sum)
        _ ≤ dist u (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum +
            dist v (lv.map fun p ↦ (p.1 : ℝ) • p.2.1).sum := dist_add_add_le _ _ _ _
        _ < ε' / 2 + ε' / 2 := add_lt_add hdu hdv
        _ = ε' := add_halves ε'
    | smul a u _ ihu =>
      intro ε' hε'
      let δa : ℝ := ε' / (2 * (‖u‖ + 1))
      have hδa : 0 < δa := by positivity
      obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (show a - δa < a + δa by linarith)
      have har : |a - (r : ℝ)| < δa := abs_lt.mpr ⟨by linarith, by linarith⟩
      let δu : ℝ := ε' / (2 * (|(r : ℝ)| + 1))
      have hδu : 0 < δu := by positivity
      obtain ⟨qu, ⟨lu, rfl⟩, hdu⟩ := ihu δu hδu
      let lr : List (ℚ × D) := lu.map fun p ↦ (r * p.1, p.2)
      have hsum_lr : (lr.map fun p ↦ (p.1 : ℝ) • p.2.1).sum =
          (r : ℝ) • (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum := by
        clear hdu
        induction lu with
        | nil => simp [lr]
        | cons hd tl ih_l =>
          simp only [lr, List.map_cons, List.sum_cons, Rat.cast_mul, mul_smul, smul_add, ih_l]
      refine ⟨(lr.map fun p ↦ (p.1 : ℝ) • p.2.1).sum, ⟨lr, rfl⟩, ?_⟩
      rw [hsum_lr]
      have h1 : dist (a • u) ((r : ℝ) • u) < ε' / 2 := by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
        calc |a - (r : ℝ)| * ‖u‖
          _ ≤ |a - (r : ℝ)| * (‖u‖ + 1) := by gcongr; linarith
          _ < δa * (‖u‖ + 1) := by gcongr
          _ = ε' / 2 := by dsimp only [δa]; field_simp
      have h2 : dist ((r : ℝ) • u) ((r : ℝ) • (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum) < ε' / 2 := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        calc |(r : ℝ)| * dist u (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum
          _ ≤ (|(r : ℝ)| + 1) * dist u (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum := by
            gcongr; linarith
          _ < (|(r : ℝ)| + 1) * δu := by gcongr
          _ = ε' / 2 := by dsimp only [δu]; field_simp
      calc dist (a • u) ((r : ℝ) • (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum)
        _ ≤ dist (a • u) ((r : ℝ) • u) +
            dist ((r : ℝ) • u) ((r : ℝ) • (lu.map fun p ↦ (p.1 : ℝ) • p.2.1).sum) :=
          dist_triangle _ _ _
        _ < ε' / 2 + ε' / 2 := add_lt_add h1 h2
        _ = ε' := add_halves ε'
  obtain ⟨q, hq_mem, hq_dist⟩ := hy_approx (ε / 2) (half_pos hε)
  exact ⟨q, hq_mem, (dist_triangle x y q).trans_lt (by linarith)⟩

/-- **Corollary 4.3**: Let $1 < p < \infty$, $1/p + 1/q = 1$, and let
$\lambda$ be a $\sigma$-finite measure on $(X, \mathcal{A})$ such that $L^p(\lambda)$ is
separable. Suppose $k_1$ is a measurable symmetric positive semidefinite kernel on $X$ satisfying
$\int_X k_1(x, x)^{q/2}\,d\lambda(x) < \infty$ and
$\int_X \int_X k_1(x, y) g(x) g(y)\,d\lambda(y)\,d\lambda(x) > 0$ for all
$g \in L^p(\lambda) \setminus \{0\}$. Then for any
$\varphi \in \Phi_\infty^+$,
$$k_2(f, g) := \varphi\Big(\int_X \int_X k_1(x, y)(f(x) - g(x))(f(y) - g(y))\,d\lambda(y)\,
d\lambda(x)\Big)$$
is integrally strictly positive definite with respect to $\mathcal{M}(L^p(\lambda))$. -/
theorem lpIntegralKernel_isIntegrallyStrictlyPosDef {X : Type*} [MeasurableSpace X]
    {lam : Measure X} [SigmaFinite lam]
    {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    [TopologicalSpace.SeparableSpace (Lp ℝ (ENNReal.ofReal p) lam)]
    [MeasurableSpace (Lp ℝ (ENNReal.ofReal p) lam)]
    [BorelSpace (Lp ℝ (ENNReal.ofReal p) lam)]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_meas : Measurable (Function.uncurry k₁))
    (hk₁_diag_q : Integrable (fun x : X ↦ (k₁ x x) ^ (Real.conjExponent p / 2)) lam)
    (hk₁_pd : ∀ g : Lp ℝ (ENNReal.ofReal p) lam, g ≠ 0 →
      0 < ∫ x : X, ∫ y : X, k₁ x y * g x * g y ∂lam ∂lam)
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef (lpIntegralKernel k₁ lam p φ) Set.univ := by
  let V := Lp ℝ (ENNReal.ofReal p) lam
  have : SecondCountableTopology V := UniformSpace.secondCountable_of_separable V
  have : TopologicalSpace.IsCompletelyMetrizableSpace V :=
    MetricSpace.toIsCompletelyMetrizableSpace
  have : PolishSpace V := ⟨⟩
  let B : V → V → ℝ := fun f g ↦ ∫ x : X, ∫ y : X, k₁ x y * f x * g y ∂lam ∂lam
  have hB_int (f g : V) : Integrable (fun z : X × X ↦ k₁ z.1 z.2 * f z.1 * g z.2) (lam.prod lam) :=
    integrable_kernel_mul_Lp hp hk₁_psd hk₁_meas hk₁_diag_q f g
  have hB_symm (f g : V) : B f g = B g f := by
    dsimp only [B]
    rw [integral_integral_swap (hB_int f g)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only
    have hsymm : k₁ x y = k₁ y x := by
      simpa using (hk₁_psd.isHermitian.apply x y).symm
    rw [hsymm]
    ring
  have hB_add_left (f₁ f₂ g : V) : B (f₁ + f₂) g = B f₁ g + B f₂ g := by
    dsimp only [B]
    rw [← integral_prod _ (hB_int (f₁ + f₂) g), ← integral_prod _ (hB_int f₁ g),
      ← integral_prod _ (hB_int f₂ g), ← integral_add (hB_int f₁ g) (hB_int f₂ g)]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f₁ f₂)] with z hz
    rw [hz, Pi.add_apply]
    ring
  have hB_smul_left (c : ℝ) (f g : V) : B (c • f) g = c * B f g := by
    dsimp only [B]
    rw [← integral_prod _ (hB_int (c • f) g), ← integral_prod _ (hB_int f g), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c f)] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul]
    ring
  have hB_sub_left (f₁ f₂ g : V) : B (f₁ - f₂) g = B f₁ g - B f₂ g := by
    rw [sub_eq_add_neg, hB_add_left, ← neg_one_smul ℝ f₂, hB_smul_left]
    ring
  have hB_sub_right (f g₁ g₂ : V) : B f (g₁ - g₂) = B f g₁ - B f g₂ := by
    rw [hB_symm f (g₁ - g₂), hB_sub_left, hB_symm g₁ f, hB_symm g₂ f]
  have hB_diag_nonneg (g : V) : 0 ≤ B g g := by
    by_cases hg : g = 0
    · subst hg
      dsimp only [B]
      have hae : (fun z : X × X ↦ k₁ z.1 z.2 * (0 : V) z.1 * (0 : V) z.2) =ᵐ[lam.prod lam] 0 := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (Lp.coeFn_zero ℝ (ENNReal.ofReal p) lam)] with z hz
        rw [hz]
        simp
      rw [← integral_prod _ (hB_int 0 0), integral_congr_ae hae]
      simp only [Pi.zero_apply, integral_zero, le_rfl]
    · exact (hk₁_pd g hg).le
  have hB_psd : Matrix.PosSemidef B := by
    refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun f g ↦ by simp [hB_symm f g], ?_⟩
    intro (ι : Type) instFin v c
    classical
    simp only [star_trivial]
    have h_lin :
        ∑ i : ι, ∑ j : ι, c i * B (v i) (v j) * c j =
          B (∑ i : ι, c i • v i) (∑ j : ι, c j • v j) := by
      have h1 : ∀ g : V, B (∑ i : ι, c i • v i) g = ∑ i : ι, c i * B (v i) g := by
        intro g
        induction (Finset.univ : Finset ι) using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have := hB_smul_left 0 0 g
          simpa using this
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, hB_add_left, hB_smul_left, ih, Finset.sum_insert ha]
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hB_symm (v i), h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hB_symm (v j)]
      ring
    rw [h_lin]
    exact hB_diag_nonneg _
  have hB_cont : Continuous (Function.uncurry B) := by
    have hq_conj : Real.HolderConjugate p (Real.conjExponent p) :=
      Real.HolderConjugate.conjExponent hp
    have hdiag_memLp := sqrt_diag_memLp hp hk₁_psd hk₁_meas hk₁_diag_q
    have : ENNReal.HolderTriple (ENNReal.ofReal (Real.conjExponent p)) (ENNReal.ofReal p) 1 :=
      holderTriple_conjExponent hp
    let Ck : ℝ := (eLpNorm (fun x : X ↦ Real.sqrt (k₁ x x))
      (ENNReal.ofReal (Real.conjExponent p)) lam).toReal
    have hCk_nn : 0 ≤ Ck := ENNReal.toReal_nonneg
    have holder_nonneg {a b : X → ℝ} (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x)
        (ha_mem : MemLp a (ENNReal.ofReal (Real.conjExponent p)) lam)
        (hb_mem : MemLp b (ENNReal.ofReal p) lam) :
        ∫ x : X, a x * b x ∂lam ≤
          (eLpNorm a (ENNReal.ofReal (Real.conjExponent p)) lam).toReal *
            (eLpNorm b (ENNReal.ofReal p) lam).toReal := by
      have hq_pos : 0 < Real.conjExponent p := hq_conj.symm.pos
      have hp_pos : 0 < p := by linarith
      have hab_int : Integrable (fun x : X ↦ a x * b x) lam := ha_mem.integrable_mul hb_mem
      have ha_lt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top ha_mem.eLpNorm_lt_top
      have hb_lt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
        (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top hb_mem.eLpNorm_lt_top
      rw [ENNReal.toReal_ofReal hq_pos.le] at ha_lt
      rw [ENNReal.toReal_ofReal hp_pos.le] at hb_lt
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ mul_nonneg (ha_nn x) (hb_nn x))
        hab_int.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
          ENNReal.ofReal_ne_top ha_mem.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hb_mem.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ha_lt.ne)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hb_lt.ne)) ?_
      have hlin : ∫⁻ x : X, ENNReal.ofReal (a x * b x) ∂lam =
          ∫⁻ x : X, ((fun y ↦ ‖a y‖ₑ) * (fun y ↦ ‖b y‖ₑ)) x ∂lam := by
        refine lintegral_congr fun x ↦ ?_
        rw [Pi.mul_apply, ENNReal.ofReal_mul (ha_nn x), Real.eNorm_eq_ofReal (ha_nn x),
          Real.eNorm_eq_ofReal (hb_nn x)]
      rw [hlin]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq lam hq_conj.symm
        ha_mem.aestronglyMeasurable.eNorm hb_mem.aestronglyMeasurable.eNorm
    have hB_bound (f g : V) : |B f g| ≤ Ck ^ 2 * ‖f‖ * ‖g‖ := by
      dsimp only [B]
      rw [← integral_prod _ (hB_int f g), ← Real.norm_eq_abs]
      have h1 : ‖∫ z : X × X, k₁ z.1 z.2 * f z.1 * g z.2 ∂(lam.prod lam)‖ ≤
          ∫ z : X × X, (Real.sqrt (k₁ z.1 z.1) * |f z.1|) *
            (Real.sqrt (k₁ z.2 z.2) * |g z.2|) ∂(lam.prod lam) := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ norm_nonneg _) ?_ (ae_of_all _ fun z ↦ ?_))
        · have h_f : Integrable (fun x : X ↦ Real.sqrt (k₁ x x) * |f x|) lam :=
            (hdiag_memLp.integrable_mul (Lp.memLp f).norm).congr
              (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
          have h_g : Integrable (fun y : X ↦ Real.sqrt (k₁ y y) * |g y|) lam :=
            (hdiag_memLp.integrable_mul (Lp.memLp g).norm).congr
              (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])
          exact h_f.mul_prod h_g
        · dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hk_bd := (psd_kernel_abs_le_sqrt_mul_sqrt hk₁_psd z.1 z.2).2
          calc |k₁ z.1 z.2| * |f z.1| * |g z.2|
            _ ≤ (Real.sqrt (k₁ z.1 z.1) * Real.sqrt (k₁ z.2 z.2)) * |f z.1| * |g z.2| := by gcongr
            _ = (Real.sqrt (k₁ z.1 z.1) * |f z.1|) * (Real.sqrt (k₁ z.2 z.2) * |g z.2|) := by ring
      rw [integral_prod_mul (f := fun x : X ↦ Real.sqrt (k₁ x x) * |f x|)
        (g := fun y : X ↦ Real.sqrt (k₁ y y) * |g y|)] at h1
      have h_hf : ∫ x : X, Real.sqrt (k₁ x x) * |f x| ∂lam ≤ Ck * ‖f‖ := by
        have hf_abs : MemLp (fun x : X ↦ |f x|) (ENNReal.ofReal p) lam :=
          ((Lp.memLp f).norm).ae_eq (ae_of_all _ fun x ↦ Real.norm_eq_abs _)
        have h_hold := holder_nonneg (fun _ ↦ Real.sqrt_nonneg _) (fun x ↦ abs_nonneg (f x))
          hdiag_memLp hf_abs
        have heq_f : (eLpNorm (fun x : X ↦ |f x|) (ENNReal.ofReal p) lam).toReal = ‖f‖ := by
          rw [Lp.norm_def]
          congr 1
          exact (eLpNorm_congr_ae (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).symm)).trans
            (eLpNorm_norm (f : X → ℝ) (Lp.aestronglyMeasurable f))
        rwa [heq_f] at h_hold
      have h_hg : ∫ y : X, Real.sqrt (k₁ y y) * |g y| ∂lam ≤ Ck * ‖g‖ := by
        have hg_abs : MemLp (fun y : X ↦ |g y|) (ENNReal.ofReal p) lam :=
          ((Lp.memLp g).norm).ae_eq (ae_of_all _ fun y ↦ Real.norm_eq_abs _)
        have h_hold := holder_nonneg (fun _ ↦ Real.sqrt_nonneg _) (fun y ↦ abs_nonneg (g y))
          hdiag_memLp hg_abs
        have heq_g : (eLpNorm (fun y : X ↦ |g y|) (ENNReal.ofReal p) lam).toReal = ‖g‖ := by
          rw [Lp.norm_def]
          congr 1
          exact (eLpNorm_congr_ae (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).symm)).trans
            (eLpNorm_norm (g : X → ℝ) (Lp.aestronglyMeasurable g))
        rwa [heq_g] at h_hold
      have h_prod_le : (∫ x : X, Real.sqrt (k₁ x x) * |f x| ∂lam) *
          (∫ y : X, Real.sqrt (k₁ y y) * |g y| ∂lam) ≤ (Ck * ‖f‖) * (Ck * ‖g‖) :=
        mul_le_mul h_hf h_hg
          (integral_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
          (mul_nonneg hCk_nn (norm_nonneg _))
      linarith [show (Ck * ‖f‖) * (Ck * ‖g‖) = Ck ^ 2 * ‖f‖ * ‖g‖ by ring]
    rw [continuous_iff_seqContinuous]
    rintro u ⟨f₀, g₀⟩ hu
    have hf_lim : Tendsto (fun n ↦ (u n).1) atTop (𝓝 f₀) := (continuous_fst.tendsto _).comp hu
    have hg_lim : Tendsto (fun n ↦ (u n).2) atTop (𝓝 g₀) := (continuous_snd.tendsto _).comp hu
    obtain ⟨Mf, hMf_pos, hMf⟩ : ∃ Mf : ℝ, 0 < Mf ∧ ∀ n : ℕ, ‖(u n).1‖ ≤ Mf := by
      obtain ⟨M, hM⟩ := (hf_lim.cauchySeq.isBounded_range).exists_pos_norm_le
      exact ⟨M, hM.1, fun n ↦ hM.2 _ ⟨n, rfl⟩⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ1 : 0 < ε / (2 * (Ck ^ 2 + 1) * (Mf + 1)) := by positivity
    have hδ2 : 0 < ε / (2 * (Ck ^ 2 + 1) * (‖g₀‖ + 1)) := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hg_lim _ hδ1,
      Metric.tendsto_nhds.mp hf_lim _ hδ2] with n hgn hfn
    rw [dist_eq_norm] at hgn hfn
    rw [Real.dist_eq]
    have hsplit : Function.uncurry B (u n) - Function.uncurry B (f₀, g₀) =
        B (u n).1 ((u n).2 - g₀) + B ((u n).1 - f₀) g₀ := by
      dsimp only [Function.uncurry]
      rw [hB_sub_right, hB_sub_left]
      ring
    dsimp only [Function.comp_apply]
    rw [hsplit]
    have hb1 : |B (u n).1 ((u n).2 - g₀)| < ε / 2 := by
      calc |B (u n).1 ((u n).2 - g₀)|
        _ ≤ Ck ^ 2 * ‖(u n).1‖ * ‖(u n).2 - g₀‖ := hB_bound _ _
        _ ≤ (Ck ^ 2 + 1) * (Mf + 1) * ‖(u n).2 - g₀‖ := by
          gcongr <;> linarith [hMf n]
        _ < (Ck ^ 2 + 1) * (Mf + 1) * (ε / (2 * (Ck ^ 2 + 1) * (Mf + 1))) := by gcongr
        _ = ε / 2 := by field_simp
    have hb2 : |B ((u n).1 - f₀) g₀| < ε / 2 := by
      calc |B ((u n).1 - f₀) g₀|
        _ ≤ Ck ^ 2 * ‖(u n).1 - f₀‖ * ‖g₀‖ := hB_bound _ _
        _ ≤ (Ck ^ 2 + 1) * ‖(u n).1 - f₀‖ * (‖g₀‖ + 1) := by
          gcongr <;> linarith
        _ < (Ck ^ 2 + 1) * (ε / (2 * (Ck ^ 2 + 1) * (‖g₀‖ + 1))) * (‖g₀‖ + 1) := by gcongr
        _ = ε / 2 := by field_simp
    linarith [abs_add_le (B (u n).1 ((u n).2 - g₀)) (B ((u n).1 - f₀) g₀)]
  let T : V → hB_psd.KolmogorovSpace := hB_psd.kolmogorovFeature
  have hT_cont : Continuous T := hB_psd.continuous_kolmogorovFeature hB_cont
  have : TopologicalSpace.SeparableSpace hB_psd.KolmogorovSpace := by
    obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense V
    have h_span_top : (Submodule.span ℝ (T '' S)).topologicalClosure = ⊤ := by
      apply le_antisymm le_top
      rw [← hB_psd.kolmogorovFeature_dense]
      refine Submodule.topologicalClosure_minimal (Submodule.span ℝ (Set.range T))
        (Submodule.span_le.mpr ?_) (Submodule.span ℝ (T '' S)).isClosed_topologicalClosure
      rintro _ ⟨f, rfl⟩
      have hmem : T f ∈ closure (T '' S) :=
        image_closure_subset_closure_image hT_cont (Set.mem_image_of_mem T (hS_dense f))
      exact (IsClosed.closure_subset_iff
        (Submodule.span ℝ (T '' S)).isClosed_topologicalClosure).mpr
        (Set.Subset.trans Submodule.subset_span
          (Submodule.le_topologicalClosure (Submodule.span ℝ (T '' S)))) hmem
    exact separableSpace_of_dense_span (hS_count.image T) h_span_top
  have hT_norm_sq (f g : V) : ‖T f - T g‖ ^ 2 = B (f - g) (f - g) := by
    dsimp only [T]
    rw [hB_psd.norm_kolmogorovFeature_sub_sq, hB_sub_left, hB_sub_right, hB_sub_right, hB_symm g f]
    simp only [RCLike.re_to_real]
    ring
  have hT_inj : Function.Injective T := by
    intro f g h_eq
    have h0 : B (f - g) (f - g) = 0 := by
      rw [← hT_norm_sq f g, h_eq, sub_self, norm_zero, sq, mul_zero]
    by_contra hne
    have hfg_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
    exact (hk₁_pd (f - g) hfg_ne).ne' h0
  let _ : MeasurableSpace hB_psd.KolmogorovSpace := borel hB_psd.KolmogorovSpace
  have : BorelSpace hB_psd.KolmogorovSpace := ⟨rfl⟩
  have h_ker_eq : lpIntegralKernel k₁ lam p φ = fun f g : V ↦ φ (‖T f - T g‖ ^ 2) := by
    ext f g
    rw [hT_norm_sq]
    dsimp only [lpIntegralKernel, B]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g] with x hx
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g] with y hy
    rw [hx, hy]
    rfl
  rw [h_ker_eq]
  exact polishHilbertMapKernel_isIntegrallyStrictlyPosDef hT_cont.measurable hT_inj hφ

end LpIntegralKernel

/-! ### Corollary 4.4: Negative type and radial Laplace kernels on $L^p(\lambda)$ -/

section LpLaplaceKernel

/-- On any $L^p(\lambda)$ space with $1 \le p \le 2$, the $p$-th power of the metric
$(f, g) \mapsto \|f - g\|_{L^p}^p$ is conditionally negative definite (via symmetric $p$-stable
laws on finite simple-function partitions and density of simple functions). -/
theorem lp_rpow_isConditionallyNegDef {X : Type*} [MeasurableSpace X]
    (lam : Measure X) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    TauCeti.IsConditionallyNegDef
      (fun f g : Lp ℝ (ENNReal.ofReal p) lam ↦ ‖f - g‖ ^ p) := by
  have hp_pos : 0 < p := by linarith
  have hp_ioc : p ∈ Set.Ioc 0 2 := ⟨hp_pos, hp2⟩
  let ep : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have : Fact (1 ≤ ep) := ‹Fact (1 ≤ ENNReal.ofReal p)›
  have hep_toReal : ep.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hep_ne_top : ep ≠ ⊤ := ENNReal.ofReal_ne_top
  have hep_ne_zero : ep ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg]
  intro t ht
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun f g ↦ ?_, fun {ι : Type} _ f c ↦ ?_⟩
  · simp only [star_trivial, norm_sub_rev]
  · simp only [star_trivial]
    have h_simple (s : ι → Lp.simpleFunc ℝ ep lam) :
        0 ≤ ∑ i : ι, ∑ j : ι,
          c i * c j * Real.exp (-t * ‖(s i : Lp ℝ ep lam) - (s j : Lp ℝ ep lam)‖ ^ p) := by
      let sf : ι → SimpleFunc X ℝ := fun i ↦ Lp.simpleFunc.toSimpleFunc (s i)
      let tuple : X → (ι → ℝ) := fun x i ↦ sf i x
      have hrange_fin : (Set.range tuple).Finite := by
        refine (Set.Finite.pi fun i : ι ↦ (sf i).finite_range).subset ?_
        rintro _ ⟨x, rfl⟩ i _
        exact ⟨x, rfl⟩
      let V : Finset (ι → ℝ) := hrange_fin.toFinset.erase 0
      let A : (ι → ℝ) → Set X := fun v ↦ tuple ⁻¹' {v}
      have hA_meas (v : ι → ℝ) : MeasurableSet (A v) := by
        have h_tup_meas : Measurable tuple := Measurable.of_eval fun i ↦ (sf i).measurable
        exact h_tup_meas (MeasurableSet.singleton v)
      have hA_fin (v : ι → ℝ) (hv : v ∈ V) : lam (A v) < ⊤ := by
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, v i₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hv0 (funext hall)
        have hsub : A v ⊆ {x : X | sf i₀ x ≠ 0} := fun x hx ↦ by
          have hx' : tuple x = v := hx
          have hval : sf i₀ x = v i₀ := congr_fun hx' i₀
          change sf i₀ x ≠ 0
          rw [hval]
          exact hi₀
        have h_sf_aem : AEStronglyMeasurable (sf i₀) lam := (sf i₀).measurable.aestronglyMeasurable
        have hmem_lp : eLpNorm (sf i₀) ep lam < ⊤ := Lp.simpleFunc.memLp (s i₀)
        rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hep_ne_zero hep_ne_top h_sf_aem,
          hep_toReal] at hmem_lp
        have h_supp_lt : lam {x : X | sf i₀ x ≠ 0} < ⊤ := by
          have h_decomp : {x : X | sf i₀ x ≠ 0} =
              ⋃ r ∈ (sf i₀).finite_range.toFinset.erase 0, {x : X | sf i₀ x = r} := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase,
              Set.Finite.mem_toFinset, Set.mem_range, exists_prop]
            exact ⟨fun hne ↦ ⟨sf i₀ x, ⟨hne, x, rfl⟩, rfl⟩, fun ⟨_, ⟨hne, _⟩, heq⟩ ↦ heq ▸ hne⟩
          rw [h_decomp]
          refine (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun r hr ↦ ?_)
          have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
          have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (|r| ^ p) :=
            ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hr0) p)
          have h_le_int : ENNReal.ofReal (|r| ^ p) * lam {x : X | sf i₀ x = r} ≤
              ∫⁻ x : X, ‖sf i₀ x‖ₑ ^ p ∂lam := by
            calc ENNReal.ofReal (|r| ^ p) * lam {x : X | sf i₀ x = r}
              _ = ∫⁻ _ in {x : X | sf i₀ x = r}, ENNReal.ofReal (|r| ^ p) ∂lam := by
                  rw [setLIntegral_const]
              _ = ∫⁻ x in {x : X | sf i₀ x = r}, ‖sf i₀ x‖ₑ ^ p ∂lam := by
                  refine setLIntegral_congr_fun ((sf i₀).measurable (MeasurableSet.singleton r))
                    (fun x hx ↦ ?_)
                  rw [Set.mem_ofPred_eq] at hx
                  rw [hx, Real.eNorm_eq_ofReal_abs,
                    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
              _ ≤ ∫⁻ x : X, ‖sf i₀ x‖ₑ ^ p ∂lam := setLIntegral_le_lintegral _ _
          have hprod_lt : ENNReal.ofReal (|r| ^ p) * lam {x : X | sf i₀ x = r} < ⊤ :=
            h_le_int.trans_lt hmem_lp
          rcases ENNReal.mul_lt_top_iff.mp hprod_lt with ⟨_, hlt⟩ | h0 | h0
          · exact hlt
          · exact absurd h0 hc_pos.ne'
          · simp [h0]
        exact (measure_mono hsub).trans_lt h_supp_lt
      have hnorm_p (i j : ι) :
          ‖(s i : Lp ℝ ep lam) - (s j : Lp ℝ ep lam)‖ ^ p =
            ∑ v : V, lam.real (A v.1) * |v.1 i - v.1 j| ^ p := by
        have h1 : ‖(s i : Lp ℝ ep lam) - (s j : Lp ℝ ep lam)‖ ^ p =
            ∫ x : X, |sf i x - sf j x| ^ p ∂lam := by
          have hae : ((s i : Lp ℝ ep lam) - (s j : Lp ℝ ep lam) : X → ℝ) =ᵐ[lam]
              fun x ↦ sf i x - sf j x := by
            filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (s i),
              Lp.simpleFunc.toSimpleFunc_eq_toFun (s j)] with x hi hj
            change ((s i : Lp ℝ ep lam) : X → ℝ) x - ((s j : Lp ℝ ep lam) : X → ℝ) x =
              sf i x - sf j x
            rw [← hi, ← hj]
          have hd_aem : AEStronglyMeasurable (fun x : X ↦ sf i x - sf j x) lam :=
            ((sf i).measurable.sub (sf j).measurable).aestronglyMeasurable
          have h_toReal_pow :
              ((∫⁻ x : X, ‖sf i x - sf j x‖ₑ ^ p ∂lam) ^ p⁻¹).toReal =
                (∫⁻ x : X, ‖sf i x - sf j x‖ₑ ^ p ∂lam).toReal ^ p⁻¹ := by
            rw [ENNReal.toReal_rpow]
          rw [Lp.norm_def,
            eLpNorm_congr_ae (Lp.coeFn_sub (s i : Lp ℝ ep lam) (s j : Lp ℝ ep lam)),
            eLpNorm_congr_ae hae,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hep_ne_zero hep_ne_top hd_aem,
            hep_toReal, one_div, h_toReal_pow, ← Real.rpow_mul ENNReal.toReal_nonneg,
            inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
          rw [integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (by fun_prop)]
          congr 1
          refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
        rw [h1]
        have hpt : (fun x : X ↦ |sf i x - sf j x| ^ p) =
            fun x : X ↦ ∑ v ∈ V, (A v).indicator (fun _ ↦ |v i - v j| ^ p) x := by
          ext x
          by_cases hx0 : tuple x = 0
          · have hxi : sf i x = 0 := congr_fun hx0 i
            have hxj : sf j x = 0 := congr_fun hx0 j
            rw [hxi, hxj, sub_self, abs_zero, Real.zero_rpow hp_pos.ne', Finset.sum_eq_zero]
            intro v _
            rw [Set.indicator_of_notMem]
            intro hmem
            exact (Finset.mem_erase.mp ‹v ∈ V›).1 (hmem.symm.trans hx0)
          · have hxV : tuple x ∈ V :=
              Finset.mem_erase.mpr ⟨hx0, hrange_fin.mem_toFinset.mpr ⟨x, rfl⟩⟩
            rw [Finset.sum_eq_single (tuple x)
              (fun v _ hne ↦ Set.indicator_of_notMem (fun hxA : tuple x = v ↦ hne hxA.symm) _)
              (fun hnot ↦ absurd hxV hnot), Set.indicator_of_mem rfl]
        rw [hpt, integral_finsetSum V (fun v hv ↦
          (integrableOn_const (hs := (hA_fin v hv).ne)).integrable_indicator (hA_meas v)),
          ← Finset.sum_coe_sort V]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [integral_indicator_const _ (hA_meas v.1), smul_eq_mul, mul_comm]
      have hw_nn (v : V) : 0 ≤ (t * lam.real (A v.1)) ^ (1 / p) :=
        Real.rpow_nonneg (mul_nonneg ht ENNReal.toReal_nonneg) _
      let w : V → ℝ≥0 := fun v ↦ ⟨(t * lam.real (A v.1)) ^ (1 / p), hw_nn v⟩
      let P : V → Measure ℝ := fun v ↦ TauCeti.Probability.stableMeasure p 0 (w v) 0
      have hP_prob (v : V) : IsProbabilityMeasure (P v) :=
        TauCeti.Probability.isProbabilityMeasure_stableMeasure hp_ioc (by simp) (w v) 0
      let P_prod : Measure (V → ℝ) := Measure.pi P
      have hchar (v : V) (ξ : ℝ) :
          (∫ z : ℝ, Complex.exp ((ξ * z : ℝ) * Complex.I) ∂(P v)) =
            ((Real.exp (-(t * lam.real (A v.1) * |ξ| ^ p)) : ℝ) : ℂ) := by
        have h1 : charFun (P v) ξ = ∫ z : ℝ, Complex.exp ((ξ * z : ℝ) * Complex.I) ∂(P v) := by
          rw [charFun_apply_real]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          push_cast
          ring
        rw [← h1, TauCeti.Probability.charFun_stableMeasure hp_ioc (by simp) (w v) 0 ξ]
        have hψ : TauCeti.Probability.stableCharacteristicExponent p 0 ((w v : ℝ) * ξ) =
            ((-|(w v : ℝ) * ξ| ^ p : ℝ) : ℂ) :=
          Complex.ext (by simp [hp_pos.ne'])
            (by rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]; simp)
        rw [hψ]
        simp only [zero_mul, Complex.ofReal_zero, zero_add, ← Complex.ofReal_exp]
        congr 2
        rw [abs_mul, abs_of_nonneg (w v).coe_nonneg, Real.mul_rpow (w v).coe_nonneg (abs_nonneg ξ)]
        change -(((t * lam.real (A v.1)) ^ (1 / p)) ^ p * |ξ| ^ p) = _
        rw [← Real.rpow_mul (mul_nonneg ht measureReal_nonneg),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one, mul_assoc]
      have h_pair_eq (i j : ι) :
          ((Real.exp (-t * ‖(s i : Lp ℝ ep lam) - (s j : Lp ℝ ep lam)‖ ^ p) : ℝ) : ℂ) =
            ∫ ω : V → ℝ,
              Complex.exp ((∑ v : V, (v.1 i - v.1 j) * ω v : ℝ) * Complex.I) ∂P_prod := by
        have h_prod_int :
            (∫ ω : V → ℝ, ∏ v : V, Complex.exp (((v.1 i - v.1 j) * ω v : ℝ) * Complex.I) ∂P_prod) =
              ∏ v : V, ∫ z : ℝ, Complex.exp (((v.1 i - v.1 j) * z : ℝ) * Complex.I) ∂(P v) :=
          MeasureTheory.integral_fintype_prod_eq_prod
            (fun v : V ↦ fun z : ℝ ↦ Complex.exp (((v.1 i - v.1 j) * z : ℝ) * Complex.I))
        have h_exp_sum (ω : V → ℝ) :
            Complex.exp ((∑ v : V, (v.1 i - v.1 j) * ω v : ℝ) * Complex.I) =
              ∏ v : V, Complex.exp (((v.1 i - v.1 j) * ω v : ℝ) * Complex.I) := by
          push_cast
          rw [Finset.sum_mul, Complex.exp_sum]
        simp_rw [h_exp_sum]
        rw [h_prod_int]
        simp_rw [hchar]
        rw [← Complex.ofReal_prod, ← Real.exp_sum, hnorm_p i j]
        congr 2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      let Z : (V → ℝ) → ℂ := fun ω ↦
        ∑ i : ι, (c i : ℂ) * Complex.exp ((∑ v : V, v.1 i * ω v : ℝ) * Complex.I)
      have hZ_cont : Continuous Z := by
        dsimp only [Z]
        fun_prop
      have hZ_int : Integrable (fun ω : V → ℝ ↦ ‖Z ω‖ ^ 2) P_prod := by
        refine Integrable.of_bound ((continuous_norm.comp hZ_cont).pow 2).aestronglyMeasurable
          ((∑ i : ι, |c i|) ^ 2) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖Z ω‖ ≤ ∑ i : ι, |c i| := by
          calc ‖Z ω‖
            _ ≤ ∑ i : ι, ‖(c i : ℂ) * Complex.exp ((∑ v : V, v.1 i * ω v : ℝ) * Complex.I)‖ :=
              norm_sum_le _ _
            _ = ∑ i : ι, |c i| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_exp_ofReal_mul_I, mul_one]
        nlinarith [norm_nonneg (Z ω),
          Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (c i)]
      have h_quad_c :
          ((∑ i : ι, ∑ j : ι,
            c i * c j * Real.exp (-t * ‖(s i : Lp ℝ ep lam) - (s j : Lp ℝ ep lam)‖ ^ p) : ℝ) : ℂ) =
            ∫ ω : V → ℝ, ((‖Z ω‖ ^ 2 : ℝ) : ℂ) ∂P_prod := by
        have h_z_sq (ω : V → ℝ) : ((‖Z ω‖ ^ 2 : ℝ) : ℂ) =
            ∑ i : ι, ∑ j : ι,
              ((c i * c j : ℝ) : ℂ) *
                Complex.exp ((∑ v : V, (v.1 i - v.1 j) * ω v : ℝ) * Complex.I) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Finset.sum_comm]
          dsimp only [Z]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
          have hexp_mul :
              Complex.exp (-((∑ v : V, v.1 j * ω v : ℝ) * Complex.I)) *
                Complex.exp ((∑ v : V, v.1 i * ω v : ℝ) * Complex.I) =
              Complex.exp ((∑ v : V, (v.1 i - v.1 j) * ω v : ℝ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            rw [Finset.sum_mul]
            simp only [sub_mul]
            rw [Finset.sum_sub_distrib]
            have hsum_j : ∑ v : V, (v.1 j : ℂ) * (ω v : ℂ) * Complex.I =
                Complex.I * ∑ v : V, (v.1 j : ℂ) * (ω v : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ by ring
            rw [hsum_j]
            ring
          calc ((c j : ℂ) * Complex.exp (-((∑ v : V, v.1 j * ω v : ℝ) * Complex.I))) *
                ((c i : ℂ) * Complex.exp ((∑ v : V, v.1 i * ω v : ℝ) * Complex.I))
            _ = ((c i * c j : ℝ) : ℂ) *
                  (Complex.exp (-((∑ v : V, v.1 j * ω v : ℝ) * Complex.I)) *
                    Complex.exp ((∑ v : V, v.1 i * ω v : ℝ) * Complex.I)) := by
                rw [Complex.ofReal_mul]
                ring
            _ = ((c i * c j : ℝ) : ℂ) *
                  Complex.exp ((∑ v : V, (v.1 i - v.1 j) * ω v : ℝ) * Complex.I) := by
                rw [hexp_mul]
        simp_rw [h_z_sq]
        have hint_ij (i j : ι) :
            Integrable (fun ω : V → ℝ ↦
              ((c i * c j : ℝ) : ℂ) *
                Complex.exp ((∑ v : V, (v.1 i - v.1 j) * ω v : ℝ) * Complex.I)) P_prod := by
          have h_ij_cont : Continuous (fun ω : V → ℝ ↦
              ((c i * c j : ℝ) : ℂ) *
                Complex.exp ((∑ v : V, (v.1 i - v.1 j) * ω v : ℝ) * Complex.I)) := by fun_prop
          refine Integrable.of_bound h_ij_cont.aestronglyMeasurable |c i * c j|
            (ae_of_all _ fun ω ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have h_sum_cast :
            ((∑ i : ι, ∑ j : ι,
              c i * c j *
                Real.exp (-t * ‖(s i : Lp ℝ ep lam) - (s j : Lp ℝ ep lam)‖ ^ p) : ℝ) : ℂ) =
              ∑ i : ι, ∑ j : ι,
                ((c i * c j : ℝ) : ℂ) *
                  ((Real.exp (-t * ‖(s i : Lp ℝ ep lam) - (s j : Lp ℝ ep lam)‖ ^ p) : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [h_sum_cast, integral_finsetSum Finset.univ (fun i _ ↦
          integrable_finsetSum Finset.univ (fun j _ ↦ hint_ij i j))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_ij i j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, h_pair_eq i j]
      have hre := congr_arg Complex.re h_quad_c
      simp only [Complex.ofReal_re] at hre
      rw [hre]
      have h_comm : Complex.reCLM (∫ ω : V → ℝ, ((‖Z ω‖ ^ 2 : ℝ) : ℂ) ∂P_prod) =
          ∫ ω : V → ℝ, Complex.reCLM ((‖Z ω‖ ^ 2 : ℝ) : ℂ) ∂P_prod :=
        (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hZ_int)).symm
      change Complex.reCLM (∫ ω : V → ℝ, ((‖Z ω‖ ^ 2 : ℝ) : ℂ) ∂P_prod) ≥ 0
      rw [h_comm]
      exact integral_nonneg fun ω ↦ sq_nonneg (‖Z ω‖)
    have hdense := Lp.simpleFunc.denseRange (E := ℝ) (μ := lam) hep_ne_top
    have hseq : ∀ i : ι, ∃ u : ℕ → Lp.simpleFunc ℝ ep lam,
        Tendsto (fun m ↦ (u m : Lp ℝ ep lam)) atTop (𝓝 (f i)) := by
      intro i
      obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp (hdense (f i))
      choose s hs using hv_mem
      exact ⟨s, by simpa only [hs] using hv_lim⟩
    choose u hu using hseq
    have hsum_lim : Tendsto
        (fun m ↦ ∑ i : ι, ∑ j : ι,
          c i * c j * Real.exp (-t * ‖(u i m : Lp ℝ ep lam) - (u j m : Lp ℝ ep lam)‖ ^ p))
        atTop
        (𝓝 (∑ i : ι, ∑ j : ι, c i * c j * Real.exp (-t * ‖f i - f j‖ ^ p))) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      refine tendsto_const_nhds.mul ?_
      have hnorm_lim : Tendsto (fun m ↦ ‖(u i m : Lp ℝ ep lam) - (u j m : Lp ℝ ep lam)‖)
          atTop (𝓝 ‖f i - f j‖) :=
        ((hu i).sub (hu j)).norm
      have hrpow_lim : Tendsto (fun m ↦ ‖(u i m : Lp ℝ ep lam) - (u j m : Lp ℝ ep lam)‖ ^ p)
          atTop (𝓝 (‖f i - f j‖ ^ p)) :=
        hnorm_lim.rpow_const (Or.inr hp_pos.le)
      exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hrpow_lim)
    have h_goal_eq :
        ∑ i : ι, ∑ j : ι, c i * Real.exp (-(t * ‖f i - f j‖ ^ p)) * c j =
          ∑ i : ι, ∑ j : ι, c i * c j * Real.exp (-t * ‖f i - f j‖ ^ p) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [neg_mul]
      ring
    rw [h_goal_eq]
    exact ge_of_tendsto' hsum_lim fun m ↦ h_simple fun i ↦ u i m

end LpLaplaceKernel

end Papers.arxiv_2206_07588
