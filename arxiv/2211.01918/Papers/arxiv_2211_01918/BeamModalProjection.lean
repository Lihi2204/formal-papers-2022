module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "A Dynamic
   Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures",
   arXiv:2211.01918, https://arxiv.org/abs/2211.01918, DOI:
   https://doi.org/10.23919/ECC57647.2023.10178223. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2211_01918.BeamEigenfreq

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Variational Equation of Motion, Galerkin Modal Projection, and Bessel Bounds

This module formalizes the variational equation of motion, separation of variables, modal Galerkin
projection onto the eigenfunction span, $\ell^2$ Bessel bounds for the point-mass and piezoelectric
actuator input coefficients, and the first-order Hamiltonian state-space reduction for the pinned
Euler–Bernoulli beam with an attached point mass and spring under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_01918.normalizedBeamEigenmode`,
  `Papers.arxiv_2211_01918.isBeamEigenfunction_normalizedBeamEigenmode`,
  `Papers.arxiv_2211_01918.tildeHNormSq_normalizedBeamEigenmode`,
  `Papers.arxiv_2211_01918.tildeHInner_normalizedBeamEigenmode`: unit-$\tilde H$-normalized
  eigenmodes $\hat W_j = \|W_j\|_{\tilde H}^{-1} W_j$ and their $\tilde H$-orthonormality.
* `Papers.arxiv_2211_01918.beamEigenfunction_weak_form`: Rayleigh–Ritz / Green weak identity
  $\int_0^l E I W''(x) \varphi''(x)\,dx + \varkappa W(l_0)\varphi(l_0) =
  \omega^2 \langle W, \varphi \rangle_{\tilde H}$ for any $C^2[0, l]$ test function $\varphi$
  vanishing at $0$ and $l$.
* `Papers.arxiv_2211_01918.beamVirtualWork`,
  `Papers.arxiv_2211_01918.IsAdmissibleBeamVariation`,
  `Papers.arxiv_2211_01918.beamVirtualWork_harmonic_eigenfunction_eq_zero`: spatial virtual-work
  functional of the controlled beam–mass system and separation of variables in the homogeneous
  variational problem.
* `Papers.arxiv_2211_01918.beamModalSpan`, `Papers.arxiv_2211_01918.beamInputCoeff`,
  `Papers.arxiv_2211_01918.beamOutputCoeff`,
  `Papers.arxiv_2211_01918.beamVirtualWork_modal_sum_eq`,
  `Papers.arxiv_2211_01918.beamVirtualWork_modal_eq_zero_iff_ode`,
  `Papers.arxiv_2211_01918.spacetime_beamVirtualWork_modal_ode`: modal span $\mathcal{S}$,
  input/output coefficients $b_{ji}, c_{sj}$, spatial Galerkin projection, and spacetime
  calculus-of-variations projection onto the infinite modal ODE system.
* `Papers.arxiv_2211_01918.summable_sq_normalizedBeamEigenmode_l0`,
  `Papers.arxiv_2211_01918.summable_sq_beamInputCoeff_normalized`,
  `Papers.arxiv_2211_01918.beamInputOperator`,
  `Papers.arxiv_2211_01918.beam_modal_ode_iff_first_order`: sharp point-evaluation Bessel bound
  $\sum_j \hat W_j(l_0)^2 \le 1/m$, square-summability $\sum_j b_{ji}^2 < \infty$ for $C^2$
  actuators supported away from $\{0, l_0, l\}$, bounded input operator
  $B : \mathbb{R}^{k+1} \to H$, and equivalence between the second-order modal ODEs and first-order
  Hamiltonian equations in $(\xi_j, \eta_j) = (\omega_j q_j, \dot q_j)$.

## Source correspondence

* `root.tex`, Section VI (`\label{sec_beam}`, lines 427–488):
  variational equation of motion `\label{VF}` (lines 428–438), separation of variables into
  `\label{spectral}` (lines 439–447), modal span $\mathcal{S} = \mathrm{span}\{W_1, W_2, \dots\}$
  and Galerkin ODE system `\label{prj}` (lines 477–481), output and input parameters
  $c_{sj}, b_{ji}$ (lines 482–486), and first-order reduction $\xi_j = \omega_j q_j$,
  $\eta_j = \dot q_j$ to `\eqref{linsys}`–`\eqref{output}` (lines 487–488).

## Formalization Notes

None for the variational equation and modal Galerkin projection. Note that square-summability of
the modal input and point-displacement output columns (`\eqref{linsys}`–`\eqref{output}`, lines
165 and 173) requires evaluating $b_{ji}$ and $c_{1j}$ in the unit-$\tilde H$-normalized eigenbasis
`normalizedBeamEigenmode p`, where $\|\hat W_j\|_{\tilde H} = 1$.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2211_01918

/-! ### 1. Unit-$\tilde H$-Normalized Eigenmodes and Orthonormal Sums -/

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {u : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s' ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s', f i x) = f a + fun x ↦ ∑ i ∈ s', f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Unit-$\tilde H$-normalized eigenmode
$\hat W_j(x) = \|W_j\|_{\tilde H}^{-1} W_j(x)$ associated with `beamEigenfreq p j`. -/
def normalizedBeamEigenmode (p : BeamParams) (j : ℕ) : ℝ → ℝ :=
  (Real.sqrt (tildeHNormSq p (beamEigenmode p j)))⁻¹ • beamEigenmode p j

theorem normalizedBeamEigenmode_def (p : BeamParams) (j : ℕ) :
    normalizedBeamEigenmode p j =
      (Real.sqrt (tildeHNormSq p (beamEigenmode p j)))⁻¹ • beamEigenmode p j := rfl

@[simp, grind =]
theorem normalizedBeamEigenmode_apply (p : BeamParams) (j : ℕ) (x : ℝ) :
    normalizedBeamEigenmode p j x =
      (Real.sqrt (tildeHNormSq p (beamEigenmode p j)))⁻¹ * beamEigenmode p j x := rfl

/-- Left scalar homogeneity of the weighted beam–mass inner product `tildeHInner`. -/
theorem tildeHInner_smul_left (p : BeamParams) (c : ℝ) (f g : ℝ → ℝ) :
    tildeHInner p (c • f) g = c * tildeHInner p f g := by
  rw [tildeHInner_def, tildeHInner_def]
  have hint : (∫ x in (0 : ℝ)..p.l, p.rho * (c • f) x * g x) =
      c * ∫ x in (0 : ℝ)..p.l, p.rho * f x * g x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hint]; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Right scalar homogeneity of the weighted beam–mass inner product `tildeHInner`. -/
theorem tildeHInner_smul_right (p : BeamParams) (c : ℝ) (f g : ℝ → ℝ) :
    tildeHInner p f (c • g) = c * tildeHInner p f g := by
  rw [tildeHInner_comm, tildeHInner_smul_left, tildeHInner_comm]

/-- Quadratic scaling of `tildeHNormSq` under scalar multiplication. -/
theorem tildeHNormSq_smul (p : BeamParams) (c : ℝ) (f : ℝ → ℝ) :
    tildeHNormSq p (c • f) = c ^ 2 * tildeHNormSq p f := by
  rw [tildeHNormSq_def, tildeHInner_smul_left, tildeHInner_smul_right, ← tildeHNormSq_def]; ring

/-- Every `normalizedBeamEigenmode p j` solves the fourth-order boundary/interface spectral problem
at frequency `beamEigenfreq p j`. -/
theorem isBeamEigenfunction_normalizedBeamEigenmode (p : BeamParams) (j : ℕ) :
    IsBeamEigenfunction p (beamEigenfreq p j) (normalizedBeamEigenmode p j) :=
  (isBeamEigenfunction_beamEigenmode p j).1.smul _

/-- Every `normalizedBeamEigenmode p j` has unit squared $\tilde H$-norm. -/
@[simp, grind =]
theorem tildeHNormSq_normalizedBeamEigenmode (p : BeamParams) (j : ℕ) :
    tildeHNormSq p (normalizedBeamEigenmode p j) = 1 := by
  have hpos : 0 < tildeHNormSq p (beamEigenmode p j) := (isBeamEigenfunction_beamEigenmode p j).2.2
  rw [normalizedBeamEigenmode_def, tildeHNormSq_smul, inv_pow, Real.sq_sqrt hpos.le,
    inv_mul_cancel₀ hpos.ne']

/-- Distinct unit-normalized eigenmodes are orthogonal with respect to `tildeHInner p`. -/
theorem tildeHInner_normalizedBeamEigenmode_eq_zero_of_ne (p : BeamParams) {i j : ℕ}
    (hij : i ≠ j) :
    tildeHInner p (normalizedBeamEigenmode p i) (normalizedBeamEigenmode p j) = 0 := by
  rw [normalizedBeamEigenmode_def, normalizedBeamEigenmode_def, tildeHInner_smul_left,
    tildeHInner_smul_right, tildeHInner_beamEigenmode_eq_zero_of_ne p hij, mul_zero, mul_zero]

/-- Exact Kronecker-delta $\tilde H$-orthonormality of `normalizedBeamEigenmode p`. -/
theorem tildeHInner_normalizedBeamEigenmode (p : BeamParams) (i j : ℕ) :
    tildeHInner p (normalizedBeamEigenmode p i) (normalizedBeamEigenmode p j) =
      if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; rw [← tildeHNormSq_def, tildeHNormSq_normalizedBeamEigenmode]
  · exact tildeHInner_normalizedBeamEigenmode_eq_zero_of_ne p hij

/-- Every `normalizedBeamEigenmode p j` is non-identically-zero on `[0, l]`. -/
theorem exists_ne_zero_normalizedBeamEigenmode (p : BeamParams) (j : ℕ) :
    ∃ x ∈ Icc 0 p.l, normalizedBeamEigenmode p j x ≠ 0 := by
  obtain ⟨x, hx, hne⟩ := (isBeamEigenfunction_beamEigenmode p j).2.1
  have hpos := Real.sqrt_pos.mpr (isBeamEigenfunction_beamEigenmode p j).2.2
  exact ⟨x, hx, by rw [normalizedBeamEigenmode_apply]; exact mul_ne_zero (inv_ne_zero hpos.ne') hne⟩

private lemma tildeHInner_finset_sum_left {ι : Type*} (p : BeamParams) (s : Finset ι)
    (c : ι → ℝ) (f : ι → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc 0 p.l)) (hg : ContinuousOn g (Icc 0 p.l)) :
    tildeHInner p (fun x ↦ ∑ i ∈ s, c i * f i x) g = ∑ i ∈ s, c i * tildeHInner p (f i) g := by
  rw [tildeHInner_def]
  have hint : (∫ x in (0 : ℝ)..p.l, p.rho * (∑ i ∈ s, c i * f i x) * g x) =
      ∑ i ∈ s, c i * ∫ x in (0 : ℝ)..p.l, p.rho * f i x * g x := by
    have hcongr : (∫ x in (0 : ℝ)..p.l, p.rho * (∑ i ∈ s, c i * f i x) * g x) =
        ∫ x in (0 : ℝ)..p.l, ∑ i ∈ s, c i * (p.rho * f i x * g x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
    · exact fun i hi ↦ (continuousOn_const.mul ((continuousOn_const.mul (hf i hi)).mul hg))
        |>.intervalIntegrable_of_Icc p.l_nonneg
  rw [hint, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [tildeHInner_def]; ring

/-- Pythagorean identity in $\tilde H$ for finite linear combinations of `normalizedBeamEigenmode`.
-/
theorem tildeHNormSq_sum_normalizedBeamEigenmode (p : BeamParams) (s : Finset ℕ) (c : ℕ → ℝ) :
    tildeHNormSq p (fun x ↦ ∑ j ∈ s, c j * normalizedBeamEigenmode p j x) =
      ∑ j ∈ s, (c j) ^ 2 := by
  have hcont : ∀ j : ℕ, ContinuousOn (normalizedBeamEigenmode p j) (Icc 0 p.l) :=
    fun j ↦ (isBeamEigenfunction_normalizedBeamEigenmode p j).continuousOn
  have hcont_sum :
      ContinuousOn (fun x ↦ ∑ j ∈ s, c j * normalizedBeamEigenmode p j x) (Icc 0 p.l) :=
    continuousOn_sum s fun j _ ↦ continuousOn_const.mul (hcont j)
  rw [tildeHNormSq_def, tildeHInner_finset_sum_left p s c _ _ (fun j _ ↦ hcont j) hcont_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [tildeHInner_comm, tildeHInner_finset_sum_left p s c _ _ (fun j _ ↦ hcont j) (hcont i),
    Finset.sum_eq_single i]
  · rw [tildeHInner_normalizedBeamEigenmode]; simp [sq]
  · exact fun j _ hji ↦ by rw [tildeHInner_normalizedBeamEigenmode_eq_zero_of_ne p hji, mul_zero]
  · exact fun hnot ↦ False.elim (hnot hi)

/-! ### 2. Weak Rayleigh–Ritz / Green Identity for `IsBeamEigenfunction` -/

private lemma iteratedDerivWithin_two_subset_Icc {f : ℝ → ℝ} {a b c d x : ℝ}
    (hab : a < b) (hca : c ≤ a) (hbd : b ≤ d) (hc2 : ContDiffOn ℝ 2 f (Icc c d))
    (hx : x ∈ Icc a b) :
    iteratedDerivWithin 2 f (Icc a b) x = iteratedDerivWithin 2 f (Icc c d) x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset (Icc_subset_Icc hca hbd) (uniqueDiffOn_Icc hab)
      (uniqueDiffOn_Icc (lt_of_le_of_lt hca (lt_of_lt_of_le hab hbd))) hc2 hx]

private lemma hasDerivAt_iteratedDerivWithin_Icc_of_mem_Ioo {φ : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hφ : ContDiffOn ℝ 2 φ (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt φ (iteratedDerivWithin 1 φ (Icc a b) x) x ∧
      HasDerivAt (iteratedDerivWithin 1 φ (Icc a b))
        (iteratedDerivWithin 2 φ (Icc a b) x) x := by
  have hx_Icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hd0 : HasDerivAt φ (iteratedDerivWithin 1 φ (Icc a b) x) x := by
    rw [iteratedDerivWithin_one]
    exact ((hφ.differentiableOn (by norm_num) x hx_Icc).hasDerivWithinAt).hasDerivAt hnhds
  have hd1_on : DifferentiableOn ℝ (iteratedDerivWithin 1 φ (Icc a b)) (Icc a b) :=
    hφ.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hab)
  have hd1 : HasDerivAt (iteratedDerivWithin 1 φ (Icc a b))
      (iteratedDerivWithin 2 φ (Icc a b) x) x := by
    rw [iteratedDerivWithin_succ (n := 1)]
    exact (hd1_on x hx_Icc).hasDerivWithinAt.hasDerivAt hnhds
  exact ⟨hd0, hd1⟩

private lemma intervalIntegral_smooth_second_deriv_ibp {f φ : ℝ → ℝ} {a b l : ℝ}
    (ha₀ : 0 ≤ a) (hab : a < b) (hbl : b ≤ l)
    (hf : ContDiff ℝ ⊤ f) (hφ : ContDiffOn ℝ 2 φ (Icc 0 l)) :
    let φ₁ := iteratedDerivWithin 1 φ (Icc 0 l)
    let φ₂ := iteratedDerivWithin 2 φ (Icc 0 l)
    (∫ x in a..b, (iteratedDeriv 2 f x * φ₂ x - iteratedDeriv 4 f x * φ x)) =
      (iteratedDeriv 2 f b * φ₁ b - iteratedDeriv 3 f b * φ b) -
        (iteratedDeriv 2 f a * φ₁ a - iteratedDeriv 3 f a * φ a) := by
  intro φ₁ φ₂
  have hl_pos : 0 < l := lt_of_le_of_lt ha₀ (lt_of_lt_of_le hab hbl)
  have hU : UniqueDiffOn ℝ (Icc 0 l) := uniqueDiffOn_Icc hl_pos
  have hsub : Icc a b ⊆ Icc 0 l := Icc_subset_Icc ha₀ hbl
  let B : ℝ → ℝ := fun y ↦ iteratedDeriv 2 f y * φ₁ y - iteratedDeriv 3 f y * φ y
  let B' : ℝ → ℝ := fun y ↦ iteratedDeriv 2 f y * φ₂ y - iteratedDeriv 4 f y * φ y
  have hφ_cont : ContinuousOn φ (Icc a b) := hφ.continuousOn.mono hsub
  have hφ₁_cont : ContinuousOn φ₁ (Icc a b) :=
    (hφ.continuousOn_iteratedDerivWithin (by norm_num) hU).mono hsub
  have hφ₂_cont : ContinuousOn φ₂ (Icc a b) :=
    (hφ.continuousOn_iteratedDerivWithin le_rfl hU).mono hsub
  have hB_cont : ContinuousOn B (Icc a b) :=
    ((hf.continuous_iteratedDeriv 2 le_top).continuousOn.mul hφ₁_cont).sub
      ((hf.continuous_iteratedDeriv 3 le_top).continuousOn.mul hφ_cont)
  have hB'_cont : ContinuousOn B' (Icc a b) :=
    ((hf.continuous_iteratedDeriv 2 le_top).continuousOn.mul hφ₂_cont).sub
      ((hf.continuous_iteratedDeriv 4 le_top).continuousOn.mul hφ_cont)
  have hB_deriv : ∀ x ∈ Ioo a b, HasDerivAt B (B' x) x := fun x hx ↦ by
    obtain ⟨hdφ₀, hdφ₁⟩ := hasDerivAt_iteratedDerivWithin_Icc_of_mem_Ioo hl_pos hφ
      ⟨lt_of_le_of_lt ha₀ hx.1, lt_of_lt_of_le hx.2 hbl⟩
    have hdf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
      rw [iteratedDeriv_succ (n := 2)]
      exact (hf.differentiable_iteratedDeriv 2 (WithTop.coe_lt_top _) x).hasDerivAt
    have hdf3 : HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f x) x := by
      rw [iteratedDeriv_succ (n := 3)]
      exact (hf.differentiable_iteratedDeriv 3 (WithTop.coe_lt_top _) x).hasDerivAt
    exact ((hdf2.mul hdφ₁).sub (hdf3.mul hdφ₀)).congr_deriv (by dsimp only [B']; ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hB_cont hB_deriv
    (hB'_cont.intervalIntegrable_of_Icc hab.le)

/-- Weak Rayleigh–Ritz / Green identity for any positive-frequency beam eigenfunction `W` and any
`C²[0, l]` spatial test function `φ` satisfying `φ(0) = 0` and `φ(l) = 0`:
`(∫_0^l E I W''(x) φ''(x) dx) + κ W(l₀) φ(l₀) = ω² ⟨W, φ⟩_{\tilde H}`. -/
theorem beamEigenfunction_weak_form (p : BeamParams) {ω : ℝ} (hω : 0 < ω)
    {W φ : ℝ → ℝ} (hW : IsBeamEigenfunction p ω W)
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 p.l)) (hφ0 : φ 0 = 0) (hφl : φ p.l = 0) :
    (∫ x in (0 : ℝ)..p.l,
        p.E * p.I * iteratedDerivWithin 2 W (Icc 0 p.l) x *
          iteratedDerivWithin 2 φ (Icc 0 p.l) x) +
      p.kappa * W p.l0 * φ p.l0 =
      ω ^ 2 * tildeHInner p W φ := by
  obtain ⟨A₁, B₁, A₂, B₂, heqL, heqR, _, _, hm2, hjump⟩ :=
    beamEigenfunction_representation p hω hW
  let μ := beamMu p ω
  let fL := leftBeamBasis μ A₁ B₁
  let fR := rightBeamBasis μ p.l A₂ B₂
  let φ₁ := iteratedDerivWithin 1 φ (Icc 0 p.l)
  let φ₂ := iteratedDerivWithin 2 φ (Icc 0 p.l)
  have hμ4 : μ ^ 4 = ω ^ 2 * (p.rho / (p.E * p.I)) := beamMu_pow_four p hω
  have hEI : p.E * p.I ≠ 0 := p.EI_pos.ne'
  have hU_full : UniqueDiffOn ℝ (Icc 0 p.l) := uniqueDiffOn_Icc p.l_pos
  have hd2L : ∀ x ∈ Icc 0 p.l0, iteratedDerivWithin 2 W (Icc 0 p.l) x = iteratedDeriv 2 fL x :=
    fun x hx ↦ by
      rw [← iteratedDerivWithin_two_subset_Icc p.l0_pos le_rfl p.l0_lt_l.le hW.contDiffOn hx,
        iteratedDerivWithin_congr heqL hx,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc p.l0_pos)
          ((contDiff_leftBeamBasis μ A₁ B₁).of_le le_top).contDiffAt hx]
  have hd2R : ∀ x ∈ Icc p.l0 p.l, iteratedDerivWithin 2 W (Icc 0 p.l) x = iteratedDeriv 2 fR x :=
    fun x hx ↦ by
      rw [← iteratedDerivWithin_two_subset_Icc p.l0_lt_l p.l0_pos.le le_rfl hW.contDiffOn hx,
        iteratedDerivWithin_congr heqR hx,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc p.l0_lt_l)
          ((contDiff_rightBeamBasis μ p.l A₂ B₂).of_le le_top).contDiffAt hx]
  have hW''_cont := hW.contDiffOn.continuousOn_iteratedDerivWithin le_rfl hU_full
  have hφ₂_cont : ContinuousOn φ₂ (Icc 0 p.l) :=
    hφ.continuousOn_iteratedDerivWithin le_rfl hU_full
  have hint_stiff_split :
      (∫ x in (0 : ℝ)..p.l, p.E * p.I * iteratedDerivWithin 2 W (Icc 0 p.l) x * φ₂ x) =
        (∫ x in (0 : ℝ)..p.l0, p.E * p.I * iteratedDeriv 2 fL x * φ₂ x) +
          (∫ x in p.l0..p.l, p.E * p.I * iteratedDeriv 2 fR x * φ₂ x) := by
    have hc : ContinuousOn (fun x ↦ p.E * p.I * iteratedDerivWithin 2 W (Icc 0 p.l) x * φ₂ x)
        (Icc 0 p.l) := (continuousOn_const.mul hW''_cont).mul hφ₂_cont
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Icc_subset_Icc_right p.l0_lt_l.le)).intervalIntegrable_of_Icc p.l0_pos.le)
      ((hc.mono (Icc_subset_Icc_left p.l0_pos.le)).intervalIntegrable_of_Icc p.l0_lt_l.le)]
    exact congr_arg₂ (· + ·)
      (intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le p.l0_pos.le] at hx; rw [hd2L x hx])
      (intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le p.l0_lt_l.le] at hx; rw [hd2R x hx])
  have hint_mass_split :
      (∫ x in (0 : ℝ)..p.l, p.rho * W x * φ x) =
        (∫ x in (0 : ℝ)..p.l0, p.rho * fL x * φ x) +
          (∫ x in p.l0..p.l, p.rho * fR x * φ x) := by
    have hc : ContinuousOn (fun x ↦ p.rho * W x * φ x) (Icc 0 p.l) :=
      (continuousOn_const.mul hW.continuousOn).mul hφ.continuousOn
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Icc_subset_Icc_right p.l0_lt_l.le)).intervalIntegrable_of_Icc p.l0_pos.le)
      ((hc.mono (Icc_subset_Icc_left p.l0_pos.le)).intervalIntegrable_of_Icc p.l0_lt_l.le)]
    exact congr_arg₂ (· + ·)
      (intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le p.l0_pos.le] at hx; rw [heqL hx])
      (intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le p.l0_lt_l.le] at hx; rw [heqR hx])
  have hibpL := intervalIntegral_smooth_second_deriv_ibp le_rfl p.l0_pos p.l0_lt_l.le
    (contDiff_leftBeamBasis μ A₁ B₁) hφ
  have hibpR := intervalIntegral_smooth_second_deriv_ibp p.l0_pos.le p.l0_lt_l le_rfl
    (contDiff_rightBeamBasis μ p.l A₂ B₂) hφ
  dsimp only at hibpL hibpR
  have hfL0'' : iteratedDeriv 2 fL 0 = 0 := by simp [fL, iteratedDeriv_two_leftBeamBasis]
  have hfRl'' : iteratedDeriv 2 fR p.l = 0 := by simp [fR, iteratedDeriv_two_rightBeamBasis]
  rw [hfL0'', hφ0, zero_mul, mul_zero, sub_zero, sub_zero] at hibpL
  rw [hfRl'', hφl, zero_mul, mul_zero, sub_zero, zero_sub] at hibpR
  have hibp_sum := congr_arg₂ (· + ·) hibpL hibpR
  change iteratedDeriv 2 fL p.l0 = iteratedDeriv 2 fR p.l0 at hm2
  change iteratedDeriv 3 fL p.l0 - iteratedDeriv 3 fR p.l0 =
    ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * W p.l0 at hjump
  have hrhs_ibp :
      (iteratedDeriv 2 fL p.l0 * φ₁ p.l0 - iteratedDeriv 3 fL p.l0 * φ p.l0) +
        -(iteratedDeriv 2 fR p.l0 * φ₁ p.l0 - iteratedDeriv 3 fR p.l0 * φ p.l0) =
      -(((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * W p.l0) * φ p.l0 := by
    calc (iteratedDeriv 2 fL p.l0 * φ₁ p.l0 - iteratedDeriv 3 fL p.l0 * φ p.l0) +
            -(iteratedDeriv 2 fR p.l0 * φ₁ p.l0 - iteratedDeriv 3 fR p.l0 * φ p.l0)
        = (iteratedDeriv 2 fL p.l0 - iteratedDeriv 2 fR p.l0) * φ₁ p.l0 -
            (iteratedDeriv 3 fL p.l0 - iteratedDeriv 3 fR p.l0) * φ p.l0 := by ring
      _ = -(((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * W p.l0) * φ p.l0 := by
            rw [hm2, hjump]; ring
  rw [hrhs_ibp] at hibp_sum
  have hmul_L : p.E * p.I *
      (∫ x in (0 : ℝ)..p.l0, (iteratedDeriv 2 fL x * φ₂ x - iteratedDeriv 4 fL x * φ x)) =
      (∫ x in (0 : ℝ)..p.l0, p.E * p.I * iteratedDeriv 2 fL x * φ₂ x) -
        ω ^ 2 * ∫ x in (0 : ℝ)..p.l0, p.rho * fL x * φ x := by
    have hi1 : IntervalIntegrable (fun x ↦ iteratedDeriv 2 fL x * φ₂ x) volume 0 p.l0 :=
      (((contDiff_leftBeamBasis μ A₁ B₁).continuous_iteratedDeriv 2 le_top).continuousOn.mul
        (hφ₂_cont.mono (Icc_subset_Icc_right p.l0_lt_l.le))).intervalIntegrable_of_Icc
        p.l0_pos.le
    have hi2 : IntervalIntegrable (fun x ↦ iteratedDeriv 4 fL x * φ x) volume 0 p.l0 :=
      (((contDiff_leftBeamBasis μ A₁ B₁).continuous_iteratedDeriv 4 le_top).continuousOn.mul
        (hφ.continuousOn.mono (Icc_subset_Icc_right p.l0_lt_l.le))).intervalIntegrable_of_Icc
        p.l0_pos.le
    rw [intervalIntegral.integral_sub hi1 hi2, mul_sub, ← intervalIntegral.integral_const_mul]
    refine congr_arg₂ (· - ·) (intervalIntegral.integral_congr fun x _ ↦ by ring) ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change p.E * p.I * (iteratedDeriv 4 (leftBeamBasis μ A₁ B₁) x * φ x) =
      ω ^ 2 * (p.rho * fL x * φ x)
    rw [iteratedDeriv_four_leftBeamBasis, hμ4]
    change p.E * p.I * (ω ^ 2 * (p.rho / (p.E * p.I)) * fL x * φ x) =
      ω ^ 2 * (p.rho * fL x * φ x)
    calc p.E * p.I * (ω ^ 2 * (p.rho / (p.E * p.I)) * fL x * φ x)
        = ω ^ 2 * (p.rho * ((p.E * p.I) / (p.E * p.I)) * fL x * φ x) := by ring
      _ = ω ^ 2 * (p.rho * fL x * φ x) := by rw [div_self hEI, mul_one]
  have hmul_R : p.E * p.I *
      (∫ x in p.l0..p.l, (iteratedDeriv 2 fR x * φ₂ x - iteratedDeriv 4 fR x * φ x)) =
      (∫ x in p.l0..p.l, p.E * p.I * iteratedDeriv 2 fR x * φ₂ x) -
        ω ^ 2 * ∫ x in p.l0..p.l, p.rho * fR x * φ x := by
    have hi1 : IntervalIntegrable (fun x ↦ iteratedDeriv 2 fR x * φ₂ x) volume p.l0 p.l :=
      (((contDiff_rightBeamBasis μ p.l A₂ B₂).continuous_iteratedDeriv 2 le_top).continuousOn.mul
        (hφ₂_cont.mono (Icc_subset_Icc_left p.l0_pos.le))).intervalIntegrable_of_Icc
        p.l0_lt_l.le
    have hi2 : IntervalIntegrable (fun x ↦ iteratedDeriv 4 fR x * φ x) volume p.l0 p.l :=
      (((contDiff_rightBeamBasis μ p.l A₂ B₂).continuous_iteratedDeriv 4 le_top).continuousOn.mul
        (hφ.continuousOn.mono (Icc_subset_Icc_left p.l0_pos.le))).intervalIntegrable_of_Icc
        p.l0_lt_l.le
    rw [intervalIntegral.integral_sub hi1 hi2, mul_sub, ← intervalIntegral.integral_const_mul]
    refine congr_arg₂ (· - ·) (intervalIntegral.integral_congr fun x _ ↦ by ring) ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change p.E * p.I * (iteratedDeriv 4 (rightBeamBasis μ p.l A₂ B₂) x * φ x) =
      ω ^ 2 * (p.rho * fR x * φ x)
    rw [iteratedDeriv_four_rightBeamBasis, hμ4]
    change p.E * p.I * (ω ^ 2 * (p.rho / (p.E * p.I)) * fR x * φ x) =
      ω ^ 2 * (p.rho * fR x * φ x)
    calc p.E * p.I * (ω ^ 2 * (p.rho / (p.E * p.I)) * fR x * φ x)
        = ω ^ 2 * (p.rho * ((p.E * p.I) / (p.E * p.I)) * fR x * φ x) := by ring
      _ = ω ^ 2 * (p.rho * fR x * φ x) := by rw [div_self hEI, mul_one]
  have hscaled := congr_arg (p.E * p.I * ·) hibp_sum
  rw [mul_add, hmul_L, hmul_R] at hscaled
  have hrhs_scaled : p.E * p.I * (-(((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * W p.l0) * φ p.l0) =
      -(p.kappa - ω ^ 2 * p.m) * W p.l0 * φ p.l0 := by
    calc p.E * p.I * (-(((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * W p.l0) * φ p.l0)
        = -(p.E * p.I * ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * W p.l0 * φ p.l0) := by ring
      _ = -(p.kappa - ω ^ 2 * p.m) * W p.l0 * φ p.l0 := by rw [mul_div_cancel₀ _ hEI]; ring
  rw [hrhs_scaled] at hscaled
  rw [tildeHInner_def, hint_stiff_split, hint_mass_split]
  linarith [hscaled]

/-! ### 3. Variational Equation of Motion and Separation of Variables -/

/-- Spatial virtual-work functional of the controlled Euler–Bernoulli beam with attached rigid-body
mass `m` and spring `kappa` at `l0`, pairing deflection `w(x, t)` and control inputs
`u = (u_0, u_1, …, u_k)` against a spatial virtual displacement `δw(x)` at time `t`. -/
def beamVirtualWork (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (u : Fin (k + 1) → ℝ → ℝ) (w : ℝ → ℝ → ℝ) (δw : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..p.l,
      (p.rho * iteratedDeriv 2 (fun s ↦ w x s) t * δw x +
        (p.E * p.I * iteratedDerivWithin 2 (fun y ↦ w y t) (Icc 0 p.l) x -
          ∑ i : Fin k, u i.succ t * ψ i x) *
          iteratedDerivWithin 2 δw (Icc 0 p.l) x)) +
    (p.m * iteratedDeriv 2 (fun s ↦ w p.l0 s) t + p.kappa * w p.l0 t - u 0 t) * δw p.l0

theorem beamVirtualWork_def (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (u : Fin (k + 1) → ℝ → ℝ) (w : ℝ → ℝ → ℝ) (δw : ℝ → ℝ) (t : ℝ) :
    beamVirtualWork p ψ u w δw t =
      (∫ x in (0 : ℝ)..p.l,
          (p.rho * iteratedDeriv 2 (fun s ↦ w x s) t * δw x +
            (p.E * p.I * iteratedDerivWithin 2 (fun y ↦ w y t) (Icc 0 p.l) x -
              ∑ i : Fin k, u i.succ t * ψ i x) *
              iteratedDerivWithin 2 δw (Icc 0 p.l) x)) +
        (p.m * iteratedDeriv 2 (fun s ↦ w p.l0 s) t + p.kappa * w p.l0 t - u 0 t) * δw p.l0 :=
  rfl

/-- Linearity of `beamVirtualWork` under scalar multiplication of the test variation `δw`. -/
theorem beamVirtualWork_smul_variation (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (u : Fin (k + 1) → ℝ → ℝ) (w : ℝ → ℝ → ℝ) (c : ℝ) (δw : ℝ → ℝ) (t : ℝ) :
    beamVirtualWork p ψ u w (fun x ↦ c * δw x) t = c * beamVirtualWork p ψ u w δw t := by
  rw [beamVirtualWork_def, beamVirtualWork_def]
  have hd2 : ∀ x : ℝ, iteratedDerivWithin 2 (fun y ↦ c * δw y) (Icc 0 p.l) x =
      c * iteratedDerivWithin 2 δw (Icc 0 p.l) x :=
    fun _ ↦ iteratedDerivWithin_const_smul_field c δw
  have hint :
      (∫ x in (0 : ℝ)..p.l,
        (p.rho * iteratedDeriv 2 (fun s ↦ w x s) t * (c * δw x) +
          (p.E * p.I * iteratedDerivWithin 2 (fun y ↦ w y t) (Icc 0 p.l) x -
            ∑ i : Fin k, u i.succ t * ψ i x) *
            iteratedDerivWithin 2 (fun y ↦ c * δw y) (Icc 0 p.l) x)) =
      c * ∫ x in (0 : ℝ)..p.l,
        (p.rho * iteratedDeriv 2 (fun s ↦ w x s) t * δw x +
          (p.E * p.I * iteratedDerivWithin 2 (fun y ↦ w y t) (Icc 0 p.l) x -
            ∑ i : Fin k, u i.succ t * ψ i x) *
            iteratedDerivWithin 2 δw (Icc 0 p.l) x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [hd2 x]; ring
  rw [hint]; ring

/-- Admissible spacetime variation `δw(x, t)` on `[0, l] × [0, τ]` for Hamilton's principle:
`δw ∈ C²([0, l] × [0, τ])` with `δw(x, 0) = δw(x, τ) = 0` and `δw(0, t) = δw(l, t) = 0`. -/
def IsAdmissibleBeamVariation (p : BeamParams) (τ : ℝ) (δw : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (uncurry δw) (Icc 0 p.l ×ˢ Icc 0 τ) ∧
    (∀ x ∈ Icc 0 p.l, δw x 0 = 0 ∧ δw x τ = 0) ∧
    (∀ t ∈ Icc 0 τ, δw 0 t = 0 ∧ δw p.l t = 0)

theorem isAdmissibleBeamVariation_def (p : BeamParams) (τ : ℝ) (δw : ℝ → ℝ → ℝ) :
    IsAdmissibleBeamVariation p τ δw =
      (ContDiffOn ℝ 2 (uncurry δw) (Icc 0 p.l ×ˢ Icc 0 τ) ∧
        (∀ x ∈ Icc 0 p.l, δw x 0 = 0 ∧ δw x τ = 0) ∧
        (∀ t ∈ Icc 0 τ, δw 0 t = 0 ∧ δw p.l t = 0)) := rfl

@[simp, grind =]
theorem isAdmissibleBeamVariation_iff {p : BeamParams} {τ : ℝ} {δw : ℝ → ℝ → ℝ} :
    IsAdmissibleBeamVariation p τ δw ↔
      ContDiffOn ℝ 2 (uncurry δw) (Icc 0 p.l ×ˢ Icc 0 τ) ∧
        (∀ x ∈ Icc 0 p.l, δw x 0 = 0 ∧ δw x τ = 0) ∧
        (∀ t ∈ Icc 0 τ, δw 0 t = 0 ∧ δw p.l t = 0) := Iff.rfl

/-- Any separated variation `δw(x, t) = χ(t) W(x)` with `χ ∈ C²(ℝ)`, `χ(0) = χ(τ) = 0`, and
`IsBeamEigenfunction p ω W` is an admissible `C²([0, l] × [0, τ])` spacetime variation. -/
theorem isAdmissibleBeamVariation_mul_eigenfunction (p : BeamParams) {τ ω : ℝ}
    {χ W : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ0 : χ 0 = 0) (hχτ : χ τ = 0)
    (hW : IsBeamEigenfunction p ω W) :
    IsAdmissibleBeamVariation p τ (fun x t ↦ χ t * W x) := by
  have hc_χ : ContDiffOn ℝ 2 (fun xt : ℝ × ℝ ↦ χ xt.2) (Icc 0 p.l ×ˢ Icc 0 τ) :=
    (hχ.comp contDiff_snd).contDiffOn
  have hc_W : ContDiffOn ℝ 2 (fun xt : ℝ × ℝ ↦ W xt.1) (Icc 0 p.l ×ˢ Icc 0 τ) :=
    hW.contDiffOn.comp contDiff_fst.contDiffOn fun _ hxt ↦ hxt.1
  refine ⟨hc_χ.mul hc_W, fun _ _ ↦ ⟨by simp [hχ0], by simp [hχτ]⟩,
    fun _ _ ↦ ⟨by simp [hW.2.1], by simp [hW.2.2.1]⟩⟩

/-- Every fixed-time slice `x ↦ δw x t` (`t ∈ [0, τ]`) of an admissible spacetime variation belongs
to `C²[0, l]` and vanishes at `0` and `l`. -/
theorem IsAdmissibleBeamVariation.slice {p : BeamParams} {τ : ℝ} {δw : ℝ → ℝ → ℝ}
    (hδw : IsAdmissibleBeamVariation p τ δw) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ContDiffOn ℝ 2 (fun x ↦ δw x t) (Icc 0 p.l) ∧ δw 0 t = 0 ∧ δw p.l t = 0 :=
  ⟨hδw.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx, ht⟩),
    hδw.2.2 t ht⟩

/-- Separation-of-variables identity in the homogeneous (`u = 0`) virtual-work functional: for
`w(x, t) = q(t) W(x)` with `IsBeamEigenfunction p ω W` (`ω > 0`) and any `C²[0, l]` variation `δw`
vanishing at `0` and `l`,
`beamVirtualWork p ψ 0 (fun x t ↦ q t * W x) δw t = (q̈(t) + ω² q(t)) ⟨W, δw⟩_{\tilde H}`. -/
theorem beamVirtualWork_mul_eigenfunction (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    {ω : ℝ} (hω : 0 < ω) {W : ℝ → ℝ} (hW : IsBeamEigenfunction p ω W)
    (q : ℝ → ℝ) {δw : ℝ → ℝ} (hδw : ContDiffOn ℝ 2 δw (Icc 0 p.l))
    (hδw0 : δw 0 = 0) (hδwl : δw p.l = 0) (t : ℝ) :
    beamVirtualWork p ψ 0 (fun x s ↦ q s * W x) δw t =
      (iteratedDeriv 2 q t + ω ^ 2 * q t) * tildeHInner p W δw := by
  have hU : UniqueDiffOn ℝ (Icc 0 p.l) := uniqueDiffOn_Icc p.l_pos
  have hd_t : ∀ x : ℝ, iteratedDeriv 2 (fun s ↦ q s * W x) t = iteratedDeriv 2 q t * W x :=
    fun x ↦ by
      rw [show (fun s ↦ q s * W x) = (W x) • q from funext fun s ↦ mul_comm (q s) (W x),
        iteratedDeriv_const_smul_field, smul_eq_mul, mul_comm]
  have hd_x : ∀ x : ℝ, iteratedDerivWithin 2 (fun y ↦ q t * W y) (Icc 0 p.l) x =
      q t * iteratedDerivWithin 2 W (Icc 0 p.l) x :=
    fun _ ↦ iteratedDerivWithin_const_smul_field (q t) W
  have hi1 : IntervalIntegrable
      (fun x ↦ iteratedDeriv 2 q t * (p.rho * W x * δw x)) volume 0 p.l :=
    (continuousOn_const.mul ((continuousOn_const.mul hW.continuousOn).mul hδw.continuousOn))
      |>.intervalIntegrable_of_Icc p.l_nonneg
  have hi2 : IntervalIntegrable
      (fun x ↦ q t * (p.E * p.I * iteratedDerivWithin 2 W (Icc 0 p.l) x *
        iteratedDerivWithin 2 δw (Icc 0 p.l) x)) volume 0 p.l :=
    (continuousOn_const.mul ((continuousOn_const.mul
      (hW.contDiffOn.continuousOn_iteratedDerivWithin le_rfl hU)).mul
      (hδw.continuousOn_iteratedDerivWithin le_rfl hU)))
      |>.intervalIntegrable_of_Icc p.l_nonneg
  rw [beamVirtualWork_def]
  have hint :
      (∫ x in (0 : ℝ)..p.l,
        (p.rho * iteratedDeriv 2 (fun s ↦ q s * W x) t * δw x +
          (p.E * p.I * iteratedDerivWithin 2 (fun y ↦ q t * W y) (Icc 0 p.l) x -
            ∑ i : Fin k, (0 : Fin (k + 1) → ℝ → ℝ) i.succ t * ψ i x) *
            iteratedDerivWithin 2 δw (Icc 0 p.l) x)) =
      iteratedDeriv 2 q t * (∫ x in (0 : ℝ)..p.l, p.rho * W x * δw x) +
        q t * ∫ x in (0 : ℝ)..p.l,
          p.E * p.I * iteratedDerivWithin 2 W (Icc 0 p.l) x *
            iteratedDerivWithin 2 δw (Icc 0 p.l) x := by
    have hcongr :
        (∫ x in (0 : ℝ)..p.l,
          (p.rho * iteratedDeriv 2 (fun s ↦ q s * W x) t * δw x +
            (p.E * p.I * iteratedDerivWithin 2 (fun y ↦ q t * W y) (Icc 0 p.l) x -
              ∑ i : Fin k, (0 : Fin (k + 1) → ℝ → ℝ) i.succ t * ψ i x) *
              iteratedDerivWithin 2 δw (Icc 0 p.l) x)) =
        ∫ x in (0 : ℝ)..p.l,
          (iteratedDeriv 2 q t * (p.rho * W x * δw x) +
            q t * (p.E * p.I * iteratedDerivWithin 2 W (Icc 0 p.l) x *
              iteratedDerivWithin 2 δw (Icc 0 p.l) x)) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [hd_t x, hd_x x]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]; ring
    rw [hcongr, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hint, hd_t p.l0]; simp only [Pi.zero_apply, sub_zero]
  have hweak := beamEigenfunction_weak_form p hω hW hδw hδw0 hδwl
  rw [tildeHInner_def] at hweak ⊢
  linarith [congr_arg (q t * ·) hweak]

/-- Separation of variables: if `W` solves `IsBeamEigenfunction p ω W` (`ω > 0`) and `q` solves
the harmonic oscillator equation `q̈(t) + ω² q(t) = 0`, then the standing wave
`w(x, t) = q(t) W(x)` satisfies the homogeneous variational equation of motion identically in `t`.
-/
theorem beamVirtualWork_harmonic_eigenfunction_eq_zero (p : BeamParams) {k : ℕ}
    (ψ : Fin k → ℝ → ℝ) {ω : ℝ} (hω : 0 < ω) {W q δw : ℝ → ℝ}
    (hW : IsBeamEigenfunction p ω W)
    (hq_ode : ∀ t : ℝ, iteratedDeriv 2 q t + ω ^ 2 * q t = 0)
    (hδw : ContDiffOn ℝ 2 δw (Icc 0 p.l)) (hδw0 : δw 0 = 0) (hδwl : δw p.l = 0) (t : ℝ) :
    beamVirtualWork p ψ 0 (fun x s ↦ q s * W x) δw t = 0 := by
  rw [beamVirtualWork_mul_eigenfunction p ψ hω hW q hδw hδw0 hδwl t, hq_ode t, zero_mul]

/-- Integrated spacetime form of separation of variables: any standing-wave solution
`w(x, t) = q(t) W(x)` with `IsBeamEigenfunction p ω W` (`ω > 0`) and `q̈ + ω² q = 0` has zero
spacetime virtual work on `[0, τ]` (`0 ≤ τ`) against every admissible spacetime variation `δw`. -/
theorem integral_beamVirtualWork_harmonic_eigenfunction_eq_zero (p : BeamParams) {k : ℕ}
    (ψ : Fin k → ℝ → ℝ) {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 ≤ τ) {W q : ℝ → ℝ}
    (hW : IsBeamEigenfunction p ω W)
    (hq_ode : ∀ t : ℝ, iteratedDeriv 2 q t + ω ^ 2 * q t = 0)
    {δw : ℝ → ℝ → ℝ} (hδw : IsAdmissibleBeamVariation p τ δw) :
    (∫ t in (0 : ℝ)..τ,
        beamVirtualWork p ψ 0 (fun x s ↦ q s * W x) (fun x ↦ δw x t) t) = 0 := by
  have hcongr :
      (∫ t in (0 : ℝ)..τ, beamVirtualWork p ψ 0 (fun x s ↦ q s * W x) (fun x ↦ δw x t) t) =
      ∫ _t in (0 : ℝ)..τ, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hτ] at ht
    obtain ⟨hc, h0, hl⟩ := hδw.slice ht
    exact beamVirtualWork_harmonic_eigenfunction_eq_zero p ψ hω hW hq_ode hc h0 hl t
  rw [hcongr, intervalIntegral.integral_zero]

/-! ### 4. Modal Span, Input/Output Coefficients, and Galerkin Projection -/

/-- Infinite-dimensional modal subspace $\mathcal{S} = \mathrm{span}\{W_0, W_1, \dots\}$ generated
by the canonical beam eigenfunctions `beamEigenmode p`. -/
def beamModalSpan (p : BeamParams) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (beamEigenmode p))

theorem beamModalSpan_def (p : BeamParams) :
    beamModalSpan p = Submodule.span ℝ (Set.range (beamEigenmode p)) := rfl

theorem beamEigenmode_mem_beamModalSpan (p : BeamParams) (j : ℕ) :
    beamEigenmode p j ∈ beamModalSpan p :=
  Submodule.subset_span ⟨j, rfl⟩

theorem normalizedBeamEigenmode_mem_beamModalSpan (p : BeamParams) (j : ℕ) :
    normalizedBeamEigenmode p j ∈ beamModalSpan p := by
  rw [normalizedBeamEigenmode_def]
  exact (beamModalSpan p).smul_mem _ (beamEigenmode_mem_beamModalSpan p j)

/-- The unit-normalized eigenfunctions `normalizedBeamEigenmode p` span the exact same linear
manifold `beamModalSpan p` as `beamEigenmode p`. -/
theorem span_normalizedBeamEigenmode_eq_beamModalSpan (p : BeamParams) :
    Submodule.span ℝ (Set.range (normalizedBeamEigenmode p)) = beamModalSpan p := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩; exact normalizedBeamEigenmode_mem_beamModalSpan p j
  · rintro _ ⟨j, rfl⟩
    have hpos := Real.sqrt_pos.mpr (isBeamEigenfunction_beamEigenmode p j).2.2
    have heq : beamEigenmode p j =
        Real.sqrt (tildeHNormSq p (beamEigenmode p j)) • normalizedBeamEigenmode p j := by
      ext x; simp [normalizedBeamEigenmode_apply, mul_inv_cancel_left₀ hpos.ne']
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Modal input coefficient $b_{ji}$ for mode family `W : ℕ → ℝ → ℝ` and piezoelectric actuator
shape functions `ψ : Fin k → ℝ → ℝ`:
$b_{j0} = W_j(l_0) / \|W_j\|_{\tilde H}^2$ and
$b_{j,m+1} = (\int_0^l \psi_m(x) W_j''(x)\,dx) / \|W_j\|_{\tilde H}^2$. -/
def beamInputCoeff (p : BeamParams) (W : ℕ → ℝ → ℝ) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (j : ℕ) (i : Fin (k + 1)) : ℝ :=
  Fin.cases (W j p.l0 / tildeHNormSq p (W j))
    (fun m ↦ (∫ x in (0 : ℝ)..p.l,
      ψ m x * iteratedDerivWithin 2 (W j) (Icc 0 p.l) x) / tildeHNormSq p (W j)) i

theorem beamInputCoeff_def (p : BeamParams) (W : ℕ → ℝ → ℝ) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (j : ℕ) (i : Fin (k + 1)) :
    beamInputCoeff p W ψ j i =
      Fin.cases (W j p.l0 / tildeHNormSq p (W j))
        (fun m ↦ (∫ x in (0 : ℝ)..p.l,
          ψ m x * iteratedDerivWithin 2 (W j) (Icc 0 p.l) x) / tildeHNormSq p (W j)) i := rfl

@[simp, grind =]
theorem beamInputCoeff_zero (p : BeamParams) (W : ℕ → ℝ → ℝ) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (j : ℕ) :
    beamInputCoeff p W ψ j 0 = W j p.l0 / tildeHNormSq p (W j) := rfl

@[simp, grind =]
theorem beamInputCoeff_succ (p : BeamParams) (W : ℕ → ℝ → ℝ) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (j : ℕ) (m : Fin k) :
    beamInputCoeff p W ψ j m.succ =
      (∫ x in (0 : ℝ)..p.l,
        ψ m x * iteratedDerivWithin 2 (W j) (Icc 0 p.l) x) / tildeHNormSq p (W j) := rfl

/-- Modal output coefficient $c_{sj}$ for mode family `W : ℕ → ℝ → ℝ` and curvature sensor
coordinates `sensorLoc : Fin r → ℝ`:
$c_{0,j} = W_j(l_0)$ and $c_{m+1,j} = W_j''(\mathrm{sensorLoc}(m))$. -/
def beamOutputCoeff (p : BeamParams) (W : ℕ → ℝ → ℝ) {r : ℕ} (sensorLoc : Fin r → ℝ)
    (s : Fin (r + 1)) (j : ℕ) : ℝ :=
  Fin.cases (W j p.l0)
    (fun m ↦ iteratedDerivWithin 2 (W j) (Icc 0 p.l) (sensorLoc m)) s

theorem beamOutputCoeff_def (p : BeamParams) (W : ℕ → ℝ → ℝ) {r : ℕ} (sensorLoc : Fin r → ℝ)
    (s : Fin (r + 1)) (j : ℕ) :
    beamOutputCoeff p W sensorLoc s j =
      Fin.cases (W j p.l0)
        (fun m ↦ iteratedDerivWithin 2 (W j) (Icc 0 p.l) (sensorLoc m)) s := rfl

@[simp, grind =]
theorem beamOutputCoeff_zero (p : BeamParams) (W : ℕ → ℝ → ℝ) {r : ℕ} (sensorLoc : Fin r → ℝ)
    (j : ℕ) :
    beamOutputCoeff p W sensorLoc 0 j = W j p.l0 := rfl

@[simp, grind =]
theorem beamOutputCoeff_succ (p : BeamParams) (W : ℕ → ℝ → ℝ) {r : ℕ} (sensorLoc : Fin r → ℝ)
    (m : Fin r) (j : ℕ) :
    beamOutputCoeff p W sensorLoc m.succ j =
      iteratedDerivWithin 2 (W j) (Icc 0 p.l) (sensorLoc m) := rfl

private lemma iteratedDeriv_two_finset_sum_mul (S : Finset ℕ) (q : ℕ → ℝ → ℝ)
    (W : ℕ → ℝ → ℝ) (hq : ∀ i ∈ S, ContDiff ℝ 2 (q i)) (x t : ℝ) :
    iteratedDeriv 2 (fun s ↦ ∑ i ∈ S, q i s * W i x) t =
      ∑ i ∈ S, iteratedDeriv 2 (q i) t * W i x := by
  classical
  induction S using Finset.induction_on with
  | empty => change iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) t = 0; simp
  | @insert a S' ha ih =>
    have hqa : ContDiff ℝ 2 (fun s ↦ q a s * W a x) :=
      (hq a (Finset.mem_insert_self a S')).mul contDiff_const
    have hqS : ContDiff ℝ 2 (fun s ↦ ∑ i ∈ S', q i s * W i x) :=
      ContDiff.sum fun i hi ↦ (hq i (Finset.mem_insert_of_mem hi)).mul contDiff_const
    have hsplit : (fun s ↦ ∑ i ∈ insert a S', q i s * W i x) =
        (fun s ↦ q a s * W a x) + (fun s ↦ ∑ i ∈ S', q i s * W i x) :=
      funext fun _ ↦ Finset.sum_insert ha
    have hsmul : iteratedDeriv 2 (fun s ↦ q a s * W a x) t = iteratedDeriv 2 (q a) t * W a x := by
      rw [show (fun s ↦ q a s * W a x) = (W a x) • q a from funext fun s ↦ mul_comm (q a s) (W a x),
        iteratedDeriv_const_smul_field, smul_eq_mul, mul_comm]
    rw [hsplit, iteratedDeriv_add hqa.contDiffAt hqS.contDiffAt, hsmul,
      ih (fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma iteratedDerivWithin_two_finset_sum_mul (p : BeamParams) (S : Finset ℕ)
    (q : ℕ → ℝ → ℝ) (W : ℕ → ℝ → ℝ) (hW : ∀ i ∈ S, ContDiffOn ℝ 2 (W i) (Icc 0 p.l))
    {x : ℝ} (hx : x ∈ Icc 0 p.l) (t : ℝ) :
    iteratedDerivWithin 2 (fun y ↦ ∑ i ∈ S, q i t * W i y) (Icc 0 p.l) x =
      ∑ i ∈ S, q i t * iteratedDerivWithin 2 (W i) (Icc 0 p.l) x := by
  classical
  have hU : UniqueDiffOn ℝ (Icc 0 p.l) := uniqueDiffOn_Icc p.l_pos
  induction S using Finset.induction_on with
  | empty => change iteratedDerivWithin 2 (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 p.l) x = 0; simp
  | @insert a S' ha ih =>
    have hWa : ContDiffOn ℝ 2 (fun y ↦ q a t * W a y) (Icc 0 p.l) :=
      contDiffOn_const.mul (hW a (Finset.mem_insert_self a S'))
    have hWS : ContDiffOn ℝ 2 (fun y ↦ ∑ i ∈ S', q i t * W i y) (Icc 0 p.l) :=
      ContDiffOn.sum fun i hi ↦ contDiffOn_const.mul (hW i (Finset.mem_insert_of_mem hi))
    have hsplit : (fun y ↦ ∑ i ∈ insert a S', q i t * W i y) =
        (fun y ↦ q a t * W a y) + (fun y ↦ ∑ i ∈ S', q i t * W i y) :=
      funext fun _ ↦ Finset.sum_insert ha
    have hsmul : iteratedDerivWithin 2 (fun y ↦ q a t * W a y) (Icc 0 p.l) x =
        q a t * iteratedDerivWithin 2 (W a) (Icc 0 p.l) x :=
      iteratedDerivWithin_const_smul_field (q a t) (W a)
    rw [hsplit, iteratedDerivWithin_add hx hU (hWa x hx) (hWS x hx), hsmul,
      ih (fun i hi ↦ hW i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Exact modal Galerkin virtual-work identity for any eigenfunction sequence `W` associated with
`beamEigenfreq p`: for `w(x, t) = ∑_{i ∈ S} q_i(t) W_i(x)` and `j ∈ S` with
`tildeHNormSq p (W j) ≠ 0`, pairing `beamVirtualWork` against `W_j` isolates the `j`-th forced
modal ODE scaled by `tildeHNormSq p (W j)`. -/
theorem beamVirtualWork_modal_sum_eq (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (hψ : ∀ m : Fin k, ContinuousOn (ψ m) (Icc 0 p.l))
    (u : Fin (k + 1) → ℝ → ℝ) {W : ℕ → ℝ → ℝ}
    (hW : ∀ i : ℕ, IsBeamEigenfunction p (beamEigenfreq p i) (W i))
    (S : Finset ℕ) (q : ℕ → ℝ → ℝ) (hq : ∀ i ∈ S, ContDiff ℝ 2 (q i))
    {j : ℕ} (hj : j ∈ S) (hWj_norm : tildeHNormSq p (W j) ≠ 0) (t : ℝ) :
    beamVirtualWork p ψ u (fun x s ↦ ∑ i ∈ S, q i s * W i x) (W j) t =
      tildeHNormSq p (W j) *
        (iteratedDeriv 2 (q j) t + (beamEigenfreq p j) ^ 2 * q j t -
          (beamInputCoeff p W ψ j 0 * u 0 t +
            ∑ m : Fin k, beamInputCoeff p W ψ j m.succ * u m.succ t)) := by
  have hU : UniqueDiffOn ℝ (Icc 0 p.l) := uniqueDiffOn_Icc p.l_pos
  have hW_cont : ∀ i : ℕ, ContinuousOn (W i) (Icc 0 p.l) := fun i ↦ (hW i).continuousOn
  have hW''_cont : ∀ i : ℕ, ContinuousOn (iteratedDerivWithin 2 (W i) (Icc 0 p.l)) (Icc 0 p.l) :=
    fun i ↦ (hW i).contDiffOn.continuousOn_iteratedDerivWithin le_rfl hU
  let modalTerm : ℕ → ℝ → ℝ := fun i x ↦
    iteratedDeriv 2 (q i) t * (p.rho * W i x * W j x) +
      q i t * (p.E * p.I * iteratedDerivWithin 2 (W i) (Icc 0 p.l) x *
        iteratedDerivWithin 2 (W j) (Icc 0 p.l) x)
  let actTerm : Fin k → ℝ → ℝ := fun m x ↦
    u m.succ t * (ψ m x * iteratedDerivWithin 2 (W j) (Icc 0 p.l) x)
  have hmodal_int : ∀ i ∈ S, IntervalIntegrable (modalTerm i) volume 0 p.l := fun i _ ↦
    ((continuousOn_const.mul ((continuousOn_const.mul (hW_cont i)).mul (hW_cont j))).add
      (continuousOn_const.mul ((continuousOn_const.mul (hW''_cont i)).mul (hW''_cont j))))
      |>.intervalIntegrable_of_Icc p.l_nonneg
  have hact_int : ∀ m : Fin k, IntervalIntegrable (actTerm m) volume 0 p.l := fun m ↦
    (continuousOn_const.mul ((hψ m).mul (hW''_cont j))).intervalIntegrable_of_Icc p.l_nonneg
  have hsum_modal_int : IntervalIntegrable (fun x ↦ ∑ i ∈ S, modalTerm i x) volume 0 p.l := by
    convert IntervalIntegrable.sum S hmodal_int using 1
    ext x; simp
  have hsum_act_int : IntervalIntegrable (fun x ↦ ∑ m : Fin k, actTerm m x) volume 0 p.l := by
    convert IntervalIntegrable.sum Finset.univ (fun m _ ↦ hact_int m) using 1
    ext x; simp
  rw [beamVirtualWork_def]
  have hint_eq :
      (∫ x in (0 : ℝ)..p.l,
        (p.rho * iteratedDeriv 2 (fun s ↦ ∑ i ∈ S, q i s * W i x) t * W j x +
          (p.E * p.I * iteratedDerivWithin 2 (fun y ↦ ∑ i ∈ S, q i t * W i y) (Icc 0 p.l) x -
            ∑ m : Fin k, u m.succ t * ψ m x) *
            iteratedDerivWithin 2 (W j) (Icc 0 p.l) x)) =
      (∑ i ∈ S, ∫ x in (0 : ℝ)..p.l, modalTerm i x) -
        ∑ m : Fin k, u m.succ t *
          ∫ x in (0 : ℝ)..p.l, ψ m x * iteratedDerivWithin 2 (W j) (Icc 0 p.l) x := by
    have hcongr :
        (∫ x in (0 : ℝ)..p.l,
          (p.rho * iteratedDeriv 2 (fun s ↦ ∑ i ∈ S, q i s * W i x) t * W j x +
            (p.E * p.I * iteratedDerivWithin 2 (fun y ↦ ∑ i ∈ S, q i t * W i y) (Icc 0 p.l) x -
              ∑ m : Fin k, u m.succ t * ψ m x) *
              iteratedDerivWithin 2 (W j) (Icc 0 p.l) x)) =
        ∫ x in (0 : ℝ)..p.l, ((∑ i ∈ S, modalTerm i x) - ∑ m : Fin k, actTerm m x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le p.l_nonneg] at hx
      rw [iteratedDeriv_two_finset_sum_mul S q W hq x t,
        iteratedDerivWithin_two_finset_sum_mul p S q W (fun i _ ↦ (hW i).contDiffOn) hx t]
      dsimp only [modalTerm, actTerm]
      rw [Finset.mul_sum, Finset.sum_mul, sub_mul, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_mul, ← add_sub_assoc, ← Finset.sum_add_distrib]
      exact congr_arg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
        (Finset.sum_congr rfl fun m _ ↦ by ring)
    rw [hcongr, intervalIntegral.integral_sub hsum_modal_int hsum_act_int,
      intervalIntegral.integral_finsetSum hmodal_int,
      intervalIntegral.integral_finsetSum (fun m _ ↦ hact_int m)]
    exact congr_arg _ (Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _)
  rw [hint_eq, iteratedDeriv_two_finset_sum_mul S q W hq p.l0 t]
  have hmodal_eval : ∀ i ∈ S,
      (∫ x in (0 : ℝ)..p.l, modalTerm i x) +
        (iteratedDeriv 2 (q i) t * (p.m * W i p.l0 * W j p.l0) +
          q i t * (p.kappa * W i p.l0 * W j p.l0)) =
      (iteratedDeriv 2 (q i) t + (beamEigenfreq p i) ^ 2 * q i t) * tildeHInner p (W i) (W j) := by
    intro i _
    have hi1 : IntervalIntegrable
        (fun x ↦ iteratedDeriv 2 (q i) t * (p.rho * W i x * W j x)) volume 0 p.l :=
      (continuousOn_const.mul ((continuousOn_const.mul (hW_cont i)).mul (hW_cont j)))
        |>.intervalIntegrable_of_Icc p.l_nonneg
    have hi2 : IntervalIntegrable
        (fun x ↦ q i t * (p.E * p.I * iteratedDerivWithin 2 (W i) (Icc 0 p.l) x *
          iteratedDerivWithin 2 (W j) (Icc 0 p.l) x)) volume 0 p.l :=
      (continuousOn_const.mul ((continuousOn_const.mul (hW''_cont i)).mul (hW''_cont j)))
        |>.intervalIntegrable_of_Icc p.l_nonneg
    dsimp only [modalTerm]
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hweak := beamEigenfunction_weak_form p (beamEigenfreq_pos p i) (hW i)
      (hW j).contDiffOn (hW j).2.1 (hW j).2.2.1
    rw [tildeHInner_def] at hweak ⊢
    linarith [congr_arg (q i t * ·) hweak]
  have hl0_expand :
      (p.m * (∑ i ∈ S, iteratedDeriv 2 (q i) t * W i p.l0) +
        p.kappa * (∑ i ∈ S, q i t * W i p.l0) - u 0 t) * W j p.l0 =
      (∑ i ∈ S, (iteratedDeriv 2 (q i) t * (p.m * W i p.l0 * W j p.l0) +
        q i t * (p.kappa * W i p.l0 * W j p.l0))) - u 0 t * W j p.l0 := by
    rw [sub_mul, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact congr_arg (· - u 0 t * W j p.l0) (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [hl0_expand]
  have hcombine_S :
      (∑ i ∈ S, ∫ x in (0 : ℝ)..p.l, modalTerm i x) +
        (∑ i ∈ S, (iteratedDeriv 2 (q i) t * (p.m * W i p.l0 * W j p.l0) +
          q i t * (p.kappa * W i p.l0 * W j p.l0))) =
      tildeHNormSq p (W j) * (iteratedDeriv 2 (q j) t + (beamEigenfreq p j) ^ 2 * q j t) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hmodal_eval, Finset.sum_eq_single j]
    · rw [← tildeHNormSq_def]; ring
    · intro i _ hij
      rw [tildeHInner_eq_zero_of_ne p (beamEigenfreq_pos p i) (beamEigenfreq_pos p j)
        ((strictMono_beamEigenfreq p).injective.ne hij) (hW i) (hW j), mul_zero]
    · exact fun hnot ↦ False.elim (hnot hj)
  have hu0_eq : u 0 t * W j p.l0 = tildeHNormSq p (W j) * (beamInputCoeff p W ψ j 0 * u 0 t) := by
    rw [beamInputCoeff_zero]; field_simp [hWj_norm]
  have hum_eq :
      (∑ m : Fin k, u m.succ t *
        ∫ x in (0 : ℝ)..p.l, ψ m x * iteratedDerivWithin 2 (W j) (Icc 0 p.l) x) =
      tildeHNormSq p (W j) * ∑ m : Fin k, beamInputCoeff p W ψ j m.succ * u m.succ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [beamInputCoeff_succ]; field_simp [hWj_norm]
  linarith [hcombine_S, hu0_eq, hum_eq]

/-- Modal Galerkin virtual-work identity specialized to the canonical eigenmodes `beamEigenmode p`.
-/
theorem beamVirtualWork_modal_sum_beamEigenmode_eq (p : BeamParams) {k : ℕ}
    (ψ : Fin k → ℝ → ℝ) (hψ : ∀ m : Fin k, ContinuousOn (ψ m) (Icc 0 p.l))
    (u : Fin (k + 1) → ℝ → ℝ) (S : Finset ℕ) (q : ℕ → ℝ → ℝ)
    (hq : ∀ i ∈ S, ContDiff ℝ 2 (q i)) {j : ℕ} (hj : j ∈ S) (t : ℝ) :
    beamVirtualWork p ψ u (fun x s ↦ ∑ i ∈ S, q i s * beamEigenmode p i x)
        (beamEigenmode p j) t =
      tildeHNormSq p (beamEigenmode p j) *
        (iteratedDeriv 2 (q j) t + (beamEigenfreq p j) ^ 2 * q j t -
          (beamInputCoeff p (beamEigenmode p) ψ j 0 * u 0 t +
            ∑ m : Fin k, beamInputCoeff p (beamEigenmode p) ψ j m.succ * u m.succ t)) :=
  beamVirtualWork_modal_sum_eq p ψ hψ u (fun i ↦ (isBeamEigenfunction_beamEigenmode p i).1)
    S q hq hj (isBeamEigenfunction_beamEigenmode p j).2.2.ne' t

/-- Modal Galerkin virtual-work identity specialized to `normalizedBeamEigenmode p`, where
`tildeHNormSq p (normalizedBeamEigenmode p j) = 1`. -/
theorem beamVirtualWork_modal_sum_normalizedBeamEigenmode_eq (p : BeamParams) {k : ℕ}
    (ψ : Fin k → ℝ → ℝ) (hψ : ∀ m : Fin k, ContinuousOn (ψ m) (Icc 0 p.l))
    (u : Fin (k + 1) → ℝ → ℝ) (S : Finset ℕ) (q : ℕ → ℝ → ℝ)
    (hq : ∀ i ∈ S, ContDiff ℝ 2 (q i)) {j : ℕ} (hj : j ∈ S) (t : ℝ) :
    beamVirtualWork p ψ u (fun x s ↦ ∑ i ∈ S, q i s * normalizedBeamEigenmode p i x)
        (normalizedBeamEigenmode p j) t =
      iteratedDeriv 2 (q j) t + (beamEigenfreq p j) ^ 2 * q j t -
        (beamInputCoeff p (normalizedBeamEigenmode p) ψ j 0 * u 0 t +
          ∑ m : Fin k, beamInputCoeff p (normalizedBeamEigenmode p) ψ j m.succ * u m.succ t) := by
  have h := beamVirtualWork_modal_sum_eq p ψ hψ u
    (isBeamEigenfunction_normalizedBeamEigenmode p) S q hq hj
    (by rw [tildeHNormSq_normalizedBeamEigenmode]; exact one_ne_zero) t
  rwa [tildeHNormSq_normalizedBeamEigenmode, one_mul] at h

/-- Spatial Galerkin projection equivalence: for `w(x, t) = ∑_{i ∈ S} q_i(t) W_i(x)` and `j ∈ S`
with `tildeHNormSq p (W j) ≠ 0`, `beamVirtualWork` against `W_j` vanishes at time `t` if and only
if `q_j` satisfies the forced modal differential equation at time `t`. -/
theorem beamVirtualWork_modal_eq_zero_iff_ode (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (hψ : ∀ m : Fin k, ContinuousOn (ψ m) (Icc 0 p.l))
    (u : Fin (k + 1) → ℝ → ℝ) {W : ℕ → ℝ → ℝ}
    (hW : ∀ i : ℕ, IsBeamEigenfunction p (beamEigenfreq p i) (W i))
    (S : Finset ℕ) (q : ℕ → ℝ → ℝ) (hq : ∀ i ∈ S, ContDiff ℝ 2 (q i))
    {j : ℕ} (hj : j ∈ S) (hWj_norm : tildeHNormSq p (W j) ≠ 0) (t : ℝ) :
    beamVirtualWork p ψ u (fun x s ↦ ∑ i ∈ S, q i s * W i x) (W j) t = 0 ↔
      iteratedDeriv 2 (q j) t + (beamEigenfreq p j) ^ 2 * q j t =
        beamInputCoeff p W ψ j 0 * u 0 t +
          ∑ m : Fin k, beamInputCoeff p W ψ j m.succ * u m.succ t := by
  rw [beamVirtualWork_modal_sum_eq p ψ hψ u hW S q hq hj hWj_norm t,
    mul_eq_zero, or_iff_right hWj_norm, sub_eq_zero]

/-! #### Piecewise Cubic $C^2$ Bump and Spacetime Galerkin Projection -/

private def cubicBump (a b t : ℝ) : ℝ :=
  if t ≤ a then 0 else if t ≤ b then (t - a) ^ 3 * (b - t) ^ 3 else 0

private lemma contDiff_two_cubicBump {a b : ℝ} (hab : a < b) :
    ContDiff ℝ 2 (cubicBump a b) := by
  let P : ℝ → ℝ := fun t ↦ (t - a) ^ 3 * (b - t) ^ 3
  have hP_top : ContDiff ℝ ⊤ P :=
    ((contDiff_id.sub contDiff_const).pow 3).mul ((contDiff_const.sub contDiff_id).pow 3)
  have hdP : ∀ t : ℝ, HasDerivAt P
      (3 * (t - a) ^ 2 * (b - t) ^ 3 - 3 * (t - a) ^ 3 * (b - t) ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ (s - a) ^ 3) (3 * (t - a) ^ 2) t :=
      (((hasDerivAt_id t).sub_const a).pow 3).congr_deriv (by simp only [id_eq]; ring)
    have h2 : HasDerivAt (fun s ↦ (b - s) ^ 3) (-3 * (b - t) ^ 2) t :=
      (((hasDerivAt_id t).const_sub b).pow 3).congr_deriv (by simp only [id_eq]; ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hderivP : deriv P = fun t ↦ 3 * (t - a) ^ 2 * (b - t) ^ 3 - 3 * (t - a) ^ 3 * (b - t) ^ 2 :=
    funext fun t ↦ (hdP t).deriv
  have hd2P : ∀ t : ℝ, HasDerivAt (deriv P)
      (6 * (t - a) * (b - t) ^ 3 - 18 * (t - a) ^ 2 * (b - t) ^ 2 +
        6 * (t - a) ^ 3 * (b - t)) t := fun t ↦ by
    rw [hderivP]
    have ha2 : HasDerivAt (fun s ↦ (s - a) ^ 2) (2 * (t - a)) t :=
      (((hasDerivAt_id t).sub_const a).pow 2).congr_deriv (by simp only [id_eq]; ring)
    have ha3 : HasDerivAt (fun s ↦ (s - a) ^ 3) (3 * (t - a) ^ 2) t :=
      (((hasDerivAt_id t).sub_const a).pow 3).congr_deriv (by simp only [id_eq]; ring)
    have hb2 : HasDerivAt (fun s ↦ (b - s) ^ 2) (-2 * (b - t)) t :=
      (((hasDerivAt_id t).const_sub b).pow 2).congr_deriv (by simp only [id_eq]; ring)
    have hb3 : HasDerivAt (fun s ↦ (b - s) ^ 3) (-3 * (b - t) ^ 2) t :=
      (((hasDerivAt_id t).const_sub b).pow 3).congr_deriv (by simp only [id_eq]; ring)
    exact (((ha2.const_mul 3).mul hb3).sub ((ha3.const_mul 3).mul hb2)).congr_deriv (by ring)
  have hiter2P : ∀ t : ℝ, iteratedDeriv 2 P t =
      6 * (t - a) * (b - t) ^ 3 - 18 * (t - a) ^ 2 * (b - t) ^ 2 + 6 * (t - a) ^ 3 * (b - t) :=
    fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd2P t).deriv
  let χ₁ : ℝ → ℝ := fun t ↦ if t ≤ b then P t else 0
  have hχ₁ : ContDiff ℝ 2 χ₁ := by
    refine contDiff_two_if_le (hP_top.of_le le_top) contDiff_const ?_ ?_ ?_
    · simp [P]
    · rw [hderivP]; simp
    · rw [hiter2P b]; simp
  have hev_a : χ₁ =ᶠ[𝓝 a] P := by
    filter_upwards [Iio_mem_nhds hab] with t ht; simp [χ₁, ht.le]
  refine contDiff_two_if_le contDiff_const hχ₁ ?_ ?_ ?_
  · simp [hab.le]
  · rw [deriv_const, hev_a.deriv_eq, hderivP]; simp
  · rw [hev_a.iteratedDeriv_eq 2, hiter2P a]; simp

private lemma cubicBump_eq_zero_of_le {a b t : ℝ} (ht : t ≤ a) : cubicBump a b t = 0 := by
  simp [cubicBump, ht]

private lemma cubicBump_eq_zero_of_ge {a b t : ℝ} (ht : b ≤ t) : cubicBump a b t = 0 := by
  dsimp only [cubicBump]
  split_ifs with h1 h2
  · rfl
  · obtain rfl := le_antisymm h2 ht; simp
  · rfl

private lemma cubicBump_pos_of_mem_Ioo {a b t : ℝ} (ht : t ∈ Ioo a b) : 0 < cubicBump a b t := by
  dsimp only [cubicBump]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr ht.1) h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht.2.le))]
  exact mul_pos (pow_pos (sub_pos.mpr ht.1) 3) (pow_pos (sub_pos.mpr ht.2) 3)

private lemma cubicBump_nonneg {a b t : ℝ} : 0 ≤ cubicBump a b t := by
  rcases le_or_gt t a with hta | hta
  · rw [cubicBump_eq_zero_of_le hta]
  · rcases lt_or_ge t b with htb | htb
    · exact (cubicBump_pos_of_mem_Ioo ⟨hta, htb⟩).le
    · rw [cubicBump_eq_zero_of_ge htb]

private lemma tsupport_cubicBump_subset_Icc {a b : ℝ} : tsupport (cubicBump a b) ⊆ Icc a b := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at ht
  by_contra hnot
  rcases not_and_or.mp hnot with ha | hb
  · exact ht (cubicBump_eq_zero_of_le (le_of_not_ge ha))
  · exact ht (cubicBump_eq_zero_of_ge (le_of_not_ge hb))

private lemma eqOn_zero_of_integral_mul_contDiff_two_eq_zero {τ : ℝ} (hτ : 0 < τ)
    {R : ℝ → ℝ} (hR : ContinuousOn R (Icc 0 τ))
    (horth : ∀ χ : ℝ → ℝ, ContDiff ℝ 2 χ → χ 0 = 0 → χ τ = 0 →
      (∫ t in (0 : ℝ)..τ, χ t * R t) = 0) :
    EqOn R 0 (Icc 0 τ) := by
  have hIoo : EqOn R 0 (Ioo 0 τ) := by
    intro t₀ ht₀
    change R t₀ = 0
    by_contra hne
    let G : ℝ → ℝ := fun t ↦ R t₀ * R t
    have hG_cont : ContinuousOn G (Icc 0 τ) := continuousOn_const.mul hR
    have hG_pos₀ : 0 < G t₀ := mul_self_pos.mpr hne
    have hopen : {t : ℝ | 0 < G t} ∈ 𝓝 t₀ :=
      (hG_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)).preimage_mem_nhds (Ioi_mem_nhds hG_pos₀)
    obtain ⟨m, M, ⟨hm, hM⟩, hsub_pos⟩ := mem_nhds_iff_exists_Ioo_subset.mp hopen
    let d₁ := min t₀ (τ - t₀)
    let d₂ := min (t₀ - m) (M - t₀)
    let δ : ℝ := min d₁ d₂ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
      (lt_min (sub_pos.mpr hm) (sub_pos.mpr hM)))
    have hd_t₀ : 2 * δ ≤ t₀ := by
      have := (min_le_left d₁ d₂).trans (min_le_left t₀ (τ - t₀)); dsimp only [δ]; linarith
    have hd_τ : 2 * δ ≤ τ - t₀ := by
      have := (min_le_left d₁ d₂).trans (min_le_right t₀ (τ - t₀)); dsimp only [δ]; linarith
    have hd_m : 2 * δ ≤ t₀ - m := by
      have := (min_le_right d₁ d₂).trans (min_le_left (t₀ - m) (M - t₀)); dsimp only [δ]; linarith
    have hd_M : 2 * δ ≤ M - t₀ := by
      have := (min_le_right d₁ d₂).trans (min_le_right (t₀ - m) (M - t₀)); dsimp only [δ]; linarith
    let a := t₀ - δ; let b := t₀ + δ
    have hab : a < b := by dsimp only [a, b]; linarith
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hb_lt : b < τ := by dsimp only [b]; linarith
    have hχ_cd : ContDiff ℝ 2 (cubicBump a b) := contDiff_two_cubicBump hab
    have hnonneg : ∀ t ∈ Icc 0 τ, 0 ≤ cubicBump a b t * G t := fun t _ ↦ by
      rcases le_or_gt t a with hta | hta
      · rw [cubicBump_eq_zero_of_le hta, zero_mul]
      · rcases lt_or_ge t b with htb | htb
        · exact mul_nonneg cubicBump_nonneg
            (hsub_pos ⟨by dsimp only [a] at hta; linarith, by dsimp only [b] at htb; linarith⟩).le
        · rw [cubicBump_eq_zero_of_ge htb, zero_mul]
    have ht₀_ab : t₀ ∈ Ioo a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
    have hpos_int : 0 < ∫ t in (0 : ℝ)..τ, cubicBump a b t * G t :=
      intervalIntegral.integral_pos hτ (hχ_cd.continuous.continuousOn.mul hG_cont)
        (fun t ht ↦ hnonneg t (Ioc_subset_Icc_self ht))
        ⟨t₀, Ioo_subset_Icc_self ht₀, mul_pos (cubicBump_pos_of_mem_Ioo ht₀_ab) hG_pos₀⟩
    have hzero_int : (∫ t in (0 : ℝ)..τ, cubicBump a b t * G t) = 0 := by
      have hfac : (∫ t in (0 : ℝ)..τ, cubicBump a b t * G t) =
          R t₀ * ∫ t in (0 : ℝ)..τ, cubicBump a b t * R t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [G]; ring
      rw [hfac, horth (cubicBump a b) hχ_cd (cubicBump_eq_zero_of_le ha_pos.le)
        (cubicBump_eq_zero_of_ge hb_lt.le), mul_zero]
    exact hpos_int.ne' hzero_int
  exact EqOn.of_subset_closure hIoo hR continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hτ.ne])

/-- Spacetime Galerkin projection: if the integrated virtual work on `[0, τ]` (`τ > 0`) vanishes
for all separated spacetime test variations `(x, t) ↦ χ(t) W_j(x)` with `χ ∈ C²(ℝ)` and
`χ(0) = χ(τ) = 0`, then the `j`-th modal differential equation holds at every `t ∈ [0, τ]`. -/
theorem spacetime_beamVirtualWork_modal_ode (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (hψ : ∀ m : Fin k, ContinuousOn (ψ m) (Icc 0 p.l))
    {τ : ℝ} (hτ : 0 < τ) (u : Fin (k + 1) → ℝ → ℝ)
    (hu : ∀ i : Fin (k + 1), ContinuousOn (u i) (Icc 0 τ))
    {W : ℕ → ℝ → ℝ} (hW : ∀ i : ℕ, IsBeamEigenfunction p (beamEigenfreq p i) (W i))
    (S : Finset ℕ) (q : ℕ → ℝ → ℝ) (hq : ∀ i ∈ S, ContDiff ℝ 2 (q i))
    {j : ℕ} (hj : j ∈ S) (hWj_norm : tildeHNormSq p (W j) ≠ 0)
    (hvar : ∀ χ : ℝ → ℝ, ContDiff ℝ 2 χ → χ 0 = 0 → χ τ = 0 →
      (∫ t in (0 : ℝ)..τ,
        beamVirtualWork p ψ u (fun x s ↦ ∑ i ∈ S, q i s * W i x)
          (fun x ↦ χ t * W j x) t) = 0) :
    ∀ t ∈ Icc 0 τ,
      iteratedDeriv 2 (q j) t + (beamEigenfreq p j) ^ 2 * q j t =
        beamInputCoeff p W ψ j 0 * u 0 t +
          ∑ m : Fin k, beamInputCoeff p W ψ j m.succ * u m.succ t := by
  let R : ℝ → ℝ := fun t ↦
    iteratedDeriv 2 (q j) t + (beamEigenfreq p j) ^ 2 * q j t -
      (beamInputCoeff p W ψ j 0 * u 0 t +
        ∑ m : Fin k, beamInputCoeff p W ψ j m.succ * u m.succ t)
  have hqj : ContDiff ℝ 2 (q j) := hq j hj
  have hR_cont : ContinuousOn R (Icc 0 τ) :=
    (((hqj.continuous_iteratedDeriv 2 le_rfl).continuousOn).add
      (continuousOn_const.mul hqj.continuous.continuousOn)).sub
      ((continuousOn_const.mul (hu 0)).add
        (continuousOn_sum Finset.univ fun m _ ↦ continuousOn_const.mul (hu m.succ)))
  have horth : ∀ χ : ℝ → ℝ, ContDiff ℝ 2 χ → χ 0 = 0 → χ τ = 0 →
      (∫ t in (0 : ℝ)..τ, χ t * R t) = 0 := fun χ hχ hχ0 hχτ ↦ by
    have hv := hvar χ hχ hχ0 hχτ
    have hrewrite :
        (∫ t in (0 : ℝ)..τ,
          beamVirtualWork p ψ u (fun x s ↦ ∑ i ∈ S, q i s * W i x) (fun x ↦ χ t * W j x) t) =
        tildeHNormSq p (W j) * ∫ t in (0 : ℝ)..τ, χ t * R t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [beamVirtualWork_smul_variation,
        beamVirtualWork_modal_sum_eq p ψ hψ u hW S q hq hj hWj_norm t]
      dsimp only [R]; ring
    rw [hrewrite] at hv
    exact (mul_eq_zero.mp hv).resolve_left hWj_norm
  exact fun _ ht ↦
    sub_eq_zero.mp (eqOn_zero_of_integral_mul_contDiff_two_eq_zero hτ hR_cont horth ht)

/-- Full Hamilton-principle spacetime projection: if the integrated virtual work on `[0, τ]`
(`τ > 0`) vanishes for every admissible `C²([0, l] × [0, τ])` variation `δw` satisfying
`IsAdmissibleBeamVariation p τ δw`, then every mode `j ∈ S` satisfies the forced modal ODE on
`[0, τ]`. -/
theorem spacetime_admissible_variation_modal_ode (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (hψ : ∀ m : Fin k, ContinuousOn (ψ m) (Icc 0 p.l))
    {τ : ℝ} (hτ : 0 < τ) (u : Fin (k + 1) → ℝ → ℝ)
    (hu : ∀ i : Fin (k + 1), ContinuousOn (u i) (Icc 0 τ))
    {W : ℕ → ℝ → ℝ} (hW : ∀ i : ℕ, IsBeamEigenfunction p (beamEigenfreq p i) (W i))
    (S : Finset ℕ) (q : ℕ → ℝ → ℝ) (hq : ∀ i ∈ S, ContDiff ℝ 2 (q i))
    (hVF : ∀ δw : ℝ → ℝ → ℝ, IsAdmissibleBeamVariation p τ δw →
      (∫ t in (0 : ℝ)..τ,
        beamVirtualWork p ψ u (fun x s ↦ ∑ i ∈ S, q i s * W i x)
          (fun x ↦ δw x t) t) = 0)
    {j : ℕ} (hj : j ∈ S) (hWj_norm : tildeHNormSq p (W j) ≠ 0) :
    ∀ t ∈ Icc 0 τ,
      iteratedDeriv 2 (q j) t + (beamEigenfreq p j) ^ 2 * q j t =
        beamInputCoeff p W ψ j 0 * u 0 t +
          ∑ m : Fin k, beamInputCoeff p W ψ j m.succ * u m.succ t :=
  spacetime_beamVirtualWork_modal_ode p ψ hψ hτ u hu hW S q hq hj hWj_norm
    fun χ hχ hχ0 hχτ ↦
      hVF (fun x t ↦ χ t * W j x) (isAdmissibleBeamVariation_mul_eigenfunction p hχ hχ0 hχτ (hW j))

/-! ### 5. Bessel Square-Summability and First-Order Hamiltonian Reduction -/

/-- Sharp Bessel point-evaluation bound at the attachment point `l0`: the values
`normalizedBeamEigenmode p j p.l0` are square-summable with sum at most `1 / p.m`. -/
theorem summable_sq_normalizedBeamEigenmode_l0 (p : BeamParams) :
    Summable (fun j : ℕ ↦ (normalizedBeamEigenmode p j p.l0) ^ 2) ∧
      (∑' j : ℕ, (normalizedBeamEigenmode p j p.l0) ^ 2) ≤ 1 / p.m := by
  have hnonneg : 0 ≤ fun j : ℕ ↦ (normalizedBeamEigenmode p j p.l0) ^ 2 := fun _ ↦ sq_nonneg _
  have hfin : ∀ s : Finset ℕ,
      (∑ j ∈ s, (normalizedBeamEigenmode p j p.l0) ^ 2) ≤ 1 / p.m := fun s ↦ by
    let c : ℕ → ℝ := fun j ↦ normalizedBeamEigenmode p j p.l0
    let F : ℝ → ℝ := fun x ↦ ∑ j ∈ s, c j * normalizedBeamEigenmode p j x
    let S : ℝ := ∑ j ∈ s, (c j) ^ 2
    have hnorm : tildeHNormSq p F = S := tildeHNormSq_sum_normalizedBeamEigenmode p s c
    have hFl0 : F p.l0 = S := Finset.sum_congr rfl fun j _ ↦ (sq (c j)).symm
    have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..p.l, p.rho * F x * F x :=
      intervalIntegral.integral_nonneg p.l_nonneg fun x _ ↦ by
        rw [mul_assoc]; exact mul_nonneg p.rho_pos.le (mul_self_nonneg (F x))
    have hm_le : p.m * S ^ 2 ≤ S := calc
      p.m * S ^ 2 = p.m * F p.l0 * F p.l0 := by rw [hFl0]; ring
      _ ≤ (∫ x in (0 : ℝ)..p.l, p.rho * F x * F x) + p.m * F p.l0 * F p.l0 :=
          le_add_of_nonneg_left hint_nonneg
      _ = S := by rw [← tildeHInner_def, ← tildeHNormSq_def, hnorm]
    rcases eq_or_lt_of_le (Finset.sum_nonneg (s := s) fun j _ ↦ sq_nonneg (c j)) with hS0 | hS_pos
    · change ∑ j ∈ s, (c j) ^ 2 ≤ 1 / p.m; rw [← hS0]; exact (div_pos one_pos p.m_pos).le
    · change S ≤ 1 / p.m; rw [le_div_iff₀ p.m_pos]; nlinarith [hm_le, p.m_pos]
  exact ⟨summable_of_sum_le hnonneg hfin, Real.tsum_le_of_sum_le hnonneg hfin⟩

/-- Square-summability of the point-displacement output row `c_{0,j} = Ŵ_j(l_0)` in the
unit-normalized eigenbasis. -/
theorem summable_sq_beamOutputCoeff_zero_normalized (p : BeamParams) {r : ℕ}
    (sensorLoc : Fin r → ℝ) :
    Summable (fun j : ℕ ↦ (beamOutputCoeff p (normalizedBeamEigenmode p) sensorLoc 0 j) ^ 2) := by
  simpa only [beamOutputCoeff_zero] using (summable_sq_normalizedBeamEigenmode_l0 p).1

private lemma intervalIntegral_contDiff_two_ibp {ψ W : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (hψ : ContDiff ℝ 2 ψ) (hW : ContDiffOn ℝ 2 W (Icc 0 l))
    (hψ0 : ψ 0 = 0) (hψl : ψ l = 0) (hW0 : W 0 = 0) (hWl : W l = 0) :
    (∫ x in (0 : ℝ)..l, ψ x * iteratedDerivWithin 2 W (Icc 0 l) x) =
      ∫ x in (0 : ℝ)..l, iteratedDeriv 2 ψ x * W x := by
  have hU : UniqueDiffOn ℝ (Icc 0 l) := uniqueDiffOn_Icc hl
  let W₁ := iteratedDerivWithin 1 W (Icc 0 l)
  let W₂ := iteratedDerivWithin 2 W (Icc 0 l)
  let C : ℝ → ℝ := fun y ↦ ψ y * W₁ y - deriv ψ y * W y
  let C' : ℝ → ℝ := fun y ↦ ψ y * W₂ y - iteratedDeriv 2 ψ y * W y
  have hψ1_cd : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ).2.2
  have hC_cont : ContinuousOn C (Icc 0 l) :=
    (hψ.continuous.continuousOn.mul (hW.continuousOn_iteratedDerivWithin (by norm_num) hU)).sub
      (hψ1_cd.continuous.continuousOn.mul hW.continuousOn)
  have hi1 : IntervalIntegrable (fun y ↦ ψ y * W₂ y) volume 0 l :=
    (hψ.continuous.continuousOn.mul (hW.continuousOn_iteratedDerivWithin le_rfl hU))
      |>.intervalIntegrable_of_Icc hl.le
  have hi2 : IntervalIntegrable (fun y ↦ iteratedDeriv 2 ψ y * W y) volume 0 l :=
    ((hψ.continuous_iteratedDeriv 2 le_rfl).continuousOn.mul hW.continuousOn)
      |>.intervalIntegrable_of_Icc hl.le
  have hC_deriv : ∀ x ∈ Ioo 0 l, HasDerivAt C (C' x) x := fun x hx ↦ by
    obtain ⟨hdW₀, hdW₁⟩ := hasDerivAt_iteratedDerivWithin_Icc_of_mem_Ioo hl hW hx
    have hdψ₀ : HasDerivAt ψ (deriv ψ x) x := (hψ.differentiable (by norm_num) x).hasDerivAt
    have hdψ₁ : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hψ1_cd.differentiable (by norm_num) x).hasDerivAt
    exact ((hdψ₀.mul hdW₁).sub (hdψ₁.mul hdW₀)).congr_deriv (by dsimp only [C']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le hC_cont hC_deriv
    (hi1.sub hi2)
  dsimp only [C, C'] at hftc
  simp only [hψl, hWl, hψ0, hW0, zero_mul, mul_zero, sub_zero] at hftc
  rw [intervalIntegral.integral_sub hi1 hi2] at hftc
  exact sub_eq_zero.mp hftc

/-- Every column `j ↦ beamInputCoeff p (normalizedBeamEigenmode p) ψ j i` (`i : Fin (k + 1)`) of
the modal input matrix is square-summable whenever each piezoelectric actuator shape function
`ψ m` is `C²` and has closed support disjoint from `{0, l₀, l}`. -/
theorem summable_sq_beamInputCoeff_normalized (p : BeamParams) {k : ℕ}
    (ψ : Fin k → ℝ → ℝ) (hψ_smooth : ∀ m : Fin k, ContDiff ℝ 2 (ψ m))
    (hψ_supp : ∀ m : Fin k, Disjoint (tsupport (ψ m)) ({0, p.l0, p.l} : Set ℝ))
    (i : Fin (k + 1)) :
    Summable (fun j : ℕ ↦ (beamInputCoeff p (normalizedBeamEigenmode p) ψ j i) ^ 2) := by
  refine Fin.cases ?_ (fun m ↦ ?_) i
  · have heq : (fun j : ℕ ↦ (beamInputCoeff p (normalizedBeamEigenmode p) ψ j 0) ^ 2) =
        fun j : ℕ ↦ (normalizedBeamEigenmode p j p.l0) ^ 2 := by
      ext j; rw [beamInputCoeff_zero, tildeHNormSq_normalizedBeamEigenmode, div_one]
    rw [heq]; exact (summable_sq_normalizedBeamEigenmode_l0 p).1
  · let a : ℕ → ℝ := fun j ↦ beamInputCoeff p (normalizedBeamEigenmode p) ψ j m.succ
    have hψ0 : ψ m 0 = 0 :=
      image_eq_zero_of_notMem_tsupport (Disjoint.notMem_of_mem_right (hψ_supp m) (by simp))
    have hψl : ψ m p.l = 0 :=
      image_eq_zero_of_notMem_tsupport (Disjoint.notMem_of_mem_right (hψ_supp m) (by simp))
    have ha_eq : ∀ j : ℕ, a j = ∫ x in (0 : ℝ)..p.l,
        iteratedDeriv 2 (ψ m) x * normalizedBeamEigenmode p j x := fun j ↦ by
      have hWj := isBeamEigenfunction_normalizedBeamEigenmode p j
      dsimp only [a]; rw [beamInputCoeff_succ, tildeHNormSq_normalizedBeamEigenmode, div_one]
      exact intervalIntegral_contDiff_two_ibp p.l_pos (hψ_smooth m) hWj.contDiffOn
        hψ0 hψl hWj.2.1 hWj.2.2.1
    have hψ''_cont : ContinuousOn (iteratedDeriv 2 (ψ m)) (Icc 0 p.l) :=
      ((hψ_smooth m).continuous_iteratedDeriv 2 le_rfl).continuousOn
    let B : ℝ := ∫ x in (0 : ℝ)..p.l, (iteratedDeriv 2 (ψ m) x) ^ 2 / p.rho
    have hfin : ∀ s : Finset ℕ, (∑ j ∈ s, (a j) ^ 2) ≤ B := fun s ↦ by
      let G : ℝ → ℝ := fun x ↦ ∑ j ∈ s, a j * normalizedBeamEigenmode p j x
      let g : ℝ → ℝ := fun x ↦ iteratedDeriv 2 (ψ m) x / p.rho
      have hG_cont : ContinuousOn G (Icc 0 p.l) :=
        continuousOn_sum s fun j _ ↦
          continuousOn_const.mul (isBeamEigenfunction_normalizedBeamEigenmode p j).continuousOn
      have hnonneg_Q :
          0 ≤ (∫ x in (0 : ℝ)..p.l, p.rho * (G x - g x) ^ 2) + p.m * (G p.l0) ^ 2 :=
        add_nonneg
          (intervalIntegral.integral_nonneg p.l_nonneg fun x _ ↦
            mul_nonneg p.rho_pos.le (sq_nonneg _))
          (mul_nonneg p.m_pos.le (sq_nonneg _))
      have hi_G2 : IntervalIntegrable (fun x ↦ p.rho * G x * G x) volume 0 p.l :=
        ((continuousOn_const.mul hG_cont).mul hG_cont).intervalIntegrable_of_Icc p.l_nonneg
      have hi_cross : IntervalIntegrable
          (fun x ↦ 2 * (iteratedDeriv 2 (ψ m) x * G x)) volume 0 p.l :=
        (continuousOn_const.mul (hψ''_cont.mul hG_cont)).intervalIntegrable_of_Icc p.l_nonneg
      have hi_g2 :
          IntervalIntegrable (fun x ↦ (iteratedDeriv 2 (ψ m) x) ^ 2 / p.rho) volume 0 p.l :=
        ((hψ''_cont.pow 2).div_const p.rho).intervalIntegrable_of_Icc p.l_nonneg
      have hexpand_int :
          (∫ x in (0 : ℝ)..p.l, p.rho * (G x - g x) ^ 2) =
            (∫ x in (0 : ℝ)..p.l, p.rho * G x * G x) -
              2 * (∫ x in (0 : ℝ)..p.l, iteratedDeriv 2 (ψ m) x * G x) + B := by
        have hcongr :
            (∫ x in (0 : ℝ)..p.l, p.rho * (G x - g x) ^ 2) =
              ∫ x in (0 : ℝ)..p.l, ((p.rho * G x * G x - 2 * (iteratedDeriv 2 (ψ m) x * G x)) +
                (iteratedDeriv 2 (ψ m) x) ^ 2 / p.rho) :=
          intervalIntegral.integral_congr fun x _ ↦ by
            dsimp only [g]; have hrho : p.rho ≠ 0 := p.rho_pos.ne'; field_simp [hrho]; ring
        rw [hcongr, intervalIntegral.integral_add (hi_G2.sub hi_cross) hi_g2,
          intervalIntegral.integral_sub hi_G2 hi_cross, intervalIntegral.integral_const_mul]
      have hcross_eq :
          (∫ x in (0 : ℝ)..p.l, iteratedDeriv 2 (ψ m) x * G x) = ∑ j ∈ s, (a j) ^ 2 := by
        have hcongr :
            (∫ x in (0 : ℝ)..p.l, iteratedDeriv 2 (ψ m) x * G x) =
              ∫ x in (0 : ℝ)..p.l,
                ∑ j ∈ s, a j * (iteratedDeriv 2 (ψ m) x * normalizedBeamEigenmode p j x) :=
          intervalIntegral.integral_congr fun x _ ↦ by
            dsimp only [G]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hcongr, intervalIntegral.integral_finsetSum]
        · exact Finset.sum_congr rfl fun j _ ↦ by
            rw [intervalIntegral.integral_const_mul, ← ha_eq j, sq]
        · exact fun j _ ↦ (continuousOn_const.mul (hψ''_cont.mul
            (isBeamEigenfunction_normalizedBeamEigenmode p j).continuousOn))
            |>.intervalIntegrable_of_Icc p.l_nonneg
      have hnorm_G :
          (∫ x in (0 : ℝ)..p.l, p.rho * G x * G x) + p.m * (G p.l0) ^ 2 = ∑ j ∈ s, (a j) ^ 2 := by
        have h := tildeHNormSq_sum_normalizedBeamEigenmode p s a
        rw [tildeHNormSq_def, tildeHInner_def] at h
        simpa only [sq, mul_assoc] using h
      linarith [hnonneg_Q, hexpand_int, hcross_eq, hnorm_G]
    exact summable_of_sum_le (fun j ↦ sq_nonneg (a j)) hfin

/-- Non-vacuity witness for admissible piezoelectric actuator placement: for every `p : BeamParams`,
there exists a non-identically-zero `C²(ℝ)` function `ψ₀` supported inside `(0, l₀)` whose closed
support is disjoint from `{0, l₀, l}`. -/
theorem exists_contDiff_two_disjoint_tsupport (p : BeamParams) :
    ∃ ψ₀ : ℝ → ℝ, ContDiff ℝ 2 ψ₀ ∧
      Disjoint (tsupport ψ₀) ({0, p.l0, p.l} : Set ℝ) ∧
      0 < ψ₀ (p.l0 / 2) := by
  let a := p.l0 / 4; let b := 3 * p.l0 / 4
  have hab : a < b := by dsimp only [a, b]; linarith [p.l0_pos]
  refine ⟨cubicBump a b, contDiff_two_cubicBump hab, Set.disjoint_left.mpr fun x hx hmem ↦ ?_, ?_⟩
  · rcases tsupport_cubicBump_subset_Icc hx with ⟨hxa, hxb⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · dsimp only [a] at hxa; linarith [p.l0_pos]
    · dsimp only [b] at hxb; linarith [p.l0_pos]
    · dsimp only [b] at hxb; linarith [p.l0_pos, p.l0_lt_l]
  · exact cubicBump_pos_of_mem_Ioo ⟨by dsimp only [a]; linarith [p.l0_pos],
      by dsimp only [b]; linarith [p.l0_pos]⟩

/-- Bounded control input operator `B : ℝ^{k+1} →L[ℝ] StateSpace` of the modal beam–mass system in
the unit-$\tilde H$-normalized eigenbasis. -/
def beamInputOperator (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (hψ_smooth : ∀ m : Fin k, ContDiff ℝ 2 (ψ m))
    (hψ_supp : ∀ m : Fin k, Disjoint (tsupport (ψ m)) ({0, p.l0, p.l} : Set ℝ)) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] StateSpace :=
  inputOperator (beamInputCoeff p (normalizedBeamEigenmode p) ψ)
    (summable_sq_beamInputCoeff_normalized p ψ hψ_smooth hψ_supp)

theorem beamInputOperator_def (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (hψ_smooth : ∀ m : Fin k, ContDiff ℝ 2 (ψ m))
    (hψ_supp : ∀ m : Fin k, Disjoint (tsupport (ψ m)) ({0, p.l0, p.l} : Set ℝ)) :
    beamInputOperator p ψ hψ_smooth hψ_supp =
      inputOperator (beamInputCoeff p (normalizedBeamEigenmode p) ψ)
        (summable_sq_beamInputCoeff_normalized p ψ hψ_smooth hψ_supp) := rfl

@[simp, grind =]
theorem stateXi_beamInputOperator (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (hψ_smooth : ∀ m : Fin k, ContDiff ℝ 2 (ψ m))
    (hψ_supp : ∀ m : Fin k, Disjoint (tsupport (ψ m)) ({0, p.l0, p.l} : Set ℝ))
    (u : EuclideanSpace ℝ (Fin (k + 1))) (j : ℕ) :
    stateXi (beamInputOperator p ψ hψ_smooth hψ_supp u) j = 0 := rfl

@[simp, grind =]
theorem stateEta_beamInputOperator (p : BeamParams) {k : ℕ} (ψ : Fin k → ℝ → ℝ)
    (hψ_smooth : ∀ m : Fin k, ContDiff ℝ 2 (ψ m))
    (hψ_supp : ∀ m : Fin k, Disjoint (tsupport (ψ m)) ({0, p.l0, p.l} : Set ℝ))
    (u : EuclideanSpace ℝ (Fin (k + 1))) (j : ℕ) :
    stateEta (beamInputOperator p ψ hψ_smooth hψ_supp u) j =
      ∑ i : Fin (k + 1), beamInputCoeff p (normalizedBeamEigenmode p) ψ j i * u i := by
  rw [beamInputOperator_def, inputOperator_apply, stateEta_mkState, inputSuboperator_apply]

/-- Coordinate equivalence between the first-order Hamiltonian ODE system in
`ξ_j(t) = ω_j q_j(t)`, `η_j(t) = q̇_j(t)` (`ω = beamEigenfreq p`) and the second-order forced modal
differential equation `q̈_j(t) + ω_j² q_j(t) = ∑_i b_{ji} u_i(t)`. -/
theorem beam_modal_ode_iff_first_order (p : BeamParams) {k : ℕ}
    (b : ℕ → Fin (k + 1) → ℝ) (u : Fin (k + 1) → ℝ → ℝ) (q : ℕ → ℝ → ℝ)
    (j : ℕ) (hq : ContDiff ℝ 2 (q j)) (t : ℝ) :
    let ω := beamEigenfreq p
    let ξ_j : ℝ → ℝ := fun s ↦ ω j * q j s
    let η_j : ℝ → ℝ := deriv (q j)
    (HasDerivAt ξ_j (ω j * η_j t) t ∧
      HasDerivAt η_j (-ω j * ξ_j t + ∑ i : Fin (k + 1), b j i * u i t) t) ↔
      iteratedDeriv 2 (q j) t + (ω j) ^ 2 * q j t =
        ∑ i : Fin (k + 1), b j i * u i t := by
  intro ω ξ_j η_j
  have hd_ξ : HasDerivAt ξ_j (ω j * η_j t) t :=
    ((hq.differentiable (by norm_num) t).hasDerivAt).const_mul (ω j)
  have hq1 : ContDiff ℝ 1 (deriv (q j)) := (contDiff_succ_iff_deriv.mp hq).2.2
  have hd_η : HasDerivAt η_j (iteratedDeriv 2 (q j) t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hq1.differentiable (by norm_num) t).hasDerivAt
  refine ⟨fun ⟨_, hη⟩ ↦ ?_, fun hode ↦ ⟨hd_ξ, hd_η.congr_deriv ?_⟩⟩
  · have heq := hd_η.unique hη
    dsimp only [ξ_j] at heq
    linarith [show -ω j * (ω j * q j t) = -((ω j) ^ 2 * q j t) by ring]
  · dsimp only [ξ_j]
    linarith [show -ω j * (ω j * q j t) = -((ω j) ^ 2 * q j t) by ring]

/-- Coordinatewise first-order ODEs satisfied on `[0, ∞)` by any classical trajectory
`IsPlantClassicalSolution (beamEigenfreq p) b hb u z₀ z` of the infinite-dimensional beam plant. -/
theorem IsPlantClassicalSolution.coord_hasDerivWithinAt {p : BeamParams} {k : ℕ}
    {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {z₀ : StateSpace} {z : ℝ → StateSpace}
    (hz : IsPlantClassicalSolution (beamEigenfreq p) b hb u z₀ z)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ stateXi (z s) j)
      (beamEigenfreq p j * stateEta (z t) j) (Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ stateEta (z s) j)
      (-beamEigenfreq p j * stateXi (z t) j + ∑ i : Fin (k + 1), b j i * u t i) (Ici 0) t := by
  rw [isPlantClassicalSolution_iff,
    TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff] at hz
  obtain ⟨_, z', _, hderiv⟩ := hz
  obtain ⟨hzt, hd, heq⟩ := hderiv t ht
  let evXi : StateSpace →L[ℝ] ℝ := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 j).comp stateXiCLM
  let evEta : StateSpace →L[ℝ] ℝ := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 j).comp stateEtaCLM
  have hdXi := evXi.hasFDerivAt.comp_hasDerivWithinAt t hd
  have hdEta := evEta.hasFDerivAt.comp_hasDerivWithinAt t hd
  refine ⟨hdXi.congr_deriv ?_, hdEta.congr_deriv ?_⟩
  · change stateXi (z' t) j = _
    rw [heq]
    change stateXi (hamiltonianOperator (beamEigenfreq p) ⟨z t, hzt⟩ +
        inputOperator b hb (u t)) j = _
    rw [stateXi_add, lp.coeFn_add, Pi.add_apply, stateXi_hamiltonianOperator,
      inputOperator_apply, stateXi_mkState, lp.coeFn_zero, Pi.zero_apply, add_zero]
  · change stateEta (z' t) j = _
    rw [heq]
    change stateEta (hamiltonianOperator (beamEigenfreq p) ⟨z t, hzt⟩ +
        inputOperator b hb (u t)) j = _
    rw [stateEta_add, lp.coeFn_add, Pi.add_apply, stateEta_hamiltonianOperator,
      inputOperator_apply, stateEta_mkState, inputSuboperator_apply]

end Papers.arxiv_2211_01918
