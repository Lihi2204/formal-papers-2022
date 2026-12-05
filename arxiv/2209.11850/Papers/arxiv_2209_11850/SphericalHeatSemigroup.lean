module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.OperatorSemigroup.CoreChernoff
public import PaperLib.Analysis.Semigroups.Constructions
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Papers.arxiv_2209_11850.DirichletForm
public import Papers.arxiv_2209_11850.SphericalHeatGenerator
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Spherical Heat Semigroup, Chernoff Convergence, and Multi-Site Ergodicity

Building on `SphericalHeatGenerator.lean` and `DirichletForm.lean`, we formalize the spectral and
semigroup ingredients of Ira Herbst, *Griffiths inequalities for non-interacting rotors*
(`arXiv:2209.11850v1`, Section 2, lines 409–411 and 438–465):

1. **Single-site spectral heat semigroup $e^{t\Delta_0}$**: diagonalizing $-\Delta_{\mathbb{S}^d}$
   with eigenvalues $\ell(\ell + d - 1)$ on `MvPolynomial.sphericalHarmonicHilbertBasis` to build
   `sphericalHeatSemigroup d hd` on $L^2(\mathbb{S}^d, d\sigma)$.
2. **Dense invariant core and Chernoff convergence (`Theorem 2.2`, `\label{Chernoff}`)**: proving
   `sphericalHarmonicSpan d` is a graph core for the generator via
   `hasCore_generator_of_dense_invariant` and deducing $U(t/m)^m f \to e^{t\Delta_0} f$.
3. **Multi-site heat semigroup $e^{t\Delta}$ on $L^2((\mathbb{S}^d)^N)$**: constructing
   `multiSiteHeatSemigroup d N hd` via `TauCeti.piHilbertBasis`, proving factorization on
   `elementaryTensorLp`, building the smooth polynomial evolution `multiSiteHeatSemigroupPoly` on
   $\mathcal{E}$, establishing $\frac{d}{dt}\langle f, e^{t\Delta} g\rangle =
   -\int \sum_{r=1}^N \langle \nabla_r f, \nabla_r e^{t\Delta} g\rangle\, d\sigma$, and proving
   $\langle f, e^{t\Delta} g\rangle \to (Ef)(Eg)$ as $t \to \infty$.

## Main declarations

- `SingleSiteHarmonicIndex`, `singleSiteHarmonicBasis`, `sphericalLaplacianEigenvalue`,
  `sphericalHeatSemigroup`: spectral heat semigroup $e^{t\Delta_0}$ on $L^2(\mathbb{S}^d)$.
- `sphericalHarmonicSpan`, `hasCore_generator_sphericalHarmonicSpan`,
  `isChernoffConsistentOn_sphericalHeatKernelCLM`, `chernoff_theorem_banach`,
  `tendsto_chernoffApprox_sphericalHeatKernel`: generator core, Chernoff's theorem
  (`Theorem 2.2`, `\label{Chernoff}`), and strong convergence $U(t/m)^m \to e^{t\Delta_0}$.
- `MultiSiteHarmonicIndex`, `multiSiteHarmonicBasis`, `multiSiteHeatSemigroup`,
  `elementaryTensorLp`, `multiSiteHeatSemigroup_elementaryTensorLp`: multi-site spectral heat
  semigroup $e^{t\Delta}$ on $L^2((\mathbb{S}^d)^N)$.
- `dirichletForm`, `siteLaplacian`, `multiSiteHeatSemigroupPoly`,
  `hasDerivAt_inner_multiSiteHeatSemigroup`, `tendsto_inner_multiSiteHeatSemigroup_atTop`:
  Dirichlet form, smooth polynomial evolution on $\mathcal{E}$, time derivative (line 411), and
  large-time ergodicity (line 409).

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 2):
  - Large-time ergodicity $(f, e^{tA} g) \to (f, 1)(1, g)$ (line 409):
    `tendsto_inner_multiSiteHeatSemigroup_atTop`.
  - Time derivative $(d/dt) E f e^{t\Delta} g = -\int \nabla f \cdot \nabla e^{t\Delta} g\,
    d\sigma_1 \cdots d\sigma_N$ (line 411): `hasDerivAt_inner_multiSiteHeatSemigroup`.
  - Chernoff's theorem (`Theorem 2.2`, `\label{Chernoff}`, lines 439–442):
    `chernoff_theorem_banach`.
  - Strong convergence $U(t/n)^n \to e^{t\Delta_0}$ (lines 444–465):
    `hasCore_generator_sphericalHarmonicSpan`, `isChernoffConsistentOn_sphericalHeatKernelCLM`,
    `tendsto_chernoffApprox_sphericalHeatKernel`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Laplacian ContDiff Manifold

namespace Papers.arxiv_2209_11850

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by decide

private theorem continuous_finset_sum {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_prod {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CommMonoid β] [ContinuousMul β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∏ i ∈ s, f i x) (∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ((hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_deriv ?_
    rw [Finset.erase_insert ha, mul_comm (f' a), Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    have ha_not : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert ha_not]; ring

/-! ### 1. Single-Site Spectral Heat Semigroup $e^{t\Delta_0}$ on $L^2(\mathbb{S}^d)$ -/

/-- Index type `(ℓ, j)` for pure-degree spherical harmonics on
$\mathbb{S}^d \subset \mathbb{R}^{d+1}$. -/
abbrev SingleSiteHarmonicIndex (d : ℕ) : Type :=
  Σ ℓ : ℕ, Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ))

/-- Orthonormal Hilbert basis of pure-degree spherical harmonics in $L^2(\mathbb{S}^d, d\sigma)$. -/
def singleSiteHarmonicBasis (d : ℕ) :
    HilbertBasis (SingleSiteHarmonicIndex d) ℝ (Lp ℝ 2 (rotorSphereMeasure (d + 1))) :=
  MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1))

/-- Eigenvalue $\ell(\ell + d - 1) \ge 0$ of $-\Delta_{\mathbb{S}^d}$ on degree-$\ell$ spherical
harmonics ($d \ge 1$). -/
def sphericalLaplacianEigenvalue (d ℓ : ℕ) : ℝ≥0 := ((ℓ * (ℓ + d - 1) : ℕ) : ℝ≥0)

theorem sphericalLaplacianEigenvalue_def (d ℓ : ℕ) :
    sphericalLaplacianEigenvalue d ℓ = ((ℓ * (ℓ + d - 1) : ℕ) : ℝ≥0) := by
  simp only [sphericalLaplacianEigenvalue]

@[simp] theorem sphericalLaplacianEigenvalue_zero (d : ℕ) :
    sphericalLaplacianEigenvalue d 0 = 0 := by simp [sphericalLaplacianEigenvalue]

theorem coe_sphericalLaplacianEigenvalue {d : ℕ} (hd : 1 ≤ d) (ℓ : ℕ) :
    (sphericalLaplacianEigenvalue d ℓ : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) := by
  rw [sphericalLaplacianEigenvalue, NNReal.coe_natCast, Nat.cast_mul,
    Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]

theorem sphericalLaplacianEigenvalue_pos {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : ℓ ≠ 0) :
    0 < sphericalLaplacianEigenvalue d ℓ := by
  rw [sphericalLaplacianEigenvalue, Nat.cast_pos]
  exact Nat.mul_pos (Nat.pos_of_ne_zero hℓ) (by omega)

/-- Single-site spectral heat contraction semigroup $e^{t\Delta_0}$ on
$L^2(\mathbb{S}^d, d\sigma)$, acting on degree-$\ell$ spherical harmonics as
$e^{-t\ell(\ell + d - 1)}$. -/
def sphericalHeatSemigroup (d : ℕ) (_hd : 1 ≤ d) :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 (rotorSphereMeasure (d + 1))) :=
  (TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication
    (by decide : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
    (fun idx : SingleSiteHarmonicIndex d ↦ sphericalLaplacianEigenvalue d idx.1)).similarIsometry
    (singleSiteHarmonicBasis d).repr.symm

theorem sphericalHeatSemigroup_repr_apply (d : ℕ) (hd : 1 ≤ d) (t : ℝ≥0)
    (f : Lp ℝ 2 (rotorSphereMeasure (d + 1))) (idx : SingleSiteHarmonicIndex d) :
    (singleSiteHarmonicBasis d).repr (sphericalHeatSemigroup d hd t f) idx =
      Real.exp (-((t : ℝ) * (sphericalLaplacianEigenvalue d idx.1 : ℝ))) *
        (singleSiteHarmonicBasis d).repr f idx := by
  simp only [sphericalHeatSemigroup,
    TauCeti.Semigroups.ContractionSemigroup.similarIsometry_apply_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]
  exact TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication_apply_apply_apply
    (by decide : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) _ t _ idx

theorem sphericalHeatSemigroup_basis (d : ℕ) (hd : 1 ≤ d) (t : ℝ≥0)
    (idx : SingleSiteHarmonicIndex d) :
    sphericalHeatSemigroup d hd t (singleSiteHarmonicBasis d idx) =
      Real.exp (-((t : ℝ) * (sphericalLaplacianEigenvalue d idx.1 : ℝ))) •
        singleSiteHarmonicBasis d idx := by
  apply (singleSiteHarmonicBasis d).repr.injective; ext j
  rw [sphericalHeatSemigroup_repr_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_self]
  by_cases hj : j = idx <;> simp [lp.single_apply, hj]

theorem sphericalHeatSemigroup_mem_lpSubmodule {d ℓ : ℕ} (hd : 1 ≤ d) (t : ℝ≥0)
    {f : Lp ℝ 2 (rotorSphereMeasure (d + 1))}
    (hf : f ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ) :
    sphericalHeatSemigroup d hd t f =
      Real.exp (-((t : ℝ) * (sphericalLaplacianEigenvalue d ℓ : ℝ))) • f := by
  apply (singleSiteHarmonicBasis d).repr.injective
  ext idx
  rw [sphericalHeatSemigroup_repr_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hidx : idx.1 = ℓ
  · rw [hidx]
  · have horth := MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin (d + 1))
      hidx ⟨singleSiteHarmonicBasis d idx, MvPolynomial.sphericalHarmonicHilbertBasis_mem idx⟩
      ⟨f, hf⟩
    have hcoeff : (singleSiteHarmonicBasis d).repr f idx = 0 := by
      rw [HilbertBasis.repr_apply_apply]; exact horth
    rw [hcoeff, mul_zero, mul_zero]

theorem sphericalHeatSemigroup_toLp_of_mem_sphericalHarmonicSubmodule
    {d ℓ : ℕ} (hd : 1 ≤ d) {Y : C(RotorSphere (d + 1), ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) (t : ℝ≥0) :
    sphericalHeatSemigroup d hd t (ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ Y) =
      Real.exp (-((t : ℝ) * (sphericalLaplacianEigenvalue d ℓ : ℝ))) •
        ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ Y := by
  refine sphericalHeatSemigroup_mem_lpSubmodule hd t ?_
  exact MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨Y, hY, rfl⟩

/-! ### 2. Dense Invariant Core and Chernoff's Product Theorem (`Theorem 2.2`) -/

/-- Algebraic span of all pure-degree spherical harmonics in $L^2(\mathbb{S}^d, d\sigma)$. -/
def sphericalHarmonicSpan (d : ℕ) : Submodule ℝ (Lp ℝ 2 (rotorSphereMeasure (d + 1))) :=
  ⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ

theorem dense_sphericalHarmonicSpan (d : ℕ) :
    Dense (sphericalHarmonicSpan d : Set (Lp ℝ 2 (rotorSphereMeasure (d + 1)))) := by
  have horth : (sphericalHarmonicSpan d)ᗮ = ⊥ :=
    MvPolynomial.orthogonal_iSup_sphericalHarmonicLpSubmodule_eq_bot (σ := Fin (d + 1))
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    ← Submodule.orthogonal_orthogonal_eq_closure (sphericalHarmonicSpan d), horth,
    Submodule.bot_orthogonal_eq_top, Submodule.top_coe]

private theorem tendsto_sphericalHeatSemigroup_quotient_lpSubmodule {d ℓ : ℕ} (hd : 1 ≤ d)
    {f : Lp ℝ 2 (rotorSphereMeasure (d + 1))}
    (hf : f ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ) :
    Tendsto (fun t : ℝ ↦
        (1 / t) •
          ((sphericalHeatSemigroup d hd).toStronglyContinuousSemigroup.realOperator t f - f))
      (𝓝[>] 0)
      (𝓝 ((-(sphericalLaplacianEigenvalue d ℓ : ℝ)) • f)) := by
  let lam : ℝ := (sphericalLaplacianEigenvalue d ℓ : ℝ)
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * lam)) (-lam) 0 := by
    have hd0 : HasDerivAt (fun t : ℝ ↦ -t * lam) (-lam) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const lam)
    have hexp := (Real.hasDerivAt_exp (-(0 : ℝ) * lam)).comp (0 : ℝ) hd0
    have hval : Real.exp (-(0 : ℝ) * lam) * -lam = -lam := by simp
    exact hval ▸ hexp
  have hslope : Tendsto (fun t : ℝ ↦ (Real.exp (-t * lam) - 1) / t) (𝓝[>] 0) (𝓝 (-lam)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left (nhdsGT_le_nhdsNE 0)
    refine h1.congr fun t ↦ ?_
    simp [div_eq_inv_mul]
  refine (hslope.smul (tendsto_const_nhds (x := f))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    sphericalHeatSemigroup_mem_lpSubmodule hd t.toNNReal hf, Real.coe_toNNReal t ht.le]
  dsimp only [lam]
  rw [one_div, div_eq_inv_mul, mul_smul, sub_smul, one_smul, neg_mul]

private theorem mem_domain_and_generator_eq_of_mem_lpSubmodule {d ℓ : ℕ} (hd : 1 ≤ d)
    {f : Lp ℝ 2 (rotorSphereMeasure (d + 1))}
    (hf : f ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ) :
    ∃ hdom : f ∈ (sphericalHeatSemigroup d hd).toStronglyContinuousSemigroup.domain,
      (sphericalHeatSemigroup d hd).toStronglyContinuousSemigroup.generator
        ⟨f, by rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]; exact hdom⟩ =
        (-(sphericalLaplacianEigenvalue d ℓ : ℝ)) • f := by
  let S := (sphericalHeatSemigroup d hd).toStronglyContinuousSemigroup
  have hlim := tendsto_sphericalHeatSemigroup_quotient_lpSubmodule hd hf
  have hdom : f ∈ S.domain := (S.mem_domain_iff_tendsto f).mpr ⟨_, hlim⟩
  exact ⟨hdom, S.generator_eq_of_tendsto hdom hlim⟩

theorem sphericalHarmonicSpan_le_domain (d : ℕ) (hd : 1 ≤ d) :
    sphericalHarmonicSpan d ≤
      (sphericalHeatSemigroup d hd).toStronglyContinuousSemigroup.domain := by
  refine iSup_le fun ℓ f hf ↦ ?_
  exact (mem_domain_and_generator_eq_of_mem_lpSubmodule hd hf).1

theorem sphericalHeatSemigroup_mapsTo_sphericalHarmonicSpan (d : ℕ) (hd : 1 ≤ d) (t : ℝ≥0) :
    ∀ f ∈ sphericalHarmonicSpan d, sphericalHeatSemigroup d hd t f ∈ sphericalHarmonicSpan d := by
  let K : Submodule ℝ (Lp ℝ 2 (rotorSphereMeasure (d + 1))) :=
    (sphericalHarmonicSpan d).comap (sphericalHeatSemigroup d hd t).toLinearMap
  change sphericalHarmonicSpan d ≤ K
  refine iSup_le fun ℓ f hf ↦ ?_
  change sphericalHeatSemigroup d hd t f ∈ sphericalHarmonicSpan d
  rw [sphericalHeatSemigroup_mem_lpSubmodule hd t hf]
  exact Submodule.mem_iSup_of_mem (p := MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)))
    ℓ ((MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ).smul_mem _ hf)

/-- **Watanabe invariant core for $\Delta_{\mathbb{S}^d}$**: the algebraic span of spherical
harmonics is a graph core (`LinearPMap.HasCore`) for the generator of
`sphericalHeatSemigroup d hd`. -/
theorem hasCore_generator_sphericalHarmonicSpan (d : ℕ) (hd : 1 ≤ d) :
    (sphericalHeatSemigroup d hd).toStronglyContinuousSemigroup.generator.HasCore
      (sphericalHarmonicSpan d) :=
  (sphericalHeatSemigroup d hd).toStronglyContinuousSemigroup.hasCore_generator_of_dense_invariant
    (sphericalHarmonicSpan_le_domain d hd)
    (dense_sphericalHarmonicSpan d)
    (sphericalHeatSemigroup_mapsTo_sphericalHarmonicSpan d hd)

/-- Small-time Chernoff consistency of `sphericalHeatKernelCLM d` with the generator of
`sphericalHeatSemigroup d hd` on `sphericalHarmonicSpan d` (Section 2, lines 444–465). -/
theorem isChernoffConsistentOn_sphericalHeatKernelCLM (d : ℕ) (hd : 1 ≤ d) :
    TauCeti.Semigroups.IsChernoffConsistentOn
      (fun t : ℝ≥0 ↦ sphericalHeatKernelCLM d t)
      (sphericalHeatSemigroup d hd).toStronglyContinuousSemigroup.generator
      (sphericalHarmonicSpan d) := by
  let S := (sphericalHeatSemigroup d hd).toStronglyContinuousSemigroup
  have hD_le : sphericalHarmonicSpan d ≤ S.generator.domain := by
    rw [S.generator_domain]; exact sphericalHarmonicSpan_le_domain d hd
  rw [TauCeti.Semigroups.isChernoffConsistentOn_iff]
  refine ⟨sphericalHeatKernelCLM_zero d, hD_le, fun x hxD ↦ ?_⟩
  let K : Submodule ℝ (Lp ℝ 2 (rotorSphereMeasure (d + 1))) :=
    { carrier := { f | ∃ hf : f ∈ S.generator.domain,
        Tendsto (fun h : ℝ ↦ h⁻¹ • (sphericalHeatKernelCLM d h.toNNReal f - f)) (𝓝[>] 0)
          (𝓝 (S.generator ⟨f, hf⟩)) }
      zero_mem' := ⟨S.generator.domain.zero_mem, by
        have hz : S.generator ⟨0, S.generator.domain.zero_mem⟩ = 0 := S.generator.map_zero
        rw [hz]; simp⟩
      add_mem' := fun {f g} ⟨hf, hlim_f⟩ ⟨hg, hlim_g⟩ ↦
        ⟨S.generator.domain.add_mem hf hg, by
          rw [show S.generator ⟨f + g, S.generator.domain.add_mem hf hg⟩ =
            S.generator ⟨f, hf⟩ + S.generator ⟨g, hg⟩ from S.generator.map_add ⟨f, hf⟩ ⟨g, hg⟩]
          exact (hlim_f.add hlim_g).congr fun h ↦ by rw [map_add, add_sub_add_comm, smul_add]⟩
      smul_mem' := fun c {f} ⟨hf, hlim_f⟩ ↦
        ⟨S.generator.domain.smul_mem c hf, by
          rw [show S.generator ⟨c • f, S.generator.domain.smul_mem c hf⟩ =
            c • S.generator ⟨f, hf⟩ from S.generator.map_smul c ⟨f, hf⟩]
          exact (hlim_f.const_smul c).congr fun h ↦ by rw [map_smul, ← smul_sub, smul_comm]⟩ }
  have hspan_le : sphericalHarmonicSpan d ≤ K := by
    refine iSup_le fun ℓ f hf ↦ ?_
    obtain ⟨Y, hY, hfY⟩ := (MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff).mp hf
    have hfY' : f = ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ Y := hfY.symm
    subst hfY'
    obtain ⟨hdom, hgen⟩ := mem_domain_and_generator_eq_of_mem_lpSubmodule hd hf
    have hgen_dom : ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ Y ∈ S.generator.domain := by
      rw [S.generator_domain]; exact hdom
    refine ⟨hgen_dom, ?_⟩
    have hcont_eq : (⟨fun σ ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (Y : RotorSphere (d + 1) → ℝ) σ,
        by simp_rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY]
           fun_prop⟩ : C(RotorSphere (d + 1), ℝ)) =
        (-(sphericalLaplacianEigenvalue d ℓ : ℝ)) • Y := by
      ext σ
      rw [ContinuousMap.coe_mk, MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY,
        coe_sphericalLaplacianEigenvalue hd ℓ, ContinuousMap.smul_apply, smul_eq_mul, neg_mul]
    rw [show (S.generator ⟨ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ Y, hgen_dom⟩ :
        Lp ℝ 2 (rotorSphereMeasure (d + 1))) =
        (-(sphericalLaplacianEigenvalue d ℓ : ℝ)) •
          ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ Y from hgen, ← map_smul, ← hcont_eq]
    exact tendsto_sphericalHeatKernelCLM_generator_of_mem_sphericalHarmonicSubmodule hd hY
  obtain ⟨hf_dom, hlim⟩ := hspan_le hxD
  exact (Subtype.ext rfl : (⟨(x : Lp ℝ 2 (rotorSphereMeasure (d + 1))), hf_dom⟩ :
    S.generator.domain) = x) ▸ hlim

/-- **Chernoff's product theorem** (`Theorem 2.2`, `\label{Chernoff}`, Section 2, lines 439–442):
if $U(t)$ ($t \ge 0$) is a contraction family on a real Banach space $B$ with $U(0) = I$, and $A$
is the generator of a strongly continuous contraction semigroup $S$ on $B$ such that
$t^{-1}(U(t) - I) f \to A f$ as $t \to 0^+$ on a core $D$ for $A$, then $U(t/m)^m f \to e^{tA} f$
strongly as $m \to \infty$ for every $t \ge 0$ and $f \in B$. -/
theorem chernoff_theorem_banach {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (S : TauCeti.Semigroups.ContractionSemigroup B)
    {U : ℝ≥0 → B →L[ℝ] B} (hU0 : U 0 = ContinuousLinearMap.id ℝ B)
    (hU_contr : ∀ t : ℝ≥0, ‖U t‖ ≤ 1) {D : Submodule ℝ B}
    (hcore : S.toStronglyContinuousSemigroup.generator.HasCore D)
    (hcons : TauCeti.Semigroups.IsChernoffConsistentOn U
      S.toStronglyContinuousSemigroup.generator D)
    (t : ℝ≥0) (f : B) :
    Tendsto (fun m : ℕ ↦ (U (t / (m : ℝ≥0)) ^ m) f) atTop (𝓝 (S t f)) :=
  S.toStronglyContinuousSemigroup.tendsto_chernoffApprox S.hasGrowthBound
    (TauCeti.Semigroups.IsChernoffPowerBounded.of_norm_le_one hU0 hU_contr) hcore hcons t f

/-- Strong convergence $U(t/m)^m f \to e^{t\Delta_0} f$ in $L^2(\mathbb{S}^d, d\sigma)$ as
$m \to \infty$ for $d \ge 1$ and $t \ge 0$ (Section 2, line 465). -/
theorem tendsto_chernoffApprox_sphericalHeatKernel {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    Tendsto (fun m : ℕ ↦ (sphericalHeatKernelCLM d (t / (m : ℝ)).toNNReal ^ m) f)
      atTop (𝓝 (sphericalHeatSemigroup d hd t.toNNReal f)) := by
  have h := chernoff_theorem_banach (sphericalHeatSemigroup d hd)
    (sphericalHeatKernelCLM_zero d) (fun s : ℝ≥0 ↦ norm_sphericalHeatKernelCLM_le_one d s)
    (hasCore_generator_sphericalHarmonicSpan d hd)
    (isChernoffConsistentOn_sphericalHeatKernelCLM d hd) t.toNNReal f
  refine h.congr fun m ↦ ?_
  have hdiv : t.toNNReal / (m : ℝ≥0) = (t / (m : ℝ)).toNNReal := by
    ext
    rw [NNReal.coe_div, NNReal.coe_natCast, Real.coe_toNNReal t ht,
      Real.coe_toNNReal (t / (m : ℝ)) (div_nonneg ht (Nat.cast_nonneg m))]
  rw [hdiv]

/-! ### 3. Multi-Site Spectral Heat Semigroup $e^{t\Delta}$ on $L^2((\mathbb{S}^d)^N)$ -/

/-- Multi-site harmonic mode index `Fin N → SingleSiteHarmonicIndex d`. -/
abbrev MultiSiteHarmonicIndex (d N : ℕ) : Type :=
  Fin N → SingleSiteHarmonicIndex d

/-- Tensor-product Hilbert basis of $L^2((\mathbb{S}^d)^N, d\sigma_1 \cdots d\sigma_N)$. -/
def multiSiteHarmonicBasis (d N : ℕ) :
    HilbertBasis (MultiSiteHarmonicIndex d N) ℝ (Lp ℝ 2 (rotorProductMeasure (d + 1) N)) :=
  TauCeti.piHilbertBasis (fun _ : Fin N ↦ singleSiteHarmonicBasis d)

theorem multiSiteHarmonicBasis_def (d N : ℕ) :
    multiSiteHarmonicBasis d N =
      TauCeti.piHilbertBasis (fun _ : Fin N ↦ singleSiteHarmonicBasis d) := by
  dsimp only [multiSiteHarmonicBasis]

/-- Multi-site Laplacian eigenvalue $\sum_{r=1}^N \ell_r(\ell_r + d - 1) \ge 0$. -/
def multiSiteLaplacianEigenvalue (d N : ℕ) (k : MultiSiteHarmonicIndex d N) : ℝ≥0 :=
  ∑ r : Fin N, sphericalLaplacianEigenvalue d (k r).1

/-- Multi-site spectral heat contraction semigroup $e^{t\Delta}$ on
$L^2((\mathbb{S}^d)^N, d\sigma_1 \cdots d\sigma_N)$ ($\Delta = \sum_{r=1}^N \Delta_r$). -/
def multiSiteHeatSemigroup (d N : ℕ) (_hd : 1 ≤ d) :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 (rotorProductMeasure (d + 1) N)) :=
  (TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication
    (by decide : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
    (multiSiteLaplacianEigenvalue d N)).similarIsometry
    (multiSiteHarmonicBasis d N).repr.symm

theorem multiSiteHeatSemigroup_repr_apply (d N : ℕ) (hd : 1 ≤ d) (t : ℝ≥0)
    (f : Lp ℝ 2 (rotorProductMeasure (d + 1) N)) (k : MultiSiteHarmonicIndex d N) :
    (multiSiteHarmonicBasis d N).repr (multiSiteHeatSemigroup d N hd t f) k =
      Real.exp (-((t : ℝ) * (multiSiteLaplacianEigenvalue d N k : ℝ))) *
        (multiSiteHarmonicBasis d N).repr f k := by
  simp only [multiSiteHeatSemigroup,
    TauCeti.Semigroups.ContractionSemigroup.similarIsometry_apply_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]
  exact TauCeti.Semigroups.ContractionSemigroup.ofLpMultiplication_apply_apply_apply
    (by decide : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) _ t _ k

/-- Elementary tensor product $\bigotimes_{r=1}^N f_r$ in $L^2((\mathbb{S}^d)^N)$. -/
def elementaryTensorLp (d N : ℕ) (f : Fin N → Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    Lp ℝ 2 (rotorProductMeasure (d + 1) N) :=
  TauCeti.L2piMul f

theorem elementaryTensorLp_def (d N : ℕ) (f : Fin N → Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    elementaryTensorLp d N f = TauCeti.L2piMul f := by
  dsimp only [elementaryTensorLp]

/-- Factorization $e^{t\Delta} (\bigotimes_{r=1}^N f_r) = \bigotimes_{r=1}^N e^{t\Delta_r} f_r$. -/
theorem multiSiteHeatSemigroup_elementaryTensorLp (d N : ℕ) (hd : 1 ≤ d) (t : ℝ≥0)
    (f : Fin N → Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    multiSiteHeatSemigroup d N hd t (elementaryTensorLp d N f) =
      elementaryTensorLp d N (fun r ↦ sphericalHeatSemigroup d hd t (f r)) := by
  apply (multiSiteHarmonicBasis d N).repr.injective
  ext k
  have h1 := TauCeti.piHilbertBasis_repr_L2piMul (fun _ : Fin N ↦ singleSiteHarmonicBasis d) f k
  have h2 := TauCeti.piHilbertBasis_repr_L2piMul (fun _ : Fin N ↦ singleSiteHarmonicBasis d)
    (fun r ↦ sphericalHeatSemigroup d hd t (f r)) k
  rw [multiSiteHeatSemigroup_repr_apply]
  change Real.exp (-((t : ℝ) * (multiSiteLaplacianEigenvalue d N k : ℝ))) *
      (TauCeti.piHilbertBasis (fun _ : Fin N ↦ singleSiteHarmonicBasis d)).repr
        (TauCeti.L2piMul f) k =
    (TauCeti.piHilbertBasis (fun _ : Fin N ↦ singleSiteHarmonicBasis d)).repr
      (TauCeti.L2piMul fun r ↦ sphericalHeatSemigroup d hd t (f r)) k
  rw [h1, h2]
  simp_rw [sphericalHeatSemigroup_repr_apply]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, multiSiteLaplacianEigenvalue, NNReal.coe_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]

theorem toLp_pi_prod_continuousMap (d N : ℕ) (φ : Fin N → C(RotorSphere (d + 1), ℝ)) :
    ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
        ⟨fun σ : RotorConfig (d + 1) N ↦ ∏ r : Fin N, φ r (σ r), by fun_prop⟩ =
      elementaryTensorLp d N
        (fun r ↦ ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ (φ r)) := by
  let μN := rotorProductMeasure (d + 1) N
  let μ := rotorSphereMeasure (d + 1)
  have hae_site : ∀ r : Fin N, ∀ᵐ σ ∂μN,
      (ContinuousMap.toLp 2 μ ℝ (φ r) : RotorSphere (d + 1) → ℝ) (σ r) = φ r (σ r) := fun r ↦
    (measurePreserving_eval (fun _ : Fin N ↦ μ) r).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (φ r))
  refine Lp.ext ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μN) (𝕜 := ℝ)
      (⟨fun σ : RotorConfig (d + 1) N ↦ ∏ r : Fin N, φ r (σ r), by fun_prop⟩ :
        C(RotorConfig (d + 1) N, ℝ)),
    TauCeti.coeFn_L2piMul (fun r ↦ ContinuousMap.toLp 2 μ ℝ (φ r)),
    ae_all_iff.mpr hae_site] with σ h1 h2 h3
  change (ContinuousMap.toLp 2 μN ℝ
      (⟨fun σ : RotorConfig (d + 1) N ↦ ∏ r : Fin N, φ r (σ r), by fun_prop⟩ :
        C(RotorConfig (d + 1) N, ℝ)) : RotorConfig (d + 1) N → ℝ) σ =
    (TauCeti.L2piMul (fun r ↦ ContinuousMap.toLp 2 μ ℝ (φ r)) :
      (Fin N → RotorSphere (d + 1)) → ℝ) σ
  rw [h1, h2, ContinuousMap.coe_mk]
  exact Finset.prod_congr rfl fun r _ ↦ (h3 r).symm

/-! ### 4. Dirichlet Form, Smooth Polynomial Evolution, Time Derivative, and Ergodicity -/

/-- Multi-site spherical Dirichlet form
$\int_{(\mathbb{S}^d)^N} \sum_{r=1}^N \langle \nabla_r f(\sigma), \nabla_r h(\sigma) \rangle
\, d\sigma_1 \cdots d\sigma_N$ (Section 2, lines 411–412). -/
def dirichletForm (d N : ℕ) (f h : RotorConfig (d + 1) N → ℝ) : ℝ :=
  ∫ σ : RotorConfig (d + 1) N,
    ∑ r : Fin N, ⟪siteSphereGrad d N r f σ, siteSphereGrad d N r h σ⟫
    ∂rotorProductMeasure (d + 1) N

theorem dirichletForm_def (d N : ℕ) (f h : RotorConfig (d + 1) N → ℝ) :
    dirichletForm d N f h =
      ∫ σ : RotorConfig (d + 1) N,
        ∑ r : Fin N, ⟪siteSphereGrad d N r f σ, siteSphereGrad d N r h σ⟫
        ∂rotorProductMeasure (d + 1) N := by simp only [dirichletForm]

theorem dirichletForm_nonneg_of_mem_rotorCone {d N : ℕ}
    {f h : RotorConfig (d + 1) N → ℝ}
    (hf : f ∈ RotorCone (d + 1) N) (hh : h ∈ RotorCone (d + 1) N) :
    0 ≤ dirichletForm d N f h :=
  dirichletForm_rotorCone_nonneg d N hf hh

/-- Multi-site spherical Laplacian $\Delta f(\sigma) = \sum_{r=1}^N (\Delta_r f)(\sigma)$. -/
def siteLaplacian (d N : ℕ) (f : RotorConfig (d + 1) N → ℝ) (σ : RotorConfig (d + 1) N) : ℝ :=
  ∑ r : Fin N,
    TauCeti.Manifold.laplaceBeltrami (𝓡 d)
      (fun u : RotorSphere (d + 1) ↦ f (Function.update σ r u)) (σ r)

theorem siteLaplacian_def (d N : ℕ) (f : RotorConfig (d + 1) N → ℝ)
    (σ : RotorConfig (d + 1) N) :
    siteLaplacian d N f σ =
      ∑ r : Fin N,
        TauCeti.Manifold.laplaceBeltrami (𝓡 d)
          (fun u : RotorSphere (d + 1) ↦ f (Function.update σ r u)) (σ r) := by
  simp only [siteLaplacian]

private def harmonicDecompSubmodule (d : ℕ) : Submodule ℝ C(RotorSphere (d + 1), ℝ) where
  carrier := { f | ∃ (D : ℕ) (Y : ℕ → C(RotorSphere (d + 1), ℝ)),
    (∀ ℓ, Y ℓ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) ∧
    f = ∑ ℓ ∈ Finset.range (D + 1), Y ℓ }
  zero_mem' := ⟨0, fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro f g ⟨D₁, Y₁, hY₁, rfl⟩ ⟨D₂, Y₂, hY₂, rfl⟩
    let Z (Y : ℕ → C(RotorSphere (d + 1), ℝ)) (D ℓ : ℕ) := if ℓ ≤ D then Y ℓ else 0
    have hZ_sum (Y : ℕ → C(RotorSphere (d + 1), ℝ)) {D M : ℕ} (hDM : D ≤ M) :
        ∑ ℓ ∈ Finset.range (D + 1), Y ℓ = ∑ ℓ ∈ Finset.range (M + 1), Z Y D ℓ := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hDM))]
      · exact Finset.sum_congr rfl fun ℓ hℓ ↦
          (ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)) h).symm
      · intro ℓ _ hnot; exact ite_eq_right_iff.mpr fun h ↦
          absurd h fun hle ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    refine ⟨max D₁ D₂, fun ℓ ↦ Z Y₁ D₁ ℓ + Z Y₂ D₂ ℓ, fun ℓ ↦ Submodule.add_mem _
      (by dsimp only [Z]; split_ifs; exacts [hY₁ ℓ, Submodule.zero_mem _])
      (by dsimp only [Z]; split_ifs; exacts [hY₂ ℓ, Submodule.zero_mem _]), ?_⟩
    rw [hZ_sum Y₁ (le_max_left D₁ D₂), hZ_sum Y₂ (le_max_right D₁ D₂), Finset.sum_add_distrib]
  smul_mem' := by
    rintro c f ⟨D, Y, hY, rfl⟩
    exact ⟨D, fun ℓ ↦ c • Y ℓ, fun ℓ ↦ Submodule.smul_mem _ c (hY ℓ), Finset.smul_sum⟩

private theorem harmonicDecomp_sphereEval (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    MvPolynomial.sphereEval P ∈ harmonicDecompSubmodule d := by
  have hle : (⨆ (ℓ : ℕ) (_ : ℓ ≤ P.totalDegree),
      MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) ≤ harmonicDecompSubmodule d := by
    refine iSup_le fun ℓ ↦ iSup_le fun _ f hf ↦ ⟨ℓ, fun k ↦ if k = ℓ then f else 0, fun k ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hk
      · subst hk; exact hf
      · exact Submodule.zero_mem _
    · rw [Finset.sum_eq_single ℓ] <;> simp_all
  exact hle (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule le_rfl)

private noncomputable def harmDeg (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) : ℕ :=
  Classical.choose (harmonicDecomp_sphereEval d P)

private noncomputable def harmComp (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) (ℓ : ℕ) :
    C(RotorSphere (d + 1), ℝ) :=
  Classical.choose (Classical.choose_spec (harmonicDecomp_sphereEval d P)) ℓ

private theorem harmComp_mem (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) (ℓ : ℕ) :
    harmComp d P ℓ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ :=
  (Classical.choose_spec (Classical.choose_spec (harmonicDecomp_sphereEval d P))).1 ℓ

private theorem sphereEval_eq_sum_harmComp (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    MvPolynomial.sphereEval P = ∑ ℓ ∈ Finset.range (harmDeg d P + 1), harmComp d P ℓ :=
  (Classical.choose_spec (Classical.choose_spec (harmonicDecomp_sphereEval d P))).2

private theorem contMDiff_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) {n : WithTop ℕ∞}
    {f : ι → RotorSphere (d + 1) → ℝ}
    (hf : ∀ i ∈ s, ContMDiff (𝓡 d) 𝓘(ℝ) n (f i)) :
    ContMDiff (𝓡 d) 𝓘(ℝ) n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact contMDiff_const
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem laplaceBeltrami_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → RotorSphere (d + 1) → ℝ}
    (hf : ∀ i ∈ s, ContMDiff (𝓡 d) 𝓘(ℝ) 2 (f i)) (σ : RotorSphere (d + 1)) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d) (∑ i ∈ s, f i) σ =
      ∑ i ∈ s, TauCeti.Manifold.laplaceBeltrami (𝓡 d) (f i) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      TauCeti.Manifold.laplaceBeltrami_add (𝓡 d) (hf a (Finset.mem_insert_self a s))
        (contMDiff_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def singleSiteHeatPoly (d : ℕ) (t : ℝ)
    (P : MvPolynomial (Fin (d + 1)) ℝ) : C(RotorSphere (d + 1), ℝ) :=
  ∑ ℓ ∈ Finset.range (harmDeg d P + 1),
    Real.exp (-t * (sphericalLaplacianEigenvalue d ℓ : ℝ)) • harmComp d P ℓ

private theorem singleSiteHeatPoly_zero (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    singleSiteHeatPoly d 0 P = MvPolynomial.sphereEval P := by
  simp [singleSiteHeatPoly, sphereEval_eq_sum_harmComp]

private theorem singleSiteHeatPoly_toLp {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t)
    (P : MvPolynomial (Fin (d + 1)) ℝ) :
    ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ (singleSiteHeatPoly d t P) =
      sphericalHeatSemigroup d hd t.toNNReal
        (ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ (MvPolynomial.sphereEval P)) := by
  rw [singleSiteHeatPoly, sphereEval_eq_sum_harmComp d P, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [map_smul, sphericalHeatSemigroup_toLp_of_mem_sphericalHarmonicSubmodule hd
    (harmComp_mem d P ℓ) t.toNNReal, Real.coe_toNNReal t ht, neg_mul]

private theorem contMDiff_singleSiteHeatPoly (d : ℕ) (t : ℝ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (singleSiteHeatPoly d t P : RotorSphere (d + 1) → ℝ) := by
  have heq : (singleSiteHeatPoly d t P : RotorSphere (d + 1) → ℝ) =
      ∑ ℓ ∈ Finset.range (harmDeg d P + 1),
        fun u ↦ Real.exp (-t * (sphericalLaplacianEigenvalue d ℓ : ℝ)) *
          (harmComp d P ℓ : RotorSphere (d + 1) → ℝ) u := by
    ext σ; simp [singleSiteHeatPoly, Finset.sum_apply]
  rw [heq]
  exact contMDiff_finset_sum _ fun ℓ _ ↦
    contMDiff_const.mul
      (MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule (harmComp_mem d P ℓ))

private theorem continuous_uncurry_singleSiteHeatPoly (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    Continuous (fun p : ℝ × RotorSphere (d + 1) ↦ singleSiteHeatPoly d p.1 P p.2) := by
  have heq : (fun p : ℝ × RotorSphere (d + 1) ↦ singleSiteHeatPoly d p.1 P p.2) =
      fun p ↦ ∑ ℓ ∈ Finset.range (harmDeg d P + 1),
        Real.exp (-p.1 * (sphericalLaplacianEigenvalue d ℓ : ℝ)) * harmComp d P ℓ p.2 := by
    ext p; simp [singleSiteHeatPoly, Finset.sum_apply]
  rw [heq]
  refine continuous_finset_sum _ fun ℓ _ ↦ ?_
  have hY_cont : Continuous (fun p : ℝ × RotorSphere (d + 1) ↦ harmComp d P ℓ p.2) :=
    (harmComp d P ℓ).continuous.comp continuous_snd
  fun_prop

private theorem continuous_sphereGrad_sphereEval (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    Continuous (sphereGrad d (MvPolynomial.sphereEval P : RotorSphere (d + 1) → ℝ)) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have heq : sphereGrad d (MvPolynomial.sphereEval (p + q) : RotorSphere (d + 1) → ℝ) =
        sphereGrad d (MvPolynomial.sphereEval p : RotorSphere (d + 1) → ℝ) +
          sphereGrad d (MvPolynomial.sphereEval q : RotorSphere (d + 1) → ℝ) := by
      ext σ
      have hfun : (MvPolynomial.sphereEval (p + q) : RotorSphere (d + 1) → ℝ) =
          (MvPolynomial.sphereEval p : RotorSphere (d + 1) → ℝ) +
            (MvPolynomial.sphereEval q : RotorSphere (d + 1) → ℝ) := by
        ext u; simp [MvPolynomial.sphereEval_apply]
      rw [hfun, sphereGrad_add d ((MvPolynomial.contMDiff_sphereEval p).mdifferentiable (by simp))
        ((MvPolynomial.contMDiff_sphereEval q).mdifferentiable (by simp)), Pi.add_apply]
    rw [heq]; exact hp.add hq
  | monomial n c =>
    have hfun : (MvPolynomial.sphereEval (MvPolynomial.monomial n c) :
        RotorSphere (d + 1) → ℝ) =
        c • fun u : RotorSphere (d + 1) ↦
          ∏ i : Fin (d + 1), ⟪EuclideanSpace.single i (1 : ℝ),
            (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ n i := by
      ext u
      simp [MvPolynomial.sphereEval_apply, MvPolynomial.eval_monomial, Finsupp.prod_pow,
        EuclideanSpace.inner_single_left]
    have hlin (i : Fin (d + 1)) : MDifferentiable (𝓡 d) 𝓘(ℝ)
        (fun u : RotorSphere (d + 1) ↦
          ⟪EuclideanSpace.single i (1 : ℝ), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫) :=
      fun u ↦ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contMDiff.mdifferentiable
        (n := ∞) (by simp) _ |>.comp u ((contMDiff_coe_sphere (n := d) (m := 1)).mdifferentiable
          one_ne_zero u)
    have hprod : sphereGrad d (MvPolynomial.sphereEval (MvPolynomial.monomial n c) :
        RotorSphere (d + 1) → ℝ) =
        fun σ : RotorSphere (d + 1) ↦ c • ∑ i : Fin (d + 1),
          ((∏ j ∈ Finset.univ.erase i, ⟪EuclideanSpace.single j (1 : ℝ),
              (σ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ n j) *
            ((n i : ℝ) * ⟪EuclideanSpace.single i (1 : ℝ),
              (σ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (n i - 1))) •
            (EuclideanSpace.single i (1 : ℝ) -
              ⟪EuclideanSpace.single i (1 : ℝ), (σ : EuclideanSpace ℝ (Fin (d + 1)))⟫ •
                (σ : EuclideanSpace ℝ (Fin (d + 1)))) := by
      funext σ
      rw [hfun, sphereGrad_smul, sphereGrad_finset_prod d Finset.univ
        (f := fun i (u : RotorSphere (d + 1)) ↦
          ⟪EuclideanSpace.single i (1 : ℝ), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ n i)
        (fun i _ u ↦ (hlin i u).pow (n i))]
      refine congrArg (c • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [sphereGrad_pow d (hlin i) (n i) σ, sphereGrad_inner_eq, smul_smul]
    rw [hprod]
    refine Continuous.const_smul
      (continuous_finset_sum Finset.univ (β := EuclideanSpace ℝ (Fin (d + 1))) fun i _ ↦ ?_) c
    fun_prop

private theorem continuous_sphereGrad_singleSiteHeatPoly (d : ℕ) (t : ℝ)
    (P : MvPolynomial (Fin (d + 1)) ℝ) :
    Continuous (sphereGrad d (singleSiteHeatPoly d t P : RotorSphere (d + 1) → ℝ)) := by
  have heq : sphereGrad d (singleSiteHeatPoly d t P : RotorSphere (d + 1) → ℝ) =
      fun σ ↦ ∑ ℓ ∈ Finset.range (harmDeg d P + 1),
        Real.exp (-t * (sphericalLaplacianEigenvalue d ℓ : ℝ)) •
          sphereGrad d (harmComp d P ℓ : RotorSphere (d + 1) → ℝ) σ := by
    funext σ
    have hfun : (singleSiteHeatPoly d t P : RotorSphere (d + 1) → ℝ) =
        fun u ↦ ∑ ℓ ∈ Finset.range (harmDeg d P + 1),
          Real.exp (-t * (sphericalLaplacianEigenvalue d ℓ : ℝ)) *
            (harmComp d P ℓ : RotorSphere (d + 1) → ℝ) u := by
      ext u; simp [singleSiteHeatPoly, Finset.sum_apply]
    rw [hfun, sphereGrad_finset_sum d (Finset.range (harmDeg d P + 1))
      (f := fun ℓ (u : RotorSphere (d + 1)) ↦
        Real.exp (-t * (sphericalLaplacianEigenvalue d ℓ : ℝ)) *
          (harmComp d P ℓ : RotorSphere (d + 1) → ℝ) u)
      fun ℓ _ u ↦ (mdifferentiable_const u).mul
        ((MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule
          (harmComp_mem d P ℓ)).mdifferentiable (n := ∞) (by simp) u)]
    exact Finset.sum_congr rfl fun ℓ _ ↦
      sphereGrad_smul d (Real.exp (-t * (sphericalLaplacianEigenvalue d ℓ : ℝ)))
        (harmComp d P ℓ : RotorSphere (d + 1) → ℝ) σ
  rw [heq]
  refine continuous_finset_sum _ fun ℓ _ ↦
    Continuous.const_smul ?_ (Real.exp (-t * (sphericalLaplacianEigenvalue d ℓ : ℝ)))
  obtain ⟨Q, _, hQ⟩ := (MvPolynomial.mem_sphericalHarmonicSubmodule_iff).mp (harmComp_mem d P ℓ)
  rw [← hQ]; exact continuous_sphereGrad_sphereEval d Q

private theorem laplaceBeltrami_singleSiteHeatPoly {d : ℕ} (hd : 1 ≤ d) (t : ℝ)
    (P : MvPolynomial (Fin (d + 1)) ℝ) (σ : RotorSphere (d + 1)) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d)
      (singleSiteHeatPoly d t P : RotorSphere (d + 1) → ℝ) σ =
      ∑ ℓ ∈ Finset.range (harmDeg d P + 1),
        (-(sphericalLaplacianEigenvalue d ℓ : ℝ)) *
          Real.exp (-t * (sphericalLaplacianEigenvalue d ℓ : ℝ)) * harmComp d P ℓ σ := by
  have heq : (singleSiteHeatPoly d t P : RotorSphere (d + 1) → ℝ) =
      ∑ ℓ ∈ Finset.range (harmDeg d P + 1),
        fun u ↦ Real.exp (-t * (sphericalLaplacianEigenvalue d ℓ : ℝ)) *
          (harmComp d P ℓ : RotorSphere (d + 1) → ℝ) u := by
    ext u; simp [singleSiteHeatPoly, Finset.sum_apply]
  rw [heq, laplaceBeltrami_finset_sum (Finset.range (harmDeg d P + 1))
    (f := fun ℓ u ↦ Real.exp (-t * (sphericalLaplacianEigenvalue d ℓ : ℝ)) *
      (harmComp d P ℓ : RotorSphere (d + 1) → ℝ) u)
    (fun ℓ _ ↦ contMDiff_const.mul
      ((MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule (harmComp_mem d P ℓ)).of_le
        two_le_infty))]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change TauCeti.Manifold.laplaceBeltrami (𝓡 d)
    (Real.exp (-t * (sphericalLaplacianEigenvalue d ℓ : ℝ)) •
      (harmComp d P ℓ : RotorSphere (d + 1) → ℝ)) σ = _
  rw [TauCeti.Manifold.laplaceBeltrami_smul (𝓡 d) _
      ((MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule (harmComp_mem d P ℓ)).of_le
        two_le_infty),
    MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule (harmComp_mem d P ℓ),
    coe_sphericalLaplacianEigenvalue hd ℓ]
  ring

private theorem hasDerivAt_singleSiteHeatPoly {d : ℕ} (hd : 1 ≤ d)
    (P : MvPolynomial (Fin (d + 1)) ℝ) (σ : RotorSphere (d + 1)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ singleSiteHeatPoly d s P σ)
      (TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (singleSiteHeatPoly d t P : RotorSphere (d + 1) → ℝ) σ) t := by
  rw [laplaceBeltrami_singleSiteHeatPoly hd t P σ]
  have heq : (fun s : ℝ ↦ singleSiteHeatPoly d s P σ) =
      fun s : ℝ ↦ ∑ ℓ ∈ Finset.range (harmDeg d P + 1),
        Real.exp (-s * (sphericalLaplacianEigenvalue d ℓ : ℝ)) * harmComp d P ℓ σ := by
    ext s; simp [singleSiteHeatPoly, Finset.sum_apply]
  rw [heq]
  refine HasDerivAt.fun_sum fun ℓ _ ↦ ?_
  let lam : ℝ := (sphericalLaplacianEigenvalue d ℓ : ℝ)
  have hd1 : HasDerivAt (fun s : ℝ ↦ -s * lam) (-lam) t := by
    simpa using ((hasDerivAt_id t).neg.mul_const lam)
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    ((Real.hasDerivAt_exp _).comp t hd1).mul_const (harmComp d P ℓ σ)

private theorem continuous_laplaceBeltrami_singleSiteHeatPoly {d : ℕ} (hd : 1 ≤ d)
    (P : MvPolynomial (Fin (d + 1)) ℝ) :
    Continuous (fun p : ℝ × RotorSphere (d + 1) ↦
      TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (singleSiteHeatPoly d p.1 P : RotorSphere (d + 1) → ℝ) p.2) := by
  simp_rw [laplaceBeltrami_singleSiteHeatPoly hd]
  refine continuous_finset_sum _ fun ℓ _ ↦ ?_
  have hY_cont : Continuous (fun p : ℝ × RotorSphere (d + 1) ↦ harmComp d P ℓ p.2) :=
    (harmComp d P ℓ).continuous.comp continuous_snd
  fun_prop

private noncomputable def coordMonomialPoly (d : ℕ) (a : Fin (d + 1) → ℕ) :
    MvPolynomial (Fin (d + 1)) ℝ :=
  ∏ i : Fin (d + 1), (MvPolynomial.X i) ^ (a i)

private theorem sphereEval_coordMonomialPoly (d : ℕ) (a : Fin (d + 1) → ℕ)
    (u : RotorSphere (d + 1)) :
    MvPolynomial.sphereEval (coordMonomialPoly d a) u =
      ∏ i : Fin (d + 1), ((u : EuclideanSpace ℝ (Fin (d + 1))).ofLp i) ^ (a i) := by
  simp [coordMonomialPoly, MvPolynomial.sphereEval_apply, MvPolynomial.eval_X]

private theorem exists_sitePoly_expansion {d N : ℕ} {g : RotorConfig (d + 1) N → ℝ}
    (hg : g ∈ RotorCone (d + 1) N) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (P : ι → Fin N → MvPolynomial (Fin (d + 1)) ℝ),
      ∀ σ : RotorConfig (d + 1) N,
        g σ = ∑ k : ι, c k * ∏ r : Fin N, MvPolynomial.sphereEval (P k r) (σ r) := by
  obtain ⟨ι₀, hfin₀, c₀, m₀, _, hgeq⟩ := hg
  choose ι₁ hfin₁ w₁ a₁ hmon using fun k : ι₀ ↦
    exists_coord_expansion_rotorMonomial (n := d + 1) (m₀ k)
  refine ⟨Σ k : ι₀, ι₁ k, inferInstance, fun p ↦ c₀ p.1 * w₁ p.1 p.2,
    fun p r ↦ coordMonomialPoly d (a₁ p.1 p.2 r), fun σ ↦ ?_⟩
  rw [hgeq σ, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hmon k).2 σ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [sphereEval_coordMonomialPoly]; ring

private def coneIdx {d N : ℕ} {g : RotorConfig (d + 1) N → ℝ} (hg : g ∈ RotorCone (d + 1) N) :
    Type := Classical.choose (exists_sitePoly_expansion hg)

private instance instFintypeConeIdx {d N : ℕ} {g : RotorConfig (d + 1) N → ℝ}
    (hg : g ∈ RotorCone (d + 1) N) : Fintype (coneIdx hg) :=
  Classical.choose (Classical.choose_spec (exists_sitePoly_expansion hg))

private def coneCoeff {d N : ℕ} {g : RotorConfig (d + 1) N → ℝ}
    (hg : g ∈ RotorCone (d + 1) N) : coneIdx hg → ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_sitePoly_expansion hg)))

private noncomputable def conePoly {d N : ℕ} {g : RotorConfig (d + 1) N → ℝ}
    (hg : g ∈ RotorCone (d + 1) N) : coneIdx hg → Fin N → MvPolynomial (Fin (d + 1)) ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_sitePoly_expansion hg))))

private theorem cone_eq {d N : ℕ} {g : RotorConfig (d + 1) N → ℝ}
    (hg : g ∈ RotorCone (d + 1) N) (σ : RotorConfig (d + 1) N) :
    g σ = ∑ k : coneIdx hg, coneCoeff hg k *
      ∏ r : Fin N, MvPolynomial.sphereEval (conePoly hg k r) (σ r) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_sitePoly_expansion hg)))) σ

/-- Explicit smooth polynomial evolution $e^{t\Delta} g$ for $g \in \mathcal{E}$ (and $0$ outside
$\mathcal{E}$), obtained by expanding $g$ into site-wise products of spherical harmonics and
scaling each degree-$\ell$ mode by $e^{-t\ell(\ell + d - 1)}$. -/
def multiSiteHeatSemigroupPoly (d N : ℕ) (t : ℝ) (g : RotorConfig (d + 1) N → ℝ)
    (σ : RotorConfig (d + 1) N) : ℝ := by
  classical
  exact if hg : g ∈ RotorCone (d + 1) N then
    ∑ k : coneIdx hg, coneCoeff hg k *
      ∏ r : Fin N, singleSiteHeatPoly d t (conePoly hg k r) (σ r)
  else 0

private theorem multiSiteHeatSemigroupPoly_of_mem {d N : ℕ} (t : ℝ)
    {g : RotorConfig (d + 1) N → ℝ} (hg : g ∈ RotorCone (d + 1) N)
    (σ : RotorConfig (d + 1) N) :
    multiSiteHeatSemigroupPoly d N t g σ =
      ∑ k : coneIdx hg, coneCoeff hg k *
        ∏ r : Fin N, singleSiteHeatPoly d t (conePoly hg k r) (σ r) := by
  classical
  simp [multiSiteHeatSemigroupPoly, hg]

private theorem multiSiteHeatSemigroupPoly_of_not_mem {d N : ℕ} (t : ℝ)
    {g : RotorConfig (d + 1) N → ℝ} (hg : g ∉ RotorCone (d + 1) N)
    (σ : RotorConfig (d + 1) N) :
    multiSiteHeatSemigroupPoly d N t g σ = 0 := by
  classical
  simp [multiSiteHeatSemigroupPoly, hg]

theorem continuous_multiSiteHeatSemigroupPoly (d N : ℕ) (t : ℝ)
    (g : RotorConfig (d + 1) N → ℝ) :
    Continuous (multiSiteHeatSemigroupPoly d N t g) := by
  by_cases hg : g ∈ RotorCone (d + 1) N
  · have heq : multiSiteHeatSemigroupPoly d N t g =
        fun σ ↦ ∑ k : coneIdx hg, coneCoeff hg k *
          ∏ r : Fin N, singleSiteHeatPoly d t (conePoly hg k r) (σ r) :=
      funext (multiSiteHeatSemigroupPoly_of_mem t hg)
    rw [heq]
    refine continuous_finset_sum _ fun k _ ↦
      Continuous.const_mul (continuous_finset_prod _ fun r _ ↦
        (singleSiteHeatPoly d t _).continuous.comp (continuous_apply r)) (coneCoeff hg k)
  · have heq : multiSiteHeatSemigroupPoly d N t g = 0 :=
      funext (multiSiteHeatSemigroupPoly_of_not_mem t hg)
    rw [heq]; exact continuous_zero

theorem multiSiteHeatSemigroupPoly_zero {d N : ℕ} {g : RotorConfig (d + 1) N → ℝ}
    (hg : g ∈ RotorCone (d + 1) N) :
    multiSiteHeatSemigroupPoly d N 0 g = g := by
  ext σ
  rw [multiSiteHeatSemigroupPoly_of_mem 0 hg, cone_eq hg σ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [singleSiteHeatPoly_zero]

theorem multiSiteHeatSemigroup_toLp_of_mem_rotorCone {d N : ℕ} (hd : 1 ≤ d)
    {g : RotorConfig (d + 1) N → ℝ} (hg : g ∈ RotorCone (d + 1) N)
    {t : ℝ} (ht : 0 ≤ t) :
    multiSiteHeatSemigroup d N hd t.toNNReal
        (ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
          ⟨g, continuous_of_mem_rotorCone hg⟩) =
      ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
        ⟨multiSiteHeatSemigroupPoly d N t g, continuous_multiSiteHeatSemigroupPoly d N t g⟩ := by
  have hg_cont : (⟨g, continuous_of_mem_rotorCone hg⟩ : C(RotorConfig (d + 1) N, ℝ)) =
      ∑ k : coneIdx hg, coneCoeff hg k •
        (⟨fun σ : RotorConfig (d + 1) N ↦
            ∏ r : Fin N, MvPolynomial.sphereEval (conePoly hg k r) (σ r),
          by fun_prop⟩ : C(RotorConfig (d + 1) N, ℝ)) := by
    ext σ; simp only [ContinuousMap.coe_mk, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, cone_eq hg σ]
  have hUt_cont : (⟨multiSiteHeatSemigroupPoly d N t g,
      continuous_multiSiteHeatSemigroupPoly d N t g⟩ : C(RotorConfig (d + 1) N, ℝ)) =
      ∑ k : coneIdx hg, coneCoeff hg k •
        (⟨fun σ : RotorConfig (d + 1) N ↦
            ∏ r : Fin N, singleSiteHeatPoly d t (conePoly hg k r) (σ r),
          by fun_prop⟩ : C(RotorConfig (d + 1) N, ℝ)) := by
    ext σ; simp only [ContinuousMap.coe_mk, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, multiSiteHeatSemigroupPoly_of_mem t hg]
  rw [hg_cont, hUt_cont, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, map_smul, toLp_pi_prod_continuousMap, toLp_pi_prod_continuousMap,
    multiSiteHeatSemigroup_elementaryTensorLp]
  exact congrArg (fun x ↦ coneCoeff hg k • elementaryTensorLp d N x)
    (funext fun r ↦ (singleSiteHeatPoly_toLp hd ht (conePoly hg k r)).symm)

private theorem multiSiteHeatPoly_update_eq {d N : ℕ} (t : ℝ)
    {g : RotorConfig (d + 1) N → ℝ} (hg : g ∈ RotorCone (d + 1) N)
    (σ : RotorConfig (d + 1) N) (r : Fin N) :
    (fun u : RotorSphere (d + 1) ↦ multiSiteHeatSemigroupPoly d N t g (Function.update σ r u)) =
      fun u : RotorSphere (d + 1) ↦ ∑ k : coneIdx hg, coneCoeff hg k *
        ((∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d t (conePoly hg k q) (σ q)) *
          singleSiteHeatPoly d t (conePoly hg k r) u) := by
  ext u
  rw [multiSiteHeatSemigroupPoly_of_mem t hg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]

theorem contMDiff_multiSiteHeatSemigroupPoly_update {d N : ℕ} (t : ℝ)
    (g : RotorConfig (d + 1) N → ℝ) (σ : RotorConfig (d + 1) N) (r : Fin N) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞
      (fun u : RotorSphere (d + 1) ↦
        multiSiteHeatSemigroupPoly d N t g (Function.update σ r u)) := by
  by_cases hg : g ∈ RotorCone (d + 1) N
  · rw [multiSiteHeatPoly_update_eq t hg σ r, ← Finset.sum_fn]
    refine contMDiff_finset_sum Finset.univ (n := ∞)
      (f := fun k (u : RotorSphere (d + 1)) ↦ coneCoeff hg k *
        ((∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d t (conePoly hg k q) (σ q)) *
          singleSiteHeatPoly d t (conePoly hg k r) u))
      fun k _ ↦ (contMDiff_const (c := coneCoeff hg k)).mul
        ((contMDiff_const (c := ∏ q ∈ Finset.univ.erase r,
          singleSiteHeatPoly d t (conePoly hg k q) (σ q))).mul
          (contMDiff_singleSiteHeatPoly d t (conePoly hg k r)))
  · have heq : (fun u : RotorSphere (d + 1) ↦
        multiSiteHeatSemigroupPoly d N t g (Function.update σ r u)) = 0 :=
      funext fun u ↦ multiSiteHeatSemigroupPoly_of_not_mem t hg _
    rw [heq]; exact contMDiff_const

theorem continuous_siteSphereGrad_multiSiteHeatSemigroupPoly (d N : ℕ) (t : ℝ)
    (g : RotorConfig (d + 1) N → ℝ) (r : Fin N) :
    Continuous (siteSphereGrad d N r (multiSiteHeatSemigroupPoly d N t g)) := by
  by_cases hg : g ∈ RotorCone (d + 1) N
  · have heq : siteSphereGrad d N r (multiSiteHeatSemigroupPoly d N t g) =
        fun σ ↦ ∑ k : coneIdx hg, coneCoeff hg k •
          ((∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d t (conePoly hg k q) (σ q)) •
            sphereGrad d (singleSiteHeatPoly d t (conePoly hg k r) :
              RotorSphere (d + 1) → ℝ) (σ r)) := by
      funext σ
      rw [siteSphereGrad_def, multiSiteHeatPoly_update_eq t hg σ r,
        sphereGrad_finset_sum d Finset.univ
          (fun k (u : RotorSphere (d + 1)) ↦ coneCoeff hg k *
            ((∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d t (conePoly hg k q) (σ q)) *
              singleSiteHeatPoly d t (conePoly hg k r) u))
          (fun k _ ↦ mdifferentiable_const.mul (mdifferentiable_const.mul
            ((contMDiff_singleSiteHeatPoly d t _).mdifferentiable (by simp))))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (sphereGrad_smul d _ _ (σ r)).trans
        (congrArg (coneCoeff hg k • ·) (sphereGrad_smul d _ _ (σ r)))
    rw [heq]
    refine continuous_finset_sum (s := Finset.univ)
      (f := fun k (σ : RotorConfig (d + 1) N) ↦ coneCoeff hg k •
        ((∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d t (conePoly hg k q) (σ q)) •
          sphereGrad d (singleSiteHeatPoly d t (conePoly hg k r) :
            RotorSphere (d + 1) → ℝ) (σ r)))
      fun k _ ↦ Continuous.const_smul (Continuous.smul
        (continuous_finset_prod _ fun q _ ↦
          (singleSiteHeatPoly d t (conePoly hg k q)).continuous.comp (continuous_apply q))
        ((continuous_sphereGrad_singleSiteHeatPoly d t (conePoly hg k r)).comp
          (continuous_apply r))) (coneCoeff hg k)
  · have heq : siteSphereGrad d N r (multiSiteHeatSemigroupPoly d N t g) = 0 := by
      funext σ; rw [siteSphereGrad_def]; simp_rw [multiSiteHeatSemigroupPoly_of_not_mem t hg]
      exact sphereGrad_const d 0 (σ r)
    rw [heq]; exact continuous_zero

private theorem laplaceBeltrami_multiSiteHeatPoly_update_eq {d N : ℕ} (t : ℝ)
    {g : RotorConfig (d + 1) N → ℝ} (hg : g ∈ RotorCone (d + 1) N)
    (σ : RotorConfig (d + 1) N) (r : Fin N) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d)
      (fun u : RotorSphere (d + 1) ↦ multiSiteHeatSemigroupPoly d N t g (Function.update σ r u))
      (σ r) =
      ∑ k : coneIdx hg, coneCoeff hg k *
        (TauCeti.Manifold.laplaceBeltrami (𝓡 d)
          (singleSiteHeatPoly d t (conePoly hg k r) : RotorSphere (d + 1) → ℝ) (σ r) *
          ∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d t (conePoly hg k q) (σ q)) := by
  have hk_md (k : coneIdx hg) : ContMDiff (𝓡 d) 𝓘(ℝ) 2
      (fun u : RotorSphere (d + 1) ↦ coneCoeff hg k *
        ((∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d t (conePoly hg k q) (σ q)) *
          singleSiteHeatPoly d t (conePoly hg k r) u)) :=
    (contMDiff_const (c := coneCoeff hg k)).mul
      ((contMDiff_const (c := ∏ q ∈ Finset.univ.erase r,
        singleSiteHeatPoly d t (conePoly hg k q) (σ q))).mul
        ((contMDiff_singleSiteHeatPoly d t (conePoly hg k r)).of_le two_le_infty))
  rw [multiSiteHeatPoly_update_eq t hg σ r, ← Finset.sum_fn,
    laplaceBeltrami_finset_sum Finset.univ
      (f := fun k (u : RotorSphere (d + 1)) ↦ coneCoeff hg k *
        ((∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d t (conePoly hg k q) (σ q)) *
          singleSiteHeatPoly d t (conePoly hg k r) u))
      (fun k _ ↦ hk_md k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := TauCeti.Manifold.laplaceBeltrami_smul (𝓡 d) (coneCoeff hg k)
    ((contMDiff_const (c := ∏ q ∈ Finset.univ.erase r,
      singleSiteHeatPoly d t (conePoly hg k q) (σ q))).mul
      ((contMDiff_singleSiteHeatPoly d t (conePoly hg k r)).of_le two_le_infty)) (σ r)
  have h2 := TauCeti.Manifold.laplaceBeltrami_smul (𝓡 d)
    (∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d t (conePoly hg k q) (σ q))
    ((contMDiff_singleSiteHeatPoly d t (conePoly hg k r)).of_le two_le_infty) (σ r)
  rw [show (fun u ↦ coneCoeff hg k * ((∏ q ∈ Finset.univ.erase r,
      singleSiteHeatPoly d t (conePoly hg k q) (σ q)) *
      singleSiteHeatPoly d t (conePoly hg k r) u)) =
    coneCoeff hg k • ((fun _ : RotorSphere (d + 1) ↦ ∏ q ∈ Finset.univ.erase r,
      singleSiteHeatPoly d t (conePoly hg k q) (σ q)) *
      (singleSiteHeatPoly d t (conePoly hg k r) : RotorSphere (d + 1) → ℝ)) from rfl, h1]
  change coneCoeff hg k * TauCeti.Manifold.laplaceBeltrami (𝓡 d)
    ((∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d t (conePoly hg k q) (σ q)) •
      (singleSiteHeatPoly d t (conePoly hg k r) : RotorSphere (d + 1) → ℝ)) (σ r) = _
  rw [h2]; ring

private theorem hasDerivAt_multiSiteHeatSemigroupPoly {d N : ℕ} (hd : 1 ≤ d)
    {g : RotorConfig (d + 1) N → ℝ} (hg : g ∈ RotorCone (d + 1) N)
    (σ : RotorConfig (d + 1) N) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ multiSiteHeatSemigroupPoly d N s g σ)
      (siteLaplacian d N (multiSiteHeatSemigroupPoly d N t g) σ) t := by
  have heq : (fun s : ℝ ↦ multiSiteHeatSemigroupPoly d N s g σ) =
      fun s ↦ ∑ k : coneIdx hg, coneCoeff hg k *
        ∏ r : Fin N, singleSiteHeatPoly d s (conePoly hg k r) (σ r) :=
    funext fun s ↦ multiSiteHeatSemigroupPoly_of_mem s hg σ
  rw [heq, siteLaplacian_def]
  simp_rw [laplaceBeltrami_multiSiteHeatPoly_update_eq t hg σ]
  rw [Finset.sum_comm]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  refine ((hasDerivAt_finset_prod Finset.univ fun r _ ↦
    hasDerivAt_singleSiteHeatPoly hd _ (σ r) t).const_mul _).congr_deriv ?_
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private theorem continuous_uncurry_siteLaplacian_summand_multiSiteHeatSemigroupPoly {d N : ℕ}
    (hd : 1 ≤ d) (g : RotorConfig (d + 1) N → ℝ) (r : Fin N) :
    Continuous (fun p : ℝ × RotorConfig (d + 1) N ↦
      TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun u : RotorSphere (d + 1) ↦
          multiSiteHeatSemigroupPoly d N p.1 g (Function.update p.2 r u))
        (p.2 r)) := by
  by_cases hg : g ∈ RotorCone (d + 1) N
  · have heq : (fun p : ℝ × RotorConfig (d + 1) N ↦
        TauCeti.Manifold.laplaceBeltrami (𝓡 d)
          (fun u : RotorSphere (d + 1) ↦
            multiSiteHeatSemigroupPoly d N p.1 g (Function.update p.2 r u))
          (p.2 r)) =
        fun p ↦ ∑ k : coneIdx hg, coneCoeff hg k *
          (TauCeti.Manifold.laplaceBeltrami (𝓡 d)
            (singleSiteHeatPoly d p.1 (conePoly hg k r) : RotorSphere (d + 1) → ℝ) (p.2 r) *
            ∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d p.1 (conePoly hg k q) (p.2 q)) :=
      funext fun p ↦ laplaceBeltrami_multiSiteHeatPoly_update_eq p.1 hg p.2 r
    rw [heq]
    refine continuous_finset_sum (s := Finset.univ)
      (f := fun k (p : ℝ × RotorConfig (d + 1) N) ↦ coneCoeff hg k *
        (TauCeti.Manifold.laplaceBeltrami (𝓡 d)
          (singleSiteHeatPoly d p.1 (conePoly hg k r) : RotorSphere (d + 1) → ℝ) (p.2 r) *
          ∏ q ∈ Finset.univ.erase r, singleSiteHeatPoly d p.1 (conePoly hg k q) (p.2 q)))
      fun k _ ↦ Continuous.const_mul (Continuous.mul ?_ ?_) (coneCoeff hg k)
    · exact (continuous_laplaceBeltrami_singleSiteHeatPoly hd _).comp
        (continuous_fst.prodMk ((continuous_apply r).comp continuous_snd))
    · exact continuous_finset_prod _ fun q _ ↦
        (continuous_uncurry_singleSiteHeatPoly d _).comp
          (continuous_fst.prodMk ((continuous_apply q).comp continuous_snd))
  · have heq : (fun p : ℝ × RotorConfig (d + 1) N ↦
        TauCeti.Manifold.laplaceBeltrami (𝓡 d)
          (fun u : RotorSphere (d + 1) ↦
            multiSiteHeatSemigroupPoly d N p.1 g (Function.update p.2 r u))
          (p.2 r)) = 0 := by
      funext p; simp_rw [multiSiteHeatSemigroupPoly_of_not_mem p.1 hg]
      exact TauCeti.Manifold.laplaceBeltrami_const (𝓡 d) 0 (p.2 r)
    rw [heq]; exact continuous_zero

private theorem continuous_siteLaplacian_summand_multiSiteHeatSemigroupPoly {d N : ℕ}
    (hd : 1 ≤ d) (t : ℝ) (g : RotorConfig (d + 1) N → ℝ) (r : Fin N) :
    Continuous (fun σ : RotorConfig (d + 1) N ↦
      TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun u : RotorSphere (d + 1) ↦ multiSiteHeatSemigroupPoly d N t g (Function.update σ r u))
        (σ r)) := by
  have hcomp : (fun σ : RotorConfig (d + 1) N ↦
      TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun u : RotorSphere (d + 1) ↦ multiSiteHeatSemigroupPoly d N t g (Function.update σ r u))
        (σ r)) =
      (fun p : ℝ × RotorConfig (d + 1) N ↦
        TauCeti.Manifold.laplaceBeltrami (𝓡 d)
          (fun u : RotorSphere (d + 1) ↦
            multiSiteHeatSemigroupPoly d N p.1 g (Function.update p.2 r u))
          (p.2 r)) ∘ (fun σ : RotorConfig (d + 1) N ↦ (t, σ)) := rfl
  rw [hcomp]
  exact (continuous_uncurry_siteLaplacian_summand_multiSiteHeatSemigroupPoly hd g r).comp
    (continuous_const.prodMk continuous_id)

theorem continuous_siteSphereGrad_of_mem_rotorCone {d N : ℕ}
    {f : RotorConfig (d + 1) N → ℝ} (hf : f ∈ RotorCone (d + 1) N) (r : Fin N) :
    Continuous (siteSphereGrad d N r f) := by
  simpa [multiSiteHeatSemigroupPoly_zero hf] using
    continuous_siteSphereGrad_multiSiteHeatSemigroupPoly d N 0 f r

private theorem continuous_siteLaplacian_summand_of_mem_rotorCone {d N : ℕ} (hd : 1 ≤ d)
    {f : RotorConfig (d + 1) N → ℝ} (hf : f ∈ RotorCone (d + 1) N) (r : Fin N) :
    Continuous (fun σ : RotorConfig (d + 1) N ↦
      TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun u : RotorSphere (d + 1) ↦ f (Function.update σ r u)) (σ r)) := by
  simpa [multiSiteHeatSemigroupPoly_zero hf] using
    continuous_siteLaplacian_summand_multiSiteHeatSemigroupPoly hd 0 f r

theorem continuous_siteLaplacian_of_mem_rotorCone {d N : ℕ} (hd : 1 ≤ d)
    {f : RotorConfig (d + 1) N → ℝ} (hf : f ∈ RotorCone (d + 1) N) :
    Continuous (siteLaplacian d N f) :=
  continuous_finset_sum _ fun r _ ↦ continuous_siteLaplacian_summand_of_mem_rotorCone hd hf r

theorem dirichletForm_eq_neg_integral_mul_siteLaplacian_right {d N : ℕ}
    {f h : RotorConfig (d + 1) N → ℝ}
    (hf_cont : Continuous f)
    (hf_md : ∀ (σ : RotorConfig (d + 1) N) (r : Fin N),
      ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun u : RotorSphere (d + 1) ↦ f (Function.update σ r u)))
    (hh_md : ∀ (σ : RotorConfig (d + 1) N) (r : Fin N),
      ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun u : RotorSphere (d + 1) ↦ h (Function.update σ r u)))
    (hf_grad : ∀ r : Fin N, Continuous (siteSphereGrad d N r f))
    (hh_grad : ∀ r : Fin N, Continuous (siteSphereGrad d N r h))
    (hh_lap_r : ∀ r : Fin N, Continuous (fun σ : RotorConfig (d + 1) N ↦
      TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun u : RotorSphere (d + 1) ↦ h (Function.update σ r u)) (σ r))) :
    dirichletForm d N f h =
      -∫ σ : RotorConfig (d + 1) N, f σ * siteLaplacian d N h σ
        ∂rotorProductMeasure (d + 1) N := by
  let μN := rotorProductMeasure (d + 1) N
  let μ := rotorSphereMeasure (d + 1)
  have hint_g : ∀ r : Fin N, Integrable (fun σ : RotorConfig (d + 1) N ↦
      ⟪siteSphereGrad d N r f σ, siteSphereGrad d N r h σ⟫) μN := fun r ↦
    integrable_of_continuous_rotorConfig ((hf_grad r).inner (hh_grad r))
  have hint_l : ∀ r : Fin N, Integrable (fun σ : RotorConfig (d + 1) N ↦
      f σ * TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun u : RotorSphere (d + 1) ↦ h (Function.update σ r u)) (σ r)) μN := fun r ↦
    integrable_of_continuous_rotorConfig (hf_cont.mul (hh_lap_r r))
  rw [dirichletForm_def, integral_finsetSum _ fun r _ ↦ hint_g r]
  simp_rw [siteLaplacian_def, Finset.mul_sum]
  rw [integral_finsetSum _ fun r _ ↦ hint_l r, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin N ↦ μ) r
  have hmap_g : ∫ σ, ⟪siteSphereGrad d N r f σ, siteSphereGrad d N r h σ⟫
      ∂(Measure.pi fun _ : Fin N ↦ μ) =
      ∫ q, ⟪siteSphereGrad d N r f (Function.update q.1 r q.2),
        siteSphereGrad d N r h (Function.update q.1 r q.2)⟫
      ∂((Measure.pi fun _ : Fin N ↦ μ).prod μ) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (hint_g r).aestronglyMeasurable)
  have hmap_l : ∫ σ, f σ * TauCeti.Manifold.laplaceBeltrami (𝓡 d)
      (fun u : RotorSphere (d + 1) ↦ h (Function.update σ r u)) (σ r)
      ∂(Measure.pi fun _ : Fin N ↦ μ) =
      ∫ q, f (Function.update q.1 r q.2) * TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun u : RotorSphere (d + 1) ↦ h (Function.update (Function.update q.1 r q.2) r u))
        (Function.update q.1 r q.2 r)
      ∂((Measure.pi fun _ : Fin N ↦ μ).prod μ) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (hint_l r).aestronglyMeasurable)
  have hint_prod_g : Integrable (fun q : RotorConfig (d + 1) N × RotorSphere (d + 1) ↦
      ⟪siteSphereGrad d N r f (Function.update q.1 r q.2),
        siteSphereGrad d N r h (Function.update q.1 r q.2)⟫)
      ((Measure.pi fun _ : Fin N ↦ μ).prod μ) :=
    (hmp.integrable_comp (hint_g r).aestronglyMeasurable).mpr (hint_g r)
  have hint_prod_l : Integrable (fun q : RotorConfig (d + 1) N × RotorSphere (d + 1) ↦
      f (Function.update q.1 r q.2) * TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun u : RotorSphere (d + 1) ↦ h (Function.update (Function.update q.1 r q.2) r u))
        (Function.update q.1 r q.2 r))
      ((Measure.pi fun _ : Fin N ↦ μ).prod μ) :=
    (hmp.integrable_comp (hint_l r).aestronglyMeasurable).mpr (hint_l r)
  change ∫ σ, ⟪siteSphereGrad d N r f σ, siteSphereGrad d N r h σ⟫
      ∂(Measure.pi fun _ : Fin N ↦ μ) =
    -∫ σ, f σ * TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun u : RotorSphere (d + 1) ↦ h (Function.update σ r u)) (σ r)
      ∂(Measure.pi fun _ : Fin N ↦ μ)
  rw [hmap_g, hmap_l, integral_prod _ hint_prod_g, integral_prod _ hint_prod_l, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
  dsimp only [μ]; simp only [siteSphereGrad_def, Function.update_idem, Function.update_self]
  have hsymm_int : (∫ y : RotorSphere (d + 1),
      ⟪sphereGrad d (fun u ↦ f (Function.update σ r u)) y,
        sphereGrad d (fun u ↦ h (Function.update σ r u)) y⟫ ∂rotorSphereMeasure (d + 1)) =
      ∫ y : RotorSphere (d + 1),
        ⟪sphereGrad d (fun u ↦ h (Function.update σ r u)) y,
          sphereGrad d (fun u ↦ f (Function.update σ r u)) y⟫ ∂rotorSphereMeasure (d + 1) :=
    integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)
  rw [hsymm_int, integral_inner_sphereGrad_eq_neg_integral_mul_laplaceBeltrami d
    (hh_md σ r) ((hf_md σ r).of_le one_le_two)]
  congr 1; exact integral_congr_ae (ae_of_all _ fun u ↦ mul_comm _ _)

private lemma contMDiff_of_mem_rotorCone_update {d N : ℕ}
    {f : RotorConfig (d + 1) N → ℝ} (hf : f ∈ RotorCone (d + 1) N)
    (σ : RotorConfig (d + 1) N) (r : Fin N) :
    ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun u : RotorSphere (d + 1) ↦ f (Function.update σ r u)) := by
  have h0 := (contMDiff_multiSiteHeatSemigroupPoly_update 0 f σ r).of_le two_le_infty
  rwa [multiSiteHeatSemigroupPoly_zero hf] at h0

private theorem inner_toLp_rotorProduct {d N : ℕ} (f g : C(RotorConfig (d + 1) N, ℝ)) :
    ⟪ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ f,
      ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ g⟫ =
      ∫ σ : RotorConfig (d + 1) N, f σ * g σ ∂rotorProductMeasure (d + 1) N := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := rotorProductMeasure (d + 1) N) (𝕜 := ℝ) f,
    ContinuousMap.coeFn_toLp (p := 2) (μ := rotorProductMeasure (d + 1) N) (𝕜 := ℝ) g] with σ h1 h2
  rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

private theorem norm_toLp_one_rotorProduct (d N : ℕ) :
    ‖ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
      (1 : C(RotorConfig (d + 1) N, ℝ))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    inner_toLp_rotorProduct]; simp [probReal_univ]

theorem dirichletForm_eq_neg_inner_siteLaplacian_left {d N : ℕ} (hd : 1 ≤ d)
    {f : RotorConfig (d + 1) N → ℝ} (hf : f ∈ RotorCone (d + 1) N)
    {h : RotorConfig (d + 1) N → ℝ} (hh_cont : Continuous h)
    (hh_md : ∀ (σ : RotorConfig (d + 1) N) (r : Fin N),
      ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun u : RotorSphere (d + 1) ↦ h (Function.update σ r u)))
    (hh_grad : ∀ r : Fin N, Continuous (siteSphereGrad d N r h)) :
    dirichletForm d N f h =
      -⟪ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
          ⟨siteLaplacian d N f, continuous_siteLaplacian_of_mem_rotorCone hd hf⟩,
        ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ ⟨h, hh_cont⟩⟫ := by
  have hsymm : dirichletForm d N f h = dirichletForm d N h f := by
    rw [dirichletForm_def, dirichletForm_def]
    exact integral_congr_ae (ae_of_all _ fun σ ↦ Finset.sum_congr rfl fun r _ ↦ real_inner_comm _ _)
  rw [hsymm, dirichletForm_eq_neg_integral_mul_siteLaplacian_right hh_cont hh_md
    (contMDiff_of_mem_rotorCone_update hf) hh_grad (continuous_siteSphereGrad_of_mem_rotorCone hf)
    (continuous_siteLaplacian_summand_of_mem_rotorCone hd hf), inner_toLp_rotorProduct]
  congr 1; exact integral_congr_ae (ae_of_all _ fun σ ↦ mul_comm _ _)

theorem dirichletForm_eq_neg_inner_siteLaplacian_of_mem_rotorCone {d N : ℕ} (hd : 1 ≤ d)
    {f : RotorConfig (d + 1) N → ℝ} (hf : f ∈ RotorCone (d + 1) N)
    {h : RotorConfig (d + 1) N → ℝ} (hh : h ∈ RotorCone (d + 1) N) :
    dirichletForm d N f h =
      -⟪ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
          ⟨siteLaplacian d N f, continuous_siteLaplacian_of_mem_rotorCone hd hf⟩,
        ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
          ⟨h, continuous_of_mem_rotorCone hh⟩⟫ :=
  dirichletForm_eq_neg_inner_siteLaplacian_left hd hf (continuous_of_mem_rotorCone hh)
    (contMDiff_of_mem_rotorCone_update hh) (continuous_siteSphereGrad_of_mem_rotorCone hh)

/-- **Time derivative of $\langle f, e^{t\Delta} g\rangle$** (Section 2, line 411):
for $d \ge 1$, $f, g \in \mathcal{E}$, and $t > 0$,
$$\frac{d}{dt}\langle f, e^{t\Delta} g\rangle =
-\int_{(\mathbb{S}^d)^N} \sum_{r=1}^N \langle \nabla_r f(\sigma),
\nabla_r (e^{t\Delta} g)(\sigma)\rangle\, d\sigma_1 \cdots d\sigma_N.$$ -/
theorem hasDerivAt_inner_multiSiteHeatSemigroup {d N : ℕ} (hd : 1 ≤ d)
    {f g : RotorConfig (d + 1) N → ℝ}
    (hf : f ∈ RotorCone (d + 1) N) (hg : g ∈ RotorCone (d + 1) N)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦
        ⟪ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
            ⟨f, continuous_of_mem_rotorCone hf⟩,
          multiSiteHeatSemigroup d N hd s.toNNReal
            (ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
              ⟨g, continuous_of_mem_rotorCone hg⟩)⟫)
      (-dirichletForm d N f (multiSiteHeatSemigroupPoly d N t g)) t := by
  let μN := rotorProductMeasure (d + 1) N
  let F : ℝ → RotorConfig (d + 1) N → ℝ := fun s σ ↦ f σ * multiSiteHeatSemigroupPoly d N s g σ
  let F' : ℝ → RotorConfig (d + 1) N → ℝ :=
    fun s σ ↦ f σ * siteLaplacian d N (multiSiteHeatSemigroupPoly d N s g) σ
  have hcont_poly : Continuous (fun p : ℝ × RotorConfig (d + 1) N ↦
      multiSiteHeatSemigroupPoly d N p.1 g p.2) := by
    simp_rw [multiSiteHeatSemigroupPoly_of_mem _ hg]
    exact continuous_finset_sum _ fun k _ ↦ continuous_const.mul (continuous_finset_prod _ fun r _ ↦
      (continuous_uncurry_singleSiteHeatPoly d _).comp
        (continuous_fst.prodMk ((continuous_apply r).comp continuous_snd)))
  have hF_cont : Continuous (Function.uncurry F) :=
    ((continuous_of_mem_rotorCone hf).comp continuous_snd).mul hcont_poly
  have hF'_cont : Continuous (Function.uncurry F') :=
    ((continuous_of_mem_rotorCone hf).comp continuous_snd).mul
      (continuous_finset_sum _ fun r _ ↦
        continuous_uncurry_siteLaplacian_summand_multiSiteHeatSemigroupPoly hd g r)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hF'_cont.continuousOn (s := Icc (t - 1) (t + 1) ×ˢ Set.univ))
  have hderiv_int : HasDerivAt (fun s : ℝ ↦ ∫ σ : RotorConfig (d + 1) N, F s σ ∂μN)
      (∫ σ : RotorConfig (d + 1) N, F' t σ ∂μN) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun s ↦
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (integrable_of_continuous_rotorConfig (hF_cont.comp (continuous_const.prodMk continuous_id)))
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun σ s hs ↦ by
        have hs' : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        refine (hB (s, σ) ⟨⟨?_, ?_⟩, trivial⟩).trans (le_max_left B 0) <;>
          linarith [(abs_lt.mp hs').1, (abs_lt.mp hs').2])
      (integrable_const (max B 0))
      (ae_of_all _ fun σ s _ ↦
        (hasDerivAt_multiSiteHeatSemigroupPoly hd hg σ s).const_mul (f σ))).2
  have hev_eq : (fun s : ℝ ↦
      ⟪ContinuousMap.toLp 2 μN ℝ ⟨f, continuous_of_mem_rotorCone hf⟩,
        multiSiteHeatSemigroup d N hd s.toNNReal
          (ContinuousMap.toLp 2 μN ℝ ⟨g, continuous_of_mem_rotorCone hg⟩)⟫) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∫ σ : RotorConfig (d + 1) N, F s σ ∂μN := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    rw [multiSiteHeatSemigroup_toLp_of_mem_rotorCone hd hg hs.le, inner_toLp_rotorProduct]; rfl
  rw [dirichletForm_eq_neg_integral_mul_siteLaplacian_right (continuous_of_mem_rotorCone hf)
    (contMDiff_of_mem_rotorCone_update hf)
    (fun σ r ↦ (contMDiff_multiSiteHeatSemigroupPoly_update t g σ r).of_le two_le_infty)
    (continuous_siteSphereGrad_of_mem_rotorCone hf)
    (continuous_siteSphereGrad_multiSiteHeatSemigroupPoly d N t g)
    (continuous_siteLaplacian_summand_multiSiteHeatSemigroupPoly hd t g), neg_neg]
  exact hderiv_int.congr_of_eventuallyEq hev_eq

/-- Uniform boundedness extension (`3ε` argument) for strong convergence of contractions on a
dense submodule along any filter. -/
theorem tendsto_of_dense_contraction {H α : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D : Submodule ℝ H} (hD : Dense (D : Set H)) {l : Filter α}
    (T : α → H →L[ℝ] H) (hT : ∀ᶠ a in l, ‖T a‖ ≤ 1)
    (P : H →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    (hlim : ∀ y ∈ D, Tendsto (fun a : α ↦ T a y) l (𝓝 (P y))) (x : H) :
    Tendsto (fun a : α ↦ T a x) l (𝓝 (P x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨y, hy_ball, hyD⟩ := Metric.dense_iff.mp hD x (ε / 3) (by positivity)
  have hy_dist : ‖y - x‖ < ε / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  have hx_dist : ‖x - y‖ < ε / 3 := by rwa [norm_sub_rev]
  filter_upwards [hT, Metric.tendsto_nhds.mp (hlim y hyD) (ε / 3) (by positivity)] with a hTa hya
  rw [dist_eq_norm] at hya ⊢
  have h1 : ‖T a x - T a y‖ ≤ ε / 3 := by
    rw [← map_sub]; exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hTa hx_dist.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h3 : ‖P y - P x‖ ≤ ε / 3 := by
    rw [← map_sub]; exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hP hy_dist.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  linarith [norm_sub_le_norm_sub_add_norm_sub (T a x) (T a y) (P x),
    norm_sub_le_norm_sub_add_norm_sub (T a y) (P y) (P x)]

private theorem tendsto_multiSiteHeatSemigroup_atTop_basis {d N : ℕ} (hd : 1 ≤ d)
    (k : MultiSiteHarmonicIndex d N) :
    Tendsto
      (fun t : ℝ ↦ multiSiteHeatSemigroup d N hd t.toNNReal (multiSiteHarmonicBasis d N k))
      atTop
      (𝓝 (⟪ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
            (1 : C(RotorConfig (d + 1) N, ℝ)),
          multiSiteHarmonicBasis d N k⟫ •
        ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ
          (1 : C(RotorConfig (d + 1) N, ℝ)))) := by
  let μN := rotorProductMeasure (d + 1) N
  let μ := rotorSphereMeasure (d + 1)
  let oneN : Lp ℝ 2 μN := ContinuousMap.toLp 2 μN ℝ (1 : C(RotorConfig (d + 1) N, ℝ))
  let oneS : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (1 : C(RotorSphere (d + 1), ℝ))
  have honeN_eq : oneN = elementaryTensorLp d N (fun _ : Fin N ↦ oneS) := by
    have h1 : (1 : C(RotorConfig (d + 1) N, ℝ)) =
        ⟨fun σ ↦ ∏ r : Fin N, (1 : C(RotorSphere (d + 1), ℝ)) (σ r), by fun_prop⟩ := by ext; simp
    simpa only [oneN, oneS, h1] using
      toLp_pi_prod_continuousMap d N (fun _ : Fin N ↦ (1 : C(RotorSphere (d + 1), ℝ)))
  by_cases hzero : ∀ r : Fin N, (k r).1 = 0
  · have hlam0 : multiSiteLaplacianEigenvalue d N k = 0 := by
      rw [multiSiteLaplacianEigenvalue]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [hzero r, sphericalLaplacianEigenvalue_zero]
    have hconst_t (t : ℝ) :
        multiSiteHeatSemigroup d N hd t.toNNReal (multiSiteHarmonicBasis d N k) =
          multiSiteHarmonicBasis d N k := by
      apply (multiSiteHarmonicBasis d N).repr.injective; ext j
      rw [multiSiteHeatSemigroup_repr_apply, HilbertBasis.repr_self]
      by_cases hj : j = k <;> simp [hlam0, lp.single_apply, hj]
    have hcomp : ∀ r : Fin N, ∃ c_r : ℝ, singleSiteHarmonicBasis d (k r) = c_r • oneS := by
      intro r
      have hmem := MvPolynomial.sphericalHarmonicHilbertBasis_mem (σ := Fin (d + 1)) (k r)
      rw [hzero r, MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff] at hmem
      obtain ⟨Y, hY, hYeq⟩ := hmem
      have hYeq' : ContinuousMap.toLp 2 μ ℝ Y = singleSiteHarmonicBasis d (k r) := hYeq
      obtain ⟨P, hP, rfl⟩ := (MvPolynomial.mem_sphericalHarmonicSubmodule_iff).mp hY
      obtain ⟨hPhom, _⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hP
      have hP_eq : P = MvPolynomial.C (P.coeff 0) := by
        rcases eq_or_ne P 0 with rfl | hP0
        · simp
        · exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hPhom.totalDegree hP0)
      refine ⟨P.coeff 0, ?_⟩; rw [← hYeq']
      have hY_const : MvPolynomial.sphereEval P = (P.coeff 0) • (1 : C(_, ℝ)) := by
        ext u; conv_lhs => rw [hP_eq]
        simp
      rw [hY_const, map_smul]
    choose c hc using hcomp
    have hbk_span : multiSiteHarmonicBasis d N k = (∏ r : Fin N, c r) • oneN := by
      have hb_eq : multiSiteHarmonicBasis d N k =
          elementaryTensorLp d N (fun r ↦ singleSiteHarmonicBasis d (k r)) :=
        TauCeti.piHilbertBasis_apply (fun _ : Fin N ↦ singleSiteHarmonicBasis d) k
      rw [hb_eq, honeN_eq, elementaryTensorLp_def]; simp_rw [hc]
      change TauCeti.L2piMul (fun r ↦ c r • oneS) =
        (∏ r : Fin N, c r) • TauCeti.L2piMul (fun _ : Fin N ↦ oneS)
      have hae_smul : ∀ r : Fin N, ∀ᵐ σ ∂(Measure.pi fun _ : Fin N ↦ μ),
          ((c r • oneS : Lp ℝ 2 μ) : RotorSphere (d + 1) → ℝ) (σ r) =
            c r * (oneS : RotorSphere (d + 1) → ℝ) (σ r) := fun r ↦
        (measurePreserving_eval (fun _ : Fin N ↦ μ) r).quasiMeasurePreserving.ae
          (Lp.coeFn_smul (c r) oneS)
      refine Lp.ext ?_
      filter_upwards [TauCeti.coeFn_L2piMul (fun r ↦ c r • oneS),
        Lp.coeFn_smul (∏ r : Fin N, c r) (TauCeti.L2piMul (fun _ : Fin N ↦ oneS)),
        TauCeti.coeFn_L2piMul (fun _ : Fin N ↦ oneS), ae_all_iff.mpr hae_smul] with σ h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [h4 r]
    have hproj : ⟪oneN, multiSiteHarmonicBasis d N k⟫ • oneN = multiSiteHarmonicBasis d N k := by
      rw [hbk_span, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_toLp_one_rotorProduct, one_pow, mul_one]
    have heq_fun :
        (fun t : ℝ ↦ multiSiteHeatSemigroup d N hd t.toNNReal (multiSiteHarmonicBasis d N k)) =
          fun _ ↦ ⟪oneN, multiSiteHarmonicBasis d N k⟫ • oneN :=
      funext fun t ↦ (hconst_t t).trans hproj.symm
    rw [heq_fun]; exact tendsto_const_nhds
  · push Not at hzero
    obtain ⟨r₀, hr₀⟩ := hzero
    have hlam_pos : 0 < (multiSiteLaplacianEigenvalue d N k : ℝ) := by
      rw [NNReal.coe_pos, multiSiteLaplacianEigenvalue]
      exact Finset.sum_pos' (fun _ _ ↦ by positivity)
        ⟨r₀, Finset.mem_univ r₀, sphericalLaplacianEigenvalue_pos hd hr₀⟩
    have hinner0 : ⟪oneN, multiSiteHarmonicBasis d N k⟫ = 0 := by
      have hb_eq : multiSiteHarmonicBasis d N k =
          elementaryTensorLp d N (fun r ↦ singleSiteHarmonicBasis d (k r)) :=
        TauCeti.piHilbertBasis_apply (fun _ : Fin N ↦ singleSiteHarmonicBasis d) k
      rw [honeN_eq, hb_eq, elementaryTensorLp_def]
      change ⟪TauCeti.L2piMul (fun _ : Fin N ↦ oneS),
        TauCeti.L2piMul (fun r ↦ singleSiteHarmonicBasis d (k r))⟫ = 0
      rw [TauCeti.inner_L2piMul]
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      have honeS_mem : oneS ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) 0 :=
        MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr
          ⟨MvPolynomial.sphereEval (1 : MvPolynomial (Fin (d + 1)) ℝ),
            MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero, by rw [map_one]; rfl⟩
      exact MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin (d + 1))
        (Ne.symm hr₀) ⟨oneS, honeS_mem⟩
        ⟨singleSiteHarmonicBasis d (k r₀), MvPolynomial.sphericalHarmonicHilbertBasis_mem (k r₀)⟩
    rw [hinner0, zero_smul]
    have hlim_exp : Tendsto
        (fun t : ℝ ↦ Real.exp (-(t * (multiSiteLaplacianEigenvalue d N k : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hlam_pos))
    have hlim_smul := hlim_exp.smul (tendsto_const_nhds (x := multiSiteHarmonicBasis d N k))
    rw [zero_smul] at hlim_smul
    refine hlim_smul.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
    apply (multiSiteHarmonicBasis d N).repr.injective; ext j
    rw [multiSiteHeatSemigroup_repr_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      Real.coe_toNNReal t ht, HilbertBasis.repr_self]
    by_cases hj : j = k <;> simp [lp.single_apply, hj]

/-- **Large-time ergodicity** (Section 2, line 409): for $d \ge 1$ and continuous
$f, g : (\mathbb{S}^d)^N \to \mathbb{R}$,
$$\lim_{t \to \infty} \langle f, e^{t\Delta} g\rangle_{L^2((\mathbb{S}^d)^N)} = (E f)(E g).$$ -/
theorem tendsto_inner_multiSiteHeatSemigroup_atTop {d N : ℕ} (hd : 1 ≤ d)
    {f g : RotorConfig (d + 1) N → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Tendsto
      (fun t : ℝ ↦
        ⟪ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ ⟨f, hf⟩,
          multiSiteHeatSemigroup d N hd t.toNNReal
            (ContinuousMap.toLp 2 (rotorProductMeasure (d + 1) N) ℝ ⟨g, hg⟩)⟫)
      atTop
      (𝓝 (rotorExpectation (d + 1) N f * rotorExpectation (d + 1) N g)) := by
  let μN := rotorProductMeasure (d + 1) N
  let H := Lp ℝ 2 μN
  let oneN : H := ContinuousMap.toLp 2 μN ℝ (1 : C(RotorConfig (d + 1) N, ℝ))
  let fLp : H := ContinuousMap.toLp 2 μN ℝ ⟨f, hf⟩
  let gLp : H := ContinuousMap.toLp 2 μN ℝ ⟨g, hg⟩
  let P : H →L[ℝ] H := ContinuousLinearMap.smulRight (innerSL ℝ oneN) oneN
  have hP_norm : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    dsimp only [P, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [norm_smul, Real.norm_eq_abs, norm_toLp_one_rotorProduct, mul_one]
    exact (abs_real_inner_le_norm oneN x).trans (by rw [norm_toLp_one_rotorProduct, one_mul])
  let D : Submodule ℝ H := Submodule.span ℝ (Set.range (multiSiteHarmonicBasis d N))
  have hD_dense : Dense (D : Set H) := dense_iff_closure_eq.mpr
    ((Submodule.topologicalClosure_coe D).symm.trans
      (congrArg SetLike.coe (multiSiteHarmonicBasis d N).dense_span))
  have hD_lim : ∀ x ∈ D,
      Tendsto (fun t : ℝ ↦ multiSiteHeatSemigroup d N hd t.toNNReal x) atTop (𝓝 (P x)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact tendsto_multiSiteHeatSemigroup_atTop_basis hd k
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add u v _ _ hu hv => simp only [map_add]; exact hu.add hv
    | smul c u _ hu => simp only [map_smul]; exact hu.const_smul c
  have hg_lim := tendsto_of_dense_contraction hD_dense
    (fun t : ℝ ↦ multiSiteHeatSemigroup d N hd t.toNNReal)
    (Eventually.of_forall fun t ↦ (multiSiteHeatSemigroup d N hd).contracting t.toNNReal)
    P hP_norm hD_lim gLp
  have hinner_lim : Tendsto (fun t : ℝ ↦ ⟪fLp, multiSiteHeatSemigroup d N hd t.toNNReal gLp⟫) atTop
      (𝓝 ⟪fLp, P gLp⟫) :=
    ((continuous_const (y := fLp) (X := H)).inner
      (continuous_id : Continuous fun y : H ↦ y)).continuousAt.tendsto.comp hg_lim
  have hlim_eq : ⟪fLp, P gLp⟫ = rotorExpectation (d + 1) N f * rotorExpectation (d + 1) N g := by
    dsimp only [P, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, fLp, gLp]
    rw [inner_smul_right, inner_toLp_rotorProduct, inner_toLp_rotorProduct,
      rotorExpectation_def, rotorExpectation_def]; simp [mul_comm]
  rwa [hlim_eq] at hinner_lim

end Papers.arxiv_2209_11850
end
