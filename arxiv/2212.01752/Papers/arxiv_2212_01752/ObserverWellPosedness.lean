module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Tarek Ahmed Ali,
   "Sampled-Data Observer Design for Linear Kuramoto-Sivashinsky Systems with Non-Local Output",
   arXiv:2212.01752, https://arxiv.org/abs/2212.01752. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2212_01752.InhomogeneousEvolution
public import Papers.arxiv_2212_01752.SpectralSetup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Augmented Hilbert Space, Maximal Monotonicity, and Sampled-Data Observer Well-Posedness

This module formalizes in Lean with standard axioms the augmented Hilbert space $\bar{H}$, the
unbounded linear operators $B$, $\tilde{B}$, $P$, and $A$, maximal monotonicity of $A + \sigma I$,
strongly continuous semigroup generation for $-A$ and $-B$, and global sampled-data closed-loop
well-posedness and regularity for `arXiv:2212.01752v1`.

## Main declarations

* `Papers.«arxiv-2212.01752».HBar`, `Papers.«arxiv-2212.01752».mkHBar`,
  `Papers.«arxiv-2212.01752».hbarU`, `Papers.«arxiv-2212.01752».hbarUHat`,
  `Papers.«arxiv-2212.01752».hbarW`: augmented Hilbert space
  $\bar{H} = (L^2((0, 1)))^2 \times \mathbb{R}$, constructor, and bounded projections.
* `Papers.«arxiv-2212.01752».ksPlantOpH4`, `Papers.«arxiv-2212.01752».ksPlantOp`,
  `Papers.«arxiv-2212.01752».observerGainProfile`, `Papers.«arxiv-2212.01752».ksTildeOpH4`,
  `Papers.«arxiv-2212.01752».predictorKernel`, `Papers.«arxiv-2212.01752».predictorOp`,
  `Papers.«arxiv-2212.01752».ksAugmentedDomain`, `Papers.«arxiv-2212.01752».ksAugmentedOp`,
  `Papers.«arxiv-2212.01752».ksAugmentedForcing`: linear plant operator $B$, observer spatial
  profile $\varphi$, perturbed operator $\tilde{B}$, predictor kernel $k$ and operator $P$,
  augmented domain $D(A)$, augmented operator $A$, and augmented forcing.
* `Papers.«arxiv-2212.01752».ksMonotoneShift`,
  `Papers.«arxiv-2212.01752».inner_ksAugmentedOp_shift_ge`,
  `Papers.«arxiv-2212.01752».isSetMonotone_ksAugmentedOp_shift`,
  `Papers.«arxiv-2212.01752».exists_shift_isMaximalMonotone`,
  `Papers.«arxiv-2212.01752».exists_ksAugmentedSemigroup`,
  `Papers.«arxiv-2212.01752».exists_ksPlantSemigroup`: maximal monotonicity of $A + \sigma I$ and
  strongly continuous semigroup generation for $-A$ and $-B$.
* `Papers.«arxiv-2212.01752».plantOutput`, `Papers.«arxiv-2212.01752».predictorReset`,
  `Papers.«arxiv-2212.01752».IsSampledDataSolution`,
  `Papers.«arxiv-2212.01752».IsSampledDataSolution.contDiffOn_uHat_Ioo`,
  `Papers.«arxiv-2212.01752».IsSampledDataSolution.isGlobalEvolutionSol_plant`,
  `Papers.«arxiv-2212.01752».exists_unique_sampledDataSolution`: sampled-data output, predictor
  reset map, global existence, uniqueness, and $C^1$ / piecewise-$C^1$ regularity.

## Source correspondence

In `arxiv_version.tex` (`arXiv:2212.01752v1`):
* Section 3, equations (11)–(19) (lines 263–317): `HBar`, `mkHBar`, `hbarU`, `hbarUHat`, `hbarW`,
  `ksPlantOpH4`, `ksPlantOp`, `observerGainProfile`, `ksTildeOpH4`, `predictorKernel`,
  `predictorOp`, `ksAugmentedDomain`, `ksAugmentedOp`, `ksAugmentedForcing`, `plantOutput`,
  `predictorReset`, `IsSampledDataSolution`.
* Section 3 and Section 5, Proposition 1 (lines 323–345, 512–568): `ksMonotoneShift`,
  `inner_ksAugmentedOp_shift_ge`, `isSetMonotone_ksAugmentedOp_shift`,
  `exists_shift_isMaximalMonotone`, `exists_ksAugmentedSemigroup`, `exists_ksPlantSemigroup`,
  `exists_unique_sampledDataSolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01752

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Matrix Real Topology

/-! ### 1. Augmented Hilbert Space `HBar` and Unbounded Operator `A` -/

section AugmentedSpaceAndOperator

/-- The augmented Hilbert space `H̄ = (L²((0, 1)))² × ℝ`, modeled as
`WithLp 2 (WithLp 2 (L2Unit × L2Unit) × ℝ)`. -/
abbrev HBar : Type := WithLp 2 (WithLp 2 (L2Unit × L2Unit) × ℝ)

/-- Constructor `mkHBar u uHat w` of elements in the augmented Hilbert space `H̄`. -/
def mkHBar (u uHat : L2Unit) (w : ℝ) : HBar :=
  WithLp.toLp 2 (WithLp.toLp 2 (u, uHat), w)

/-- Definitional unfolding of `mkHBar`. -/
theorem mkHBar_def (u uHat : L2Unit) (w : ℝ) :
    mkHBar u uHat w = WithLp.toLp 2 (WithLp.toLp 2 (u, uHat), w) := by rfl

/-- Bounded linear projection onto the plant state `u ∈ L²((0, 1))` from `H̄`. -/
def hbarU : HBar →L[ℝ] L2Unit :=
  (WithLp.fstL 2 ℝ L2Unit L2Unit).comp (WithLp.fstL 2 ℝ (WithLp 2 (L2Unit × L2Unit)) ℝ)

/-- Definitional unfolding of `hbarU`. -/
theorem hbarU_def :
    hbarU =
      (WithLp.fstL 2 ℝ L2Unit L2Unit).comp (WithLp.fstL 2 ℝ (WithLp 2 (L2Unit × L2Unit)) ℝ) := by
  rfl

/-- Bounded linear projection onto the observer state `uHat ∈ L²((0, 1))` from `H̄`. -/
def hbarUHat : HBar →L[ℝ] L2Unit :=
  (WithLp.sndL 2 ℝ L2Unit L2Unit).comp (WithLp.fstL 2 ℝ (WithLp 2 (L2Unit × L2Unit)) ℝ)

/-- Definitional unfolding of `hbarUHat`. -/
theorem hbarUHat_def :
    hbarUHat =
      (WithLp.sndL 2 ℝ L2Unit L2Unit).comp (WithLp.fstL 2 ℝ (WithLp 2 (L2Unit × L2Unit)) ℝ) := by
  rfl

/-- Bounded linear projection onto the scalar predictor state `w ∈ ℝ` from `H̄`. -/
def hbarW : HBar →L[ℝ] ℝ := WithLp.sndL 2 ℝ (WithLp 2 (L2Unit × L2Unit)) ℝ

/-- Definitional unfolding of `hbarW`. -/
theorem hbarW_def : hbarW = WithLp.sndL 2 ℝ (WithLp 2 (L2Unit × L2Unit)) ℝ := by rfl

/-- Evaluation of `hbarU` on `mkHBar u uHat w`. -/
@[simp, grind =]
theorem hbarU_mkHBar (u uHat : L2Unit) (w : ℝ) : hbarU (mkHBar u uHat w) = u := by rfl

/-- Evaluation of `hbarUHat` on `mkHBar u uHat w`. -/
@[simp, grind =]
theorem hbarUHat_mkHBar (u uHat : L2Unit) (w : ℝ) : hbarUHat (mkHBar u uHat w) = uHat := by rfl

/-- Evaluation of `hbarW` on `mkHBar u uHat w`. -/
@[simp, grind =]
theorem hbarW_mkHBar (u uHat : L2Unit) (w : ℝ) : hbarW (mkHBar u uHat w) = w := by rfl

/-- Reconstruction of any `v : HBar` from its three projections `(hbarU v, hbarUHat v, hbarW v)`. -/
@[simp, grind =]
theorem mkHBar_projections (v : HBar) : mkHBar (hbarU v) (hbarUHat v) (hbarW v) = v := by rfl

/-- Extensionality principle for `HBar` in terms of `hbarU`, `hbarUHat`, and `hbarW`. -/
theorem hbar_ext {v₁ v₂ : HBar} (hu : hbarU v₁ = hbarU v₂) (huHat : hbarUHat v₁ = hbarUHat v₂)
    (hw : hbarW v₁ = hbarW v₂) : v₁ = v₂ := by
  rw [← mkHBar_projections v₁, ← mkHBar_projections v₂, hu, huHat, hw]

/-- `mkHBar` preserves addition componentwise. -/
theorem mkHBar_add (u₁ u₂ uHat₁ uHat₂ : L2Unit) (w₁ w₂ : ℝ) :
    mkHBar u₁ uHat₁ w₁ + mkHBar u₂ uHat₂ w₂ = mkHBar (u₁ + u₂) (uHat₁ + uHat₂) (w₁ + w₂) := by
  rfl

/-- `mkHBar` preserves real scalar multiplication componentwise. -/
theorem mkHBar_smul (a : ℝ) (u uHat : L2Unit) (w : ℝ) :
    a • mkHBar u uHat w = mkHBar (a • u) (a • uHat) (a * w) := by rfl

/-- Exact inner product on `HBar` in terms of its three components. -/
theorem inner_hbar_eq (v₁ v₂ : HBar) :
    ⟪v₁, v₂⟫_ℝ =
      ⟪hbarU v₁, hbarU v₂⟫_ℝ + ⟪hbarUHat v₁, hbarUHat v₂⟫_ℝ + hbarW v₁ * hbarW v₂ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change (⟪hbarU v₁, hbarU v₂⟫_ℝ + ⟪hbarUHat v₁, hbarUHat v₂⟫_ℝ) + hbarW v₂ * hbarW v₁ = _
  ring

/-- Exact inner product on `HBar` evaluated at `mkHBar`. -/
theorem inner_mkHBar (u₁ u₂ uHat₁ uHat₂ : L2Unit) (w₁ w₂ : ℝ) :
    ⟪mkHBar u₁ uHat₁ w₁, mkHBar u₂ uHat₂ w₂⟫_ℝ =
      ⟪u₁, u₂⟫_ℝ + ⟪uHat₁, uHat₂⟫_ℝ + w₁ * w₂ := by
  rw [inner_hbar_eq, hbarU_mkHBar, hbarU_mkHBar, hbarUHat_mkHBar, hbarUHat_mkHBar, hbarW_mkHBar,
    hbarW_mkHBar]

/-- Exact squared Hilbert norm on `HBar` in terms of its three components. -/
theorem norm_sq_hbar_eq (v : HBar) :
    ‖v‖ ^ 2 = ‖hbarU v‖ ^ 2 + ‖hbarUHat v‖ ^ 2 + hbarW v ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rfl

/-- Exact squared Hilbert norm on `HBar` evaluated at `mkHBar`. -/
theorem norm_sq_mkHBar (u uHat : L2Unit) (w : ℝ) :
    ‖mkHBar u uHat w‖ ^ 2 = ‖u‖ ^ 2 + ‖uHat‖ ^ 2 + w ^ 2 := by
  rw [norm_sq_hbar_eq, hbarU_mkHBar, hbarUHat_mkHBar, hbarW_mkHBar]

/-- Smoothness of `mkHBar` from smooth component trajectories on a set `s ⊆ ℝ`. -/
theorem contDiffOn_mkHBar {n : WithTop ℕ∞} {s : Set ℝ} {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hu : ContDiffOn ℝ n u s) (huHat : ContDiffOn ℝ n uHat s) (hw : ContDiffOn ℝ n w s) :
    ContDiffOn ℝ n (fun τ ↦ mkHBar (u τ) (uHat τ) (w τ)) s := by
  have h1 : ContDiffOn ℝ n (fun τ ↦ WithLp.toLp 2 (u τ, uHat τ)) s :=
    WithLp.contDiff_toLp.comp_contDiffOn (hu.prodMk huHat)
  exact WithLp.contDiff_toLp.comp_contDiffOn (h1.prodMk hw)

/-- Bounded fourth-order linear Kuramoto–Sivashinsky operator `B u = u'''' + q u''` from
`H⁴((0, 1))` to `L²((0, 1))`. -/
def ksPlantOpH4 (q : ℝ) : H4Unit →L[ℝ] L2Unit := deriv4L2 + q • deriv2L2

/-- Definitional unfolding of `ksPlantOpH4`. -/
theorem ksPlantOpH4_def (q : ℝ) : ksPlantOpH4 q = deriv4L2 + q • deriv2L2 := by rfl

/-- Pointwise evaluation of `ksPlantOpH4`. -/
@[grind =]
theorem ksPlantOpH4_apply (q : ℝ) (u : H4Unit) :
    ksPlantOpH4 q u = deriv4L2 u + q • deriv2L2 u := by rfl

/-- Spectral action of `ksPlantOpH4` on a cosine mode `cosineModeH4 n`:
`B φ_n = -μ_n φ_n`. -/
theorem ksPlantOpH4_cosineModeH4 (q : ℝ) (n : ℕ) :
    ksPlantOpH4 q (cosineModeH4 n) = (-ksEigenvalue q n) • cosineBasis n := by
  rw [ksPlantOpH4_apply, deriv4L2_cosineModeH4, deriv2L2_cosineModeH4, smul_smul, ← add_smul,
    ksEigenvalue_def]
  congr 1; ring

/-- Spectral pairing of `ksPlantOpH4 q u` against `cosineBasis n` for `u ∈ ksDomainSubmodule`:
`⟪φ_n, B u⟫ = -μ_n ⟪φ_n, u⟫`. -/
theorem inner_cosineBasis_ksPlantOpH4 {q : ℝ} {u : H4Unit} (hu : u ∈ ksDomainSubmodule) (n : ℕ) :
    ⟪cosineBasis n, ksPlantOpH4 q u⟫_ℝ = -ksEigenvalue q n * ⟪cosineBasis n, valL2 u⟫_ℝ := by
  rw [ksPlantOpH4_apply, inner_add_right, real_inner_smul_right, inner_cosineBasis_deriv4L2 hu n,
    inner_cosineBasis_deriv2L2 hu n, ksEigenvalue_def]
  ring

/-- Unbounded linear plant operator `B : D(B) ⊂ L²((0, 1)) → L²((0, 1))` with domain `ksDomainL2`.
-/
def ksPlantOp (q : ℝ) : L2Unit →ₗ.[ℝ] L2Unit where
  domain := ksDomainL2
  toFun :=
    (ksPlantOpH4 q).toLinearMap.comp (ksDomainSubmodule.subtype.comp ksDomainEquiv.symm.toLinearMap)

/-- Domain of `ksPlantOp q` is `ksDomainL2`. -/
@[simp, grind =]
theorem ksPlantOp_domain (q : ℝ) : (ksPlantOp q).domain = ksDomainL2 := by rfl

/-- Evaluation of `ksPlantOp q` on `valL2 u` for `u ∈ ksDomainSubmodule`. -/
theorem ksPlantOp_apply_valL2 (q : ℝ) {u : H4Unit} (hu : u ∈ ksDomainSubmodule)
    (huL2 : valL2 u ∈ (ksPlantOp q).domain :=
      ksPlantOp_domain q ▸ mem_ksDomainL2_iff.mpr ⟨u, hu, rfl⟩) :
    ksPlantOp q ⟨valL2 u, huL2⟩ = ksPlantOpH4 q u := by
  change ksPlantOpH4 q (ksDomainEquiv.symm ⟨valL2 u, huL2⟩).1 = ksPlantOpH4 q u
  have hsub : (ksDomainEquiv.symm ⟨valL2 u, huL2⟩).1 = u :=
    valL2_injective (valL2_ksDomainEquiv_symm ⟨valL2 u, huL2⟩)
  rw [hsub]

/-- Spatial observer gain profile `φ = ∑_{n = 0}^N L_n φ_n ∈ L²((0, 1))`. -/
def observerGainProfile (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) : L2Unit :=
  ∑ i : Fin (N + 1), (L i 0) • cosineBasis i

/-- Definitional unfolding of `observerGainProfile`. -/
theorem observerGainProfile_def (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) :
    observerGainProfile N L = ∑ i : Fin (N + 1), (L i 0) • cosineBasis i := by rfl

/-- Fourier cosine coefficients of `observerGainProfile N L`. -/
theorem inner_cosineBasis_observerGainProfile (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (n : ℕ) :
    ⟪cosineBasis n, observerGainProfile N L⟫_ℝ =
      if hn : n < N + 1 then L ⟨n, hn⟩ 0 else 0 := by
  rw [observerGainProfile_def, inner_sum]
  by_cases hn : n < N + 1
  · rw [dite_eq_left hn]
    have hterm : ∀ i : Fin (N + 1),
        ⟪cosineBasis n, L i 0 • cosineBasis i⟫_ℝ = if i = ⟨n, hn⟩ then L i 0 else 0 := fun i ↦ by
      rw [real_inner_smul_right, orthonormal_iff_ite.mp cosineBasis.orthonormal n (i : ℕ)]
      by_cases hi : i = ⟨n, hn⟩
      · subst hi; simp
      · have hne : n ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
        simp [hi, hne]
    simp [hterm]
  · rw [dite_eq_right hn]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : n ≠ (i : ℕ) := fun h ↦ hn (h ▸ i.2)
    rw [real_inner_smul_right, orthonormal_iff_ite.mp cosineBasis.orthonormal n (i : ℕ),
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

/-- Squared `L²` norm of `observerGainProfile N L` equals `∑_i L_{i, 0}²`. -/
theorem norm_observerGainProfile_sq (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) :
    ‖observerGainProfile N L‖ ^ 2 = ∑ i : Fin (N + 1), (L i 0) ^ 2 := by
  have hterm : ∀ i j : Fin (N + 1),
      ⟪(L i 0) • cosineBasis i, (L j 0) • cosineBasis j⟫_ℝ =
        if i = j then (L i 0) ^ 2 else 0 := fun i j ↦ by
    rw [real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp cosineBasis.orthonormal (i : ℕ) (j : ℕ)]
    by_cases hij : i = j
    · subst hij; simp [sq]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hij, hne]
  rw [← real_inner_self_eq_norm_sq, observerGainProfile_def, sum_inner]
  simp_rw [inner_sum, hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `modalProj N` fixes `observerGainProfile N L`. -/
@[grind =]
theorem modalProj_observerGainProfile (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) :
    modalProj N (observerGainProfile N L) = observerGainProfile N L := by
  rw [modalProj_apply_inner_left, observerGainProfile_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← observerGainProfile_def, inner_cosineBasis_observerGainProfile, dite_eq_left i.2]

/-- Perturbed observer spatial operator `B̃ u = B u - ⟪G c, u⟫ • φ` from `H⁴((0, 1))` to
`L²((0, 1))`. -/
def ksTildeOpH4 (q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) :
    H4Unit →L[ℝ] L2Unit :=
  ksPlantOpH4 q -
    ((innerSL ℝ (modalProj N c)).comp valL2).smulRight (observerGainProfile N L)

/-- Definitional unfolding of `ksTildeOpH4`. -/
theorem ksTildeOpH4_def (q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) :
    ksTildeOpH4 q c N L =
      ksPlantOpH4 q -
        ((innerSL ℝ (modalProj N c)).comp valL2).smulRight (observerGainProfile N L) := by
  rfl

/-- Pointwise evaluation of `ksTildeOpH4`. -/
@[grind =]
theorem ksTildeOpH4_apply (q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (u : H4Unit) :
    ksTildeOpH4 q c N L u =
      ksPlantOpH4 q u - ⟪modalProj N c, valL2 u⟫_ℝ • observerGainProfile N L := by
  rfl

/-- Inter-sample predictor kernel `k = r G_N c + ∑_{n = 0}^N μ_n c_n φ_n ∈ L²((0, 1))`. -/
def predictorKernel (q : ℝ) (c : L2Unit) (N : ℕ) (r : ℝ) : L2Unit :=
  r • modalProj N c +
    ∑ i : Fin (N + 1), (ksEigenvalue q i * outputCoeff c i) • cosineBasis i

/-- Definitional unfolding of `predictorKernel`. -/
theorem predictorKernel_def (q : ℝ) (c : L2Unit) (N : ℕ) (r : ℝ) :
    predictorKernel q c N r =
      r • modalProj N c +
        ∑ i : Fin (N + 1), (ksEigenvalue q i * outputCoeff c i) • cosineBasis i := by
  rfl

/-- Fourier cosine coefficients of `predictorKernel q c N r`. -/
theorem inner_cosineBasis_predictorKernel (q : ℝ) (c : L2Unit) (N : ℕ) (r : ℝ) (n : ℕ) :
    ⟪cosineBasis n, predictorKernel q c N r⟫_ℝ =
      if n < N + 1 then (r + ksEigenvalue q n) * outputCoeff c n else 0 := by
  rw [predictorKernel_def, inner_add_right, real_inner_smul_right, inner_cosineBasis_modalProj,
    inner_sum]
  by_cases hn : n < N + 1
  · have hterm : ∀ i : Fin (N + 1),
        ⟪cosineBasis n, (ksEigenvalue q i * outputCoeff c i) • cosineBasis i⟫_ℝ =
          if i = ⟨n, hn⟩ then ksEigenvalue q i * outputCoeff c i else 0 := fun i ↦ by
      rw [real_inner_smul_right, orthonormal_iff_ite.mp cosineBasis.orthonormal n (i : ℕ)]
      by_cases hi : i = ⟨n, hn⟩
      · subst hi; simp
      · have hne : n ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
        simp [hi, hne]
    simp_rw [hterm]
    simp only [hn, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, outputCoeff_eq_inner_left]
    ring
  · have hzero : ∀ i : Fin (N + 1),
        ⟪cosineBasis n, (ksEigenvalue q i * outputCoeff c i) • cosineBasis i⟫_ℝ = 0 := fun i ↦ by
      have hne : n ≠ (i : ℕ) := fun h ↦ hn (h ▸ i.2)
      rw [real_inner_smul_right, orthonormal_iff_ite.mp cosineBasis.orthonormal n (i : ℕ),
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    simp_rw [hzero]
    simp [hn]

/-- Continuous linear predictor functional `P u = ⟪k, u⟫` on `L²((0, 1))`. -/
def predictorOp (q : ℝ) (c : L2Unit) (N : ℕ) (r : ℝ) : L2Unit →L[ℝ] ℝ :=
  innerSL ℝ (predictorKernel q c N r)

/-- Definitional unfolding of `predictorOp`. -/
theorem predictorOp_def (q : ℝ) (c : L2Unit) (N : ℕ) (r : ℝ) :
    predictorOp q c N r = innerSL ℝ (predictorKernel q c N r) := by rfl

/-- Pointwise evaluation of `predictorOp`. -/
@[simp, grind =]
theorem predictorOp_apply (q : ℝ) (c : L2Unit) (N : ℕ) (r : ℝ) (u : L2Unit) :
    predictorOp q c N r u = ⟪predictorKernel q c N r, u⟫_ℝ := by rfl

/-- Modal matrix formula for `predictorOp q c N r`:
`P u = ((C_N (A_N + r I)) *ᵥ Q_N u) 0`. -/
theorem predictorOp_eq_matrix_mulVec (q : ℝ) (c : L2Unit) (N : ℕ) (r : ℝ) (u : L2Unit) :
    predictorOp q c N r u =
      ((ksOutputMatrix c N * (ksModeMatrix q N + r • 1)) *ᵥ (modalCoord N u).ofLp) 0 := by
  have hsum : predictorKernel q c N r =
      ∑ i : Fin (N + 1), ((r + ksEigenvalue q i) * outputCoeff c i) • cosineBasis i := by
    rw [predictorKernel_def, modalProj_apply_inner_left, ← Fin.sum_univ_eq_sum_range,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← add_smul, outputCoeff_eq_inner_left]
    congr 1; ring
  rw [predictorOp_apply, hsum, sum_inner]
  simp only [real_inner_smul_left, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.add_apply,
    ksOutputMatrix_apply, ksModeMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    modalCoord_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : (∑ x : Fin (N + 1),
      outputCoeff c x * ((if x = i then ksEigenvalue q x else 0) +
        r * (if x = i then 1 else 0))) =
      outputCoeff c i * (ksEigenvalue q i + r) := by
    have hcongr : ∀ x : Fin (N + 1),
        outputCoeff c x * ((if x = i then ksEigenvalue q x else 0) +
          r * (if x = i then 1 else 0)) =
          if x = i then outputCoeff c i * (ksEigenvalue q i + r) else 0 := fun x ↦ by
      split_ifs with hx
      · subst hx; ring
      · ring
    simp_rw [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hrow]
  ring

/-- Domain `D(A) = X² × ℝ` of the unbounded augmented operator `A` in `H̄`. -/
def ksAugmentedDomain : Submodule ℝ HBar :=
  ksDomainL2.comap hbarU.toLinearMap ⊓ ksDomainL2.comap hbarUHat.toLinearMap

/-- Definitional unfolding of `ksAugmentedDomain`. -/
theorem ksAugmentedDomain_def :
    ksAugmentedDomain =
      ksDomainL2.comap hbarU.toLinearMap ⊓ ksDomainL2.comap hbarUHat.toLinearMap := by rfl

/-- Membership characterization for `ksAugmentedDomain`. -/
@[simp, grind =]
theorem mem_ksAugmentedDomain_iff {v : HBar} :
    v ∈ ksAugmentedDomain ↔ hbarU v ∈ ksDomainL2 ∧ hbarUHat v ∈ ksDomainL2 :=
  Submodule.mem_inf

/-- Membership of `mkHBar (valL2 u) (valL2 uHat) w` in `ksAugmentedDomain` when
`u, uHat ∈ ksDomainSubmodule`. -/
theorem mkHBar_mem_ksAugmentedDomain {u uHat : H4Unit} (hu : u ∈ ksDomainSubmodule)
    (huHat : uHat ∈ ksDomainSubmodule) (w : ℝ) :
    mkHBar (valL2 u) (valL2 uHat) w ∈ ksAugmentedDomain :=
  mem_ksAugmentedDomain_iff.mpr
    ⟨mem_ksDomainL2_iff.mpr ⟨u, hu, rfl⟩, mem_ksDomainL2_iff.mpr ⟨uHat, huHat, rfl⟩⟩

private def ksAugmentedLinearOn (q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (r : ℝ) : ksAugmentedDomain →ₗ[ℝ] HBar where
  toFun v :=
    let uH4 := (ksDomainEquiv.symm ⟨hbarU v.1, (mem_ksAugmentedDomain_iff.mp v.2).1⟩).1
    let uHatH4 := (ksDomainEquiv.symm ⟨hbarUHat v.1, (mem_ksAugmentedDomain_iff.mp v.2).2⟩).1
    mkHBar (ksPlantOpH4 q uH4)
      (ksTildeOpH4 q c N L uHatH4 + hbarW v.1 • observerGainProfile N L)
      (-predictorOp q c N r (hbarUHat v.1) + r * hbarW v.1)
  map_add' x y := by
    have hxU : (ksDomainEquiv.symm ⟨hbarU (x + y).1, (mem_ksAugmentedDomain_iff.mp (x + y).2).1⟩) =
        ksDomainEquiv.symm ⟨hbarU x.1, (mem_ksAugmentedDomain_iff.mp x.2).1⟩ +
          ksDomainEquiv.symm ⟨hbarU y.1, (mem_ksAugmentedDomain_iff.mp y.2).1⟩ := by
      rw [← map_add]; rfl
    have hxUHat :
        (ksDomainEquiv.symm ⟨hbarUHat (x + y).1, (mem_ksAugmentedDomain_iff.mp (x + y).2).2⟩) =
          ksDomainEquiv.symm ⟨hbarUHat x.1, (mem_ksAugmentedDomain_iff.mp x.2).2⟩ +
            ksDomainEquiv.symm ⟨hbarUHat y.1, (mem_ksAugmentedDomain_iff.mp y.2).2⟩ := by
      rw [← map_add]; rfl
    dsimp only
    rw [hxU, hxUHat, Submodule.coe_add, Submodule.coe_add, map_add, map_add]
    have hW : hbarW ((x + y : ksAugmentedDomain) : HBar) = hbarW (x : HBar) + hbarW (y : HBar) :=
      map_add hbarW (x : HBar) (y : HBar)
    have hUHat : hbarUHat ((x + y : ksAugmentedDomain) : HBar) =
        hbarUHat (x : HBar) + hbarUHat (y : HBar) :=
      map_add hbarUHat (x : HBar) (y : HBar)
    rw [hW, hUHat, map_add, add_smul, neg_add, mul_add, mkHBar_add]
    congr 1 <;> abel
  map_smul' a x := by
    have hxU : (ksDomainEquiv.symm ⟨hbarU (a • x).1, (mem_ksAugmentedDomain_iff.mp (a • x).2).1⟩) =
        a • ksDomainEquiv.symm ⟨hbarU x.1, (mem_ksAugmentedDomain_iff.mp x.2).1⟩ := by
      rw [← map_smul]; rfl
    have hxUHat :
        (ksDomainEquiv.symm ⟨hbarUHat (a • x).1, (mem_ksAugmentedDomain_iff.mp (a • x).2).2⟩) =
          a • ksDomainEquiv.symm ⟨hbarUHat x.1, (mem_ksAugmentedDomain_iff.mp x.2).2⟩ := by
      rw [← map_smul]; rfl
    dsimp only
    rw [hxU, hxUHat, Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul]
    have hW : hbarW ((a • x : ksAugmentedDomain) : HBar) = a * hbarW (x : HBar) := by
      change hbarW (a • (x : HBar)) = a * hbarW (x : HBar)
      rw [map_smul, smul_eq_mul]
    have hUHat : hbarUHat ((a • x : ksAugmentedDomain) : HBar) = a • hbarUHat (x : HBar) := by
      change hbarUHat (a • (x : HBar)) = a • hbarUHat (x : HBar)
      rw [map_smul]
    simp only [RingHom.id_apply]
    rw [hW, hUHat, map_smul, smul_eq_mul, mkHBar_smul, smul_add, smul_smul]
    congr 1; ring

/-- The unbounded linear operator `A : D(A) ⊂ H̄ → H̄` governing the coupled plant–observer–
predictor system. -/
def ksAugmentedOp (q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) :
    HBar →ₗ.[ℝ] HBar where
  domain := ksAugmentedDomain
  toFun := ksAugmentedLinearOn q c N L r

/-- Domain of `ksAugmentedOp q c N L r` is `ksAugmentedDomain`. -/
@[simp, grind =]
theorem ksAugmentedOp_domain (q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (r : ℝ) : (ksAugmentedOp q c N L r).domain = ksAugmentedDomain := by rfl

/-- Evaluation of `ksAugmentedOp` at `mkHBar (valL2 u) (valL2 uHat) w` for `u, uHat ∈ X`. -/
theorem ksAugmentedOp_apply_mkHBar (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) {u uHat : H4Unit} (hu : u ∈ ksDomainSubmodule)
    (huHat : uHat ∈ ksDomainSubmodule) (w : ℝ)
    (hv : mkHBar (valL2 u) (valL2 uHat) w ∈ (ksAugmentedOp q c N L r).domain :=
      ksAugmentedOp_domain q c N L r ▸ mkHBar_mem_ksAugmentedDomain hu huHat w) :
    ksAugmentedOp q c N L r ⟨mkHBar (valL2 u) (valL2 uHat) w, hv⟩ =
      mkHBar (ksPlantOpH4 q u)
        (ksTildeOpH4 q c N L uHat + w • observerGainProfile N L)
        (-predictorOp q c N r (valL2 uHat) + r * w) := by
  have hvDom : mkHBar (valL2 u) (valL2 uHat) w ∈ ksAugmentedDomain :=
    ksAugmentedOp_domain q c N L r ▸ hv
  change mkHBar
      (ksPlantOpH4 q (ksDomainEquiv.symm ⟨hbarU (mkHBar (valL2 u) (valL2 uHat) w),
        (mem_ksAugmentedDomain_iff.mp hvDom).1⟩).1)
      (ksTildeOpH4 q c N L
          (ksDomainEquiv.symm ⟨hbarUHat (mkHBar (valL2 u) (valL2 uHat) w),
            (mem_ksAugmentedDomain_iff.mp hvDom).2⟩).1 +
        hbarW (mkHBar (valL2 u) (valL2 uHat) w) • observerGainProfile N L)
      (-predictorOp q c N r (hbarUHat (mkHBar (valL2 u) (valL2 uHat) w)) +
        r * hbarW (mkHBar (valL2 u) (valL2 uHat) w)) = _
  have hu_eq : (ksDomainEquiv.symm ⟨hbarU (mkHBar (valL2 u) (valL2 uHat) w),
      (mem_ksAugmentedDomain_iff.mp hvDom).1⟩).1 = u :=
    valL2_injective (by
      simpa using valL2_ksDomainEquiv_symm
        ⟨hbarU (mkHBar (valL2 u) (valL2 uHat) w), (mem_ksAugmentedDomain_iff.mp hvDom).1⟩)
  have huHat_eq : (ksDomainEquiv.symm ⟨hbarUHat (mkHBar (valL2 u) (valL2 uHat) w),
      (mem_ksAugmentedDomain_iff.mp hvDom).2⟩).1 = uHat :=
    valL2_injective (by
      simpa using valL2_ksDomainEquiv_symm
        ⟨hbarUHat (mkHBar (valL2 u) (valL2 uHat) w), (mem_ksAugmentedDomain_iff.mp hvDom).2⟩)
  rw [hu_eq, huHat_eq, hbarUHat_mkHBar, hbarW_mkHBar]

/-- Augmented forcing trajectory `F(t) = (f(t), f(t), ⟪G_N c, f(t)⟫)` in `H̄`. -/
def ksAugmentedForcing (c : L2Unit) (N : ℕ) (f : ℝ → L2Unit) (t : ℝ) : HBar :=
  mkHBar (f t) (f t) ⟪modalProj N c, f t⟫_ℝ

/-- Definitional unfolding of `ksAugmentedForcing`. -/
theorem ksAugmentedForcing_def (c : L2Unit) (N : ℕ) (f : ℝ → L2Unit) (t : ℝ) :
    ksAugmentedForcing c N f t = mkHBar (f t) (f t) ⟪modalProj N c, f t⟫_ℝ := by rfl

/-- Component projections of `ksAugmentedForcing`. -/
@[simp, grind =]
theorem hbarU_ksAugmentedForcing (c : L2Unit) (N : ℕ) (f : ℝ → L2Unit) (t : ℝ) :
    hbarU (ksAugmentedForcing c N f t) = f t := by rfl

/-- Second component projection of `ksAugmentedForcing`. -/
@[simp, grind =]
theorem hbarUHat_ksAugmentedForcing (c : L2Unit) (N : ℕ) (f : ℝ → L2Unit) (t : ℝ) :
    hbarUHat (ksAugmentedForcing c N f t) = f t := by rfl

/-- Scalar component projection of `ksAugmentedForcing`. -/
@[simp, grind =]
theorem hbarW_ksAugmentedForcing (c : L2Unit) (N : ℕ) (f : ℝ → L2Unit) (t : ℝ) :
    hbarW (ksAugmentedForcing c N f t) = ⟪modalProj N c, f t⟫_ℝ := by rfl

/-- If `f` is `C^1` on `[0, ∞)`, then `ksAugmentedForcing c N f` is `C^1` on `[0, ∞)` in `H̄`. -/
theorem contDiffOn_ksAugmentedForcing (c : L2Unit) (N : ℕ) {f : ℝ → L2Unit}
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) :
    ContDiffOn ℝ 1 (ksAugmentedForcing c N f) (Set.Ici 0) :=
  contDiffOn_mkHBar hf hf (hf.continuousLinearMap_comp (innerSL ℝ (modalProj N c)))

end AugmentedSpaceAndOperator

/-! ### 2. Maximal Monotonicity of `A + σ I` and Semigroup Generation -/

section MaximalMonotonicity

/-- Explicit monotonicity shift threshold
`(‖φ‖ + ‖k‖) / 2 + max (‖G_N c‖ ‖φ‖ + q² / 2) (-r)`. -/
def ksMonotoneShift (q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) :
    ℝ :=
  (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖) / 2 +
    max (‖modalProj N c‖ * ‖observerGainProfile N L‖ + q ^ 2 / 2) (-r)

/-- Definitional unfolding of `ksMonotoneShift`. -/
theorem ksMonotoneShift_def (q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (r : ℝ) :
    ksMonotoneShift q c N L r =
      (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖) / 2 +
        max (‖modalProj N c‖ * ‖observerGainProfile N L‖ + q ^ 2 / 2) (-r) := by
  rfl

private lemma ksPlantOpH4_inner_self {q : ℝ} {u : H4Unit} (hu : u ∈ ksDomainSubmodule) :
    ⟪ksPlantOpH4 q u, valL2 u⟫_ℝ = ‖deriv2L2 u‖ ^ 2 + q * ⟪deriv2L2 u, valL2 u⟫_ℝ := by
  rw [ksPlantOpH4_apply, inner_add_left, real_inner_smul_left, inner_deriv4L2_valL2_self hu]

/-- Membership in the domain of `σ I +ᵥ ksAugmentedOp q c N L r` implies membership in
`ksAugmentedDomain`. -/
theorem mem_ksAugmentedDomain_of_shift {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r σ : ℝ} {v : HBar}
    (hv : v ∈ ((σ • LinearMap.id : HBar →ₗ[ℝ] HBar) +ᵥ ksAugmentedOp q c N L r).domain) :
    v ∈ ksAugmentedDomain := by
  rwa [LinearPMap.vadd_domain (σ • LinearMap.id : HBar →ₗ[ℝ] HBar) (ksAugmentedOp q c N L r),
    ksAugmentedOp_domain] at hv

private lemma abs_mul_le_half_sq (q a b : ℝ) :
    |q| * a * b ≤ (1 / 2 : ℝ) * a ^ 2 + (q ^ 2 / 2) * b ^ 2 := by
  nlinarith [sq_nonneg (a - |q| * b), sq_abs q]

private lemma abs_mul_le_avg_sq (c a b : ℝ) (hc : 0 ≤ c) :
    c * (|a| * b) ≤ c * ((1 / 2 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2) :=
  mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|a| - b), sq_abs a]) hc

private lemma neg_abs_mul_norm_le_inner (a : ℝ) (x y : L2Unit) :
    -(|a| * ‖x‖ * ‖y‖) ≤ a * ⟪x, y⟫_ℝ := by
  have hcs : |a * ⟪x, y⟫_ℝ| ≤ |a| * ‖x‖ * ‖y‖ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (abs_nonneg a)
  linarith [neg_abs_le (a * ⟪x, y⟫_ℝ)]

/-- Coercive lower bound on `⟪(A + σ I) v, v⟫` for every `v ∈ D(A)`. -/
theorem inner_ksAugmentedOp_shift_ge (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r σ : ℝ)
    (v : ((σ • LinearMap.id : HBar →ₗ[ℝ] HBar) +ᵥ ksAugmentedOp q c N L r).domain) :
    let hvDom := mem_ksAugmentedDomain_of_shift v.2
    let u := (ksDomainEquiv.symm ⟨hbarU v.1, (mem_ksAugmentedDomain_iff.mp hvDom).1⟩).1
    let uHat := (ksDomainEquiv.symm ⟨hbarUHat v.1, (mem_ksAugmentedDomain_iff.mp hvDom).2⟩).1
    (1 / 2 : ℝ) * ‖deriv2L2 u‖ ^ 2 + (1 / 2 : ℝ) * ‖deriv2L2 uHat‖ ^ 2 +
        (σ - q ^ 2 / 2) * ‖hbarU v.1‖ ^ 2 +
        (σ - ‖modalProj N c‖ * ‖observerGainProfile N L‖ - q ^ 2 / 2 -
          (1 / 2 : ℝ) * (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖)) *
          ‖hbarUHat v.1‖ ^ 2 +
        (σ + r - (1 / 2 : ℝ) * (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖)) *
          hbarW v.1 ^ 2 ≤
      ⟪((σ • LinearMap.id : HBar →ₗ[ℝ] HBar) +ᵥ ksAugmentedOp q c N L r) v, v.1⟫_ℝ := by
  dsimp only
  let vVal : HBar := v.1
  have hvDom : vVal ∈ ksAugmentedDomain := mem_ksAugmentedDomain_of_shift v.2
  have hvDomA : vVal ∈ (ksAugmentedOp q c N L r).domain := by rwa [ksAugmentedOp_domain]
  let uH4 := ksDomainEquiv.symm ⟨hbarU vVal, (mem_ksAugmentedDomain_iff.mp hvDom).1⟩
  let uHatH4 := ksDomainEquiv.symm ⟨hbarUHat vVal, (mem_ksAugmentedDomain_iff.mp hvDom).2⟩
  have hu_val : valL2 uH4.1 = hbarU vVal := valL2_ksDomainEquiv_symm _
  have huHat_val : valL2 uHatH4.1 = hbarUHat vVal := valL2_ksDomainEquiv_symm _
  have hinner :
      ⟪((σ • LinearMap.id : HBar →ₗ[ℝ] HBar) +ᵥ ksAugmentedOp q c N L r) v, vVal⟫_ℝ =
        ‖deriv2L2 uH4.1‖ ^ 2 + q * ⟪deriv2L2 uH4.1, hbarU vVal⟫_ℝ +
          ‖deriv2L2 uHatH4.1‖ ^ 2 + q * ⟪deriv2L2 uHatH4.1, hbarUHat vVal⟫_ℝ -
          ⟪modalProj N c, hbarUHat vVal⟫_ℝ * ⟪observerGainProfile N L, hbarUHat vVal⟫_ℝ +
          ⟪observerGainProfile N L, hbarUHat vVal⟫_ℝ * hbarW vVal -
          hbarW vVal * ⟪predictorKernel q c N r, hbarUHat vVal⟫_ℝ +
          σ * ‖hbarU vVal‖ ^ 2 + σ * ‖hbarUHat vVal‖ ^ 2 + (σ + r) * hbarW vVal ^ 2 := by
    rw [LinearPMap.vadd_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_sq_hbar_eq]
    have hAv : ⟪ksAugmentedOp q c N L r ⟨vVal, hvDomA⟩, vVal⟫_ℝ =
        ⟪ksPlantOpH4 q uH4.1, hbarU vVal⟫_ℝ +
          ⟪ksTildeOpH4 q c N L uHatH4.1 + hbarW vVal • observerGainProfile N L, hbarUHat vVal⟫_ℝ +
          (-predictorOp q c N r (hbarUHat vVal) + r * hbarW vVal) * hbarW vVal := by
      rw [inner_hbar_eq]; rfl
    change σ * (‖hbarU vVal‖ ^ 2 + ‖hbarUHat vVal‖ ^ 2 + hbarW vVal ^ 2) +
        ⟪ksAugmentedOp q c N L r ⟨vVal, hvDomA⟩, vVal⟫_ℝ = _
    rw [hAv, ← hu_val, ← huHat_val, ksPlantOpH4_inner_self uH4.2, inner_add_left,
      ksTildeOpH4_apply, inner_sub_left, ksPlantOpH4_inner_self uHatH4.2, real_inner_smul_left,
      real_inner_smul_left, predictorOp_apply]
    ring
  change (1 / 2 : ℝ) * ‖deriv2L2 uH4.1‖ ^ 2 + (1 / 2 : ℝ) * ‖deriv2L2 uHatH4.1‖ ^ 2 +
      (σ - q ^ 2 / 2) * ‖hbarU vVal‖ ^ 2 +
      (σ - ‖modalProj N c‖ * ‖observerGainProfile N L‖ - q ^ 2 / 2 -
        (1 / 2 : ℝ) * (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖)) *
        ‖hbarUHat vVal‖ ^ 2 +
      (σ + r - (1 / 2 : ℝ) * (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖)) *
        hbarW vVal ^ 2 ≤
      ⟪((σ • LinearMap.id : HBar →ₗ[ℝ] HBar) +ᵥ ksAugmentedOp q c N L r) v, vVal⟫_ℝ
  rw [hinner]
  have hq₁ := neg_abs_mul_norm_le_inner q (deriv2L2 uH4.1) (hbarU vVal)
  have hq₂ := neg_abs_mul_norm_le_inner q (deriv2L2 uHatH4.1) (hbarUHat vVal)
  have hgc : -(‖modalProj N c‖ * ‖observerGainProfile N L‖ * ‖hbarUHat vVal‖ ^ 2) ≤
      -(⟪modalProj N c, hbarUHat vVal⟫_ℝ * ⟪observerGainProfile N L, hbarUHat vVal⟫_ℝ) := by
    have hcs : |⟪modalProj N c, hbarUHat vVal⟫_ℝ * ⟪observerGainProfile N L, hbarUHat vVal⟫_ℝ| ≤
        ‖modalProj N c‖ * ‖observerGainProfile N L‖ * ‖hbarUHat vVal‖ ^ 2 := by
      rw [abs_mul]
      calc |⟪modalProj N c, hbarUHat vVal⟫_ℝ| * |⟪observerGainProfile N L, hbarUHat vVal⟫_ℝ|
          ≤ (‖modalProj N c‖ * ‖hbarUHat vVal‖) * (‖observerGainProfile N L‖ * ‖hbarUHat vVal‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖modalProj N c‖ * ‖observerGainProfile N L‖ * ‖hbarUHat vVal‖ ^ 2 := by ring
    linarith [le_abs_self (⟪modalProj N c, hbarUHat vVal⟫_ℝ *
      ⟪observerGainProfile N L, hbarUHat vVal⟫_ℝ)]
  have hwφ : -(‖observerGainProfile N L‖ * |hbarW vVal| * ‖hbarUHat vVal‖) ≤
      ⟪observerGainProfile N L, hbarUHat vVal⟫_ℝ * hbarW vVal := by
    have h1 := neg_abs_mul_norm_le_inner (hbarW vVal) (observerGainProfile N L) (hbarUHat vVal)
    linarith
  have hwk : -(‖predictorKernel q c N r‖ * |hbarW vVal| * ‖hbarUHat vVal‖) ≤
      -(hbarW vVal * ⟪predictorKernel q c N r, hbarUHat vVal⟫_ℝ) := by
    have h1 := neg_abs_mul_norm_le_inner (-hbarW vVal) (predictorKernel q c N r) (hbarUHat vVal)
    rw [abs_neg] at h1; linarith
  have hy₁ := abs_mul_le_half_sq q ‖deriv2L2 uH4.1‖ ‖hbarU vVal‖
  have hy₂ := abs_mul_le_half_sq q ‖deriv2L2 uHatH4.1‖ ‖hbarUHat vVal‖
  have hyw := abs_mul_le_avg_sq (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖)
    (hbarW vVal) ‖hbarUHat vVal‖ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  generalize ‖deriv2L2 uH4.1‖ = d₁, ‖deriv2L2 uHatH4.1‖ = d₂ at hy₁ hy₂ hq₁ hq₂ ⊢
  linarith

/-- Monotonicity of `A + σ I` for every `σ ≥ ksMonotoneShift q c N L r`. -/
theorem isSetMonotone_ksAugmentedOp_shift {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r σ : ℝ} (hσ : ksMonotoneShift q c N L r ≤ σ) :
    MonotoneOperator.IsSetMonotone
      (linearPMapSetOp ((σ • LinearMap.id : HBar →ₗ[ℝ] HBar) +ᵥ ksAugmentedOp q c N L r)) := by
  rw [isSetMonotone_linearPMapSetOp_iff]
  intro v
  have hge := inner_ksAugmentedOp_shift_ge q c N L r σ v
  dsimp only at hge
  rw [ksMonotoneShift_def] at hσ
  have h1 : 0 ≤ σ - q ^ 2 / 2 := by
    have hφk : 0 ≤ (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖) / 2 := by positivity
    have hgc : 0 ≤ ‖modalProj N c‖ * ‖observerGainProfile N L‖ := by positivity
    linarith [le_max_left (‖modalProj N c‖ * ‖observerGainProfile N L‖ + q ^ 2 / 2) (-r)]
  have h2 : 0 ≤ σ - ‖modalProj N c‖ * ‖observerGainProfile N L‖ - q ^ 2 / 2 -
      (1 / 2 : ℝ) * (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖) := by
    linarith [le_max_left (‖modalProj N c‖ * ‖observerGainProfile N L‖ + q ^ 2 / 2) (-r)]
  have h3 : 0 ≤ σ + r - (1 / 2 : ℝ) * (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖) := by
    linarith [le_max_right (‖modalProj N c‖ * ‖observerGainProfile N L‖ + q ^ 2 / 2) (-r)]
  generalize ‖deriv2L2 (ksDomainEquiv.symm ⟨hbarU v.1,
      (mem_ksAugmentedDomain_iff.mp (mem_ksAugmentedDomain_of_shift v.2)).1⟩).1‖ = d₁,
    ‖deriv2L2 (ksDomainEquiv.symm ⟨hbarUHat v.1,
      (mem_ksAugmentedDomain_iff.mp (mem_ksAugmentedDomain_of_shift v.2)).2⟩).1‖ = d₂ at hge
  have hp1 : 0 ≤ (1 / 2 : ℝ) * d₁ ^ 2 := by positivity
  have hp2 : 0 ≤ (1 / 2 : ℝ) * d₂ ^ 2 := by positivity
  have hp3 : 0 ≤ (σ - q ^ 2 / 2) * ‖hbarU v.1‖ ^ 2 := mul_nonneg h1 (sq_nonneg _)
  have hp4 : 0 ≤ (σ - ‖modalProj N c‖ * ‖observerGainProfile N L‖ - q ^ 2 / 2 -
      (1 / 2 : ℝ) * (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖)) *
      ‖hbarUHat v.1‖ ^ 2 := mul_nonneg h2 (sq_nonneg _)
  have hp5 : 0 ≤ (σ + r -
      (1 / 2 : ℝ) * (‖observerGainProfile N L‖ + ‖predictorKernel q c N r‖)) *
      hbarW v.1 ^ 2 := mul_nonneg h3 (sq_nonneg _)
  linarith

private lemma sl_poly_ge_neg_sq_div_four (q : ℝ) (n : ℕ) :
    -(q ^ 2 / 4) ≤ slEigenvalue n ^ 2 - q * slEigenvalue n := by
  nlinarith [sq_nonneg (slEigenvalue n - q / 2)]

private lemma summable_ks_resolvent_coeff {q σ : ℝ} (hσ : q ^ 2 / 4 < σ + 1) (g : L2Unit) :
    Summable fun n : ℕ ↦
      (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) *
        (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) ^ 2 := by
  have hparseval : Summable fun n : ℕ ↦ ⟪cosineBasis n, g⟫_ℝ ^ 2 := by
    have hsum := cosineBasis.hasSum_inner_mul_inner g g
    have hfn : (fun n : ℕ ↦ ⟪g, cosineBasis n⟫_ℝ * ⟪cosineBasis n, g⟫_ℝ) =
        fun n : ℕ ↦ ⟪cosineBasis n, g⟫_ℝ ^ 2 := by
      ext n; rw [real_inner_comm (cosineBasis n) g, sq]
    simpa only [hfn] using hsum.summable
  have hlow_pos : 0 < σ + 1 - q ^ 2 / 4 := by linarith
  have hratio_pos : 0 < 1 - q ^ 2 / (4 * (σ + 1)) := by
    have hpos : 0 < σ + 1 := by linarith [sq_nonneg q]
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  let C : ℝ := (σ + 1 - q ^ 2 / 4)⁻¹ ^ 2 + (1 - q ^ 2 / (4 * (σ + 1)))⁻¹ ^ 2
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hparseval.mul_left C)
  have hd_eq : σ + 1 - ksEigenvalue q n = σ + 1 + slEigenvalue n ^ 2 - q * slEigenvalue n := by
    rw [ksEigenvalue_def]; ring
  have hd_pos : 0 < σ + 1 - ksEigenvalue q n := by
    rw [hd_eq]; linarith [sl_poly_ge_neg_sq_div_four q n]
  have hterm1 : (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) ^ 2 ≤
      (σ + 1 - q ^ 2 / 4)⁻¹ ^ 2 * ⟪cosineBasis n, g⟫_ℝ ^ 2 := by
    have hlow : σ + 1 - q ^ 2 / 4 ≤ σ + 1 - ksEigenvalue q n := by
      rw [hd_eq]; linarith [sl_poly_ge_neg_sq_div_four q n]
    rw [div_pow, div_eq_mul_inv, mul_comm, ← inv_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hd_pos.le) ((inv_le_inv₀ hd_pos hlow_pos).mpr hlow) 2)
      (sq_nonneg _)
  have hterm2 : (n : ℝ) ^ 8 * Real.pi ^ 8 *
      (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) ^ 2 ≤
      (1 - q ^ 2 / (4 * (σ + 1)))⁻¹ ^ 2 * ⟪cosineBasis n, g⟫_ℝ ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · have hlam_pos : 0 < slEigenvalue n := by rw [slEigenvalue_def]; positivity
      have hlam_sq_pos : 0 < slEigenvalue n ^ 2 := sq_pos_of_pos hlam_pos
      have hlam4 : slEigenvalue n ^ 4 = (n : ℝ) ^ 8 * Real.pi ^ 8 := by
        rw [slEigenvalue_def]; ring
      have hdiv_ge : 1 - q ^ 2 / (4 * (σ + 1)) ≤
          (σ + 1 - ksEigenvalue q n) / slEigenvalue n ^ 2 := by
        have hσ1 : 0 < σ + 1 := by linarith [sq_nonneg q]
        have hmul : (1 - q ^ 2 / (4 * (σ + 1))) * slEigenvalue n ^ 2 ≤
            σ + 1 - ksEigenvalue q n := by
          rw [hd_eq, ← sub_nonneg]
          have hσ1_ne : 4 * (σ + 1) ≠ 0 := by positivity
          have hid : σ + 1 + slEigenvalue n ^ 2 - q * slEigenvalue n -
              (1 - q ^ 2 / (4 * (σ + 1))) * slEigenvalue n ^ 2 =
              (2 * (σ + 1) - q * slEigenvalue n) ^ 2 / (4 * (σ + 1)) := by
            field_simp [hσ1_ne]; ring
          rw [hid]; positivity
        exact (le_div_iff₀ hlam_sq_pos).mpr hmul
      have hinv : slEigenvalue n ^ 2 / (σ + 1 - ksEigenvalue q n) ≤
          (1 - q ^ 2 / (4 * (σ + 1)))⁻¹ := by
        rw [← inv_div]
        exact (inv_le_inv₀ (div_pos hd_pos hlam_sq_pos) hratio_pos).mpr hdiv_ge
      have hpow4 : (n : ℝ) ^ 8 * Real.pi ^ 8 / (σ + 1 - ksEigenvalue q n) ^ 2 =
          (slEigenvalue n ^ 2 / (σ + 1 - ksEigenvalue q n)) ^ 2 := by
        rw [div_pow, ← hlam4]; ring
      calc (n : ℝ) ^ 8 * Real.pi ^ 8 * (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) ^ 2
          = ((n : ℝ) ^ 8 * Real.pi ^ 8 / (σ + 1 - ksEigenvalue q n) ^ 2) *
              ⟪cosineBasis n, g⟫_ℝ ^ 2 := by rw [div_pow]; ring
        _ = (slEigenvalue n ^ 2 / (σ + 1 - ksEigenvalue q n)) ^ 2 * ⟪cosineBasis n, g⟫_ℝ ^ 2 := by
            rw [hpow4]
        _ ≤ (1 - q ^ 2 / (4 * (σ + 1)))⁻¹ ^ 2 * ⟪cosineBasis n, g⟫_ℝ ^ 2 := by gcongr
  calc (1 + (n : ℝ) ^ 8 * Real.pi ^ 8) *
        (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) ^ 2
      = (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) ^ 2 +
          (n : ℝ) ^ 8 * Real.pi ^ 8 *
            (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) ^ 2 := by ring
    _ ≤ (σ + 1 - q ^ 2 / 4)⁻¹ ^ 2 * ⟪cosineBasis n, g⟫_ℝ ^ 2 +
          (1 - q ^ 2 / (4 * (σ + 1)))⁻¹ ^ 2 * ⟪cosineBasis n, g⟫_ℝ ^ 2 := add_le_add hterm1 hterm2
    _ = C * ⟪cosineBasis n, g⟫_ℝ ^ 2 := by dsimp [C]; ring

private def ksResolventSol (q σ : ℝ) (g : L2Unit) : H4Unit :=
  ksSeriesH4 fun n ↦ ⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)

private lemma ksResolventSol_mem {q σ : ℝ} (hσ : q ^ 2 / 4 < σ + 1) (g : L2Unit) :
    ksResolventSol q σ g ∈ ksDomainSubmodule :=
  ksSeriesH4_mem_ksDomainSubmodule (summable_ks_resolvent_coeff hσ g)

private lemma ksResolventSol_eq {q σ : ℝ} (hσ : q ^ 2 / 4 < σ + 1) (g : L2Unit) :
    (σ + 1) • valL2 (ksResolventSol q σ g) + ksPlantOpH4 q (ksResolventSol q σ g) = g := by
  have ha := summable_ks_resolvent_coeff hσ g
  have hterm_eq : ∀ n : ℕ,
      ⟪cosineBasis n, g⟫_ℝ • cosineBasis n =
        (σ + 1) • ((⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) • cosineBasis n) +
          ((slEigenvalue n ^ 2 * (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n))) •
            cosineBasis n +
            q • ((-slEigenvalue n * (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n))) •
              cosineBasis n)) := fun n ↦ by
    have hd_eq : σ + 1 - ksEigenvalue q n = σ + 1 + slEigenvalue n ^ 2 - q * slEigenvalue n := by
      rw [ksEigenvalue_def]; ring
    have hd_pos : 0 < σ + 1 - ksEigenvalue q n := by
      rw [hd_eq]; linarith [sl_poly_ge_neg_sq_div_four q n]
    simp only [smul_smul]
    rw [← add_smul, ← add_smul]
    congr 1
    have hnum : (σ + 1) * (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) +
        (slEigenvalue n ^ 2 * (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) +
          q * (-slEigenvalue n * (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)))) =
        (σ + 1 + slEigenvalue n ^ 2 - q * slEigenvalue n) *
          (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) := by ring
    rw [hnum, ← hd_eq, mul_div_cancel₀ _ hd_pos.ne']
  have hrhs_sum : HasSum (fun n : ℕ ↦ ⟪cosineBasis n, g⟫_ℝ • cosineBasis n) g := by
    simpa only [← cosineBasis_repr_eq_inner] using cosineBasis.hasSum_repr g
  have hsumH4 : HasSum (fun n : ℕ ↦ (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) •
      cosineModeH4 n) (ksResolventSol q σ g) := by
    rw [ksResolventSol, ksSeriesH4_def]
    exact (summable_cosineModeH4_smul ha).hasSum
  have hlhs_val : HasSum (fun n : ℕ ↦ (σ + 1) •
      ((⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n)) • cosineBasis n))
      ((σ + 1) • valL2 (ksResolventSol q σ g)) := by
    refine ((hsumH4.mapL valL2).const_smul (σ + 1)).congr_fun fun n ↦ ?_
    rw [map_smul, valL2_cosineModeH4]
  have hlhs_d4 : HasSum (fun n : ℕ ↦
      (slEigenvalue n ^ 2 * (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n))) • cosineBasis n)
      (deriv4L2 (ksResolventSol q σ g)) := by
    refine (hsumH4.mapL deriv4L2).congr_fun fun n ↦ ?_
    rw [map_smul, deriv4L2_cosineModeH4, smul_smul, mul_comm]
  have hlhs_d2 : HasSum (fun n : ℕ ↦
      q • ((-slEigenvalue n * (⟪cosineBasis n, g⟫_ℝ / (σ + 1 - ksEigenvalue q n))) •
        cosineBasis n))
      (q • deriv2L2 (ksResolventSol q σ g)) := by
    refine ((hsumH4.mapL deriv2L2).const_smul q).congr_fun fun n ↦ ?_
    rw [map_smul, deriv2L2_cosineModeH4, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  exact ((hlhs_val.add (hlhs_d4.add hlhs_d2)).congr_fun hterm_eq).unique hrhs_sum

private lemma ksResolventSol_modal_pairing {q σ : ℝ} (hσ : q ^ 2 / 4 < σ + 1) (g k : L2Unit)
    (N : ℕ) (hk : modalProj N k = k) :
    ⟪k, valL2 (ksResolventSol q σ g)⟫_ℝ =
      ∑ i : Fin (N + 1), ⟪k, cosineBasis i⟫_ℝ * ⟪cosineBasis i, g⟫_ℝ /
        (σ + 1 - ksEigenvalue q i) := by
  have hk_sum : k = ∑ i : Fin (N + 1), ⟪k, cosineBasis i⟫_ℝ • cosineBasis i := by
    conv_lhs => rw [← hk, modalProj_apply, ← Fin.sum_univ_eq_sum_range]
  conv_lhs => rw [hk_sum]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoeff : ⟪cosineBasis (i : ℕ), valL2 (ksResolventSol q σ g)⟫_ℝ =
      ⟪cosineBasis i, g⟫_ℝ / (σ + 1 - ksEigenvalue q i) :=
    inner_cosineBasis_valL2_ksSeriesH4 (summable_ks_resolvent_coeff hσ g) i
  rw [real_inner_smul_left, hcoeff]; ring

private lemma surjective_id_add_ksAugmentedOp_shift {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r σ : ℝ}
    (hσ : max (ksMonotoneShift q c N L r)
      (max (q ^ 2 / 4) (max (-r) (⟪modalProj N c, observerGainProfile N L⟫_ℝ - r))) < σ + 1) :
    Function.Surjective
      (fun v : ((σ • LinearMap.id : HBar →ₗ[ℝ] HBar) +ᵥ ksAugmentedOp q c N L r).domain ↦
        (v : HBar) +
          ((σ • LinearMap.id : HBar →ₗ[ℝ] HBar) +ᵥ ksAugmentedOp q c N L r) v) := by
  intro f
  set f₁ := hbarU f
  set f₂ := hbarUHat f
  set f₃ := hbarW f
  have hσq : q ^ 2 / 4 < σ + 1 := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hσ)
  have hσr : -r < σ + 1 :=
    (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hσ))
  have hσc : ⟪modalProj N c, observerGainProfile N L⟫_ℝ - r < σ + 1 :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hσ))
  have hsr_ne : σ + 1 + r ≠ 0 := by linarith
  have hden_ne : σ + 1 + r - ⟪c, observerGainProfile N L⟫_ℝ ≠ 0 := by
    have hinner_eq :
        ⟪c, observerGainProfile N L⟫_ℝ = ⟪modalProj N c, observerGainProfile N L⟫_ℝ := by
      conv_lhs => rw [← modalProj_observerGainProfile N L]
      rw [real_inner_comm, inner_modalProj_left, real_inner_comm]
    rw [hinner_eq]; linarith
  let u := ksResolventSol q σ f₁
  have hu_mem : u ∈ ksDomainSubmodule := ksResolventSol_mem hσq f₁
  let f₄ : L2Unit := f₂ - (f₃ / (σ + 1 + r)) • observerGainProfile N L
  let u₄ := ksResolventSol q σ f₄
  let uφ := ksResolventSol q σ (observerGainProfile N L)
  have hP_uφ : predictorOp q c N r (valL2 uφ) / (σ + 1 + r) - ⟪modalProj N c, valL2 uφ⟫_ℝ =
      -(⟪c, observerGainProfile N L⟫_ℝ / (σ + 1 + r)) := by
    have hk_proj : modalProj N (predictorKernel q c N r) = predictorKernel q c N r := by
      have hsum : predictorKernel q c N r =
          ∑ i : Fin (N + 1), ((r + ksEigenvalue q i) * outputCoeff c i) • cosineBasis i := by
        rw [predictorKernel_def, modalProj_apply_inner_left, ← Fin.sum_univ_eq_sum_range,
          Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, ← add_smul, outputCoeff_eq_inner_left]; congr 1; ring
      rw [modalProj_apply_inner_left, ← Fin.sum_univ_eq_sum_range]
      conv_rhs => rw [hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [inner_cosineBasis_predictorKernel, i.2]
    have hc_proj : modalProj N (modalProj N c) = modalProj N c := modalProj_idem N c
    have h1 := ksResolventSol_modal_pairing hσq (observerGainProfile N L)
      (predictorKernel q c N r) N hk_proj
    have h2 := ksResolventSol_modal_pairing hσq (observerGainProfile N L)
      (modalProj N c) N hc_proj
    rw [predictorOp_apply, h1, h2]
    have hinner_eq : ⟪c, observerGainProfile N L⟫_ℝ =
        ∑ i : Fin (N + 1), ⟪modalProj N c, cosineBasis i⟫_ℝ *
          ⟪cosineBasis i, observerGainProfile N L⟫_ℝ := by
      conv_lhs => rw [← modalProj_observerGainProfile N L]
      rw [real_inner_comm, inner_modalProj_left, real_inner_comm]
      conv_lhs => rw [← modalProj_idem N c, modalProj_apply, ← Fin.sum_univ_eq_sum_range, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    rw [Finset.sum_div, ← Finset.sum_sub_distrib, hinner_eq, ← neg_div, ← Finset.sum_neg_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk_coeff : ⟪predictorKernel q c N r, cosineBasis i⟫_ℝ =
        (r + ksEigenvalue q i) * ⟪modalProj N c, cosineBasis i⟫_ℝ := by
      have hmc : ⟪cosineBasis (i : ℕ), modalProj N c⟫_ℝ = ⟪cosineBasis (i : ℕ), c⟫_ℝ := by
        rw [inner_cosineBasis_modalProj, ite_eq_left_iff.mpr fun h ↦ absurd i.2 h]
      rw [real_inner_comm, inner_cosineBasis_predictorKernel]
      simp only [i.2, ↓reduceIte, outputCoeff_eq_inner_left]
      rw [← hmc, real_inner_comm]
    have hd_pos : 0 < σ + 1 - ksEigenvalue q i := by
      have hd_eq : σ + 1 - ksEigenvalue q i = σ + 1 + slEigenvalue i ^ 2 - q * slEigenvalue i := by
        rw [ksEigenvalue_def]; ring
      rw [hd_eq]; linarith [sl_poly_ge_neg_sq_div_four q i]
    rw [hk_coeff]; field_simp [hsr_ne, hd_pos.ne']; ring
  let α : ℝ :=
    -((predictorOp q c N r (valL2 u₄) / (σ + 1 + r) - ⟪modalProj N c, valL2 u₄⟫_ℝ) *
      ((σ + 1 + r) / (σ + 1 + r - ⟪c, observerGainProfile N L⟫_ℝ)))
  let uHat : H4Unit := u₄ + α • uφ
  have huHat_mem : uHat ∈ ksDomainSubmodule :=
    ksDomainSubmodule.add_mem (ksResolventSol_mem hσq f₄)
      (ksDomainSubmodule.smul_mem α (ksResolventSol_mem hσq (observerGainProfile N L)))
  let w : ℝ := (predictorOp q c N r (valL2 uHat) + f₃) / (σ + 1 + r)
  have hv_mem0 : mkHBar (valL2 u) (valL2 uHat) w ∈ (ksAugmentedOp q c N L r).domain := by
    rw [ksAugmentedOp_domain]; exact mkHBar_mem_ksAugmentedDomain hu_mem huHat_mem w
  have hv_mem : mkHBar (valL2 u) (valL2 uHat) w ∈
      ((σ • LinearMap.id : HBar →ₗ[ℝ] HBar) +ᵥ ksAugmentedOp q c N L r).domain := by
    rwa [LinearPMap.vadd_domain (σ • LinearMap.id : HBar →ₗ[ℝ] HBar) (ksAugmentedOp q c N L r)]
  refine ⟨⟨mkHBar (valL2 u) (valL2 uHat) w, hv_mem⟩, ?_⟩
  have hα_eq : α + α * (predictorOp q c N r (valL2 uφ) / (σ + 1 + r) -
      ⟪modalProj N c, valL2 uφ⟫_ℝ) =
      -(predictorOp q c N r (valL2 u₄) / (σ + 1 + r) - ⟪modalProj N c, valL2 u₄⟫_ℝ) := by
    rw [hP_uφ]; dsimp only [α]; field_simp [hsr_ne, hden_ne]; ring
  have hcoeff_eq : predictorOp q c N r (valL2 uHat) / (σ + 1 + r) - ⟪modalProj N c, valL2 uHat⟫_ℝ =
      -α := by
    have huHat_val : valL2 uHat = valL2 u₄ + α • valL2 uφ := by
      dsimp only [uHat]; rw [map_add, map_smul]
    rw [huHat_val, map_add, map_smul, inner_add_right, real_inner_smul_right, smul_eq_mul, add_div,
      mul_div_assoc]
    linarith
  have h1_eq : (σ + 1) • valL2 u + ksPlantOpH4 q u = hbarU f := ksResolventSol_eq hσq f₁
  have h2_eq : (σ + 1) • valL2 uHat + ksTildeOpH4 q c N L uHat + w • observerGainProfile N L =
      hbarUHat f := by
    have h4 : (σ + 1) • valL2 u₄ + ksPlantOpH4 q u₄ = f₄ := ksResolventSol_eq hσq f₄
    have hφ : (σ + 1) • valL2 uφ + ksPlantOpH4 q uφ = observerGainProfile N L :=
      ksResolventSol_eq hσq (observerGainProfile N L)
    have hlin : (σ + 1) • valL2 uHat + ksPlantOpH4 q uHat =
        f₄ + α • observerGainProfile N L := by
      dsimp only [uHat]
      rw [map_add, map_smul, map_add, map_smul, smul_add, smul_smul, mul_comm (σ + 1) α, mul_smul]
      calc (σ + 1) • valL2 u₄ + α • ((σ + 1) • valL2 uφ) +
            (ksPlantOpH4 q u₄ + α • ksPlantOpH4 q uφ)
          = ((σ + 1) • valL2 u₄ + ksPlantOpH4 q u₄) +
              α • ((σ + 1) • valL2 uφ + ksPlantOpH4 q uφ) := by module
        _ = f₄ + α • observerGainProfile N L := by rw [h4, hφ]
    have hw_sub : w - ⟪modalProj N c, valL2 uHat⟫_ℝ = f₃ / (σ + 1 + r) - α := by
      dsimp only [w]; rw [add_div]; linarith [hcoeff_eq]
    rw [ksTildeOpH4_apply]
    calc (σ + 1) • valL2 uHat +
          (ksPlantOpH4 q uHat - ⟪modalProj N c, valL2 uHat⟫_ℝ • observerGainProfile N L) +
          w • observerGainProfile N L
        = ((σ + 1) • valL2 uHat + ksPlantOpH4 q uHat) +
            (w - ⟪modalProj N c, valL2 uHat⟫_ℝ) • observerGainProfile N L := by module
      _ = (f₄ + α • observerGainProfile N L) +
            (f₃ / (σ + 1 + r) - α) • observerGainProfile N L := by rw [hlin, hw_sub]
      _ = hbarUHat f := by dsimp only [f₄, f₂]; module
  have h3_eq : (σ + 1) * w - predictorOp q c N r (valL2 uHat) + r * w = hbarW f := by
    dsimp only [w, f₃]; field_simp [hsr_ne]; ring
  dsimp only
  rw [LinearPMap.vadd_apply, LinearMap.smul_apply, LinearMap.id_apply]
  have hAv_eq : ksAugmentedOp q c N L r ⟨mkHBar (valL2 u) (valL2 uHat) w, hv_mem0⟩ =
      mkHBar (ksPlantOpH4 q u)
        (ksTildeOpH4 q c N L uHat + w • observerGainProfile N L)
        (-predictorOp q c N r (valL2 uHat) + r * w) :=
    ksAugmentedOp_apply_mkHBar q c N L r hu_mem huHat_mem w hv_mem0
  change mkHBar (valL2 u) (valL2 uHat) w +
      (σ • mkHBar (valL2 u) (valL2 uHat) w +
        ksAugmentedOp q c N L r ⟨mkHBar (valL2 u) (valL2 uHat) w, hv_mem0⟩) = f
  rw [hAv_eq, mkHBar_smul, mkHBar_add, mkHBar_add]
  refine hbar_ext ?_ ?_ ?_
  · rw [hbarU_mkHBar, ← h1_eq]; module
  · rw [hbarUHat_mkHBar, ← h2_eq]; module
  · rw [hbarW_mkHBar]; linarith [h3_eq]

/-- Existence of a positive shift `σ > 0` such that the shifted unbounded linear operator
`A + σ I` is maximally monotone on `H̄`. -/
theorem exists_shift_isMaximalMonotone (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧
      MonotoneOperator.IsMaximalMonotone
        (linearPMapSetOp ((σ • LinearMap.id : HBar →ₗ[ℝ] HBar) +ᵥ ksAugmentedOp q c N L r)) := by
  let M : ℝ := max (ksMonotoneShift q c N L r)
    (max (q ^ 2 / 4) (max (-r) (⟪modalProj N c, observerGainProfile N L⟫_ℝ - r)))
  let σ : ℝ := max 1 (M + 1)
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (M + 1))
  have hσ_mono : ksMonotoneShift q c N L r ≤ σ :=
    (le_max_left _ _).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right 1 (M + 1)))
  have hσ_lt : M < σ + 1 := by linarith [le_max_right 1 (M + 1)]
  refine ⟨σ, hσ_pos, ?_⟩
  let Aσ := (σ • LinearMap.id : HBar →ₗ[ℝ] HBar) +ᵥ ksAugmentedOp q c N L r
  have hmono : ∀ v : Aσ.domain, 0 ≤ ⟪Aσ v, (v : HBar)⟫_ℝ :=
    (isSetMonotone_linearPMapSetOp_iff Aσ).mp (isSetMonotone_ksAugmentedOp_shift hσ_mono)
  have hsurj : Function.Surjective (fun v : Aσ.domain ↦ (v : HBar) + Aσ v) :=
    surjective_id_add_ksAugmentedOp_shift hσ_lt
  exact (isMaximalMonotone_linearPMapSetOp_iff Aσ).mpr ⟨hmono, hsurj⟩

/-- Strong continuous semigroup generation for `-A` on `H̄`, yielding a semigroup `S` whose
generator equals `-ksAugmentedOp q c N L r`. -/
theorem exists_ksAugmentedSemigroup (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup HBar,
      S.generator = -ksAugmentedOp q c N L r := by
  obtain ⟨σ, _, hmax⟩ := exists_shift_isMaximalMonotone q c N L r
  exact exists_semigroup_of_isMaximalMonotone_shift hmax

/-- Strong continuous semigroup generation for the uncoupled plant operator `-B` on `L²((0, 1))`.
-/
theorem exists_ksPlantSemigroup (q : ℝ) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit,
      S.generator = -ksPlantOp q := by
  let σ : ℝ := max 1 (q ^ 2 / 2 + 1)
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hσq : q ^ 2 / 4 < σ + 1 := by nlinarith [le_max_right 1 (q ^ 2 / 2 + 1), sq_nonneg q]
  let Bσ := (σ • LinearMap.id : L2Unit →ₗ[ℝ] L2Unit) +ᵥ ksPlantOp q
  have hmono : ∀ u : Bσ.domain, 0 ≤ ⟪Bσ u, (u : L2Unit)⟫_ℝ := by
    intro u
    let uVal : L2Unit := u.1
    have huDomB : uVal ∈ (ksPlantOp q).domain := by
      have h2 : uVal ∈ Bσ.domain := u.2
      rwa [LinearPMap.vadd_domain (σ • LinearMap.id : L2Unit →ₗ[ℝ] L2Unit) (ksPlantOp q)] at h2
    have huDom : uVal ∈ ksDomainL2 := by rwa [ksPlantOp_domain] at huDomB
    let uH4 := ksDomainEquiv.symm ⟨uVal, huDom⟩
    have hu_val : valL2 uH4.1 = uVal := valL2_ksDomainEquiv_symm _
    have hBu : ksPlantOp q ⟨uVal, huDomB⟩ = ksPlantOpH4 q uH4.1 := by
      have huDom' : valL2 uH4.1 ∈ (ksPlantOp q).domain := hu_val.symm ▸ huDomB
      exact (congrArg (ksPlantOp q) (Subtype.ext hu_val.symm)).trans
        (ksPlantOp_apply_valL2 q uH4.2 huDom')
    rw [LinearPMap.vadd_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hB_eq : ⟪ksPlantOp q ⟨uVal, huDomB⟩, uVal⟫_ℝ =
        ‖deriv2L2 uH4.1‖ ^ 2 + q * ⟪deriv2L2 uH4.1, uVal⟫_ℝ := by
      rw [hBu, ← hu_val, ksPlantOpH4_inner_self uH4.2]
    change σ * ‖uVal‖ ^ 2 + ⟪ksPlantOp q ⟨uVal, huDomB⟩, uVal⟫_ℝ ≥ 0
    rw [hB_eq]
    have hq := neg_abs_mul_norm_le_inner q (deriv2L2 uH4.1) uVal
    have hy := abs_mul_le_half_sq q ‖deriv2L2 uH4.1‖ ‖uVal‖
    have hq2 : q ^ 2 / 2 ≤ σ := by linarith [le_max_right 1 (q ^ 2 / 2 + 1)]
    generalize ‖deriv2L2 uH4.1‖ = d at hq hy ⊢
    have hp1 : 0 ≤ (1 / 2 : ℝ) * d ^ 2 := by positivity
    have hp2 : 0 ≤ (σ - q ^ 2 / 2) * ‖uVal‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hsurj : Function.Surjective (fun u : Bσ.domain ↦ (u : L2Unit) + Bσ u) := by
    intro g
    let u := ksResolventSol q σ g
    have hu_mem : u ∈ ksDomainSubmodule := ksResolventSol_mem hσq g
    have huL2B : valL2 u ∈ (ksPlantOp q).domain := by
      rw [ksPlantOp_domain]; exact mem_ksDomainL2_iff.mpr ⟨u, hu_mem, rfl⟩
    have huL2 : valL2 u ∈ Bσ.domain := by
      rwa [LinearPMap.vadd_domain (σ • LinearMap.id : L2Unit →ₗ[ℝ] L2Unit) (ksPlantOp q)]
    refine ⟨⟨valL2 u, huL2⟩, ?_⟩
    dsimp only
    rw [LinearPMap.vadd_apply, LinearMap.smul_apply, LinearMap.id_apply,
      show ksPlantOp q ⟨valL2 u, huL2B⟩ = ksPlantOpH4 q u from
        ksPlantOp_apply_valL2 q hu_mem huL2B]
    have heq := ksResolventSol_eq hσq g
    rw [← heq]; module
  have hmax : MonotoneOperator.IsMaximalMonotone (linearPMapSetOp Bσ) :=
    (isMaximalMonotone_linearPMapSetOp_iff Bσ).mpr ⟨hmono, hsurj⟩
  exact exists_semigroup_of_isMaximalMonotone_shift hmax

end MaximalMonotonicity

/-! ### 3. Global Sampled-Data Observer Well-Posedness -/

section SampledDataWellPosedness

/-- Non-local plant output `y(t) = ⟪c, u(t)⟫ + ξ(t)`. -/
def plantOutput (c : L2Unit) (ξ : ℝ → ℝ) (u : ℝ → L2Unit) (t : ℝ) : ℝ :=
  ⟪c, u t⟫_ℝ + ξ t

/-- Definitional unfolding of `plantOutput`. -/
theorem plantOutput_def (c : L2Unit) (ξ : ℝ → ℝ) (u : ℝ → L2Unit) (t : ℝ) :
    plantOutput c ξ u t = ⟪c, u t⟫_ℝ + ξ t := by rfl

/-- Inter-sample predictor reset value `w(t_j) = y(t_j) + ⟪(G_N - I) c, û(t_j)⟫`. -/
def predictorReset (c : L2Unit) (N : ℕ) (ξ : ℝ → ℝ) (u uHat : ℝ → L2Unit) (t : ℝ) : ℝ :=
  plantOutput c ξ u t + ⟪(modalProj N - 1) c, uHat t⟫_ℝ

/-- Definitional unfolding of `predictorReset`. -/
theorem predictorReset_def (c : L2Unit) (N : ℕ) (ξ : ℝ → ℝ) (u uHat : ℝ → L2Unit) (t : ℝ) :
    predictorReset c N ξ u uHat t = plantOutput c ξ u t + ⟪(modalProj N - 1) c, uHat t⟫_ℝ := by rfl

/-- Sampled-data closed-loop plant–observer–predictor solution predicate on `[0, ∞)` with
inter-sample augmented evolution and predictor resets at every sampling instant `t_j`. -/
def IsSampledDataSolution (q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (r : ℝ) (u₀ uHat₀ : H4Unit) (f : ℝ → L2Unit) (ξ : ℝ → ℝ) (tSeq : ℕ → ℝ)
    (u uHat : ℝ → L2Unit) (w : ℝ → ℝ) : Prop :=
  u 0 = valL2 u₀ ∧ uHat 0 = valL2 uHat₀ ∧
    ContDiffOn ℝ 1 u (Set.Ici 0) ∧ ContinuousOn uHat (Set.Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → u t ∈ ksDomainL2 ∧ uHat t ∈ ksDomainL2) ∧
    (∀ j : ℕ, ∃ v : ℝ → HBar,
      IsIntervalEvolutionSol (ksAugmentedOp q c N L r) (ksAugmentedForcing c N f)
        (tSeq j) (tSeq (j + 1))
        (mkHBar (u (tSeq j)) (uHat (tSeq j)) (predictorReset c N ξ u uHat (tSeq j))) v ∧
      Set.EqOn (fun t ↦ hbarU (v t)) u (Set.Icc (tSeq j) (tSeq (j + 1))) ∧
      Set.EqOn (fun t ↦ hbarUHat (v t)) uHat (Set.Icc (tSeq j) (tSeq (j + 1))) ∧
      Set.EqOn (fun t ↦ hbarW (v t)) w (Set.Ico (tSeq j) (tSeq (j + 1))))

/-- Definitional unfolding of `IsSampledDataSolution`. -/
theorem isSampledDataSolution_def (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) (u₀ uHat₀ : H4Unit)
    (f : ℝ → L2Unit) (ξ : ℝ → ℝ) (tSeq : ℕ → ℝ) (u uHat : ℝ → L2Unit) (w : ℝ → ℝ) :
    IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w =
      (u 0 = valL2 u₀ ∧ uHat 0 = valL2 uHat₀ ∧
        ContDiffOn ℝ 1 u (Set.Ici 0) ∧ ContinuousOn uHat (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → u t ∈ ksDomainL2 ∧ uHat t ∈ ksDomainL2) ∧
        (∀ j : ℕ, ∃ v : ℝ → HBar,
          IsIntervalEvolutionSol (ksAugmentedOp q c N L r) (ksAugmentedForcing c N f)
            (tSeq j) (tSeq (j + 1))
            (mkHBar (u (tSeq j)) (uHat (tSeq j)) (predictorReset c N ξ u uHat (tSeq j))) v ∧
          Set.EqOn (fun t ↦ hbarU (v t)) u (Set.Icc (tSeq j) (tSeq (j + 1))) ∧
          Set.EqOn (fun t ↦ hbarUHat (v t)) uHat (Set.Icc (tSeq j) (tSeq (j + 1))) ∧
          Set.EqOn (fun t ↦ hbarW (v t)) w (Set.Ico (tSeq j) (tSeq (j + 1))))) := by rfl

private lemma hbarU_ksAugmentedOp_eq {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {v : HBar}
    (hv : v ∈ (ksAugmentedOp q c N L r).domain) {u : L2Unit} (hvu : hbarU v = u)
    (hu_dom : u ∈ (ksPlantOp q).domain) :
    hbarU (ksAugmentedOp q c N L r ⟨v, hv⟩) = ksPlantOp q ⟨u, hu_dom⟩ := by
  have hvDom : v ∈ ksAugmentedDomain := ksAugmentedOp_domain q c N L r ▸ hv
  let uH4 := ksDomainEquiv.symm ⟨hbarU v, (mem_ksAugmentedDomain_iff.mp hvDom).1⟩
  have huH4_val : valL2 uH4.1 = u := (valL2_ksDomainEquiv_symm _).trans hvu
  have h1 : hbarU (ksAugmentedOp q c N L r ⟨v, hv⟩) = ksPlantOpH4 q uH4.1 := rfl
  have hut_dom' : valL2 uH4.1 ∈ (ksPlantOp q).domain := huH4_val ▸ hu_dom
  have h2 : ksPlantOp q ⟨u, hu_dom⟩ = ksPlantOpH4 q uH4.1 :=
    (congrArg (ksPlantOp q) (Subtype.ext huH4_val.symm)).trans
      (ksPlantOp_apply_valL2 q uH4.2 hut_dom')
  exact h1.trans h2.symm

private lemma isIntervalEvolutionSol_plant_of_augmented {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r a b : ℝ} {f : ℝ → L2Unit} {v₀ : HBar}
    {u₀ : L2Unit} {v : ℝ → HBar} (hu₀ : hbarU v₀ = u₀)
    (hv : IsIntervalEvolutionSol (ksAugmentedOp q c N L r) (ksAugmentedForcing c N f) a b v₀ v) :
    IsIntervalEvolutionSol (ksPlantOp q) f a b u₀ (fun t ↦ hbarU (v t)) := by
  rw [isIntervalEvolutionSol_iff] at hv ⊢
  obtain ⟨h0, v', hv'_cont, hd⟩ := hv
  refine ⟨by rw [h0, hu₀], fun t ↦ hbarU (v' t), hbarU.continuous.comp_continuousOn hv'_cont,
    fun t ht ↦ ?_⟩
  obtain ⟨hvt, hdv, heq⟩ := hd t ht
  have hvDom : v t ∈ ksAugmentedDomain := ksAugmentedOp_domain q c N L r ▸ hvt
  have hu_dom : hbarU (v t) ∈ (ksPlantOp q).domain :=
    (ksPlantOp_domain q).symm ▸ (mem_ksAugmentedDomain_iff.mp hvDom).1
  refine ⟨hu_dom, hbarU.hasFDerivAt.comp_hasDerivWithinAt t hdv, ?_⟩
  have heqU := congrArg hbarU heq
  rw [map_add, hbarU_ksAugmentedForcing, hbarU_ksAugmentedOp_eq hvt rfl hu_dom] at heqU
  exact heqU

/-- Any `IsSampledDataSolution` satisfies `uHat ∈ C¹(ℝ₊ \ {t_j}; L²((0, 1)))` on every open
inter-sample interval `(t_j, t_{j + 1})`. -/
theorem IsSampledDataSolution.contDiffOn_uHat_Ioo {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) (j : ℕ) :
    ContDiffOn ℝ 1 uHat (Set.Ioo (tSeq j) (tSeq (j + 1))) := by
  obtain ⟨v, hv, _, hvuHat, _⟩ := hsol.2.2.2.2.2 j
  rw [isIntervalEvolutionSol_iff] at hv
  obtain ⟨_, v', hv'_cont, hderiv⟩ := hv
  have huHat_deriv : ∀ t ∈ Set.Ioo (tSeq j) (tSeq (j + 1)),
      HasDerivWithinAt uHat (hbarUHat (v' t)) (Set.Ioo (tSeq j) (tSeq (j + 1))) t := by
    intro t ht
    have hvt := (hderiv t (Ioo_subset_Icc_self ht)).choose_spec.1
    have hcomp := (hbarUHat.hasFDerivAt.comp_hasDerivWithinAt t hvt).mono Ioo_subset_Icc_self
    exact hcomp.congr (fun s hs ↦ (hvuHat (Ioo_subset_Icc_self hs)).symm)
      (hvuHat (Ioo_subset_Icc_self ht)).symm
  have hcont_deriv : ContinuousOn (fun t ↦ hbarUHat (v' t)) (Set.Ioo (tSeq j) (tSeq (j + 1))) :=
    hbarUHat.continuous.comp_continuousOn (hv'_cont.mono Ioo_subset_Icc_self)
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioo _ _)]
  refine ⟨fun t ht ↦ (huHat_deriv t ht).differentiableWithinAt, ?_⟩
  exact hcont_deriv.congr fun t ht ↦
    (huHat_deriv t ht).derivWithin ((uniqueDiffOn_Ioo _ _) t ht)

/-- Under `IsSampledDataSolution`, the plant state `u` satisfies the global evolution equation
`u'(t) + B u(t) = f(t)` with `u(0) = u₀` whenever `tSeq` is a sampling schedule. -/
theorem IsSampledDataSolution.isGlobalEvolutionSol_plant {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq) {u uHat : ℝ → L2Unit}
    {w : ℝ → ℝ} (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) :
    IsGlobalEvolutionSol (ksPlantOp q) f (valL2 u₀) u := by
  obtain ⟨hu0, _, hu_c1, _, hu_dom, hstep⟩ := hsol
  obtain ⟨u', hu'_cont, hu'_deriv⟩ :=
    exists_continuousOn_hasDerivWithinAt_of_contDiffOn_Ici hu_c1
  rw [isGlobalEvolutionSol_iff]
  refine ⟨hu0, u', hu'_cont, fun t ht ↦ ?_⟩
  let j : ℕ := sampleIndex tSeq t
  have hj_mem : t ∈ Set.Ico (tSeq j) (tSeq (j + 1)) := htSeq.mem_Ico_sampleIndex ht
  obtain ⟨v, hv, hvu, _, _⟩ := hstep j
  have hv_mem := hv.mem_domain ⟨hj_mem.1, hj_mem.2.le⟩
  have hvt_eq : hbarU (v t) = u t := hvu ⟨hj_mem.1, hj_mem.2.le⟩
  have hut_dom : u t ∈ (ksPlantOp q).domain := (ksPlantOp_domain q).symm ▸ (hu_dom t ht).1
  refine ⟨hut_dom, hu'_deriv t ht, ?_⟩
  have hS_eq : HasDerivWithinAt (fun s ↦ hbarU (v s)) (hbarU (ksAugmentedForcing c N f t -
      ksAugmentedOp q c N L r ⟨v t, hv_mem⟩)) (Set.Icc (tSeq j) (tSeq (j + 1))) t :=
    hbarU.hasFDerivAt.comp_hasDerivWithinAt t (hv.hasDerivWithinAt ⟨hj_mem.1, hj_mem.2.le⟩)
  have hu_icc : HasDerivWithinAt u (u' t) (Set.Icc (tSeq j) (tSeq (j + 1))) t :=
    (hu'_deriv t ht).mono fun s hs ↦ (htSeq.nonneg j).trans hs.1
  have hu_v_icc : HasDerivWithinAt u (hbarU (ksAugmentedForcing c N f t -
      ksAugmentedOp q c N L r ⟨v t, hv_mem⟩)) (Set.Icc (tSeq j) (tSeq (j + 1))) t :=
    hS_eq.congr (fun s hs ↦ (hvu hs).symm) hvt_eq.symm
  have hderiv_eq : u' t = hbarU (ksAugmentedForcing c N f t -
      ksAugmentedOp q c N L r ⟨v t, hv_mem⟩) :=
    (uniqueDiffOn_Icc (htSeq.lt_succ j) t ⟨hj_mem.1, hj_mem.2.le⟩).eq_deriv
      (Set.Icc (tSeq j) (tSeq (j + 1))) hu_icc hu_v_icc
  rw [hderiv_eq, map_sub, hbarU_ksAugmentedForcing, hbarU_ksAugmentedOp_eq hv_mem hvt_eq hut_dom]
  abel

private noncomputable def sampledIntervalSol
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup HBar)
    (q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ)
    (u₀ uHat₀ : H4Unit) (f : ℝ → L2Unit) (ξ : ℝ → ℝ) (tSeq : ℕ → ℝ) :
    ℕ → ℝ → HBar
  | 0 =>
      let v₀ := mkHBar (valL2 u₀) (valL2 uHat₀)
        (⟪c, valL2 u₀⟫_ℝ + ξ (tSeq 0) + ⟪(modalProj N - 1) c, valL2 uHat₀⟫_ℝ)
      fun t ↦ S.duhamel (fun s ↦ ksAugmentedForcing c N f (tSeq 0 + s)) v₀ (t - tSeq 0)
  | j + 1 =>
      let prev := sampledIntervalSol S q c N L r u₀ uHat₀ f ξ tSeq j (tSeq (j + 1))
      let uj := hbarU prev
      let uHatj := hbarUHat prev
      let wj := ⟪c, uj⟫_ℝ + ξ (tSeq (j + 1)) + ⟪(modalProj N - 1) c, uHatj⟫_ℝ
      fun t ↦ S.duhamel (fun s ↦ ksAugmentedForcing c N f (tSeq (j + 1) + s))
        (mkHBar uj uHatj wj) (t - tSeq (j + 1))

private lemma sampledIntervalSol_spec
    {q : ℝ} {c : L2Unit} {N : ℕ} {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ}
    {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit} {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ}
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup HBar)
    (hgen : -ksAugmentedOp q c N L r = S.generator)
    (htSeq : IsSamplingSchedule tSeq) (hu₀ : u₀ ∈ ksDomainSubmodule)
    (huHat₀ : uHat₀ ∈ ksDomainSubmodule) (hf : ContDiffOn ℝ 1 f (Set.Ici 0))
    (j : ℕ) :
    let v := sampledIntervalSol S q c N L r u₀ uHat₀ f ξ tSeq j
    let uj := if j = 0 then valL2 u₀
      else hbarU (sampledIntervalSol S q c N L r u₀ uHat₀ f ξ tSeq (j - 1) (tSeq j))
    let uHatj := if j = 0 then valL2 uHat₀
      else hbarUHat (sampledIntervalSol S q c N L r u₀ uHat₀ f ξ tSeq (j - 1) (tSeq j))
    let wj := ⟪c, uj⟫_ℝ + ξ (tSeq j) + ⟪(modalProj N - 1) c, uHatj⟫_ℝ
    IsIntervalEvolutionSol (ksAugmentedOp q c N L r) (ksAugmentedForcing c N f)
      (tSeq j) (tSeq (j + 1)) (mkHBar uj uHatj wj) v ∧
      (∀ t ∈ Set.Icc (tSeq j) (tSeq (j + 1)), v t ∈ ksAugmentedDomain) := by
  induction j with
  | zero =>
    have hF := contDiffOn_ksAugmentedForcing c N hf
    let v₀ := mkHBar (valL2 u₀) (valL2 uHat₀)
      (⟪c, valL2 u₀⟫_ℝ + ξ (tSeq 0) + ⟪(modalProj N - 1) c, valL2 uHat₀⟫_ℝ)
    have hv₀_dom : v₀ ∈ (ksAugmentedOp q c N L r).domain :=
      (ksAugmentedOp_domain q c N L r).symm ▸ mkHBar_mem_ksAugmentedDomain hu₀ huHat₀ _
    have hsol := isIntervalEvolutionSol_duhamel_shift hgen (htSeq.nonneg 0) hv₀_dom hF
      (b := tSeq (0 + 1))
    dsimp only [sampledIntervalSol]
    simp only [↓reduceIte]
    exact ⟨hsol, fun t ht ↦ ksAugmentedOp_domain q c N L r ▸ hsol.mem_domain ht⟩
  | succ j ih =>
    have hF := contDiffOn_ksAugmentedForcing c N hf
    have hmem_end := ih.2 (tSeq (j + 1)) ⟨(htSeq.lt_succ j).le, le_rfl⟩
    let prev := sampledIntervalSol S q c N L r u₀ uHat₀ f ξ tSeq j (tSeq (j + 1))
    have hdom_prev := mem_ksAugmentedDomain_iff.mp hmem_end
    let uj := hbarU prev
    let uHatj := hbarUHat prev
    let wj := ⟪c, uj⟫_ℝ + ξ (tSeq (j + 1)) + ⟪(modalProj N - 1) c, uHatj⟫_ℝ
    have hv₀_dom : mkHBar uj uHatj wj ∈ (ksAugmentedOp q c N L r).domain :=
      (ksAugmentedOp_domain q c N L r).symm ▸
        mem_ksAugmentedDomain_iff.mpr ⟨hdom_prev.1, hdom_prev.2⟩
    have hsol := isIntervalEvolutionSol_duhamel_shift hgen (htSeq.nonneg (j + 1)) hv₀_dom hF
      (b := tSeq (j + 1 + 1))
    dsimp only [sampledIntervalSol]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact ⟨hsol, fun t ht ↦ ksAugmentedOp_domain q c N L r ▸ hsol.mem_domain ht⟩

/-- Global sampled-data observer existence, uniqueness, and regularity: for every `u₀, û₀ ∈ X`,
`f ∈ C¹(ℝ₊; L²((0, 1)))`, disturbance `ξ`, and sampling schedule `tSeq`, there exists a unique
triple `(u, û, w)` satisfying `IsSampledDataSolution` on `[0, ∞)` (with `w` uniquely determined
on `[0, ∞)`). -/
theorem exists_unique_sampledDataSolution (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) {u₀ uHat₀ : H4Unit}
    (hu₀ : u₀ ∈ ksDomainSubmodule) (huHat₀ : uHat₀ ∈ ksDomainSubmodule)
    {f : ℝ → L2Unit} (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) (ξ : ℝ → ℝ)
    {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq) :
    ∃ u uHat : ℝ → L2Unit, ∃ w : ℝ → ℝ,
      IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w ∧
        (∀ u' uHat' : ℝ → L2Unit, ∀ w' : ℝ → ℝ,
          IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u' uHat' w' →
            Set.EqOn u' u (Set.Ici 0) ∧ Set.EqOn uHat' uHat (Set.Ici 0) ∧
              Set.EqOn w' w (Set.Ici 0)) := by
  obtain ⟨S, hgenS⟩ := exists_ksAugmentedSemigroup q c N L r
  obtain ⟨SB, hgenSB⟩ := exists_ksPlantSemigroup q
  have hgenS' : -ksAugmentedOp q c N L r = S.generator := hgenS.symm
  have hgenSB' : -ksPlantOp q = SB.generator := hgenSB.symm
  let vBranch : ℕ → ℝ → HBar := sampledIntervalSol S q c N L r u₀ uHat₀ f ξ tSeq
  have hv_sol : ∀ j : ℕ,
      IsIntervalEvolutionSol (ksAugmentedOp q c N L r) (ksAugmentedForcing c N f)
        (tSeq j) (tSeq (j + 1))
        (mkHBar (if j = 0 then valL2 u₀ else hbarU (vBranch (j - 1) (tSeq j)))
          (if j = 0 then valL2 uHat₀ else hbarUHat (vBranch (j - 1) (tSeq j)))
          (⟪c, if j = 0 then valL2 u₀ else hbarU (vBranch (j - 1) (tSeq j))⟫_ℝ + ξ (tSeq j) +
            ⟪(modalProj N - 1) c,
              if j = 0 then valL2 uHat₀ else hbarUHat (vBranch (j - 1) (tSeq j))⟫_ℝ))
        (vBranch j) :=
    fun j ↦ (sampledIntervalSol_spec S hgenS' htSeq hu₀ huHat₀ hf j).1
  let u : ℝ → L2Unit := fun t ↦ SB.duhamel f (valL2 u₀) t
  let uHat : ℝ → L2Unit := fun t ↦
    if ht : 0 ≤ t then hbarUHat (vBranch (sampleIndex tSeq t) t) else valL2 uHat₀
  let w : ℝ → ℝ := fun t ↦
    if ht : 0 ≤ t then hbarW (vBranch (sampleIndex tSeq t) t) else 0
  have hu0_domB : valL2 u₀ ∈ (ksPlantOp q).domain :=
    (ksPlantOp_domain q).symm ▸ mem_ksDomainL2_iff.mpr ⟨u₀, hu₀, rfl⟩
  have hu_global : IsGlobalEvolutionSol (ksPlantOp q) f (valL2 u₀) u :=
    isGlobalEvolutionSol_duhamel_of_c1 hgenSB' hu0_domB hf
  have hbranch_u : ∀ j : ℕ, Set.EqOn (fun t ↦ hbarU (vBranch j t)) u
      (Set.Icc (tSeq j) (tSeq (j + 1))) := by
    intro j
    induction j with
    | zero =>
      have hv0 := hv_sol 0
      simp only [↓reduceIte] at hv0
      have hu1_sol := isIntervalEvolutionSol_plant_of_augmented (hbarU_mkHBar _ _ _) hv0
      have hu_icc := hu_global.isIntervalEvolutionSol (a := tSeq 0) (b := tSeq (0 + 1))
        (htSeq.nonneg 0)
      have hu0_init : u (tSeq 0) = valL2 u₀ := by
        rw [htSeq.zero_eq]; exact (isGlobalEvolutionSol_iff.mp hu_global).1
      rw [hu0_init] at hu_icc
      exact hu1_sol.unique hgenSB' hu_icc
    | succ j ih =>
      have hvj := hv_sol (j + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hvj
      have hu_eq_j : hbarU (vBranch j (tSeq (j + 1))) = u (tSeq (j + 1)) :=
        ih ⟨(htSeq.lt_succ j).le, le_rfl⟩
      have hu1_sol := isIntervalEvolutionSol_plant_of_augmented
        ((hbarU_mkHBar _ _ _).trans hu_eq_j) hvj
      have hu_icc := hu_global.isIntervalEvolutionSol (a := tSeq (j + 1)) (b := tSeq (j + 1 + 1))
        (htSeq.nonneg (j + 1))
      exact hu1_sol.unique hgenSB' hu_icc
  have huHat_gluing : ∀ j : ℕ, uHat (tSeq (j + 1)) = hbarUHat (vBranch j (tSeq (j + 1))) := by
    intro j
    have ht0 : 0 ≤ tSeq (j + 1) := htSeq.nonneg (j + 1)
    dsimp only [uHat]
    rw [dite_eq_left ht0, htSeq.sampleIndex_self]
    have hv_succ := (hv_sol (j + 1)).apply_left
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hv_succ
    rw [hv_succ, hbarUHat_mkHBar]
  have huHat_Icc : ∀ j : ℕ, Set.EqOn (fun t ↦ hbarUHat (vBranch j t)) uHat
      (Set.Icc (tSeq j) (tSeq (j + 1))) := by
    intro j t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact (huHat_gluing j).symm
    · have ht0 : 0 ≤ t := (htSeq.nonneg j).trans ht.1
      have hidx : sampleIndex tSeq t = j := (htSeq.sampleIndex_eq_iff ht0).mpr ⟨ht.1, hlt⟩
      dsimp only [uHat]
      rw [dite_eq_left ht0, hidx]
  have hw_Ico : ∀ j : ℕ, Set.EqOn (fun t ↦ hbarW (vBranch j t)) w
      (Set.Ico (tSeq j) (tSeq (j + 1))) := by
    intro j t ht
    have ht0 : 0 ≤ t := (htSeq.nonneg j).trans ht.1
    have hidx : sampleIndex tSeq t = j := (htSeq.sampleIndex_eq_iff ht0).mpr ht
    dsimp only [w]
    rw [dite_eq_left ht0, hidx]
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Ici 0) := by
    obtain ⟨_, u', hu'_cont, hu'_deriv⟩ := isGlobalEvolutionSol_iff.mp hu_global
    have hu_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt u (u' t) (Set.Ici 0) t := fun t ht ↦ (hu'_deriv t ht).choose_spec.1
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hu_deriv t ht).differentiableWithinAt, ?_⟩
    exact hu'_cont.congr fun t ht ↦ (hu_deriv t ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)
  have huHat_cont : ContinuousOn uHat (Set.Ici 0) := by
    have hstep_cont : ∀ j : ℕ, ContinuousOn uHat (Set.Icc (tSeq j) (tSeq (j + 1))) := fun j ↦
      (hbarUHat.continuous.comp_continuousOn (hv_sol j).continuousOn).congr
        fun t ht ↦ (huHat_Icc j ht).symm
    have hpref : ∀ n : ℕ, ContinuousOn uHat (Set.Icc 0 (tSeq n)) := fun n ↦ by
      induction n with
      | zero => rw [htSeq.zero_eq, Set.Icc_self]; exact continuousOn_singleton uHat 0
      | succ k ih =>
        rw [← Set.Icc_union_Icc_eq_Icc (htSeq.nonneg k) (htSeq.lt_succ k).le]
        exact ContinuousOn.union_of_isClosed ih (hstep_cont k) isClosed_Icc isClosed_Icc
    intro t ht
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (htSeq.tendsto_atTop.eventually_gt_atTop t)
    have hnhds : Set.Icc 0 (tSeq n) ∈ nhdsWithin t (Set.Ici 0) :=
      Filter.mem_of_superset
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hn n le_rfl)))
          self_mem_nhdsWithin)
        fun s hs ↦ ⟨hs.2, hs.1.le⟩
    exact ((hpref n).continuousWithinAt ⟨ht, (hn n le_rfl).le⟩).mono_of_mem_nhdsWithin hnhds
  have huHat_zero : uHat 0 = valL2 uHat₀ := by
    dsimp only [uHat]
    rw [dite_eq_left (le_refl (0 : ℝ)), htSeq.sampleIndex_zero]
    have h0 := (hv_sol 0).apply_left
    simp only [↓reduceIte] at h0
    rw [← htSeq.zero_eq, h0, hbarUHat_mkHBar]
  have hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w := by
    refine ⟨(isGlobalEvolutionSol_iff.mp hu_global).1, huHat_zero, hu_c1, huHat_cont,
      fun t ht ↦ ?_, fun j ↦ ?_⟩
    · have hu_dom_t : u t ∈ ksDomainL2 :=
        ksPlantOp_domain q ▸ ((isGlobalEvolutionSol_iff.mp hu_global).2.choose_spec.2 t ht).choose
      refine ⟨hu_dom_t, ?_⟩
      let j := sampleIndex tSeq t
      have hj := htSeq.mem_Ico_sampleIndex ht
      have hmem :=
        (sampledIntervalSol_spec (ξ := ξ) S hgenS' htSeq hu₀ huHat₀ hf j).2 t ⟨hj.1, hj.2.le⟩
      have huHat_eq : uHat t = hbarUHat (vBranch j t) := by
        dsimp only [uHat, j]; rw [dite_eq_left ht]
      rw [huHat_eq]
      exact (mem_ksAugmentedDomain_iff.mp hmem).2
    · refine ⟨vBranch j, ?_, hbranch_u j, huHat_Icc j, hw_Ico j⟩
      have hvj := hv_sol j
      cases j with
      | zero =>
        simp only [↓reduceIte] at hvj
        have hu0_eq : u (tSeq 0) = valL2 u₀ := by
          rw [htSeq.zero_eq]; exact (isGlobalEvolutionSol_iff.mp hu_global).1
        have huHat0_eq : uHat (tSeq 0) = valL2 uHat₀ := by rw [htSeq.zero_eq, huHat_zero]
        simpa [predictorReset, plantOutput, hu0_eq, huHat0_eq] using hvj
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hvj
        have hu_eq := hbranch_u k ⟨(htSeq.lt_succ k).le, le_rfl⟩
        have huHat_eq := huHat_Icc k ⟨(htSeq.lt_succ k).le, le_rfl⟩
        simpa [predictorReset, plantOutput, hu_eq, huHat_eq] using hvj
  refine ⟨u, uHat, w, hsol, fun u' uHat' w' hsol' ↦ ?_⟩
  have hu'_global := hsol'.isGlobalEvolutionSol_plant htSeq
  have hu'_eq : Set.EqOn u' u (Set.Ici 0) := hu'_global.unique hgenSB' hu_global
  have hstep' : ∀ j : ℕ,
      Set.EqOn uHat' uHat (Set.Icc (tSeq j) (tSeq (j + 1))) ∧
        Set.EqOn w' w (Set.Ico (tSeq j) (tSeq (j + 1))) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨v', hv', _, hvuHat', hvw'⟩ := hsol'.2.2.2.2.2 0
      obtain ⟨v, hv, _, hvuHat, hvw⟩ := hsol.2.2.2.2.2 0
      have hinit : mkHBar (u' (tSeq 0)) (uHat' (tSeq 0)) (predictorReset c N ξ u' uHat' (tSeq 0)) =
          mkHBar (u (tSeq 0)) (uHat (tSeq 0)) (predictorReset c N ξ u uHat (tSeq 0)) := by
        rw [htSeq.zero_eq]
        simp [predictorReset, plantOutput, hsol'.1, hsol'.2.1, hsol.1, hsol.2.1]
      rw [hinit] at hv'
      have hvv' := hv'.unique hgenS' hv
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · exact (hvuHat' ht).symm.trans ((congrArg hbarUHat (hvv' ht)).trans (hvuHat ht))
      · exact (hvw' ht).symm.trans ((congrArg hbarW (hvv' ⟨ht.1, ht.2.le⟩)).trans (hvw ht))
    | succ k ih =>
      obtain ⟨v', hv', _, hvuHat', hvw'⟩ := hsol'.2.2.2.2.2 (k + 1)
      obtain ⟨v, hv, _, hvuHat, hvw⟩ := hsol.2.2.2.2.2 (k + 1)
      have huk : u' (tSeq (k + 1)) = u (tSeq (k + 1)) := hu'_eq (htSeq.nonneg (k + 1))
      have huHatk : uHat' (tSeq (k + 1)) = uHat (tSeq (k + 1)) :=
        ih.1 ⟨(htSeq.lt_succ k).le, le_rfl⟩
      have hinit : mkHBar (u' (tSeq (k + 1))) (uHat' (tSeq (k + 1)))
            (predictorReset c N ξ u' uHat' (tSeq (k + 1))) =
          mkHBar (u (tSeq (k + 1))) (uHat (tSeq (k + 1)))
            (predictorReset c N ξ u uHat (tSeq (k + 1))) := by
        simp [predictorReset, plantOutput, huk, huHatk]
      rw [hinit] at hv'
      have hvv' := hv'.unique hgenS' hv
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · exact (hvuHat' ht).symm.trans ((congrArg hbarUHat (hvv' ht)).trans (hvuHat ht))
      · exact (hvw' ht).symm.trans ((congrArg hbarW (hvv' ⟨ht.1, ht.2.le⟩)).trans (hvw ht))
  refine ⟨hu'_eq, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hj := htSeq.mem_Ico_sampleIndex ht
    exact (hstep' (sampleIndex tSeq t)).1 ⟨hj.1, hj.2.le⟩
  · exact (hstep' (sampleIndex tSeq t)).2 (htSeq.mem_Ico_sampleIndex ht)

end SampledDataWellPosedness

end Papers.arxiv_2212_01752

end
