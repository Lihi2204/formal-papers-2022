module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tirthankar Bhattacharyya, Sushil Singla,
   "Sequences of operator algebras converging to odd spheres in the quantum Gromov-Hausdorff
   distance", arXiv:2211.04321, https://arxiv.org/abs/2211.04321. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04321.SplitExactCQMS
public import Papers.arxiv_2211_04321.ToeplitzExactSequence

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Compact Quantum Metric Space Structure on Toeplitz Algebras

Uses the canonical `StarOrderedRing` structure on $\mathcal{T}_\alpha$ to equip
`toeplitzAlgebra hd hdα` with the Chakraborty-style `ExtendedLipSeminorm` `toeplitzLipSeminorm`
for all $d \ge 1$, $\alpha \ge d$, and $p > 1$, proves the repaired Theorem 2.2 (`\label{44}`,
`main.tex:131`) for both real $\alpha \ge d$ and integer $n \ge d$, and formalizes standard-axiom
disproofs of the two Section 2 compiled discrepancies (`main.tex:126` and `main.tex:131`).

## Main declarations

* `Papers.«arxiv-2211.04321».bergmanBasisEquiv`,
  `Papers.«arxiv-2211.04321».enumBergmanBasis`: enumerated Hilbert basis of
  `weightedBergmanSpace d α` indexed by `ℕ`.
* `Papers.«arxiv-2211.04321».toeplitzCompactInclusion`: canonical $*$-homomorphism inclusion of
  $\mathscr{K}(\mathcal{H}_\alpha)$ into $\mathcal{T}_\alpha$.
* `Papers.«arxiv-2211.04321».toeplitzLipSeminorm`,
  `Papers.«arxiv-2211.04321».isLipNorm_toeplitzLipSeminorm`,
  `Papers.«arxiv-2211.04321».theorem2_2_toeplitzCQMS`,
  `Papers.«arxiv-2211.04321».theorem2_2_toeplitzCQMS_nat`: repaired CQMS structure on
  $\mathcal{T}_\alpha$ and $\mathcal{T}_n$ (`main.tex:131`).
* `Papers.«arxiv-2211.04321».erratum1_disproof_realEntry_not_dense`,
  `Papers.«arxiv-2211.04321».erratum2_disproof_compact_not_in_lipschitz`: disproof of the
  real-matrix-entry restriction (`main.tex:126`) and necessity check confirming why
  `main.tex:131` in `v2` restricts $\mathscr{K}(\mathcal{H}_n)$ to
  $\mathrm{Lip}(\mathscr{K}(\mathcal{H}_n))$.

## Source correspondence

Formalizes `arXiv:2211.04321v2` (`main.tex`):
* Lip-seminorm and CQMS structure on $\mathcal{T}_n$ (`main.tex:125--131`, Section 2, Theorem 2).
* Remark 4.3 (`main.tex:178`) continuous-weight extension $\mathcal{T}_\alpha$ for $\alpha \ge d$.

## Formalization notes

* (`main.tex:126`): `erratum1_disproof_realEntry_not_dense` refutes density of the real-entry
  subspace of $\mathscr{K}(\mathcal{H}_\alpha)$ (even after adding scalars and taking complex
  linear span); dropping the real-entry restriction repairs the Lip-norm.
* (`main.tex:131`, Section 2, Theorem 2): `arXiv:2211.04321v2` already restricts the compact
  summand to $\mathrm{Lip}(\mathscr{K}(\mathcal{H}_n))$ (fixing the `v1` misprint that wrote
  $\mathscr{K}(\mathcal{H}_n)$); `erratum2_disproof_compact_not_in_lipschitz` exhibits an explicit
  compact self-adjoint diagonal operator outside `lipschitzSubmodule`, confirming the necessity of
  this decay restriction, while complexifying (and taking the self-adjoint part of) the boundary
  Lipschitz domain aligns the $C^*$-algebra and order-unit-space formulations.

All declarations in this module depend only on standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_04321

open Complex ContinuousLinearMap Filter Finset Function InnerProductSpace Metric Set
open scoped BigOperators CStarAlgebra ComplexOrder ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Enumerated Bergman Hilbert Basis and Compact Inclusion -/

/-- Bijection `ℕ ≃ (Fin d → ℕ)` enumerating the holomorphic monomial indices for $d \ge 1$. -/
def bergmanBasisEquiv {d : ℕ} (hd : 0 < d) : ℕ ≃ (Fin d → ℕ) :=
  (@Denumerable.ofEncodableOfInfinite (Fin d → ℕ) (Encodable.ofCountable (Fin d → ℕ))
    (Infinite.of_injective (fun m _ ↦ m) fun _ _ h ↦ congrFun h ⟨0, hd⟩)).eqv.symm

/-- Enumerated orthonormal Hilbert basis `(e_m)_{m ∈ ℕ}` of `weightedBergmanSpace d α`. -/
def enumBergmanBasis {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    HilbertBasis ℕ ℂ (weightedBergmanSpace d α) :=
  HilbertBasis.mk
    ((bergmanHilbertBasis hd hdα).orthonormal.comp (bergmanBasisEquiv hd)
      (bergmanBasisEquiv hd).injective)
    (by
      rw [(bergmanBasisEquiv hd).surjective.range_comp, bergmanHilbertBasis_def hd hdα]
      exact (topologicalClosure_span_bergmanMonomial hd hdα).ge)

theorem enumBergmanBasis_apply {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) (m : ℕ) :
    enumBergmanBasis hd hdα m = bergmanHilbertBasis hd hdα (bergmanBasisEquiv hd m) :=
  congrFun (HilbertBasis.coe_mk _ _) m

/-- Fast scoped `NonUnitalRing` projection for the compact operator subalgebra of
`weightedBergmanSpace d α`, bypassing expensive `Submodule`/`Lp` backtracking. -/
@[instance_reducible]
scoped instance instNonUnitalRingBergmanCompactSubalgebra (d : ℕ) (α : ℝ) :
    NonUnitalRing
      ↥(compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toNonUnitalStarSubalgebra :=
  let A := weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α
  let instNC : NonUnitalCStarAlgebra A := @CStarAlgebra.toNonUnitalCStarAlgebra A _
  @NonUnitalStarSubalgebra.toNonUnitalRing ℂ A _
    (@NonUnitalNormedRing.toNonUnitalRing A instNC.toNonUnitalNormedRing)
    NormedSpace.toModule instNC.toStarRing.toStar
    (compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toNonUnitalStarSubalgebra

/-- Fast scoped `NonUnitalNonAssocSemiring` projection for the compact operator subalgebra of
`weightedBergmanSpace d α`. -/
@[instance_reducible]
scoped instance instNonUnitalNonAssocSemiringBergmanCompactSubalgebra (d : ℕ) (α : ℝ) :
    NonUnitalNonAssocSemiring
      ↥(compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toNonUnitalStarSubalgebra :=
  (instNonUnitalRingBergmanCompactSubalgebra d α
    ).toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring

/-- Fast scoped `Module ℂ` projection for the compact operator subalgebra of
`weightedBergmanSpace d α`, bypassing expensive `Submodule`/`Lp` backtracking. -/
@[instance_reducible]
scoped instance instModuleBergmanCompactSubalgebra (d : ℕ) (α : ℝ) :
    Module ℂ
      ↥(compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toNonUnitalStarSubalgebra :=
  let A := weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α
  let instNC : NonUnitalCStarAlgebra A := @CStarAlgebra.toNonUnitalCStarAlgebra A _
  let instNR : NonUnitalRing A :=
    @NonUnitalNormedRing.toNonUnitalRing A instNC.toNonUnitalNormedRing
  @NonUnitalStarSubalgebra.instModule ℂ A _
    instNR.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring
    NormedSpace.toModule instNC.toStarRing.toStar
    (compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toNonUnitalStarSubalgebra

/-- Canonical non-unital $*$-algebra inclusion
$\mathscr{K}(\mathcal{H}_\alpha) \hookrightarrow \mathcal{T}_\alpha$. -/
def toeplitzCompactInclusion {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    (compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ]
      toeplitzAlgebra hd hdα where
  toFun k := ⟨k.1, mem_toeplitzAlgebra_of_isCompactOperator hd hdα
    (mem_compactTwoSidedIdeal_iff.mp ((TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mp k.2))⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp, grind =]
theorem toeplitzCompactInclusion_apply {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (k : (compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toNonUnitalStarSubalgebra) :
    (toeplitzCompactInclusion hd hdα k :
      weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) = k.1 := by
  rfl

theorem toeplitzCompactInclusion_injective {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    Function.Injective (toeplitzCompactInclusion hd hdα) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun X : toeplitzAlgebra hd hdα ↦
    (X : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α)) h)

theorem toeplitzQuotientHom_toeplitzCompactInclusion {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α)
    (k : (compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toNonUnitalStarSubalgebra) :
    toeplitzQuotientHom hd hdα (toeplitzCompactInclusion hd hdα k) = 0 := by
  rw [ker_toeplitzQuotientHom_iff]
  exact mem_compactTwoSidedIdeal_iff.mp ((TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mp k.2)

theorem ker_toeplitzQuotientHom_subset_range {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (T : toeplitzAlgebra hd hdα) (hT : toeplitzQuotientHom hd hdα T = 0) :
    T ∈ Set.range (toeplitzCompactInclusion hd hdα) := by
  have hcomp : IsCompactOperator (T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) :=
    (ker_toeplitzQuotientHom_iff hd hdα T).mp hT
  have hmem : T.1 ∈ (compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toNonUnitalStarSubalgebra :=
    (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mpr (mem_compactTwoSidedIdeal_iff.mpr hcomp)
  exact ⟨⟨T.1, hmem⟩, Subtype.ext rfl⟩

/-! ### 2. Lip-Norm on $\mathcal{T}_\alpha$ and Repaired Theorem 2.2 (`main.tex:131`) -/

/-- Canonical compact part `k_T ∈ 𝒦(H_α)` associated with `T - σ_rad(π_α(T))`. -/
def toeplitzCompactPart {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (T : toeplitzAlgebra hd hdα) :
    (compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toNonUnitalStarSubalgebra :=
  splitExactCompactPart (toeplitzQuotientHom hd hdα) (toeplitzRadialSplitting hd hdα)
    (toeplitzCompactInclusion hd hdα) (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα)
    (ker_toeplitzQuotientHom_subset_range hd hdα) T

theorem toeplitzCompactPart_eq_sub {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (T : toeplitzAlgebra hd hdα) :
    (toeplitzCompactPart hd hdα T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) =
      T.1 - toeplitzRadialSplitting hd hdα (toeplitzQuotientHom hd hdα T) := by
  have h := map_splitExactCompactPart (toeplitzQuotientHom hd hdα)
    (toeplitzRadialSplitting hd hdα) (toeplitzCompactInclusion hd hdα)
    (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα)
    (ker_toeplitzQuotientHom_subset_range hd hdα) T
  exact congrArg Subtype.val h

theorem toeplitzAlgebra_eq_radialSplitting_add_compact {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (T : toeplitzAlgebra hd hdα) :
    T = toeplitzRadialSplitting hd hdα (toeplitzQuotientHom hd hdα T) +
      toeplitzCompactInclusion hd hdα (toeplitzCompactPart hd hdα T) := by
  ext1
  change T.1 = (toeplitzRadialSplitting hd hdα (toeplitzQuotientHom hd hdα T)).1 +
    (toeplitzCompactPart hd hdα T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α)
  rw [toeplitzCompactPart_eq_sub]
  abel

theorem toeplitzAlgebra_directSum_unique {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {T : toeplitzAlgebra hd hdα} {f : C(unitSphere d, ℂ)}
    {K : (compactTwoSidedIdeal ℂ (weightedBergmanSpace d α)).toNonUnitalStarSubalgebra}
    (hT : T = toeplitzRadialSplitting hd hdα f + toeplitzCompactInclusion hd hdα K) :
    f = toeplitzQuotientHom hd hdα T ∧ K = toeplitzCompactPart hd hdα T := by
  have hf : toeplitzQuotientHom hd hdα T = f := by
    calc toeplitzQuotientHom hd hdα T
        = toeplitzQuotientHom hd hdα
            (toeplitzRadialSplitting hd hdα f + toeplitzCompactInclusion hd hdα K) :=
          congrArg (toeplitzQuotientHom hd hdα) hT
      _ = toeplitzQuotientHom hd hdα (toeplitzRadialSplitting hd hdα f) +
            toeplitzQuotientHom hd hdα (toeplitzCompactInclusion hd hdα K) :=
          _root_.map_add (toeplitzQuotientHom hd hdα) _ _
      _ = f + 0 :=
          congrArg₂ (· + ·) (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα f)
            (toeplitzQuotientHom_toeplitzCompactInclusion hd hdα K)
      _ = f := add_zero f
  refine ⟨hf.symm, toeplitzCompactInclusion_injective hd hdα ?_⟩
  have hpart : toeplitzCompactInclusion hd hdα (toeplitzCompactPart hd hdα T) =
      T - toeplitzRadialSplitting hd hdα (toeplitzQuotientHom hd hdα T) :=
    map_splitExactCompactPart (toeplitzQuotientHom hd hdα) (toeplitzRadialSplitting hd hdα)
      (toeplitzCompactInclusion hd hdα) (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα)
      (ker_toeplitzQuotientHom_subset_range hd hdα) T
  have hK : toeplitzCompactInclusion hd hdα K = T - toeplitzRadialSplitting hd hdα f :=
    eq_sub_iff_add_eq'.mpr hT.symm
  exact hK.trans
    ((congrArg (fun g ↦ T - toeplitzRadialSplitting hd hdα g) hf.symm).trans hpart.symm)

/-- The Chakraborty-style `ExtendedLipSeminorm` $L_p$ on $\mathcal{T}_\alpha$:
$L_p(T) = \tilde{L}_p(T - \sigma_{\mathrm{rad}}(\pi_\alpha(T))) + L(\pi_\alpha(T))$. -/
def toeplitzLipSeminorm {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) (p : ℝ) :
    CStarAlgebra.ExtendedLipSeminorm (toeplitzAlgebra hd hdα) :=
  splitExactLipSeminorm (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
    ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα) (toeplitzRadialSplitting hd hdα)
    (toeplitzCompactInclusion hd hdα) (toeplitzCompactInclusion_injective hd hdα)
    (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα)
    (ker_toeplitzQuotientHom_subset_range hd hdα)

@[simp, grind =]
theorem toeplitzLipSeminorm_apply {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) (p : ℝ)
    (T : toeplitzAlgebra hd hdα) :
    toeplitzLipSeminorm hd hdα p T =
      basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p (toeplitzCompactPart hd hdα T) +
        ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα T) := by
  exact splitExactLipSeminorm_apply (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
    ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα) (toeplitzRadialSplitting hd hdα)
    (toeplitzCompactInclusion hd hdα) (toeplitzCompactInclusion_injective hd hdα)
    (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα)
    (ker_toeplitzQuotientHom_subset_range hd hdα) T

theorem toeplitzLipSeminorm_of_ker {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) (p : ℝ)
    {T : toeplitzAlgebra hd hdα} (hT : toeplitzQuotientHom hd hdα T = 0) :
    toeplitzLipSeminorm hd hdα p T =
      basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
        (T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) := by
  have h0 : (toeplitzRadialSplitting hd hdα 0 :
      weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) = 0 := by
    rw [toeplitzRadialSplitting_apply, map_zero, toeplitzOp_zero]
  have hsub : (toeplitzCompactPart hd hdα T :
      weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) =
      (T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) := by
    rw [toeplitzCompactPart_eq_sub, hT, h0, sub_zero]
  have h1 : basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
      (toeplitzCompactPart hd hdα T :
        weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) =
      basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
        (T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) :=
    congrArg (basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p) hsub
  have h2 : ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα T) = 0 := by
    rw [hT, (ContinuousMap.lipSeminorm).map_zero]
  calc toeplitzLipSeminorm hd hdα p T
      = basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
          (toeplitzCompactPart hd hdα T :
            weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) +
          ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα T) :=
        toeplitzLipSeminorm_apply hd hdα p T
    _ = basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
          (T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) + 0 :=
        congrArg₂ (· + ·) h1 h2
    _ = basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
          (T : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) := add_zero _

theorem toeplitzLipSeminorm_toeplitzRadialSplitting {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (p : ℝ) (f : C(unitSphere d, ℂ)) :
    toeplitzLipSeminorm hd hdα p (toeplitzRadialSplitting hd hdα f) =
      ContinuousMap.lipSeminorm f := by
  exact splitExactLipSeminorm_splitting (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
    ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα) (toeplitzRadialSplitting hd hdα)
    (toeplitzCompactInclusion hd hdα) (toeplitzCompactInclusion_injective hd hdα)
    (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα)
    (ker_toeplitzQuotientHom_subset_range hd hdα) f

theorem le_toeplitzLipSeminorm_quotient {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (p : ℝ) (T : toeplitzAlgebra hd hdα) :
    ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα T) ≤
      toeplitzLipSeminorm hd hdα p T :=
  le_splitExactLipSeminorm_quotient (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
    ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα) (toeplitzRadialSplitting hd hdα)
    (toeplitzCompactInclusion hd hdα) (toeplitzCompactInclusion_injective hd hdα)
    (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα)
    (ker_toeplitzQuotientHom_subset_range hd hdα) T

theorem norm_sub_toeplitzRadialSplitting_le {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {p : ℝ} (hp : 1 < p) {T : toeplitzAlgebra hd hdα}
    (hT : toeplitzLipSeminorm hd hdα p T < ⊤) :
    ‖T - toeplitzRadialSplitting hd hdα (toeplitzQuotientHom hd hdα T)‖ ≤
      (toeplitzLipSeminorm hd hdα p T).toReal * ∑' m : ℕ, (((m : ℝ) + 2) ^ p)⁻¹ := by
  exact norm_sub_splitting_le_splitExactLipSeminorm (Embedding.refl ℕ) (enumBergmanBasis hd hdα)
    hp ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα) (toeplitzRadialSplitting hd hdα)
    (toeplitzCompactInclusion hd hdα) (toeplitzCompactInclusion_injective hd hdα)
    (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα)
    (ker_toeplitzQuotientHom_subset_range hd hdα) hT

/-- For all $d \ge 1$, $\alpha \ge d$, and $p > 1$, `toeplitzLipSeminorm hd hdα p` is a genuine
Lip-norm on $\mathcal{T}_\alpha$. -/
theorem isLipNorm_toeplitzLipSeminorm {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {p : ℝ} (hp : 1 < p) :
    (toeplitzLipSeminorm hd hdα p).IsLipNorm := by
  have : Nonempty (unitSphere d) := nonempty_unitSphere hd
  have hS : (ContinuousMap.lipSeminorm (X := unitSphere d)).IsLipNorm :=
    ContinuousMap.isLipNorm_lipSeminorm
  exact isLipNorm_splitExactLipSeminorm (Embedding.refl ℕ) (enumBergmanBasis hd hdα) hp hS
    (toeplitzQuotientHom hd hdα) (toeplitzRadialSplitting hd hdα)
    (toeplitzRadialSplitting_one hd hdα) (toeplitzCompactInclusion hd hdα)
    (toeplitzCompactInclusion_injective hd hdα)
    (toeplitzQuotientHom_toeplitzCompactInclusion hd hdα)
    (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα)
    (ker_toeplitzQuotientHom_subset_range hd hdα)

theorem mem_lipschitzSubmodule_toeplitzLipSeminorm_iff {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (p : ℝ) (T : toeplitzAlgebra hd hdα) :
    T ∈ (toeplitzLipSeminorm hd hdα p).lipschitzSubmodule ↔
      basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
          (toeplitzCompactPart hd hdα T :
            weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) < ⊤ ∧
        ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα T) < ⊤ := by
  have h1 : T ∈ (toeplitzLipSeminorm hd hdα p).lipschitzSubmodule ↔
      toeplitzLipSeminorm hd hdα p T < ⊤ :=
    CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff
      (L := toeplitzLipSeminorm hd hdα p)
  have h2 : toeplitzLipSeminorm hd hdα p T < ⊤ ↔
      basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
          (toeplitzCompactPart hd hdα T :
            weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) < ⊤ ∧
        ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα T) < ⊤ := by
    rw [toeplitzLipSeminorm_apply]
    exact ENNReal.add_lt_top
  exact h1.trans h2

theorem isSelfAdjoint_continuousMap_iff {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) :
    IsSelfAdjoint f ↔ ∀ x : X, (f x).im = 0 := by
  rw [isSelfAdjoint_iff]
  constructor
  · intro hf x
    have hx := congrArg (fun g : C(X, ℂ) ↦ g x) hf
    change starRingEnd ℂ (f x) = f x at hx
    exact Complex.conj_eq_iff_im.mp hx
  · intro him
    ext x
    change starRingEnd ℂ (f x) = f x
    exact Complex.conj_eq_iff_im.mpr (him x)

theorem isSelfAdjoint_toeplitzAlgebra_iff {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (T : toeplitzAlgebra hd hdα) :
    IsSelfAdjoint T ↔
      IsSelfAdjoint (toeplitzCompactPart hd hdα T :
        weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) ∧
        ∀ z : unitSphere d, (toeplitzQuotientHom hd hdα T z).im = 0 := by
  constructor
  · intro hT
    have hπ : IsSelfAdjoint (toeplitzQuotientHom hd hdα T) := hT.map (toeplitzQuotientHom hd hdα)
    have hK : IsSelfAdjoint (toeplitzCompactPart hd hdα T :
        weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) := by
      rw [isSelfAdjoint_iff, toeplitzCompactPart_eq_sub, star_sub]
      have hTstar : star T.1 = T.1 :=
        congrArg (fun X : toeplitzAlgebra hd hdα ↦
          (X : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α)) hT.star_eq
      have hσstar :
          star (toeplitzRadialSplitting hd hdα (toeplitzQuotientHom hd hdα T) :
              weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) =
            (toeplitzRadialSplitting hd hdα (toeplitzQuotientHom hd hdα T) :
              weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) :=
        congrArg (fun X : toeplitzAlgebra hd hdα ↦
            (X : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α))
          ((toeplitzRadialSplitting_star hd hdα (toeplitzQuotientHom hd hdα T)).symm.trans
            (congrArg (toeplitzRadialSplitting hd hdα) hπ.star_eq))
      exact congrArg₂ (· - ·) hTstar hσstar
    exact ⟨hK, (isSelfAdjoint_continuousMap_iff _).mp hπ⟩
  · rintro ⟨hK, hf⟩
    have hsplit : IsSelfAdjoint
        (toeplitzRadialSplitting hd hdα (toeplitzQuotientHom hd hdα T)) := by
      rw [isSelfAdjoint_iff]
      exact (toeplitzRadialSplitting_star hd hdα (toeplitzQuotientHom hd hdα T)).symm.trans
        (congrArg (toeplitzRadialSplitting hd hdα)
          ((isSelfAdjoint_continuousMap_iff (toeplitzQuotientHom hd hdα T)).mpr hf).star_eq)
    rw [toeplitzAlgebra_eq_radialSplitting_add_compact hd hdα T]
    refine hsplit.add ?_
    rw [isSelfAdjoint_iff]
    exact Subtype.ext hK.star_eq

theorem mem_selfAdjoint_lipschitz_toeplitzLipSeminorm_iff {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (p : ℝ) (T : toeplitzAlgebra hd hdα) :
    (IsSelfAdjoint T ∧ T ∈ (toeplitzLipSeminorm hd hdα p).lipschitzSubmodule) ↔
      (IsSelfAdjoint (toeplitzCompactPart hd hdα T :
          weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) ∧
        basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
          (toeplitzCompactPart hd hdα T :
            weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) < ⊤) ∧
      ((∀ z : unitSphere d, (toeplitzQuotientHom hd hdα T z).im = 0) ∧
        ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα T) < ⊤) := by
  have hA := isSelfAdjoint_toeplitzAlgebra_iff hd hdα T
  have hB := mem_lipschitzSubmodule_toeplitzLipSeminorm_iff hd hdα p T
  constructor
  · rintro ⟨h1, h2⟩
    have hA' := hA.mp h1
    have hB' := hB.mp h2
    exact ⟨⟨hA'.1, hB'.1⟩, ⟨hA'.2, hB'.2⟩⟩
  · rintro ⟨⟨hKsa, hKdec⟩, ⟨hπim, hπlip⟩⟩
    exact ⟨hA.mpr ⟨hKsa, hπim⟩, hB.mpr ⟨hKdec, hπlip⟩⟩

/-- Repaired real-weight **Theorem 2.2** (`\label{44}`, `main.tex:131`, with Remark 4.3
`main.tex:178`): for all $d \ge 1$ and $\alpha \ge d$, `toeplitzLipSeminorm hd hdα (α + 2)` is a
Lip-norm on $\mathcal{T}_\alpha$, every element splits uniquely as $\sigma_{\mathrm{rad}}(f) + K$
with $L_\alpha(T) = \tilde{L}_\alpha(K) + L(f)$, and the Lipschitz domain is characterized by
finite decay seminorm on the compact part and Lipschitz boundary symbol (without the invalid
real-matrix-entry condition or the $\mathscr{K} \subseteq \mathrm{Lip}$ misprint). -/
theorem theorem2_2_toeplitzCQMS {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    (toeplitzLipSeminorm hd hdα (α + 2)).IsLipNorm ∧
      (∀ T : toeplitzAlgebra hd hdα,
        T = toeplitzRadialSplitting hd hdα (toeplitzQuotientHom hd hdα T) +
          toeplitzCompactInclusion hd hdα (toeplitzCompactPart hd hdα T) ∧
        toeplitzLipSeminorm hd hdα (α + 2) T =
          basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) (α + 2)
            (toeplitzCompactPart hd hdα T) +
            ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα T)) ∧
      (∀ T : toeplitzAlgebra hd hdα,
        T ∈ (toeplitzLipSeminorm hd hdα (α + 2)).lipschitzSubmodule ↔
          basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) (α + 2)
            (toeplitzCompactPart hd hdα T :
              weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) < ⊤ ∧
            ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα T) < ⊤) ∧
      (∀ T : toeplitzAlgebra hd hdα,
        (IsSelfAdjoint T ∧ T ∈ (toeplitzLipSeminorm hd hdα (α + 2)).lipschitzSubmodule) ↔
          (IsSelfAdjoint (toeplitzCompactPart hd hdα T :
              weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) ∧
            basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) (α + 2)
              (toeplitzCompactPart hd hdα T :
                weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) < ⊤) ∧
          ((∀ z : unitSphere d, (toeplitzQuotientHom hd hdα T z).im = 0) ∧
            ContinuousMap.lipSeminorm (toeplitzQuotientHom hd hdα T) < ⊤)) :=
  ⟨isLipNorm_toeplitzLipSeminorm hd hdα (by linarith [show (1 : ℝ) ≤ d from by exact_mod_cast hd]),
    fun T ↦ ⟨toeplitzAlgebra_eq_radialSplitting_add_compact hd hdα T,
      toeplitzLipSeminorm_apply hd hdα (α + 2) T⟩,
    fun T ↦ mem_lipschitzSubmodule_toeplitzLipSeminorm_iff hd hdα (α + 2) T,
    fun T ↦ mem_selfAdjoint_lipschitz_toeplitzLipSeminorm_iff hd hdα (α + 2) T⟩

/-- Repaired integer-weight **Theorem 2.2** (`\label{44}`, `main.tex:131`) for all $n \ge d \ge 1$.
-/
theorem theorem2_2_toeplitzCQMS_nat {d n : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    (toeplitzLipSeminorm hd (Nat.cast_le.mpr hdn) ((n : ℝ) + 2)).IsLipNorm ∧
      (∀ T : toeplitzAlgebra hd (Nat.cast_le.mpr hdn),
        T = toeplitzRadialSplitting hd (Nat.cast_le.mpr hdn)
            (toeplitzQuotientHom hd (Nat.cast_le.mpr hdn) T) +
          toeplitzCompactInclusion hd (Nat.cast_le.mpr hdn)
            (toeplitzCompactPart hd (Nat.cast_le.mpr hdn) T) ∧
        toeplitzLipSeminorm hd (Nat.cast_le.mpr hdn) ((n : ℝ) + 2) T =
          basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd (Nat.cast_le.mpr hdn))
              ((n : ℝ) + 2) (toeplitzCompactPart hd (Nat.cast_le.mpr hdn) T) +
            ContinuousMap.lipSeminorm (toeplitzQuotientHom hd (Nat.cast_le.mpr hdn) T)) ∧
      (∀ T : toeplitzAlgebra hd (Nat.cast_le.mpr hdn),
        T ∈ (toeplitzLipSeminorm hd (Nat.cast_le.mpr hdn) ((n : ℝ) + 2)).lipschitzSubmodule ↔
          basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd (Nat.cast_le.mpr hdn))
              ((n : ℝ) + 2)
            (toeplitzCompactPart hd (Nat.cast_le.mpr hdn) T :
              weightedBergmanSpace d (n : ℝ) →L[ℂ] weightedBergmanSpace d (n : ℝ)) < ⊤ ∧
            ContinuousMap.lipSeminorm (toeplitzQuotientHom hd (Nat.cast_le.mpr hdn) T) < ⊤) := by
  let hthm := theorem2_2_toeplitzCQMS hd (Nat.cast_le.mpr hdn)
  exact ⟨hthm.1, hthm.2.1, hthm.2.2.1⟩

/-! ### 3. Erratum #1 Disproof: Invalid Real-Matrix-Entry Restriction (`main.tex:126`) -/

private lemma rankOne_adjoint_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u v : H) :
    ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ u v) =
      InnerProductSpace.rankOne ℂ v u := by
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm y v]
  ring

private lemma rankOne_mem_compactTwoSidedIdeal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (i j : ℕ) :
    InnerProductSpace.rankOne ℂ (e i) (e j) ∈ compactTwoSidedIdeal ℂ H := by
  have heq : basisFinProj e {i} * InnerProductSpace.rankOne ℂ (e i) (e j) =
      InnerProductSpace.rankOne ℂ (e i) (e j) := by
    ext x
    change basisFinProj e {i} (InnerProductSpace.rankOne ℂ (e i) (e j) x) = _
    rw [InnerProductSpace.rankOne_apply, map_smul, basisFinProj_basis,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self i) h)]
  rw [← heq]
  exact (compactTwoSidedIdeal ℂ H).mul_mem_right _ _
    (basisFinProj_mem_compactTwoSidedIdeal e {i})

private noncomputable def skewImagOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) : H →L[ℂ] H :=
  Complex.I • InnerProductSpace.rankOne ℂ (e 1) (e 0) -
    Complex.I • InnerProductSpace.rankOne ℂ (e 0) (e 1)

private lemma exists_skewImag_counterexample {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) :
    let T₀ := skewImagOp e
    IsSelfAdjoint T₀ ∧
    IsCompactOperator T₀ ∧
    basisFinProj e {0, 1} * T₀ * basisFinProj e {0, 1} = T₀ ∧
    ¬ (∀ i j : ℕ, (⟪T₀ (e i), e j⟫_ℂ).im = 0) ∧
    (∀ S : H →L[ℂ] H, (∀ i j : ℕ, (⟪S (e i), e j⟫_ℂ).im = 0) → 1 ≤ ‖T₀ - S‖) ∧
    (∀ (S₁ S₂ : H →L[ℂ] H) (c : ℂ),
      IsSelfAdjoint S₁ → IsSelfAdjoint S₂ →
      (∀ i j : ℕ, (⟪S₁ (e i), e j⟫_ℂ).im = 0) →
      (∀ i j : ℕ, (⟪S₂ (e i), e j⟫_ℂ).im = 0) →
      1 ≤ ‖T₀ - (S₁ + Complex.I • S₂ + c • 1)‖) := by
  let T₀ : H →L[ℂ] H := skewImagOp e
  have hcomp : IsCompactOperator T₀ := by
    rw [← mem_compactTwoSidedIdeal_iff]
    exact (compactTwoSidedIdeal ℂ H).sub_mem
      (mem_compactTwoSidedIdeal_iff.mpr
        ((mem_compactTwoSidedIdeal_iff.mp (rankOne_mem_compactTwoSidedIdeal e 1 0)).smul
          Complex.I))
      (mem_compactTwoSidedIdeal_iff.mpr
        ((mem_compactTwoSidedIdeal_iff.mp (rankOne_mem_compactTwoSidedIdeal e 0 1)).smul
          Complex.I))
  have hsa : IsSelfAdjoint T₀ := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    dsimp [T₀, skewImagOp]
    rw [ContinuousLinearMap.adjoint.map_sub, LinearIsometryEquiv.map_smulₛₗ,
      LinearIsometryEquiv.map_smulₛₗ, Complex.conj_I, rankOne_adjoint_eq, rankOne_adjoint_eq]
    simp only [neg_smul, sub_neg_eq_add]
    abel
  have h00 : ⟪e 0, e 0⟫_ℂ = 1 := by simpa using orthonormal_iff_ite.mp e.orthonormal 0 0
  have h01 : ⟪e 0, e 1⟫_ℂ = 0 := by simpa using orthonormal_iff_ite.mp e.orthonormal 0 1
  have h10 : ⟪e 1, e 0⟫_ℂ = 0 := by simpa using orthonormal_iff_ite.mp e.orthonormal 1 0
  have h11 : ⟪e 1, e 1⟫_ℂ = 1 := by simpa using orthonormal_iff_ite.mp e.orthonormal 1 1
  have hT₀_entry01 : ⟪T₀ (e 0), e 1⟫_ℂ = -Complex.I := by
    dsimp only [T₀, skewImagOp]
    rw [sub_apply, smul_apply, smul_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, h00, h10, h11]
    simp [Complex.conj_I]
  have hT₀_entry10 : ⟪T₀ (e 1), e 0⟫_ℂ = Complex.I := by
    dsimp only [T₀, skewImagOp]
    rw [sub_apply, smul_apply, smul_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, h00, h01, h11]
    simp [Complex.conj_I]
  have hproj : basisFinProj e {0, 1} * T₀ * basisFinProj e {0, 1} = T₀ := by
    ext x
    change basisFinProj e {0, 1} (T₀ (basisFinProj e {0, 1} x)) = T₀ x
    have h0in : ⟪e 0, basisFinProj e {0, 1} x⟫_ℂ = ⟪e 0, x⟫_ℂ := by
      rw [← inner_basisFinProj_left, basisFinProj_basis]
      simp
    have h1in : ⟪e 1, basisFinProj e {0, 1} x⟫_ℂ = ⟪e 1, x⟫_ℂ := by
      rw [← inner_basisFinProj_left, basisFinProj_basis]
      simp
    dsimp only [T₀, skewImagOp]
    simp only [sub_apply, smul_apply, InnerProductSpace.rankOne_apply, h0in, h1in,
      map_sub, map_smul, basisFinProj_basis]
    simp
  refine ⟨hsa, hcomp, hproj, ?_, ?_, ?_⟩
  · intro him
    have h0 := him 0 1
    rw [hT₀_entry01] at h0
    norm_num at h0
  · intro S hS
    have him : (⟪(T₀ - S) (e 0), e 1⟫_ℂ).im = -1 := by
      rw [sub_apply, inner_sub_left, Complex.sub_im, hT₀_entry01, hS 0 1]
      norm_num
    have hnorm1 : (1 : ℝ) ≤ ‖⟪(T₀ - S) (e 0), e 1⟫_ℂ‖ := by
      calc (1 : ℝ) = |(-1 : ℝ)| := by norm_num
        _ = |(⟪(T₀ - S) (e 0), e 1⟫_ℂ).im| := by rw [him]
        _ ≤ ‖⟪(T₀ - S) (e 0), e 1⟫_ℂ‖ := Complex.abs_im_le_norm _
    calc (1 : ℝ) ≤ ‖⟪(T₀ - S) (e 0), e 1⟫_ℂ‖ := hnorm1
      _ ≤ ‖(T₀ - S) (e 0)‖ * ‖e 1‖ := norm_inner_le_norm _ _
      _ ≤ (‖T₀ - S‖ * ‖e 0‖) * ‖e 1‖ :=
          mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
      _ = ‖T₀ - S‖ := by
          rw [e.orthonormal.norm_eq_one 0, e.orthonormal.norm_eq_one 1, mul_one, mul_one]
  · intro S₁ S₂ c hS₁_sa hS₂_sa hS₁_re hS₂_re
    have hsymm (S : H →L[ℂ] H) (hsaS : IsSelfAdjoint S)
        (hre : ∀ i j, (⟪S (e i), e j⟫_ℂ).im = 0) :
        ⟪S (e 0), e 1⟫_ℂ = ⟪S (e 1), e 0⟫_ℂ := by
      have h1 : ⟪S (e 0), e 1⟫_ℂ = starRingEnd ℂ ⟪S (e 1), e 0⟫_ℂ := by
        calc ⟪S (e 0), e 1⟫_ℂ = ⟪(ContinuousLinearMap.adjoint S) (e 0), e 1⟫_ℂ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, hsaS.star_eq]
          _ = ⟪e 0, S (e 1)⟫_ℂ := adjoint_inner_left S (e 1) (e 0)
          _ = starRingEnd ℂ ⟪S (e 1), e 0⟫_ℂ := (inner_conj_symm (e 0) (S (e 1))).symm
      rw [h1, Complex.conj_eq_iff_im.mpr (hre 1 0)]
    let W : H →L[ℂ] H := S₁ + Complex.I • S₂ + c • 1
    have hW_symm : ⟪W (e 0), e 1⟫_ℂ - ⟪W (e 1), e 0⟫_ℂ = 0 := by
      simp only [W, add_apply, smul_apply, one_apply_eq_self, inner_add_left,
        inner_smul_left, h01, h10, hsymm S₁ hS₁_sa hS₁_re, hsymm S₂ hS₂_sa hS₂_re]
      ring
    have hdiff : ⟪(T₀ - W) (e 0), e 1⟫_ℂ - ⟪(T₀ - W) (e 1), e 0⟫_ℂ = -2 * Complex.I := by
      simp only [sub_apply, inner_sub_left]
      calc (⟪T₀ (e 0), e 1⟫_ℂ - ⟪W (e 0), e 1⟫_ℂ) -
            (⟪T₀ (e 1), e 0⟫_ℂ - ⟪W (e 1), e 0⟫_ℂ)
          = (⟪T₀ (e 0), e 1⟫_ℂ - ⟪T₀ (e 1), e 0⟫_ℂ) -
              (⟪W (e 0), e 1⟫_ℂ - ⟪W (e 1), e 0⟫_ℂ) := by ring
        _ = (-Complex.I - Complex.I) - 0 := by rw [hT₀_entry01, hT₀_entry10, hW_symm]
        _ = -2 * Complex.I := by ring
    have hbd : (2 : ℝ) ≤ 2 * ‖T₀ - W‖ := by
      calc (2 : ℝ) = ‖-2 * Complex.I‖ := by simp
        _ = ‖⟪(T₀ - W) (e 0), e 1⟫_ℂ - ⟪(T₀ - W) (e 1), e 0⟫_ℂ‖ := by rw [hdiff]
        _ ≤ ‖⟪(T₀ - W) (e 0), e 1⟫_ℂ‖ + ‖⟪(T₀ - W) (e 1), e 0⟫_ℂ‖ := norm_sub_le _ _
        _ ≤ ‖(T₀ - W) (e 0)‖ * ‖e 1‖ + ‖(T₀ - W) (e 1)‖ * ‖e 0‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ (‖T₀ - W‖ * ‖e 0‖) * ‖e 1‖ + (‖T₀ - W‖ * ‖e 1‖) * ‖e 0‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _))
        _ = 2 * ‖T₀ - W‖ := by
            rw [e.orthonormal.norm_eq_one 0, e.orthonormal.norm_eq_one 1]; ring
    linarith

/-- **Erratum #1 disproof** (`main.tex:126`): the rank-2 self-adjoint compact operator
$T_0 = i |e_1\rangle\langle e_0| - i |e_0\rangle\langle e_1| \in \mathscr{K}(\mathcal{H}_\alpha)
\subseteq \mathcal{T}_\alpha$ satisfies `toeplitzLipSeminorm hd hdα p T₀ < ⊤` for every $p$, yet
has purely imaginary entries $\langle T_0 e_0, e_1 \rangle = -i \notin \mathbb{R}$ and lies at
operator-norm distance $\ge 1$ from every real-matrix-entry operator $S$ and even from the entire
$\mathbb{C}$-linear span $\{S_1 + i S_2 + c I\}$ of self-adjoint real-matrix-entry operators.
Hence the real-entry restriction in `main.tex:126` fails density and must be dropped. -/
theorem erratum1_disproof_realEntry_not_dense {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (p : ℝ) :
    ∃ T₀ : toeplitzAlgebra hd hdα,
      IsSelfAdjoint T₀ ∧
      IsCompactOperator (T₀ : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) ∧
      toeplitzQuotientHom hd hdα T₀ = 0 ∧
      toeplitzLipSeminorm hd hdα p T₀ < ⊤ ∧
      ¬ (∀ i j : ℕ, (⟪T₀.1 (enumBergmanBasis hd hdα i), enumBergmanBasis hd hdα j⟫_ℂ).im = 0) ∧
      (∀ S : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α,
        (∀ i j : ℕ, (⟪S (enumBergmanBasis hd hdα i), enumBergmanBasis hd hdα j⟫_ℂ).im = 0) →
          1 ≤ ‖T₀.1 - S‖) ∧
      (∀ (S₁ S₂ : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) (c : ℂ),
        IsSelfAdjoint S₁ → IsSelfAdjoint S₂ →
        (∀ i j : ℕ, (⟪S₁ (enumBergmanBasis hd hdα i), enumBergmanBasis hd hdα j⟫_ℂ).im = 0) →
        (∀ i j : ℕ, (⟪S₂ (enumBergmanBasis hd hdα i), enumBergmanBasis hd hdα j⟫_ℂ).im = 0) →
        1 ≤ ‖T₀.1 - (S₁ + Complex.I • S₂ + c • 1)‖) := by
  have hce := @exists_skewImag_counterexample (weightedBergmanSpace d α) _ _ _
    (enumBergmanBasis hd hdα)
  rcases hce with ⟨hsa, hcomp, hproj, hnotre, hdistS, hdistW⟩
  let T₀ : toeplitzAlgebra hd hdα :=
    ⟨skewImagOp (enumBergmanBasis hd hdα),
      mem_toeplitzAlgebra_of_isCompactOperator hd hdα hcomp⟩
  have hT₀_sa : IsSelfAdjoint T₀ := by
    rw [isSelfAdjoint_iff]
    exact Subtype.ext hsa.star_eq
  have hT₀_ker : toeplitzQuotientHom hd hdα T₀ = 0 :=
    (ker_toeplitzQuotientHom_iff hd hdα T₀).mpr hcomp
  have hT₀_lip : toeplitzLipSeminorm hd hdα p T₀ < ⊤ := by
    rw [toeplitzLipSeminorm_of_ker hd hdα p hT₀_ker]
    change basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p
      (skewImagOp (enumBergmanBasis hd hdα)) < ⊤
    rw [← hproj]
    exact basisDecayLip_basisFinProj_lt_top (Embedding.refl ℕ)
      (enumBergmanBasis hd hdα) p {0, 1} (skewImagOp (enumBergmanBasis hd hdα))
  exact ⟨T₀, hT₀_sa, hcomp, hT₀_ker, hT₀_lip, hnotre, hdistS, hdistW⟩

theorem erratum1_nonvacuity :
    ∃ (d n : ℕ) (_ : 0 < d) (_ : (d : ℝ) ≤ n) (p : ℝ),
      1 < p ∧ (n : ℝ) = (d : ℝ) :=
  ⟨1, 1, Nat.one_pos, le_rfl, 3, by norm_num, rfl⟩

/-! ### 4. Erratum #2 Disproof: Compact Self-Adjoint Operator Outside `Lip(𝒦)` (`main.tex:131`) -/

private noncomputable def diagPartialSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) (N : ℕ) : H →L[ℂ] H :=
  ∑ m ∈ Finset.range N, (((m : ℂ) + 1)⁻¹) • InnerProductSpace.rankOne ℂ (e m) (e m)

private lemma diagPartialSum_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (N : ℕ) (x : H) :
    diagPartialSum e N x = ∑ m ∈ Finset.range N, ((((m : ℂ) + 1)⁻¹) * ⟪e m, x⟫_ℂ) • e m := by
  simp [diagPartialSum, InnerProductSpace.rankOne_apply, smul_smul]

private lemma diagPartialSum_basis_of_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) {k N : ℕ} (hk : k < N) :
    diagPartialSum e N (e k) = (((k : ℂ) + 1)⁻¹) • e k := by
  rw [diagPartialSum_apply]
  have hortho (m : ℕ) : ⟪e m, e k⟫_ℂ = if m = k then (1 : ℂ) else 0 :=
    orthonormal_iff_ite.mp e.orthonormal m k
  simp_rw [hortho, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  exact Finset.sum_ite_eq' (Finset.range N) k (fun m ↦ (((m : ℂ) + 1)⁻¹) • e m) |>.trans
    (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hk) h)

private lemma norm_sum_smul_basis_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ m ∈ s, c m • e m‖ ^ 2 = ∑ m ∈ s, ‖c m‖ ^ 2 := by
  classical
  have hre : (⟪∑ m ∈ s, c m • e m, ∑ m ∈ s, c m • e m⟫_ℂ).re =
      ∑ m ∈ s, ‖c m‖ ^ 2 := by
    rw [sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [inner_smul_left, inner_sum]
    have hortho : ∑ j ∈ s, ⟪e m, c j • e j⟫_ℂ = c m := by
      simp_rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal m, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
    rw [hortho, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hre]
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

private lemma norm_diagPartialSum_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) {N M : ℕ} (hNM : N ≤ M) :
    ‖diagPartialSum e M - diagPartialSum e N‖ ≤ ((N : ℝ) + 1)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hdiff : (diagPartialSum e M - diagPartialSum e N) x =
      ∑ m ∈ Finset.Ico N M, ((((m : ℂ) + 1)⁻¹) * ⟪e m, x⟫_ℂ) • e m := by
    rw [sub_apply, diagPartialSum_apply, diagPartialSum_apply,
      ← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
  have hsq : ‖(diagPartialSum e M - diagPartialSum e N) x‖ ^ 2 ≤
      (((N : ℝ) + 1)⁻¹ * ‖x‖) ^ 2 := by
    rw [hdiff, norm_sum_smul_basis_sq]
    have hterm (m : ℕ) (hm : m ∈ Finset.Ico N M) :
        ‖((m : ℂ) + 1)⁻¹ * ⟪e m, x⟫_ℂ‖ ^ 2 ≤ ((N : ℝ) + 1)⁻¹ ^ 2 * ‖⟪e m, x⟫_ℂ‖ ^ 2 := by
      have hmN : N ≤ m := (Finset.mem_Ico.mp hm).1
      rw [norm_mul, mul_pow, norm_inv]
      have hnorm_m : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
        rw [show (m : ℂ) + 1 = ((m : ℝ) + 1 : ℝ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [hnorm_m]
      have hinv : ((m : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith [show (N : ℝ) ≤ m from by exact_mod_cast hmN])
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hinv 2) (sq_nonneg _)
    calc ∑ m ∈ Finset.Ico N M, ‖((m : ℂ) + 1)⁻¹ * ⟪e m, x⟫_ℂ‖ ^ 2
        ≤ ∑ m ∈ Finset.Ico N M, ((N : ℝ) + 1)⁻¹ ^ 2 * ‖⟪e m, x⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ((N : ℝ) + 1)⁻¹ ^ 2 * ∑ m ∈ Finset.Ico N M, ‖⟪e m, x⟫_ℂ‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ((N : ℝ) + 1)⁻¹ ^ 2 * ‖x‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact e.orthonormal.sum_inner_products_le x
      _ = (((N : ℝ) + 1)⁻¹ * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma cauchySeq_diagPartialSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) :
    CauchySeq (diagPartialSum e) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 : ‖diagPartialSum e m - diagPartialSum e N‖ < ε / 2 :=
    (norm_diagPartialSum_sub_le e hm).trans_lt (by simpa [one_div] using hN)
  have h2 : ‖diagPartialSum e n - diagPartialSum e N‖ < ε / 2 :=
    (norm_diagPartialSum_sub_le e hn).trans_lt (by simpa [one_div] using hN)
  rw [dist_eq_norm]
  calc ‖diagPartialSum e m - diagPartialSum e n‖
      = ‖(diagPartialSum e m - diagPartialSum e N) -
          (diagPartialSum e n - diagPartialSum e N)‖ := by
        congr 1; abel
    _ ≤ ‖diagPartialSum e m - diagPartialSum e N‖ +
          ‖diagPartialSum e n - diagPartialSum e N‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma exists_diag_compact_not_basisDecayLip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) {p : ℝ} (hp : 1 < p) :
    ∃ D_op : H →L[ℂ] H,
      IsSelfAdjoint D_op ∧
      IsCompactOperator D_op ∧
      (∀ m : ℕ, D_op (e m) = (((m : ℂ) + 1)⁻¹) • e m) ∧
      basisDecayLip (Embedding.refl ℕ) e p D_op = ⊤ := by
  obtain ⟨D_op, hD_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_diagPartialSum e)
  have hDN_mem (N : ℕ) : diagPartialSum e N ∈ compactTwoSidedIdeal ℂ H := by
    change diagPartialSum e N ∈ (compactTwoSidedIdeal ℂ H).toSubmodule
    exact Submodule.sum_mem _ fun m _ ↦
      (compactTwoSidedIdeal ℂ H).toSubmodule.smul_mem _ (rankOne_mem_compactTwoSidedIdeal e m m)
  have hD_mem_ideal : D_op ∈ compactTwoSidedIdeal ℂ H :=
    instIsClosedCompactTwoSidedIdeal.mem_of_tendsto hD_lim (Eventually.of_forall hDN_mem)
  have hD_comp : IsCompactOperator D_op := mem_compactTwoSidedIdeal_iff.mp hD_mem_ideal
  have hD_sa : IsSelfAdjoint D_op := by
    have hDN_sa (N : ℕ) : star (diagPartialSum e N) = diagPartialSum e N := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      dsimp [diagPartialSum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [LinearIsometryEquiv.map_smulₛₗ, rankOne_adjoint_eq]
      congr 1
      rw [show (((m : ℂ) + 1)⁻¹) = ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.conj_ofReal]
    have hclosed : IsClosed {T : H →L[ℂ] H | star T = T} :=
      isClosed_eq continuous_star continuous_id
    exact isSelfAdjoint_iff.mpr (hclosed.mem_of_tendsto hD_lim (Eventually.of_forall hDN_sa))
  have hD_basis (m : ℕ) : D_op (e m) = (((m : ℂ) + 1)⁻¹) • e m := by
    have heval : Tendsto (fun N ↦ diagPartialSum e N (e m)) atTop (𝓝 (D_op (e m))) :=
      (ContinuousLinearMap.apply ℂ H (e m)).continuous.continuousAt.tendsto.comp hD_lim
    have hconst : Tendsto (fun N ↦ diagPartialSum e N (e m)) atTop
        (𝓝 ((((m : ℂ) + 1)⁻¹) • e m)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop m] with N hN
        exact (diagPartialSum_basis_of_lt e hN).symm)
    exact tendsto_nhds_unique heval hconst
  have hD_decay_top : basisDecayLip (Embedding.refl ℕ) e p D_op = ⊤ := by
    by_contra hne
    have hp_pos : 0 < p - 1 := sub_pos.mpr hp
    let R : ℝ := (basisDecayLip (Embedding.refl ℕ) e p D_op).toReal + 1
    have hlim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ p * ((m : ℝ) + 1) ^ (p - 1)) atTop atTop :=
      ((tendsto_rpow_atTop hp_pos).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop
        (by positivity)
    obtain ⟨m, hm⟩ := (hlim.eventually_ge_atTop R).exists
    have hentry : ‖⟪D_op (e m), e m⟫_ℂ‖ = ((m : ℝ) + 1)⁻¹ := by
      have hmm : ⟪e m, e m⟫_ℂ = 1 := by
        simpa using orthonormal_iff_ite.mp e.orthonormal m m
      rw [hD_basis, inner_smul_left, hmm, mul_one, Complex.norm_conj, norm_inv]
      rw [show (m : ℂ) + 1 = ((m : ℝ) + 1 : ℝ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hval : ((m : ℝ) + (m : ℝ) + 2) ^ p * ‖⟪D_op (e m), e m⟫_ℂ‖ =
        (2 : ℝ) ^ p * ((m : ℝ) + 1) ^ (p - 1) := by
      rw [hentry, show (m : ℝ) + (m : ℝ) + 2 = 2 * ((m : ℝ) + 1) by ring,
        Real.mul_rpow (by positivity) (by positivity), mul_assoc,
        ← Real.rpow_neg_one ((m : ℝ) + 1), ← Real.rpow_add (by positivity),
        sub_eq_add_neg]
    have hle : ENNReal.ofReal ((2 : ℝ) ^ p * ((m : ℝ) + 1) ^ (p - 1)) ≤
        basisDecayLip (Embedding.refl ℕ) e p D_op := by
      rw [basisDecayLip_apply, ← hval]
      exact le_trans
        (le_iSup (fun j : ℕ ↦
          ENNReal.ofReal (((m : ℝ) + (j : ℝ) + 2) ^ p * ‖⟪D_op (e m), e j⟫_ℂ‖)) m)
        (le_iSup (fun i : ℕ ↦ ⨆ j : ℕ,
          ENNReal.ofReal (((i : ℝ) + (j : ℝ) + 2) ^ p * ‖⟪D_op (e i), e j⟫_ℂ‖)) m)
    have hreal : (2 : ℝ) ^ p * ((m : ℝ) + 1) ^ (p - 1) ≤
        (basisDecayLip (Embedding.refl ℕ) e p D_op).toReal := by
      simpa [ENNReal.toReal_ofReal (by positivity :
          0 ≤ (2 : ℝ) ^ p * ((m : ℝ) + 1) ^ (p - 1))] using
        ENNReal.toReal_mono hne hle
    dsimp [R] at hm
    linarith
  exact ⟨D_op, hD_sa, hD_comp, hD_basis, hD_decay_top⟩

/-- **Compact-domain necessity check** (`main.tex:131`, Section 2, Theorem 2): for every $d \ge 1$,
$\alpha \ge d$, and $p > 1$, the compact self-adjoint diagonal operator
$D e_m = (m + 1)^{-1} e_m$ belongs to $\mathscr{K}(\mathcal{H}_\alpha) \subseteq
\mathcal{T}_\alpha$ and $\ker \pi_\alpha$, yet satisfies
`basisDecayLip (Embedding.refl ℕ) e p D = ⊤` and therefore
`D ∉ (toeplitzLipSeminorm hd hdα p).lipschitzSubmodule`. This confirms the necessity of the
restriction to $\mathrm{Lip}(\mathscr{K}(\mathcal{H}_n))$ adopted in `arXiv:2211.04321v2`
(`main.tex:131`, fixing the `v1` misprint $\mathscr{K}(\mathcal{H}_n) \oplus \cdots$). -/
theorem erratum2_disproof_compact_not_in_lipschitz {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) {p : ℝ} (hp : 1 < p) :
    ∃ D : toeplitzAlgebra hd hdα,
      IsSelfAdjoint D ∧
      IsCompactOperator (D : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) ∧
      toeplitzQuotientHom hd hdα D = 0 ∧
      (∀ m : ℕ, D.1 (enumBergmanBasis hd hdα m) =
        (((m : ℂ) + 1)⁻¹) • enumBergmanBasis hd hdα m) ∧
      basisDecayLip (Embedding.refl ℕ) (enumBergmanBasis hd hdα) p D.1 = ⊤ ∧
      toeplitzLipSeminorm hd hdα p D = ⊤ ∧
      D ∉ (toeplitzLipSeminorm hd hdα p).lipschitzSubmodule := by
  have hex := @exists_diag_compact_not_basisDecayLip (weightedBergmanSpace d α) _ _ _
    (enumBergmanBasis hd hdα) p hp
  rcases hex with ⟨D_op, hD_sa, hD_comp, hD_basis, hD_decay_top⟩
  let D : toeplitzAlgebra hd hdα :=
    ⟨D_op, mem_toeplitzAlgebra_of_isCompactOperator hd hdα hD_comp⟩
  have hD_alg_sa : IsSelfAdjoint D := by
    rw [isSelfAdjoint_iff]
    exact Subtype.ext hD_sa.star_eq
  have hD_ker : toeplitzQuotientHom hd hdα D = 0 :=
    (ker_toeplitzQuotientHom_iff hd hdα D).mpr hD_comp
  have hD_lip_top : toeplitzLipSeminorm hd hdα p D = ⊤ := by
    rw [toeplitzLipSeminorm_of_ker hd hdα p hD_ker]
    exact hD_decay_top
  refine ⟨D, hD_alg_sa, hD_comp, hD_ker, hD_basis, hD_decay_top, hD_lip_top, ?_⟩
  rw [CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff
    (L := toeplitzLipSeminorm hd hdα p), hD_lip_top]
  exact lt_irrefl ⊤

end Papers.arxiv_2211_04321
