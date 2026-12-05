module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Carrizo Vergara, "Necessary and
   sufficient conditions for a family of continuous functions to form a Karhunen-Lo\`eve basis",
   arXiv:2208.14779, https://arxiv.org/abs/2208.14779. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.MercerEigenfamily
public import PaperLib.MeasureTheory.Measure.CompactDomainVolume
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Foundational Definitions and Basic API for Karhunen–Loève Bases

Specializes `PaperLib.MeasureTheory.Measure.CompactDomainVolume` and
`PaperLib.Analysis.PositiveDefinite.MercerEigenfamily` to compact Euclidean domains `D ⊆ ℝ^d`
(`arXiv:2208.14779v1`, Ricardo Carrizo Vergara, *Necessary and sufficient conditions for a family
of continuous functions to form a Karhunen-Loève basis*, August 2022), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): reducible embeddings `toCompactDomainL2`,
`toCompactDomainL1`, `toCompactProdL2` aliasing `ContinuousMap.toLp`, rank-one tensor term
`klTensorTerm`, Karhunen–Loève partial sums `klKernelPartialSum` and `klDiagPartialSum`, and `ℓ¹`
summability `memℓp_one_iff_summable_of_nonneg`.

## Main declarations

* `Papers.«arxiv-2208.14779».toCompactDomainL2` (`_def`, `coeFn_`, `inner_`, `norm_sq_`,
  `_injective`, `orthonormal_toCompactDomainL2_iff`,
  `measure_univ_ne_zero_of_orthonormal_toCompactDomainL2`,
  `nonempty_of_orthonormal_toCompactDomainL2`),
  `Papers.«arxiv-2208.14779».toCompactDomainL1` (`_def`, `coeFn_`, `norm_`, `dist_`, `_injective`),
  `Papers.«arxiv-2208.14779».toCompactProdL2` (`_def`, `coeFn_`, `inner_`, `norm_sq_`,
  `_injective`), `Papers.«arxiv-2208.14779».klTensorTerm` (`_def`, `_apply`, `_symm`),
  `Papers.«arxiv-2208.14779».klKernelPartialSum` (`_def`, `_apply`, `_zero`, `_succ`, `_sub_of_le`,
  `_diag`), `Papers.«arxiv-2208.14779».klDiagPartialSum` (`_def`, `_apply`, `_zero`, `_succ`,
  `_nonneg`, `_mono`, `_sub_of_le`), `Papers.«arxiv-2208.14779».abs_klDiagPartialSum_sub_eq`,
  `Papers.«arxiv-2208.14779».memℓp_one_iff_summable_of_nonneg`.

## Source correspondence

* `CarrizoV_-_Necessary_and_sufficient_conditions_for_KL_basis.tex`
  (`arXiv:2208.14779v1`): `\label{Eq:LimitExpansion}` (`klTensorTerm`, `klKernelPartialSum`),
  `\label{Eq:DefVn}` (`klDiagPartialSum`, `klKernelPartialSum_diag`, `klDiagPartialSum_nonneg`,
  `klDiagPartialSum_mono`, `abs_klDiagPartialSum_sub_eq`), `\label{Eq:KExpansion}`
  (`memℓp_one_iff_summable_of_nonneg`).
-/

public section
noncomputable section

namespace Papers.arxiv_2208_14779

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Continuous embeddings into `L²(D)`, `L¹(D)`, and `L²(D × D)` -/

section CompactDomainEmbeddings

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

local notation "μD" => Measure.comap (Subtype.val : D → EuclideanSpace ℝ (Fin d)) volume

/-- Continuous linear embedding of `C(D, ℝ)` into `L²(D)` on compact `D ⊆ ℝ^d`. -/
abbrev toCompactDomainL2 (hD : IsCompact D) : C(D, ℝ) →L[ℝ] Lp ℝ 2 μD :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  ContinuousMap.toLp (E := ℝ) 2 μD ℝ

/-- Definitional identification of `toCompactDomainL2` with `ContinuousMap.toLp`. -/
theorem toCompactDomainL2_def (hD : IsCompact D) :
    let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
    let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
    toCompactDomainL2 hD = ContinuousMap.toLp (E := ℝ) 2 μD ℝ := rfl

/-- `toCompactDomainL2 hD g` agrees almost everywhere with `g` on `D`. -/
theorem coeFn_toCompactDomainL2 (hD : IsCompact D) (g : C(D, ℝ)) :
    (toCompactDomainL2 hD g : D → ℝ) =ᵐ[μD] g :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  g.coeFn_toLp (p := 2) (μ := μD) (𝕜 := ℝ)

/-- The `L²(D)` inner product of two embedded continuous functions. -/
theorem inner_toCompactDomainL2 (hD : IsCompact D) (g₁ g₂ : C(D, ℝ)) :
    ⟪toCompactDomainL2 hD g₁, toCompactDomainL2 hD g₂⟫_ℝ = ∫ x : D, g₁ x * g₂ x ∂μD := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  rw [ContinuousMap.inner_toLp]; exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])

/-- The squared `L²(D)` norm of an embedded continuous function. -/
theorem norm_sq_toCompactDomainL2 (hD : IsCompact D) (g : C(D, ℝ)) :
    ‖toCompactDomainL2 hD g‖ ^ 2 = ∫ x : D, (g x) ^ 2 ∂μD :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  ContinuousMap.norm_sq_toLp μD g

/-- Injectivity of `toCompactDomainL2 hD` under `IsOpenPosMeasure`. -/
theorem toCompactDomainL2_injective (hD : IsCompact D) [Measure.IsOpenPosMeasure μD] :
    Function.Injective (toCompactDomainL2 hD) :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  ContinuousMap.toLp_injective (p := 2) (E := ℝ) (𝕜 := ℝ) μD

/-- Integral characterization of `L²(D)`-orthonormality for `C(D, ℝ)` families. -/
theorem orthonormal_toCompactDomainL2_iff (hD : IsCompact D) {ι : Type*} {f : ι → C(D, ℝ)} :
    Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n)) ↔
      (∀ n, ∫ x : D, (f n x) ^ 2 ∂μD = 1) ∧ ∀ n m, n ≠ m → ∫ x : D, f n x * f m x ∂μD = 0 :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  ContinuousMap.orthonormal_toLp_iff μD

/-- A nonempty orthonormal family in `L²(D)` forces `μD Set.univ ≠ 0`. -/
theorem measure_univ_ne_zero_of_orthonormal_toCompactDomainL2 {hD : IsCompact D} {ι : Type*}
    [Nonempty ι] {f : ι → C(D, ℝ)} (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n))) :
    μD Set.univ ≠ 0 :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  measure_univ_ne_zero_of_orthonormal_toLp hf

/-- A nonempty orthonormal family in `L²(D)` forces `D.Nonempty`. -/
theorem nonempty_of_orthonormal_toCompactDomainL2 {hD : IsCompact D} {ι : Type*} [Nonempty ι]
    {f : ι → C(D, ℝ)} (hf : Orthonormal ℝ (fun n ↦ toCompactDomainL2 hD (f n))) : D.Nonempty :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  Set.nonempty_coe_sort.mp (nonempty_of_orthonormal_toLp hf)

/-- Continuous linear embedding of `C(D, ℝ)` into `L¹(D)` on compact `D ⊆ ℝ^d`. -/
abbrev toCompactDomainL1 (hD : IsCompact D) : C(D, ℝ) →L[ℝ] Lp ℝ 1 μD :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  ContinuousMap.toLp (E := ℝ) 1 μD ℝ

/-- Definitional identification of `toCompactDomainL1` with `ContinuousMap.toLp`. -/
theorem toCompactDomainL1_def (hD : IsCompact D) :
    let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
    let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
    toCompactDomainL1 hD = ContinuousMap.toLp (E := ℝ) 1 μD ℝ := rfl

/-- `toCompactDomainL1 hD g` agrees almost everywhere with `g` on `D`. -/
theorem coeFn_toCompactDomainL1 (hD : IsCompact D) (g : C(D, ℝ)) :
    (toCompactDomainL1 hD g : D → ℝ) =ᵐ[μD] g :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  g.coeFn_toLp (p := 1) (μ := μD) (𝕜 := ℝ)

/-- The `L¹(D)` norm of an embedded continuous function. -/
theorem norm_toCompactDomainL1 (hD : IsCompact D) (g : C(D, ℝ)) :
    ‖toCompactDomainL1 hD g‖ = ∫ x : D, |g x| ∂μD :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  ContinuousMap.norm_toLp_one μD g

/-- The `L¹(D)` distance between two embedded continuous functions. -/
theorem dist_toCompactDomainL1 (hD : IsCompact D) (g₁ g₂ : C(D, ℝ)) :
    dist (toCompactDomainL1 hD g₁) (toCompactDomainL1 hD g₂) = ∫ x : D, |g₁ x - g₂ x| ∂μD :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  ContinuousMap.dist_toLp_one μD g₁ g₂

/-- Injectivity of `toCompactDomainL1 hD` under `IsOpenPosMeasure`. -/
theorem toCompactDomainL1_injective (hD : IsCompact D) [Measure.IsOpenPosMeasure μD] :
    Function.Injective (toCompactDomainL1 hD) :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  ContinuousMap.toLp_injective (p := 1) (E := ℝ) (𝕜 := ℝ) μD

/-- Continuous linear embedding of `C(D × D, ℝ)` into `L²(D × D)` on compact `D ⊆ ℝ^d`. -/
abbrev toCompactProdL2 (hD : IsCompact D) : C(D × D, ℝ) →L[ℝ] Lp ℝ 2 (Measure.prod μD μD) :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  ContinuousMap.toLp (E := ℝ) 2 (Measure.prod μD μD) ℝ

/-- Definitional identification of `toCompactProdL2` with `ContinuousMap.toLp`. -/
theorem toCompactProdL2_def (hD : IsCompact D) :
    let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
    let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
    toCompactProdL2 hD = ContinuousMap.toLp (E := ℝ) 2 (Measure.prod μD μD) ℝ := rfl

/-- `toCompactProdL2 hD K` agrees almost everywhere with `K` on `D × D`. -/
theorem coeFn_toCompactProdL2 (hD : IsCompact D) (K : C(D × D, ℝ)) :
    (toCompactProdL2 hD K : D × D → ℝ) =ᵐ[Measure.prod μD μD] K :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  K.coeFn_toLp (p := 2) (μ := Measure.prod μD μD) (𝕜 := ℝ)

/-- The `L²(D × D)` inner product of two embedded continuous kernels. -/
theorem inner_toCompactProdL2 (hD : IsCompact D) (K₁ K₂ : C(D × D, ℝ)) :
    ⟪toCompactProdL2 hD K₁, toCompactProdL2 hD K₂⟫_ℝ =
      ∫ p : D × D, K₁ p * K₂ p ∂(Measure.prod μD μD) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  rw [ContinuousMap.inner_toLp]; exact integral_congr_ae (.of_forall fun p ↦ by simp [mul_comm])

/-- The squared `L²(D × D)` norm of an embedded continuous kernel. -/
theorem norm_sq_toCompactProdL2 (hD : IsCompact D) (K : C(D × D, ℝ)) :
    ‖toCompactProdL2 hD K‖ ^ 2 = ∫ p : D × D, (K p) ^ 2 ∂(Measure.prod μD μD) := by
  rw [← real_inner_self_eq_norm_sq, inner_toCompactProdL2]
  exact integral_congr_ae (.of_forall fun p ↦ (sq (K p)).symm)

/-- Injectivity of `toCompactProdL2 hD` under `IsOpenPosMeasure`. -/
theorem toCompactProdL2_injective (hD : IsCompact D) [Measure.IsOpenPosMeasure μD] :
    Function.Injective (toCompactProdL2 hD) :=
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : IsFiniteMeasure μD := isFiniteMeasure_comap_subtype_volume hD
  ContinuousMap.toLp_injective (p := 2) (E := ℝ) (𝕜 := ℝ) (Measure.prod μD μD)

end CompactDomainEmbeddings

/-! ### 2. Karhunen–Loève partial sums and `ℓ¹` summability -/

section KLPartialSums

variable {X : Type*} [TopologicalSpace X]

/-- Continuous rank-one tensor square `g ⊗ g : C(X × X, ℝ)` sending `(x, y) ↦ g x * g y`. -/
abbrev klTensorTerm (g : C(X, ℝ)) : C(X × X, ℝ) := MeasureTheory.mercerRankOneKernel g g

/-- Definitional factorization of `klTensorTerm` via coordinate projections. -/
theorem klTensorTerm_def (g : C(X, ℝ)) :
    klTensorTerm g = (g.comp ContinuousMap.fst) * (g.comp ContinuousMap.snd) := by
  ext p; simp [MeasureTheory.mercerRankOneKernel_apply]

/-- Pointwise evaluation of `klTensorTerm g` at `p : X × X`. -/
@[grind =]
theorem klTensorTerm_apply (g : C(X, ℝ)) (p : X × X) : klTensorTerm g p = g p.1 * g p.2 :=
  MeasureTheory.mercerRankOneKernel_apply g g p

/-- Symmetry of the rank-one tensor kernel `klTensorTerm g`. -/
theorem klTensorTerm_symm (g : C(X, ℝ)) (x y : X) :
    klTensorTerm g (x, y) = klTensorTerm g (y, x) := MeasureTheory.mercerRankOneKernel_symm g x y

/-- Truncated Karhunen–Loève kernel partial sum `\sum_{j \le n} \lambda_j f_j \otimes f_j`. -/
@[expose] def klKernelPartialSum (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) (n : ℕ) : C(X × X, ℝ) :=
  ∑ j ∈ Finset.Iic n, lam j • klTensorTerm (f j)

/-- Definitional expansion of `klKernelPartialSum`. -/
theorem klKernelPartialSum_def (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) (n : ℕ) :
    klKernelPartialSum f lam n = ∑ j ∈ Finset.Iic n, lam j • klTensorTerm (f j) := rfl

/-- Pointwise evaluation of `klKernelPartialSum f lam n` at `p : X × X`. -/
@[simp, grind =]
theorem klKernelPartialSum_apply (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) (n : ℕ) (p : X × X) :
    klKernelPartialSum f lam n p = ∑ j ∈ Finset.Iic n, lam j * (f j p.1 * f j p.2) := by
  simp [klKernelPartialSum]

/-- Base case `n = 0` of `klKernelPartialSum`. -/
theorem klKernelPartialSum_zero (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) :
    klKernelPartialSum f lam 0 = lam 0 • klTensorTerm (f 0) := by
  rw [klKernelPartialSum_def, ← Nat.range_succ_eq_Iic, Finset.sum_range_one]

/-- Step recurrence of `klKernelPartialSum` at `n + 1`. -/
theorem klKernelPartialSum_succ (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) (n : ℕ) :
    klKernelPartialSum f lam (n + 1) =
      klKernelPartialSum f lam n + lam (n + 1) • klTensorTerm (f (n + 1)) := by
  rw [klKernelPartialSum_def, klKernelPartialSum_def, ← Nat.range_succ_eq_Iic,
    Finset.sum_range_succ, Nat.range_succ_eq_Iic]

/-- Tail-sum formula for `klKernelPartialSum f lam n p - klKernelPartialSum f lam m p` (`m ≤ n`). -/
theorem klKernelPartialSum_sub_of_le (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (p : X × X) :
    klKernelPartialSum f lam n p - klKernelPartialSum f lam m p =
      ∑ j ∈ Finset.Ioc m n, lam j * (f j p.1 * f j p.2) := by
  have hsdiff : Finset.Iic n \ Finset.Iic m = Finset.Ioc m n := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Ioc]; omega
  rw [klKernelPartialSum_apply, klKernelPartialSum_apply,
    ← Finset.sum_sdiff_eq_sub (Finset.Iic_subset_Iic.mpr hmn), hsdiff]

/-- Truncated Karhunen–Loève diagonal variance partial sum `v_n := ∑_{j ≤ n} λ_j f_j^2`. -/
@[expose] def klDiagPartialSum (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) (n : ℕ) : C(X, ℝ) :=
  ∑ j ∈ Finset.Iic n, lam j • (f j * f j)

/-- Definitional expansion of `klDiagPartialSum`. -/
theorem klDiagPartialSum_def (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) (n : ℕ) :
    klDiagPartialSum f lam n = ∑ j ∈ Finset.Iic n, lam j • (f j * f j) := rfl

/-- Pointwise evaluation of `klDiagPartialSum f lam n` at `x : X`. -/
@[simp, grind =]
theorem klDiagPartialSum_apply (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) (n : ℕ) (x : X) :
    klDiagPartialSum f lam n x = ∑ j ∈ Finset.Iic n, lam j * (f j x) ^ 2 := by
  simp [klDiagPartialSum, sq]

/-- Restricting `klKernelPartialSum f lam n` to the diagonal `(x, x)` yields `klDiagPartialSum`. -/
@[grind =]
theorem klKernelPartialSum_diag (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) (n : ℕ) (x : X) :
    klKernelPartialSum f lam n (x, x) = klDiagPartialSum f lam n x := by simp [sq]

/-- Base case `n = 0` of `klDiagPartialSum`. -/
theorem klDiagPartialSum_zero (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) :
    klDiagPartialSum f lam 0 = lam 0 • (f 0 * f 0) := by
  rw [klDiagPartialSum_def, ← Nat.range_succ_eq_Iic, Finset.sum_range_one]

/-- Step recurrence of `klDiagPartialSum` at `n + 1`. -/
theorem klDiagPartialSum_succ (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) (n : ℕ) :
    klDiagPartialSum f lam (n + 1) =
      klDiagPartialSum f lam n + lam (n + 1) • (f (n + 1) * f (n + 1)) := by
  rw [klDiagPartialSum_def, klDiagPartialSum_def, ← Nat.range_succ_eq_Iic,
    Finset.sum_range_succ, Nat.range_succ_eq_Iic]

/-- Nonnegativity of `klDiagPartialSum f lam n x` for nonnegative weights `0 ≤ lam j`. -/
theorem klDiagPartialSum_nonneg (f : ℕ → C(X, ℝ)) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (n : ℕ) (x : X) : 0 ≤ klDiagPartialSum f lam n x := by
  rw [klDiagPartialSum_apply]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (sq_nonneg _)

/-- Pointwise monotonicity of `n ↦ klDiagPartialSum f lam n x` for nonnegative weights. -/
theorem klDiagPartialSum_mono (f : ℕ → C(X, ℝ)) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) (x : X) :
    Monotone (fun n ↦ klDiagPartialSum f lam n x) := fun m n hmn ↦ by
  simp only [klDiagPartialSum_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hmn)
    fun j _ _ ↦ mul_nonneg (hlam j) (sq_nonneg (f j x))

/-- Tail-sum formula for `klDiagPartialSum f lam n x - klDiagPartialSum f lam m x` (`m ≤ n`). -/
theorem klDiagPartialSum_sub_of_le (f : ℕ → C(X, ℝ)) (lam : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (x : X) :
    klDiagPartialSum f lam n x - klDiagPartialSum f lam m x =
      ∑ j ∈ Finset.Ioc m n, lam j * (f j x) ^ 2 := by
  have hsdiff : Finset.Iic n \ Finset.Iic m = Finset.Ioc m n := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Ioc]; omega
  rw [klDiagPartialSum_apply, klDiagPartialSum_apply,
    ← Finset.sum_sdiff_eq_sub (Finset.Iic_subset_Iic.mpr hmn), hsdiff]

/-- Symmetric absolute-difference identity for `klDiagPartialSum` under nonnegative weights. -/
theorem abs_klDiagPartialSum_sub_eq (f : ℕ → C(X, ℝ)) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (n m : ℕ) (x : X) :
    |klDiagPartialSum f lam n x - klDiagPartialSum f lam m x| =
      ∑ j ∈ Finset.Ioc (min n m) (max n m), lam j * (f j x) ^ 2 := by
  rcases le_total m n with hmn | hnm
  · rw [min_eq_right hmn, max_eq_left hmn, klDiagPartialSum_sub_of_le f lam hmn x,
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (sq_nonneg (f j x)))]
  · rw [abs_sub_comm, min_eq_left hnm, max_eq_right hnm, klDiagPartialSum_sub_of_le f lam hnm x,
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (sq_nonneg (f j x)))]

/-- A nonnegative real sequence belongs to `ℓ¹(ℕ)` (`Memℓp lam 1`) if and only if it is summable. -/
theorem memℓp_one_iff_summable_of_nonneg {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) :
    Memℓp lam 1 ↔ Summable lam := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  exact summable_congr fun n ↦ by
    rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (hlam n)]

end KLPartialSums

end Papers.arxiv_2208_14779
