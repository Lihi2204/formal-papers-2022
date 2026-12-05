module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabet Edvardsson, J Lukas K König,
   Marcus Stålhammar, "Biorthogonal Renormalization", arXiv:2212.06004 (v1),
   https://arxiv.org/abs/2212.06004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ExactSystem

/-!
# Biorthogonal Spanning Pairs and Spectral Bridges (`arXiv:2212.06004v1`)

Unnormalized biorthogonal spanning pairs `\langle L_m, R_n \rangle \propto \delta_{mn}`,
associated dual bases, biorthogonal coordinate expansions, operator extensionality, and the
finite-dimensional spectral bridge for non-defective operators with distinct eigenvalues.

## Main declarations

* `Papers.arxiv_2212_06004.IsBiorthogonalPair`: unnormalized biorthogonal spanning family
  `\langle L_m, R_n \rangle \propto \delta_{mn}` with nonzero diagonals and spanning `{R_n}`.
* `Papers.arxiv_2212_06004.IsBiorthogonalPair.normalizeLeft`,
  `Papers.arxiv_2212_06004.IsBiorthogonalPair.isBiorthogonal_normalizeLeft`: normalized dual
  rescaling satisfying `InnerProductSpace.IsBiorthogonal`.
* `Papers.arxiv_2212_06004.IsBiorthogonalPair.basisRight`,
  `Papers.arxiv_2212_06004.IsBiorthogonalPair.basisLeft`,
  `Papers.arxiv_2212_06004.IsBiorthogonalPair.sum_expansion`: `Module.Basis` realizations and
  biorthogonal expansion identities.
* `Papers.arxiv_2212_06004.IsBiorthogonalPair.of_eigenvectors`,
  `Papers.arxiv_2212_06004.exists_leftEigenvectors_of_distinct_eigenvalues`: finite-dimensional
  spectral bridge from distinct eigenvalues to biorthogonal right and left eigenbases.

## Source correspondence

Cites `main-IOP.tex` (`arXiv:2212.06004v1`):
* `\label{sec:background}` (standing finite-dimensional non-degeneracy assumption, line 120):
  `IsBiorthogonalPair.of_eigenvectors`, `exists_leftEigenvectors_of_distinct_eigenvalues`.
* `\label{sec:boip}` (`\label{eq:overlap-condition-LR}`–`\label{eq:alphadef}`):
  `IsBiorthogonalPair`, `IsBiorthogonalPair.of_isBiorthogonal`,
  `IsBiorthogonalPair.sum_expansion_of_isBiorthogonal`.
* `\label{sec:indepIP}` (spanning left/right eigenbases, line 296):
  `IsBiorthogonalPair.span_left_eq_top`, `IsBiorthogonalPair.basisLeft`,
  `IsBiorthogonalPair.sum_expansion_left`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_06004

open Complex ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

section BiorthogonalPair

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An unnormalized biorthogonal spanning pair `(R, L)` on `H`: `⟪L i, R j⟫_ℂ = 0` for `i ≠ j`,
`⟪L i, R i⟫_ℂ ≠ 0` for all `i`, and `Set.range R` spans `H`. -/
def IsBiorthogonalPair (R L : ι → H) : Prop :=
  (∀ i j : ι, i ≠ j → ⟪L i, R j⟫_ℂ = 0) ∧
    (∀ i : ι, ⟪L i, R i⟫_ℂ ≠ 0) ∧
    Submodule.span ℂ (Set.range R) = ⊤

/-- Definitional unfolding of `IsBiorthogonalPair`. -/
theorem isBiorthogonalPair_def (R L : ι → H) :
    IsBiorthogonalPair R L =
      ((∀ i j : ι, i ≠ j → ⟪L i, R j⟫_ℂ = 0) ∧
        (∀ i : ι, ⟪L i, R i⟫_ℂ ≠ 0) ∧
        Submodule.span ℂ (Set.range R) = ⊤) := by
  rw [IsBiorthogonalPair]

/-- Characterization of `IsBiorthogonalPair`. -/
@[simp, grind =]
theorem isBiorthogonalPair_iff {R L : ι → H} :
    IsBiorthogonalPair R L ↔
      (∀ i j : ι, i ≠ j → ⟪L i, R j⟫_ℂ = 0) ∧
        (∀ i : ι, ⟪L i, R i⟫_ℂ ≠ 0) ∧
        Submodule.span ℂ (Set.range R) = ⊤ := by
  rw [isBiorthogonalPair_def]

namespace IsBiorthogonalPair

/-- Off-diagonal orthogonality `⟪L i, R j⟫_ℂ = 0` (`i ≠ j`). -/
theorem inner_ne {R L : ι → H} (h : IsBiorthogonalPair R L) {i j : ι} (hij : i ≠ j) :
    ⟪L i, R j⟫_ℂ = 0 :=
  (isBiorthogonalPair_iff.mp h).1 i j hij

/-- Nonvanishing diagonal pairing `⟪L i, R i⟫_ℂ ≠ 0`. -/
theorem inner_self_ne_zero {R L : ι → H} (h : IsBiorthogonalPair R L) (i : ι) :
    ⟪L i, R i⟫_ℂ ≠ 0 :=
  (isBiorthogonalPair_iff.mp h).2.1 i

/-- Conjugate diagonal pairing `⟪R i, L i⟫_ℂ ≠ 0`. -/
theorem inner_right_left_ne_zero {R L : ι → H} (h : IsBiorthogonalPair R L) (i : ι) :
    ⟪R i, L i⟫_ℂ ≠ 0 := by
  rw [← inner_conj_symm]
  exact star_ne_zero.mpr (h.inner_self_ne_zero i)

/-- Every right basis vector is nonzero. -/
theorem right_ne_zero {R L : ι → H} (h : IsBiorthogonalPair R L) (i : ι) : R i ≠ 0 := by
  intro h0
  have hd := h.inner_self_ne_zero i
  rw [h0, inner_zero_right] at hd
  exact hd rfl

/-- Every left basis vector is nonzero. -/
theorem left_ne_zero {R L : ι → H} (h : IsBiorthogonalPair R L) (i : ι) : L i ≠ 0 := by
  intro h0
  have hd := h.inner_self_ne_zero i
  rw [h0, inner_zero_left] at hd
  exact hd rfl

/-- Spanning property of `Set.range R`. -/
theorem span_right_eq_top {R L : ι → H} (h : IsBiorthogonalPair R L) :
    Submodule.span ℂ (Set.range R) = ⊤ :=
  (isBiorthogonalPair_iff.mp h).2.2

/-- A normalized biorthogonal pair with spanning `R` forms an `IsBiorthogonalPair`. -/
theorem of_isBiorthogonal {R L : ι → H} (hbio : IsBiorthogonal ℂ L R)
    (hspan : Submodule.span ℂ (Set.range R) = ⊤) :
    IsBiorthogonalPair R L :=
  isBiorthogonalPair_iff.mpr
    ⟨fun _ _ hij ↦ hbio.inner_ne hij,
      fun i ↦ by rw [hbio.inner_self i]; exact one_ne_zero, hspan⟩

/-- Normalization of left vectors via `(⟪R i, L i⟫_ℂ)⁻¹ • L i` producing `IsBiorthogonal ℂ`. -/
noncomputable def normalizeLeft (R L : ι → H) : ι → H :=
  fun i ↦ (⟪R i, L i⟫_ℂ)⁻¹ • L i

/-- Definitional equation for `normalizeLeft`. -/
theorem normalizeLeft_def (R L : ι → H) :
    normalizeLeft R L = fun i ↦ (⟪R i, L i⟫_ℂ)⁻¹ • L i := by
  funext i
  rw [normalizeLeft]

/-- Pointwise evaluation of `normalizeLeft`. -/
@[simp, grind =]
theorem normalizeLeft_apply (R L : ι → H) (i : ι) :
    normalizeLeft R L i = (⟪R i, L i⟫_ℂ)⁻¹ • L i := by
  rw [normalizeLeft]

/-- Rescaling the left vectors by `(⟪R i, L i⟫_ℂ)⁻¹` turns an `IsBiorthogonalPair` into a
normalized biorthogonal family `IsBiorthogonal ℂ (normalizeLeft R L) R`. -/
theorem isBiorthogonal_normalizeLeft {R L : ι → H} (h : IsBiorthogonalPair R L) :
    IsBiorthogonal ℂ (normalizeLeft R L) R := by
  classical
  rw [isBiorthogonal_iff_ite]
  intro i j
  have hconj : star ⟪R i, L i⟫_ℂ = ⟪L i, R i⟫_ℂ := by
    rw [← starRingEnd_apply, inner_conj_symm]
  rw [normalizeLeft_apply, inner_smul_left, starRingEnd_apply, star_inv₀, hconj]
  split_ifs with hij
  · subst hij
    exact inv_mul_cancel₀ (h.inner_self_ne_zero i)
  · rw [h.inner_ne hij, mul_zero]

/-- Arbitrary nonzero scalar rescalings preserve `IsBiorthogonalPair`. -/
theorem rescale {R L : ι → H} (h : IsBiorthogonalPair R L) {c d : ι → ℂ}
    (hc : ∀ i, c i ≠ 0) (hd : ∀ i, d i ≠ 0) :
    IsBiorthogonalPair (fun i ↦ c i • R i) (fun i ↦ d i • L i) := by
  rw [isBiorthogonalPair_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [inner_smul_left, inner_smul_right, h.inner_ne hij, mul_zero, mul_zero]
  · rw [inner_smul_left, inner_smul_right]
    exact mul_ne_zero (star_ne_zero.mpr (hd i)) (mul_ne_zero (hc i) (h.inner_self_ne_zero i))
  · rw [eq_top_iff, ← h.span_right_eq_top]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hmem : c i • R i ∈ Submodule.span ℂ (Set.range fun j ↦ c j • R j) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hsmul := Submodule.smul_mem _ (c i)⁻¹ hmem
    simpa [smul_smul, inv_mul_cancel₀ (hc i)] using hsmul

/-- Right basis vectors of an `IsBiorthogonalPair` are linearly independent. -/
theorem linearIndependent_right {R L : ι → H} (h : IsBiorthogonalPair R L) :
    LinearIndependent ℂ R := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hinner : ⟪L i, ∑ j ∈ s, g j • R j⟫_ℂ = 0 := by rw [hsum, inner_zero_right]
  have hsingle : ⟪L i, ∑ j ∈ s, g j • R j⟫_ℂ = g i * ⟪L i, R i⟫_ℂ := by
    simp_rw [inner_sum, inner_smul_right]
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hni ↦ (hni hi).elim)
    rw [h.inner_ne hji.symm, mul_zero]
  rw [hsingle] at hinner
  exact (mul_eq_zero.mp hinner).resolve_right (h.inner_self_ne_zero i)

/-- Left basis vectors of an `IsBiorthogonalPair` are linearly independent. -/
theorem linearIndependent_left {R L : ι → H} (h : IsBiorthogonalPair R L) :
    LinearIndependent ℂ L := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hinner : ⟪∑ j ∈ s, g j • L j, R i⟫_ℂ = 0 := by rw [hsum, inner_zero_left]
  have hsingle : ⟪∑ j ∈ s, g j • L j, R i⟫_ℂ = starRingEnd ℂ (g i) * ⟪L i, R i⟫_ℂ := by
    simp_rw [sum_inner, inner_smul_left]
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hni ↦ (hni hi).elim)
    rw [h.inner_ne hji, mul_zero]
  rw [hsingle] at hinner
  exact (map_eq_zero (starRingEnd ℂ)).mp
    ((mul_eq_zero.mp hinner).resolve_right (h.inner_self_ne_zero i))

section FiniteDim

/-- The `Module.Basis` formed by the right vectors `R`. -/
noncomputable def basisRight {R L : ι → H} (h : IsBiorthogonalPair R L) : Module.Basis ι ℂ H :=
  Module.Basis.mk h.linearIndependent_right h.span_right_eq_top.ge

/-- Forward evaluation of `basisRight`. -/
@[simp, grind =]
theorem basisRight_apply {R L : ι → H} (h : IsBiorthogonalPair R L) (i : ι) :
    h.basisRight i = R i := by
  rw [basisRight, Module.Basis.coe_mk]

/-- Cardinality of the index type equals `Module.finrank ℂ H`. -/
theorem card_eq_finrank [Fintype ι] {R L : ι → H} (h : IsBiorthogonalPair R L) :
    Fintype.card ι = Module.finrank ℂ H :=
  (Module.finrank_eq_card_basis h.basisRight).symm

/-- Left basis vectors also span `H`. -/
theorem span_left_eq_top [Finite ι] [FiniteDimensional ℂ H]
    {R L : ι → H} (h : IsBiorthogonalPair R L) :
    Submodule.span ℂ (Set.range L) = ⊤ := by
  have := Fintype.ofFinite ι
  have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range L)) = Module.finrank ℂ H := by
    rw [finrank_span_eq_card h.linearIndependent_left, h.card_eq_finrank]
  exact Submodule.eq_top_of_finrank_eq hcard

/-- The `Module.Basis` formed by the left vectors `L`. -/
noncomputable def basisLeft [Finite ι] [FiniteDimensional ℂ H]
    {R L : ι → H} (h : IsBiorthogonalPair R L) : Module.Basis ι ℂ H :=
  Module.Basis.mk h.linearIndependent_left h.span_left_eq_top.ge

/-- Forward evaluation of `basisLeft`. -/
@[simp, grind =]
theorem basisLeft_apply [Finite ι] [FiniteDimensional ℂ H]
    {R L : ι → H} (h : IsBiorthogonalPair R L) (i : ι) :
    h.basisLeft i = L i := by
  rw [basisLeft, Module.Basis.coe_mk]

/-- Coordinate formula in `basisRight`: `(h.basisRight.repr x) n = ⟪L n, x⟫_ℂ / ⟪L n, R n⟫_ℂ`. -/
@[simp]
theorem basisRight_repr_apply [Finite ι] {R L : ι → H} (h : IsBiorthogonalPair R L)
    (x : H) (n : ι) :
    h.basisRight.repr x n = ⟪L n, x⟫_ℂ / ⟪L n, R n⟫_ℂ := by
  classical
  have := Fintype.ofFinite ι
  have hsum : ∑ i, h.basisRight.repr x i • R i = x := by
    simpa [basisRight_apply] using h.basisRight.sum_repr x
  have hinner : ⟪L n, x⟫_ℂ = h.basisRight.repr x n * ⟪L n, R n⟫_ℂ := by
    calc ⟪L n, x⟫_ℂ
        = ⟪L n, ∑ i, h.basisRight.repr x i • R i⟫_ℂ := by rw [hsum]
      _ = ∑ i, h.basisRight.repr x i * ⟪L n, R i⟫_ℂ := by
          simp_rw [inner_sum, inner_smul_right]
      _ = h.basisRight.repr x n * ⟪L n, R n⟫_ℂ := by
          refine Finset.sum_eq_single n
            (fun i _ hin ↦ by rw [h.inner_ne hin.symm, mul_zero])
            (fun hni ↦ (hni (Finset.mem_univ n)).elim)
  rw [hinner, mul_div_cancel_right₀ _ (h.inner_self_ne_zero n)]

/-- Coordinate formula in `basisLeft`: `(h.basisLeft.repr x) n = ⟪R n, x⟫_ℂ / ⟪R n, L n⟫_ℂ`. -/
@[simp]
theorem basisLeft_repr_apply [Finite ι] [FiniteDimensional ℂ H]
    {R L : ι → H} (h : IsBiorthogonalPair R L) (x : H) (n : ι) :
    h.basisLeft.repr x n = ⟪R n, x⟫_ℂ / ⟪R n, L n⟫_ℂ := by
  classical
  have := Fintype.ofFinite ι
  have hsum : ∑ i, h.basisLeft.repr x i • L i = x := by
    simpa [basisLeft_apply] using h.basisLeft.sum_repr x
  have hinner : ⟪R n, x⟫_ℂ = h.basisLeft.repr x n * ⟪R n, L n⟫_ℂ := by
    calc ⟪R n, x⟫_ℂ
        = ⟪R n, ∑ i, h.basisLeft.repr x i • L i⟫_ℂ := by rw [hsum]
      _ = ∑ i, h.basisLeft.repr x i * ⟪R n, L i⟫_ℂ := by
          simp_rw [inner_sum, inner_smul_right]
      _ = h.basisLeft.repr x n * ⟪R n, L n⟫_ℂ := by
          refine Finset.sum_eq_single n (fun i _ hin ↦ ?_)
            (fun hni ↦ (hni (Finset.mem_univ n)).elim)
          have h0 : ⟪R n, L i⟫_ℂ = 0 := by
            rw [← inner_conj_symm, h.inner_ne hin, map_zero]
          rw [h0, mul_zero]
  rw [hinner, mul_div_cancel_right₀ _ (h.inner_right_left_ne_zero n)]

/-- Biorthogonal expansion of any vector `x : H` in the right eigenbasis. -/
theorem sum_expansion [Fintype ι] {R L : ι → H} (h : IsBiorthogonalPair R L) (x : H) :
    ∑ n, (⟪L n, x⟫_ℂ / ⟪L n, R n⟫_ℂ) • R n = x := by
  have hsum := h.basisRight.sum_repr x
  simpa [basisRight_apply, basisRight_repr_apply] using hsum

/-- Normalized biorthogonal expansion `x = ∑ n, ⟪L n, x⟫_ℂ • R n` when `IsBiorthogonal ℂ L R`. -/
theorem sum_expansion_of_isBiorthogonal [Fintype ι] {R L : ι → H} (hbio : IsBiorthogonal ℂ L R)
    (hspan : Submodule.span ℂ (Set.range R) = ⊤) (x : H) :
    ∑ n, ⟪L n, x⟫_ℂ • R n = x := by
  have h := of_isBiorthogonal hbio hspan
  simpa [hbio.inner_self] using h.sum_expansion x

/-- Biorthogonal expansion of any vector `x : H` in the left eigenbasis. -/
theorem sum_expansion_left [Fintype ι] [FiniteDimensional ℂ H]
    {R L : ι → H} (h : IsBiorthogonalPair R L) (x : H) :
    ∑ n, (⟪R n, x⟫_ℂ / ⟪R n, L n⟫_ℂ) • L n = x := by
  have hsum := h.basisLeft.sum_repr x
  simpa [basisLeft_apply, basisLeft_repr_apply] using hsum

/-- Extensionality of continuous linear maps on the spanning family `R`. -/
theorem clm_ext_right [Finite ι] {R L : ι → H} (h : IsBiorthogonalPair R L) {A B : H →L[ℂ] H}
    (hAB : ∀ n, A (R n) = B (R n)) : A = B := by
  have := Fintype.ofFinite ι
  ext x
  have hx := h.sum_expansion x
  calc A x
      = A (∑ n, (⟪L n, x⟫_ℂ / ⟪L n, R n⟫_ℂ) • R n) := by rw [hx]
    _ = ∑ n, (⟪L n, x⟫_ℂ / ⟪L n, R n⟫_ℂ) • A (R n) := by simp_rw [map_sum, map_smul]
    _ = ∑ n, (⟪L n, x⟫_ℂ / ⟪L n, R n⟫_ℂ) • B (R n) := by simp_rw [hAB]
    _ = B (∑ n, (⟪L n, x⟫_ℂ / ⟪L n, R n⟫_ℂ) • R n) := by simp_rw [map_sum, map_smul]
    _ = B x := by rw [hx]

/-- Matrix-element extensionality on `(R m, R n)` for continuous linear maps. -/
theorem clm_ext_inner_right [Finite ι] {R L : ι → H} (h : IsBiorthogonalPair R L)
    {A B : H →L[ℂ] H} (hAB : ∀ m n, ⟪R m, A (R n)⟫_ℂ = ⟪R m, B (R n)⟫_ℂ) : A = B := by
  have := Fintype.ofFinite ι
  refine h.clm_ext_right fun n ↦ ext_inner_left ℂ fun y ↦ ?_
  have hy := h.sum_expansion y
  calc ⟪y, A (R n)⟫_ℂ
      = ⟪∑ m, (⟪L m, y⟫_ℂ / ⟪L m, R m⟫_ℂ) • R m, A (R n)⟫_ℂ := by rw [hy]
    _ = ∑ m, starRingEnd ℂ (⟪L m, y⟫_ℂ / ⟪L m, R m⟫_ℂ) * ⟪R m, A (R n)⟫_ℂ := by
        simp_rw [sum_inner, inner_smul_left]
    _ = ∑ m, starRingEnd ℂ (⟪L m, y⟫_ℂ / ⟪L m, R m⟫_ℂ) * ⟪R m, B (R n)⟫_ℂ := by
        simp_rw [hAB]
    _ = ⟪∑ m, (⟪L m, y⟫_ℂ / ⟪L m, R m⟫_ℂ) • R m, B (R n)⟫_ℂ := by
        simp_rw [sum_inner, inner_smul_left]
    _ = ⟪y, B (R n)⟫_ℂ := by rw [hy]

end FiniteDim

section SpectralBridge

variable [CompleteSpace H]

/-- Right and left eigenvectors corresponding to distinct eigenvalues of `H_op : H →L[ℂ] H`,
with spanning right eigenvectors, form an `IsBiorthogonalPair`. -/
theorem of_eigenvectors (H_op : H →L[ℂ] H) {E : ι → ℂ} (hE : Function.Injective E)
    {R L : ι → H} (hL_ne : ∀ i, L i ≠ 0)
    (hR : ∀ i, H_op (R i) = E i • R i)
    (hL : ∀ i, H_op.adjoint (L i) = star (E i) • L i)
    (hspan : Submodule.span ℂ (Set.range R) = ⊤) :
    IsBiorthogonalPair R L := by
  rw [isBiorthogonalPair_iff]
  have horth : ∀ i j : ι, i ≠ j → ⟪L i, R j⟫_ℂ = 0 := by
    intro i j hij
    have h1 : ⟪L i, H_op (R j)⟫_ℂ = E j * ⟪L i, R j⟫_ℂ := by
      rw [hR j, inner_smul_right]
    have h2 : ⟪L i, H_op (R j)⟫_ℂ = E i * ⟪L i, R j⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hL i, inner_smul_left, starRingEnd_apply,
        star_star]
    have hsub : E j * ⟪L i, R j⟫_ℂ = E i * ⟪L i, R j⟫_ℂ := h1.symm.trans h2
    have hdiff : (E j - E i) * ⟪L i, R j⟫_ℂ = 0 := by linear_combination hsub
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr fun hEq ↦ hij (hE hEq).symm)
  refine ⟨horth, fun i ↦ ?_, hspan⟩
  intro hdiag
  have hall : ∀ j : ι, ⟪L i, R j⟫_ℂ = 0 := fun j ↦ by
    by_cases hij : i = j
    · subst hij; exact hdiag
    · exact horth i j hij
  have hzero : ∀ x : H, ⟪L i, x⟫_ℂ = 0 := by
    intro x
    have hx : x ∈ Submodule.span ℂ (Set.range R) := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hx
    rintro _ ⟨j, rfl⟩
    exact hall j
  exact hL_ne i (ext_inner_right ℂ fun x ↦ by rw [hzero x, inner_zero_left])

end SpectralBridge

end IsBiorthogonalPair

end BiorthogonalPair

/-- Given a finite-dimensional operator `H_op : H →L[ℂ] H` with `Module.finrank ℂ H` distinct
eigenvalues `E : ι → ℂ` and nonzero right eigenvectors `R : ι → H`, there exists a normalized
biorthogonal family `L : ι → H` of left eigenvectors (`H_op.adjoint (L i) = star (E i) • L i`). -/
theorem exists_leftEigenvectors_of_distinct_eigenvalues
    {H ι : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H]
    (H_op : H →L[ℂ] H) {E : ι → ℂ} (hE : Function.Injective E)
    {R : ι → H} (hR_ne : ∀ i, R i ≠ 0) (hR : ∀ i, H_op (R i) = E i • R i)
    (hcard : Fintype.card ι = Module.finrank ℂ H) :
    ∃ L : ι → H,
      (∀ i, H_op.adjoint (L i) = star (E i) • L i) ∧
        IsBiorthogonal ℂ L R ∧
        Submodule.span ℂ (Set.range R) = ⊤ ∧
        Submodule.span ℂ (Set.range L) = ⊤ := by
  classical
  have hli : LinearIndependent ℂ R := by
    have heig : ∀ i, Module.End.HasEigenvector (H_op : Module.End ℂ H) (E i) (R i) := fun i ↦
      ⟨Module.End.mem_eigenspace_iff.mpr (hR i), hR_ne i⟩
    exact Module.End.eigenvectors_linearIndependent' (H_op : Module.End ℂ H) E hE R heig
  have hspanR : Submodule.span ℂ (Set.range R) = ⊤ := by
    have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range R)) = Module.finrank ℂ H := by
      rw [finrank_span_eq_card hli, hcard]
    exact Submodule.eq_top_of_finrank_eq hfin
  let b : Module.Basis ι ℂ H := Module.Basis.mk hli hspanR.ge
  have hb_apply (i : ι) : b i = R i := by simp [b]
  let φ : ι → StrongDual ℂ H := fun i ↦ (b.coord i).toContinuousLinearMap
  let L : ι → H := fun i ↦ (InnerProductSpace.toDual ℂ H).symm (φ i)
  have hL_inner (i j : ι) : ⟪L i, R j⟫_ℂ = if i = j then 1 else 0 := by
    rw [← hb_apply j]
    simp only [L, InnerProductSpace.toDual_symm_apply, φ, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hbio : IsBiorthogonal ℂ L R := (isBiorthogonal_iff_ite).mpr hL_inner
  have hpair : IsBiorthogonalPair R L := IsBiorthogonalPair.of_isBiorthogonal hbio hspanR
  have hL_eig : ∀ i, H_op.adjoint (L i) = star (E i) • L i := by
    intro i
    refine ext_inner_right ℂ fun x ↦ ?_
    have hx := hpair.sum_expansion x
    suffices hR_check : ∀ j, ⟪H_op.adjoint (L i), R j⟫_ℂ = ⟪star (E i) • L i, R j⟫_ℂ by
      calc ⟪H_op.adjoint (L i), x⟫_ℂ
          = ⟪H_op.adjoint (L i), ∑ j, (⟪L j, x⟫_ℂ / ⟪L j, R j⟫_ℂ) • R j⟫_ℂ := by rw [hx]
        _ = ∑ j, (⟪L j, x⟫_ℂ / ⟪L j, R j⟫_ℂ) * ⟪H_op.adjoint (L i), R j⟫_ℂ := by
            simp_rw [inner_sum, inner_smul_right]
        _ = ∑ j, (⟪L j, x⟫_ℂ / ⟪L j, R j⟫_ℂ) * ⟪star (E i) • L i, R j⟫_ℂ := by
            simp_rw [hR_check]
        _ = ⟪star (E i) • L i, ∑ j, (⟪L j, x⟫_ℂ / ⟪L j, R j⟫_ℂ) • R j⟫_ℂ := by
            simp_rw [inner_sum, inner_smul_right]
        _ = ⟪star (E i) • L i, x⟫_ℂ := by rw [hx]
    intro j
    rw [ContinuousLinearMap.adjoint_inner_left, hR j, inner_smul_right, inner_smul_left,
      starRingEnd_apply, star_star, hL_inner i j]
    split_ifs with hij
    · subst hij; rfl
    · simp
  exact ⟨L, hL_eig, hbio, hspanR, hpair.span_left_eq_top⟩

end Papers.arxiv_2212_06004

end
