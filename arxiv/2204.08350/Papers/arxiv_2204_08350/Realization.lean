module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Nijholt, Lee DeVille, "Dynamical
   systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces",
   arXiv:2204.08350, https://arxiv.org/abs/2204.08350, DOI: https://doi.org/10.1063/5.0093842.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08350.Model
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose

/-!
# Realization of Simplicial Vector Fields and Linear Conjugacy Classification

Formalization of vector-field realization and linear conjugacy classification on finite simplicial
complexes (`arXiv:2204.08350v1`, Section 3 and the Moore–Penrose proof in Appendix A), proved
under standard Lean axioms on top of `Papers.arxiv_2204_08350.Model`, `TauCeti`'s
`LinearMap.IsMoorePenroseInverse` / `LinearMap.moorePenroseInverse`, and `PaperLib`'s
`ContinuousLinearMap.moorePenrose`.

## Main declarations and source correspondence

- **Section 3.1 & Appendix A (`moorepenrose`, `lem:oplus`)**:
  `moorePenroseCLM`, `IsMoorePenrosePseudoinverse`,
  `isMoorePenrosePseudoinverse_iff_isMoorePenroseInverse`,
  `isMoorePenrosePseudoinverse_iff_inner_nonneg`,
  `isMoorePenrosePseudoinverse_moorePenroseCLM`, `existsUnique_moorePenrosePseudoinverse`,
  `ker_isOrtho_range_moorePenroseCLM`, `ker_sup_range_moorePenroseCLM_eq_top`,
  `ker_moorePenroseCLM_isOrtho_range`, `ker_moorePenroseCLM_sup_range_eq_top`,
  `moorePenroseCLM_adjoint`.
- **Section 3.2 (`lem:FofG`, `eq:defofF`)**:
  `IsIndependentOfSubspace`, `ker_adjoint_isOrtho_range_adjoint_moorePenroseCLM`,
  `ker_adjoint_sup_range_adjoint_moorePenroseCLM_eq_top`, `realizedInputMap`,
  `comp_realizedInputMap_comp_adjoint`, `exists_comp_comp_adjoint_eq`,
  `contDiff_realizedInputMap`, `exists_contDiff_comp_comp_adjoint_eq`.
- **Section 3.3 (`prop:invariant-converse`)**:
  `tripleDirectSumVectorField`, `simplicialCoupling_realizedInputMap_eq_tripleDirectSumVectorField`,
  `exists_simplicialCoupling_eq_tripleDirectSumVectorField`,
  `exists_contDiff_simplicialCoupling_eq_tripleDirectSumVectorField`.
- **Section 3.4 (`def:abn`, `thm:conj`, `eq:triangle`)**:
  `AreLinearlyConjugate`, `finThreeBlockEquiv`, `finThreeBlockIsometryEquiv`,
  `abnBlockVectorField`, `IsABNVectorField`, `downRank`, `upRank`,
  `downRank_add_upRank_add_finrank_harmonicSpace`, `downRank_add_upRank_le_faceCount`,
  `simplicialCoupling_linearlyConjugate_abn`, `abn_linearlyConjugate_simplicialCoupling`,
  `exists_simplicialCoupling_linearlyConjugate_iff`,
  `exists_simplicialCoupling_linearlyConjugate_iff_subspace_decomp`,
  `exists_downCoupling_linearlyConjugate_iff_of_isEmpty`,
  `exists_upCoupling_zero_linearlyConjugate_iff`.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped InnerProductSpace

universe u

/-! ### 1. Moore–Penrose pseudoinverse and orthogonal kernel-range decompositions -/

section MoorePenrose

private theorem isSymmetric_of_isIdempotent_of_inner_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : E →L[ℝ] E}
    (hIdem : P ∘L P = P) (hNonneg : ∀ x : E, 0 ≤ ⟪P x, x⟫_ℝ) : P.IsSymmetric := by
  have horth : ∀ u v : E, P u = u → P v = 0 → ⟪u, v⟫_ℝ = 0 := fun u v hu hv ↦ by
    have hquad : ∀ t : ℝ, 0 ≤ t * (t * ⟪u, u⟫_ℝ + ⟪u, v⟫_ℝ) := fun t ↦ by
      have ht := hNonneg (t • u + v)
      have hP : P (t • u + v) = t • u := by rw [map_add, map_smul, hu, hv, add_zero]
      rw [hP, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right] at ht
      linarith
    have hden : 0 < ⟪u, u⟫_ℝ + 1 := by linarith [real_inner_self_nonneg (x := u)]
    have hspec := hquad (-⟪u, v⟫_ℝ / (⟪u, u⟫_ℝ + 1))
    have halg : (-⟪u, v⟫_ℝ / (⟪u, u⟫_ℝ + 1)) *
        ((-⟪u, v⟫_ℝ / (⟪u, u⟫_ℝ + 1)) * ⟪u, u⟫_ℝ + ⟪u, v⟫_ℝ) =
        -(⟪u, v⟫_ℝ ^ 2) / (⟪u, u⟫_ℝ + 1) ^ 2 := by field_simp [hden.ne']; ring
    rw [halg] at hspec
    have hsq_pos : 0 < (⟪u, u⟫_ℝ + 1) ^ 2 := sq_pos_of_pos hden
    have hmul := mul_nonneg hspec hsq_pos.le
    rw [div_mul_cancel₀ _ hsq_pos.ne'] at hmul
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  intro x y
  have hPx : P (P x) = P x := DFunLike.congr_fun hIdem x
  have hPy : P (P y) = P y := DFunLike.congr_fun hIdem y
  have hx_ker : P (x - P x) = 0 := by rw [map_sub, hPx, sub_self]
  have hy_ker : P (y - P y) = 0 := by rw [map_sub, hPy, sub_self]
  have hxy : ⟪P x, y⟫_ℝ = ⟪P x, P y⟫_ℝ :=
    sub_eq_zero.mp (by rw [← inner_sub_right]; exact horth (P x) (y - P y) hPx hy_ker)
  have hyx : ⟪P y, x⟫_ℝ = ⟪P y, P x⟫_ℝ :=
    sub_eq_zero.mp (by rw [← inner_sub_right]; exact horth (P y) (x - P x) hPy hx_ker)
  change ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ
  calc ⟪P x, y⟫_ℝ = ⟪P x, P y⟫_ℝ := hxy
    _ = ⟪P y, P x⟫_ℝ := real_inner_comm _ _
    _ = ⟪P y, x⟫_ℝ := hyx.symm
    _ = ⟪x, P y⟫_ℝ := real_inner_comm _ _

/-- Bounded Moore–Penrose pseudoinverse `L⁺ : W →L[ℝ] V` of a continuous linear operator
`L : V →L[ℝ] W` from a complete real inner product space into a finite-dimensional real inner
product space. -/
def moorePenroseCLM {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L : V →L[ℝ] W) : W →L[ℝ] V :=
  L.moorePenrose (Submodule.isClosed_of_finiteDimensional L.range)

/-- Definitional unfolding of `moorePenroseCLM`. -/
theorem moorePenroseCLM_def {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L : V →L[ℝ] W) :
    moorePenroseCLM L = L.moorePenrose (Submodule.isClosed_of_finiteDimensional L.range) := by rfl

/-- Pointwise evaluation of `moorePenroseCLM`. -/
@[simp, grind =] theorem moorePenroseCLM_apply {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (L : V →L[ℝ] W) (w : W) :
    moorePenroseCLM L w =
      L.moorePenrose (Submodule.isClosed_of_finiteDimensional L.range) w := by rfl

/-- Positive-semidefinite Moore–Penrose pseudoinverse relation for bounded linear operators
`L : V →L[ℝ] W` and `M : W →L[ℝ] V`: `L M L = L`, `M L M = M`, and both `L M` and `M L` are
positive semidefinite. -/
def IsMoorePenrosePseudoinverse {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V →L[ℝ] W) (M : W →L[ℝ] V) : Prop :=
  L ∘L M ∘L L = L ∧ M ∘L L ∘L M = M ∧ (L ∘L M).IsPositive ∧ (M ∘L L).IsPositive

/-- Definitional unfolding of `IsMoorePenrosePseudoinverse`. -/
theorem isMoorePenrosePseudoinverse_def {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V →L[ℝ] W) (M : W →L[ℝ] V) :
    IsMoorePenrosePseudoinverse L M ↔
      L ∘L M ∘L L = L ∧ M ∘L L ∘L M = M ∧ (L ∘L M).IsPositive ∧ (M ∘L L).IsPositive := Iff.rfl

/-- Characterization of `IsMoorePenrosePseudoinverse`. -/
@[simp, grind =] theorem isMoorePenrosePseudoinverse_iff {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L : V →L[ℝ] W} {M : W →L[ℝ] V} :
    IsMoorePenrosePseudoinverse L M ↔
      L ∘L M ∘L L = L ∧ M ∘L L ∘L M = M ∧ (L ∘L M).IsPositive ∧ (M ∘L L).IsPositive := Iff.rfl

/-- Equivalence between `IsMoorePenrosePseudoinverse` and `LinearMap.IsMoorePenroseInverse`. -/
theorem isMoorePenrosePseudoinverse_iff_isMoorePenroseInverse {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V →L[ℝ] W) (M : W →L[ℝ] V) :
    IsMoorePenrosePseudoinverse L M ↔
      LinearMap.IsMoorePenroseInverse L.toLinearMap M.toLinearMap := by
  rw [isMoorePenrosePseudoinverse_def]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨congrArg ContinuousLinearMap.toLinearMap h1,
    congrArg ContinuousLinearMap.toLinearMap h2, h3.isSymmetric, h4.isSymmetric⟩, fun h ↦ ?_⟩
  refine ⟨ContinuousLinearMap.coe_injective h.comp_comp_self,
    ContinuousLinearMap.coe_injective h.comp_comp_self',
    (L ∘L M).isPositive_iff.mpr ⟨h.isSymmetric_comp, fun w ↦ ?_⟩,
    (M ∘L L).isPositive_iff.mpr ⟨h.isSymmetric_comp', fun v ↦ ?_⟩⟩
  · have hidem : (L ∘L M) ((L ∘L M) w) = (L ∘L M) w := h.apply_apply_apply (M w)
    have hsym : ⟪(L ∘L M) ((L ∘L M) w), w⟫_ℝ = ⟪(L ∘L M) w, (L ∘L M) w⟫_ℝ :=
      h.isSymmetric_comp ((L ∘L M) w) w
    rw [← hidem, hsym]; exact real_inner_self_nonneg
  · have hidem : (M ∘L L) ((M ∘L L) v) = (M ∘L L) v := h.apply_apply_apply' (L v)
    have hsym : ⟪(M ∘L L) ((M ∘L L) v), v⟫_ℝ = ⟪(M ∘L L) v, (M ∘L L) v⟫_ℝ :=
      h.isSymmetric_comp' ((M ∘L L) v) v
    rw [← hidem, hsym]; exact real_inner_self_nonneg

/-- Equivalence between `IsMoorePenrosePseudoinverse` and quadratic nonnegativity of `L ∘L M`
and `M ∘L L` without assuming symmetry a priori. -/
theorem isMoorePenrosePseudoinverse_iff_inner_nonneg {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V →L[ℝ] W) (M : W →L[ℝ] V) :
    IsMoorePenrosePseudoinverse L M ↔
      L ∘L M ∘L L = L ∧ M ∘L L ∘L M = M ∧
        (∀ w : W, 0 ≤ ⟪(L ∘L M) w, w⟫_ℝ) ∧ (∀ v : V, 0 ≤ ⟪(M ∘L L) v, v⟫_ℝ) := by
  rw [isMoorePenrosePseudoinverse_def]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3.inner_nonneg_left, h4.inner_nonneg_left⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, ?_, ?_⟩⟩
  · have hidem : (L ∘L M) ∘L (L ∘L M) = L ∘L M := by
      change (L ∘L M ∘L L) ∘L M = L ∘L M; rw [h1]
    exact (L ∘L M).isPositive_iff.mpr ⟨isSymmetric_of_isIdempotent_of_inner_nonneg hidem h3, h3⟩
  · have hidem : (M ∘L L) ∘L (M ∘L L) = M ∘L L := by
      change (M ∘L L ∘L M) ∘L L = M ∘L L; rw [h2]
    exact (M ∘L L).isPositive_iff.mpr ⟨isSymmetric_of_isIdempotent_of_inner_nonneg hidem h4, h4⟩

/-- Symmetry of `IsMoorePenrosePseudoinverse` in its two arguments. -/
theorem IsMoorePenrosePseudoinverse.symm {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L : V →L[ℝ] W} {M : W →L[ℝ] V} (h : IsMoorePenrosePseudoinverse L M) :
    IsMoorePenrosePseudoinverse M L := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Uniqueness of the Moore–Penrose pseudoinverse on real inner product spaces. -/
theorem IsMoorePenrosePseudoinverse.unique {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L : V →L[ℝ] W} {M₁ M₂ : W →L[ℝ] V}
    (h₁ : IsMoorePenrosePseudoinverse L M₁) (h₂ : IsMoorePenrosePseudoinverse L M₂) : M₁ = M₂ :=
  ContinuousLinearMap.coe_injective
    (((isMoorePenrosePseudoinverse_iff_isMoorePenroseInverse L M₁).mp h₁).unique
      ((isMoorePenrosePseudoinverse_iff_isMoorePenroseInverse L M₂).mp h₂))

/-- Kernel identity `ker(L M) = ker M` for any Moore–Penrose pair `(L, M)`. -/
theorem IsMoorePenrosePseudoinverse.ker_comp_right {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L : V →L[ℝ] W} {M : W →L[ℝ] V} (h : IsMoorePenrosePseudoinverse L M) :
    LinearMap.ker (L ∘L M).toLinearMap = LinearMap.ker M.toLinearMap := by
  ext w; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, map_zero]⟩
  have hMLM := DFunLike.congr_fun h.2.1 w
  simp only [ContinuousLinearMap.comp_apply] at hMLM; rw [← hMLM, hw, map_zero]

/-- Kernel identity `ker(M L) = ker L` for any Moore–Penrose pair `(L, M)`. -/
theorem IsMoorePenrosePseudoinverse.ker_comp_left {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L : V →L[ℝ] W} {M : W →L[ℝ] V} (h : IsMoorePenrosePseudoinverse L M) :
    LinearMap.ker (M ∘L L).toLinearMap = LinearMap.ker L.toLinearMap := h.symm.ker_comp_right

/-- Range identity `range(L M) = range L` for any Moore–Penrose pair `(L, M)`. -/
theorem IsMoorePenrosePseudoinverse.range_comp_left {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L : V →L[ℝ] W} {M : W →L[ℝ] V} (h : IsMoorePenrosePseudoinverse L M) :
    LinearMap.range (L ∘L M).toLinearMap = LinearMap.range L.toLinearMap := by
  refine le_antisymm (by rintro _ ⟨w, rfl⟩; exact ⟨M w, rfl⟩) ?_
  rintro _ ⟨v, rfl⟩; refine ⟨L v, ?_⟩
  simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun h.1 v

/-- Range identity `range(M L) = range M` for any Moore–Penrose pair `(L, M)`. -/
theorem IsMoorePenrosePseudoinverse.range_comp_right {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L : V →L[ℝ] W} {M : W →L[ℝ] V} (h : IsMoorePenrosePseudoinverse L M) :
    LinearMap.range (M ∘L L).toLinearMap = LinearMap.range M.toLinearMap :=
  h.symm.range_comp_left

section CompleteFiniteDim

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- `moorePenroseCLM L` satisfies `IsMoorePenrosePseudoinverse L (moorePenroseCLM L)`. -/
theorem isMoorePenrosePseudoinverse_moorePenroseCLM (L : V →L[ℝ] W) :
    IsMoorePenrosePseudoinverse L (moorePenroseCLM L) := by
  rw [isMoorePenrosePseudoinverse_iff_isMoorePenroseInverse, moorePenroseCLM_def]
  exact L.isMoorePenroseInverse_moorePenrose (Submodule.isClosed_of_finiteDimensional L.range)

/-- Characterization `IsMoorePenrosePseudoinverse L M ↔ M = moorePenroseCLM L`. -/
theorem isMoorePenrosePseudoinverse_iff_eq_moorePenroseCLM (L : V →L[ℝ] W) (M : W →L[ℝ] V) :
    IsMoorePenrosePseudoinverse L M ↔ M = moorePenroseCLM L := by
  rw [isMoorePenrosePseudoinverse_iff_isMoorePenroseInverse, moorePenroseCLM_def]
  exact L.eq_moorePenrose_iff_isMoorePenroseInverse
    (Submodule.isClosed_of_finiteDimensional L.range) M

/-- Existence and uniqueness of the Moore–Penrose pseudoinverse `L⁺ : W →L[ℝ] V`. -/
theorem existsUnique_moorePenrosePseudoinverse (L : V →L[ℝ] W) :
    ∃! M : W →L[ℝ] V, IsMoorePenrosePseudoinverse L M :=
  ⟨moorePenroseCLM L, isMoorePenrosePseudoinverse_moorePenroseCLM L,
    fun _ hM ↦ (isMoorePenrosePseudoinverse_iff_eq_moorePenroseCLM L _).mp hM⟩

/-- On finite-dimensional spaces, `moorePenroseCLM L` agrees with
`LinearMap.moorePenroseInverse`. -/
theorem toLinearMap_moorePenroseCLM [FiniteDimensional ℝ V] (L : V →L[ℝ] W) :
    (moorePenroseCLM L).toLinearMap = L.toLinearMap.moorePenroseInverse := by
  rw [moorePenroseCLM_def]
  exact L.moorePenrose_eq_linearMap_moorePenroseInverse
    (Submodule.isClosed_of_finiteDimensional L.range)

/-- Composition `L ∘L L⁺` equals the orthogonal projection onto `range L`. -/
@[simp, grind =] theorem comp_moorePenroseCLM_eq_starProjection (L : V →L[ℝ] W) :
    L ∘L moorePenroseCLM L = (LinearMap.range L.toLinearMap).starProjection := by
  rw [moorePenroseCLM_def]
  exact L.comp_moorePenrose_eq_starProjection_range
    (Submodule.isClosed_of_finiteDimensional L.range)

/-- Composition `L⁺ ∘L L` equals the orthogonal projection onto `(ker L)ᗮ`. -/
@[simp, grind =] theorem moorePenroseCLM_comp_eq_starProjection (L : V →L[ℝ] W) :
    moorePenroseCLM L ∘L L = (LinearMap.ker L.toLinearMap)ᗮ.starProjection := by
  rw [moorePenroseCLM_def]
  exact L.moorePenrose_comp_eq_starProjection_ker_orthogonal
    (Submodule.isClosed_of_finiteDimensional L.range)

/-- For `w ∈ range L`, `L (moorePenroseCLM L w) = w`. -/
theorem apply_moorePenroseCLM_of_mem_range (L : V →L[ℝ] W) {w : W}
    (hw : w ∈ LinearMap.range L.toLinearMap) : L (moorePenroseCLM L w) = w := by
  rw [moorePenroseCLM_def]
  exact L.apply_moorePenrose_of_mem_range (Submodule.isClosed_of_finiteDimensional L.range) hw

/-- Range identity `range L⁺ = (ker L)ᗮ`. -/
theorem range_moorePenroseCLM (L : V →L[ℝ] W) :
    LinearMap.range (moorePenroseCLM L).toLinearMap = (LinearMap.ker L.toLinearMap)ᗮ := by
  rw [moorePenroseCLM_def]
  exact L.range_moorePenrose (Submodule.isClosed_of_finiteDimensional L.range)

/-- Kernel identity `ker L⁺ = (range L)ᗮ`. -/
theorem ker_moorePenroseCLM (L : V →L[ℝ] W) :
    LinearMap.ker (moorePenroseCLM L).toLinearMap = (LinearMap.range L.toLinearMap)ᗮ := by
  rw [moorePenroseCLM_def]
  exact L.ker_moorePenrose (Submodule.isClosed_of_finiteDimensional L.range)

/-- Orthogonality `ker L ⟂ range L⁺` on `V`. -/
theorem ker_isOrtho_range_moorePenroseCLM (L : V →L[ℝ] W) :
    LinearMap.ker L.toLinearMap ⟂ LinearMap.range (moorePenroseCLM L).toLinearMap := by
  rw [range_moorePenroseCLM]; exact Submodule.isOrtho_orthogonal_right _

/-- Orthogonal direct sum span `ker L ⊔ range L⁺ = ⊤` on `V`. -/
theorem ker_sup_range_moorePenroseCLM_eq_top (L : V →L[ℝ] W) :
    LinearMap.ker L.toLinearMap ⊔ LinearMap.range (moorePenroseCLM L).toLinearMap = ⊤ := by
  have hkerClosed : IsClosed (L.ker : Set V) := isClosed_singleton.preimage L.continuous
  have : CompleteSpace L.ker := hkerClosed.completeSpace_coe
  rw [range_moorePenroseCLM]; exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Orthogonality `ker L⁺ ⟂ range L` on `W`. -/
theorem ker_moorePenroseCLM_isOrtho_range (L : V →L[ℝ] W) :
    LinearMap.ker (moorePenroseCLM L).toLinearMap ⟂ LinearMap.range L.toLinearMap := by
  rw [ker_moorePenroseCLM]; exact Submodule.isOrtho_orthogonal_left _

/-- Orthogonal direct sum span `ker L⁺ ⊔ range L = ⊤` on `W`. -/
theorem ker_moorePenroseCLM_sup_range_eq_top (L : V →L[ℝ] W) :
    LinearMap.ker (moorePenroseCLM L).toLinearMap ⊔ LinearMap.range L.toLinearMap = ⊤ := by
  rw [ker_moorePenroseCLM, sup_comm]; exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Adjoint commutation `(L*)⁺ = (L⁺)*` on finite-dimensional real inner product spaces. -/
@[simp, grind =] theorem moorePenroseCLM_adjoint [FiniteDimensional ℝ V] (L : V →L[ℝ] W) :
    moorePenroseCLM (ContinuousLinearMap.adjoint L) =
      ContinuousLinearMap.adjoint (moorePenroseCLM L) := by
  rw [moorePenroseCLM_def, moorePenroseCLM_def]
  exact L.moorePenrose_adjoint (Submodule.isClosed_of_finiteDimensional L.range)

end CompleteFiniteDim

end MoorePenrose

/-! ### 2. Subspace independence and input-map realization via the Moore–Penrose pseudoinverse -/

section RealizationLemma

/-- A map `F : V → V` is independent of `V₁` with respect to `V₁` and `V₂` if adding any vector
in `V₁` to any vector in `V₂` leaves `F` unchanged. -/
def IsIndependentOfSubspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (V₁ V₂ : Submodule ℝ V) (F : V → V) : Prop :=
  ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, F (v₁ + v₂) = F v₂

/-- Definitional unfolding of `IsIndependentOfSubspace`. -/
theorem isIndependentOfSubspace_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (V₁ V₂ : Submodule ℝ V) (F : V → V) :
    IsIndependentOfSubspace V₁ V₂ F ↔ ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, F (v₁ + v₂) = F v₂ := Iff.rfl

/-- Characterization of `IsIndependentOfSubspace`. -/
@[simp, grind =] theorem isIndependentOfSubspace_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {V₁ V₂ : Submodule ℝ V} {F : V → V} :
    IsIndependentOfSubspace V₁ V₂ F ↔ ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, F (v₁ + v₂) = F v₂ := Iff.rfl

/-- If `F` is independent of `V₁` with respect to `V₂` and `v - v₂ ∈ V₁` with `v₂ ∈ V₂`, then
`F v = F v₂`. -/
theorem IsIndependentOfSubspace.apply_eq_of_sub_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    {V₁ V₂ : Submodule ℝ V} {F : V → V} (hF : IsIndependentOfSubspace V₁ V₂ F)
    {v v₂ : V} (hv₁ : v - v₂ ∈ V₁) (hv₂ : v₂ ∈ V₂) : F v = F v₂ := by
  rw [(sub_add_cancel v v₂).symm, hF (v - v₂) hv₁ v₂ hv₂]

/-- Independence of `Uᗮ` with respect to `U` is equivalent to invariance under
`U.starProjection`. -/
theorem isIndependentOfSubspace_orthogonal_iff_starProjection {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (U : Submodule ℝ V)
    [U.HasOrthogonalProjection] (F : V → V) :
    IsIndependentOfSubspace Uᗮ U F ↔ ∀ v : V, F v = F (U.starProjection v) := by
  refine ⟨fun hF v ↦ hF.apply_eq_of_sub_mem (U.sub_starProjection_mem_orthogonal v)
    (U.starProjection_apply_mem v), fun h v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  rw [h (v₁ + v₂), map_add, U.starProjection_apply_eq_zero_iff.mpr hv₁,
    U.starProjection_eq_self_iff.mpr hv₂, zero_add]

section OperatorRealization

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Range identity `range (L⁺)* = range L` on `W`. -/
theorem range_adjoint_moorePenroseCLM (L : V →L[ℝ] W) :
    LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L)).toLinearMap =
      LinearMap.range L.toLinearMap := by
  have horth : (LinearMap.ker (moorePenroseCLM L).toLinearMap)ᗮ =
      LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L)).toLinearMap := by
    rw [ContinuousLinearMap.orthogonal_ker,
      (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]
  rw [← horth, ker_moorePenroseCLM, Submodule.orthogonal_orthogonal]

/-- Orthogonality `ker L* ⟂ range (L⁺)*` on `W`. -/
theorem ker_adjoint_isOrtho_range_adjoint_moorePenroseCLM (L : V →L[ℝ] W) :
    LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap ⟂
      LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L)).toLinearMap := by
  rw [range_adjoint_moorePenroseCLM, Submodule.isOrtho_iff_le, ← L.orthogonal_range]

/-- Orthogonal direct sum span `ker L* ⊔ range (L⁺)* = ⊤` on `W`. -/
theorem ker_adjoint_sup_range_adjoint_moorePenroseCLM_eq_top (L : V →L[ℝ] W) :
    LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap ⊔
      LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L)).toLinearMap = ⊤ := by
  rw [range_adjoint_moorePenroseCLM, ← L.orthogonal_range, sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Explicit Moore–Penrose input map `F(y) = L⁺ G((L⁺)* y)` realizing `G : W → W` as
`L ∘ F ∘ L*`. -/
def realizedInputMap (L : V →L[ℝ] W) (G : W → W) (y : V) : V :=
  moorePenroseCLM L (G (ContinuousLinearMap.adjoint (moorePenroseCLM L) y))

/-- Definitional unfolding of `realizedInputMap`. -/
theorem realizedInputMap_def (L : V →L[ℝ] W) (G : W → W) :
    realizedInputMap L G =
      fun y ↦ moorePenroseCLM L (G (ContinuousLinearMap.adjoint (moorePenroseCLM L) y)) := by
  rfl

/-- Pointwise evaluation of `realizedInputMap`. -/
@[simp, grind =] theorem realizedInputMap_apply (L : V →L[ℝ] W) (G : W → W) (y : V) :
    realizedInputMap L G y =
      moorePenroseCLM L (G (ContinuousLinearMap.adjoint (moorePenroseCLM L) y)) := by rfl

/-- Smoothness preservation for `realizedInputMap`. -/
theorem contDiff_realizedInputMap {m : WithTop ℕ∞} (L : V →L[ℝ] W) {G : W → W}
    (hG : ContDiff ℝ m G) : ContDiff ℝ m (realizedInputMap L G) := by
  rw [realizedInputMap_def]
  exact (moorePenroseCLM L).contDiff.comp
    (hG.comp (ContinuousLinearMap.adjoint (moorePenroseCLM L)).contDiff)

/-- If `G : W → W` is independent of `ker L*` with respect to `ker L* ⊕ range (L⁺)*` and takes
values in `range L`, then `F := realizedInputMap L G` satisfies `L (F (L* x)) = G x` for all `x`. -/
theorem comp_realizedInputMap_comp_adjoint (L : V →L[ℝ] W) {G : W → W}
    (hIndep : IsIndependentOfSubspace
      (LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap)
      (LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L)).toLinearMap) G)
    (hRange : Set.range G ⊆ (LinearMap.range L.toLinearMap : Set W)) (x : W) :
    L (realizedInputMap L G (ContinuousLinearMap.adjoint L x)) = G x := by
  let x₂ : W := ContinuousLinearMap.adjoint (moorePenroseCLM L) (ContinuousLinearMap.adjoint L x)
  have hx₂_mem : x₂ ∈
      LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L)).toLinearMap :=
    LinearMap.mem_range_self _ _
  have hadj_penrose : ContinuousLinearMap.adjoint L ∘L
      ContinuousLinearMap.adjoint (moorePenroseCLM L) ∘L ContinuousLinearMap.adjoint L =
      ContinuousLinearMap.adjoint L := by
    have hadj := congrArg ContinuousLinearMap.adjoint
      (isMoorePenrosePseudoinverse_moorePenroseCLM L).1
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc] using hadj
  have hx₁_mem : x - x₂ ∈ LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    have hx₂_adj := DFunLike.congr_fun hadj_penrose x
    simp only [ContinuousLinearMap.comp_apply] at hx₂_adj
    exact sub_eq_zero.mpr hx₂_adj.symm
  have hGx : G x₂ = G x := (hIndep.apply_eq_of_sub_mem hx₁_mem hx₂_mem).symm
  rw [realizedInputMap_apply, show ContinuousLinearMap.adjoint (moorePenroseCLM L)
    (ContinuousLinearMap.adjoint L x) = x₂ from rfl, hGx]
  exact apply_moorePenroseCLM_of_mem_range L (hRange ⟨x, rfl⟩)

/-- Existential form of operator realization: under independence of `ker L*` and range inclusion
in `range L`, there exists `F : V → V` with `∀ x, L (F (L* x)) = G x`. -/
theorem exists_comp_comp_adjoint_eq (L : V →L[ℝ] W) {G : W → W}
    (hIndep : IsIndependentOfSubspace
      (LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap)
      (LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L)).toLinearMap) G)
    (hRange : Set.range G ⊆ (LinearMap.range L.toLinearMap : Set W)) :
    ∃ F : V → V, ∀ x : W, L (F (ContinuousLinearMap.adjoint L x)) = G x :=
  ⟨realizedInputMap L G, comp_realizedInputMap_comp_adjoint L hIndep hRange⟩

/-- Smooth existential form of operator realization: if `G` is `C^m` smooth in addition to the
realization conditions, there exists a `C^m` map `F : V → V` with `∀ x, L (F (L* x)) = G x`. -/
theorem exists_contDiff_comp_comp_adjoint_eq {m : WithTop ℕ∞} (L : V →L[ℝ] W) {G : W → W}
    (hG : ContDiff ℝ m G)
    (hIndep : IsIndependentOfSubspace
      (LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap)
      (LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L)).toLinearMap) G)
    (hRange : Set.range G ⊆ (LinearMap.range L.toLinearMap : Set W)) :
    ∃ F : V → V, ContDiff ℝ m F ∧ ∀ x : W, L (F (ContinuousLinearMap.adjoint L x)) = G x :=
  ⟨realizedInputMap L G, contDiff_realizedInputMap L hG,
    comp_realizedInputMap_comp_adjoint L hIndep hRange⟩

end OperatorRealization

end RealizationLemma

/-! ### 3. Simplicial realization of triple direct sum vector fields -/

section TripleDirectSumRealization

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Membership of `projDown K d x` in `range B_d^*`. -/
theorem projDown_apply_mem_range (d : ℕ) (x : K.HilbertChain d) :
    projDown K d x ∈
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap := by
  rw [projDown_def]; exact Submodule.starProjection_apply_mem _ x

/-- Membership of `projUp K d x` in `range B_{d + 1}`. -/
theorem projUp_apply_mem_range (d : ℕ) (x : K.HilbertChain d) :
    projUp K d x ∈ LinearMap.range (boundaryUp K d).toLinearMap := by
  rw [projUp_def]; exact Submodule.starProjection_apply_mem _ x

/-- Membership of `projHarmonic K d x` in `harmonicSpace K d`. -/
theorem projHarmonic_apply_mem (d : ℕ) (x : K.HilbertChain d) :
    projHarmonic K d x ∈ harmonicSpace K d := by
  rw [projHarmonic_def]; exact Submodule.starProjection_apply_mem _ x

/-- Direct sum vector field `G₁ ⊕ G₂ ⊕ 0_{W_d}` on `K.HilbertChain d` constructed from arbitrary
self-maps `G₁` on `range B_d^*` and `G₂` on `range B_{d + 1}`. -/
def tripleDirectSumVectorField (d : ℕ)
    (G₁ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (G₂ : LinearMap.range (boundaryUp K d).toLinearMap →
      LinearMap.range (boundaryUp K d).toLinearMap)
    (x : K.HilbertChain d) : K.HilbertChain d :=
  (G₁ ⟨projDown K d x, projDown_apply_mem_range K d x⟩ : K.HilbertChain d) +
    (G₂ ⟨projUp K d x, projUp_apply_mem_range K d x⟩ : K.HilbertChain d)

/-- Definitional unfolding of `tripleDirectSumVectorField`. -/
theorem tripleDirectSumVectorField_def (d : ℕ)
    (G₁ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (G₂ : LinearMap.range (boundaryUp K d).toLinearMap →
      LinearMap.range (boundaryUp K d).toLinearMap) :
    tripleDirectSumVectorField K d G₁ G₂ = fun x ↦
      (G₁ ⟨projDown K d x, projDown_apply_mem_range K d x⟩ : K.HilbertChain d) +
        (G₂ ⟨projUp K d x, projUp_apply_mem_range K d x⟩ : K.HilbertChain d) := by rfl

/-- Pointwise evaluation of `tripleDirectSumVectorField`. -/
@[simp, grind =] theorem tripleDirectSumVectorField_apply (d : ℕ)
    (G₁ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (G₂ : LinearMap.range (boundaryUp K d).toLinearMap →
      LinearMap.range (boundaryUp K d).toLinearMap) (x : K.HilbertChain d) :
    tripleDirectSumVectorField K d G₁ G₂ x =
      (G₁ ⟨projDown K d x, projDown_apply_mem_range K d x⟩ : K.HilbertChain d) +
        (G₂ ⟨projUp K d x, projUp_apply_mem_range K d x⟩ : K.HilbertChain d) := by rfl

private theorem projDown_add_triple (d : ℕ)
    (u : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (v : LinearMap.range (boundaryUp K d).toLinearMap) (w : harmonicSpace K d) :
    projDown K d ((u : K.HilbertChain d) + (v : K.HilbertChain d) + (w : K.HilbertChain d)) =
      (u : K.HilbertChain d) := by
  let U := LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap
  rw [projDown_def, map_add, map_add, U.starProjection_eq_self_iff.mpr u.2,
    U.starProjection_apply_eq_zero_iff.mpr
      ((isOrtho_range_adjoint_boundaryDown_range_boundaryUp K d).symm v.2),
    U.starProjection_apply_eq_zero_iff.mpr
      ((isOrtho_range_adjoint_boundaryDown_harmonicSpace K d).symm w.2), add_zero, add_zero]

private theorem projUp_add_triple (d : ℕ)
    (u : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (v : LinearMap.range (boundaryUp K d).toLinearMap) (w : harmonicSpace K d) :
    projUp K d ((u : K.HilbertChain d) + (v : K.HilbertChain d) + (w : K.HilbertChain d)) =
      (v : K.HilbertChain d) := by
  let V := LinearMap.range (boundaryUp K d).toLinearMap
  rw [projUp_def, map_add, map_add,
    V.starProjection_apply_eq_zero_iff.mpr
      ((isOrtho_range_adjoint_boundaryDown_range_boundaryUp K d) u.2),
    V.starProjection_eq_self_iff.mpr v.2,
    V.starProjection_apply_eq_zero_iff.mpr
      ((isOrtho_range_boundaryUp_harmonicSpace K d).symm w.2), zero_add, add_zero]

private theorem projHarmonic_add_triple (d : ℕ)
    (u : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (v : LinearMap.range (boundaryUp K d).toLinearMap) (w : harmonicSpace K d) :
    projHarmonic K d ((u : K.HilbertChain d) + (v : K.HilbertChain d) + (w : K.HilbertChain d)) =
      (w : K.HilbertChain d) := by
  let W := harmonicSpace K d
  rw [projHarmonic_def, map_add, map_add,
    W.starProjection_apply_eq_zero_iff.mpr
      ((isOrtho_range_adjoint_boundaryDown_harmonicSpace K d) u.2),
    W.starProjection_apply_eq_zero_iff.mpr
      ((isOrtho_range_boundaryUp_harmonicSpace K d) v.2),
    W.starProjection_eq_self_iff.mpr w.2, zero_add, zero_add]

/-- Action of `tripleDirectSumVectorField` on a three-way orthogonal sum `u + v + w`. -/
@[grind =] theorem tripleDirectSumVectorField_add_triple (d : ℕ)
    (G₁ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (G₂ : LinearMap.range (boundaryUp K d).toLinearMap →
      LinearMap.range (boundaryUp K d).toLinearMap)
    (u : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (v : LinearMap.range (boundaryUp K d).toLinearMap) (w : harmonicSpace K d) :
    tripleDirectSumVectorField K d G₁ G₂
        ((u : K.HilbertChain d) + (v : K.HilbertChain d) + (w : K.HilbertChain d)) =
      (G₁ u : K.HilbertChain d) + (G₂ v : K.HilbertChain d) := by
  rw [tripleDirectSumVectorField_apply,
    show (⟨projDown K d ((u : K.HilbertChain d) + v + w), projDown_apply_mem_range K d _⟩ :
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) = u from
      Subtype.ext (projDown_add_triple K d u v w),
    show (⟨projUp K d ((u : K.HilbertChain d) + v + w), projUp_apply_mem_range K d _⟩ :
      LinearMap.range (boundaryUp K d).toLinearMap) = v from
      Subtype.ext (projUp_add_triple K d u v w)]

private theorem downCoupling_realizedInputMap (d : ℕ)
    (G₁ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (x : K.HilbertChain d) :
    downCoupling K d
        (realizedInputMap (ContinuousLinearMap.adjoint (boundaryDown K d))
          (fun z ↦ (G₁ ⟨projDown K d z, projDown_apply_mem_range K d z⟩ : K.HilbertChain d))) x =
      (G₁ ⟨projDown K d x, projDown_apply_mem_range K d x⟩ : K.HilbertChain d) := by
  let L₁ := ContinuousLinearMap.adjoint (boundaryDown K d)
  let G₁ext : K.HilbertChain d → K.HilbertChain d := fun z ↦
    (G₁ ⟨projDown K d z, projDown_apply_mem_range K d z⟩ : K.HilbertChain d)
  have hIndep : IsIndependentOfSubspace
      (LinearMap.ker (ContinuousLinearMap.adjoint L₁).toLinearMap)
      (LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L₁)).toLinearMap) G₁ext := by
    intro v₁ hv₁ v₂ _
    rw [ContinuousLinearMap.adjoint_adjoint] at hv₁
    have horth : v₁ ∈ (LinearMap.range L₁.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨y, rfl⟩
      have hv₁0 : boundaryDown K d v₁ = 0 := LinearMap.mem_ker.mp hv₁
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left, hv₁0,
        inner_zero_right]
    have hv₁_zero : projDown K d v₁ = 0 := by
      rw [projDown_def]
      exact (LinearMap.range L₁.toLinearMap).starProjection_apply_eq_zero_iff.mpr horth
    refine congrArg (fun u ↦ (G₁ u : K.HilbertChain d)) (Subtype.ext ?_)
    change projDown K d (v₁ + v₂) = projDown K d v₂
    rw [map_add, hv₁_zero, zero_add]
  have hRange : Set.range G₁ext ⊆ (LinearMap.range L₁.toLinearMap : Set (K.HilbertChain d)) := by
    rintro _ ⟨z, rfl⟩; exact (G₁ _).2
  have hreal := comp_realizedInputMap_comp_adjoint L₁ hIndep hRange x
  rw [ContinuousLinearMap.adjoint_adjoint] at hreal
  simpa only [downCoupling_apply, L₁, G₁ext] using hreal

private theorem upCoupling_realizedInputMap (d : ℕ)
    (G₂ : LinearMap.range (boundaryUp K d).toLinearMap →
      LinearMap.range (boundaryUp K d).toLinearMap) (x : K.HilbertChain d) :
    upCoupling K d
        (realizedInputMap (boundaryUp K d)
          (fun z ↦ (G₂ ⟨projUp K d z, projUp_apply_mem_range K d z⟩ : K.HilbertChain d))) x =
      (G₂ ⟨projUp K d x, projUp_apply_mem_range K d x⟩ : K.HilbertChain d) := by
  let L₂ := boundaryUp K d
  let G₂ext : K.HilbertChain d → K.HilbertChain d := fun z ↦
    (G₂ ⟨projUp K d z, projUp_apply_mem_range K d z⟩ : K.HilbertChain d)
  have hIndep : IsIndependentOfSubspace
      (LinearMap.ker (ContinuousLinearMap.adjoint L₂).toLinearMap)
      (LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L₂)).toLinearMap) G₂ext := by
    intro v₁ hv₁ v₂ _
    rw [← L₂.orthogonal_range] at hv₁
    have hv₁_zero : projUp K d v₁ = 0 := by
      rw [projUp_def]
      exact (LinearMap.range L₂.toLinearMap).starProjection_apply_eq_zero_iff.mpr hv₁
    refine congrArg (fun v ↦ (G₂ v : K.HilbertChain d)) (Subtype.ext ?_)
    change projUp K d (v₁ + v₂) = projUp K d v₂
    rw [map_add, hv₁_zero, zero_add]
  have hRange : Set.range G₂ext ⊆ (LinearMap.range L₂.toLinearMap : Set (K.HilbertChain d)) := by
    rintro _ ⟨z, rfl⟩; exact (G₂ _).2
  simpa only [upCoupling_apply, L₂, G₂ext] using
    comp_realizedInputMap_comp_adjoint L₂ hIndep hRange x

/-- Explicit Moore–Penrose realization of `tripleDirectSumVectorField K d G₁ G₂` via
`realizedInputMap` on `adjoint (boundaryDown K d)` and `boundaryUp K d`. -/
theorem simplicialCoupling_realizedInputMap_eq_tripleDirectSumVectorField (d : ℕ)
    (G₁ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (G₂ : LinearMap.range (boundaryUp K d).toLinearMap →
      LinearMap.range (boundaryUp K d).toLinearMap) :
    simplicialCoupling K d
        (realizedInputMap (ContinuousLinearMap.adjoint (boundaryDown K d))
          (fun z ↦ (G₁ ⟨projDown K d z, projDown_apply_mem_range K d z⟩ : K.HilbertChain d)))
        (realizedInputMap (boundaryUp K d)
          (fun z ↦ (G₂ ⟨projUp K d z, projUp_apply_mem_range K d z⟩ : K.HilbertChain d))) =
      tripleDirectSumVectorField K d G₁ G₂ := by
  funext x
  rw [simplicialCoupling_apply, tripleDirectSumVectorField_apply,
    downCoupling_realizedInputMap K d G₁ x, upCoupling_realizedInputMap K d G₂ x]

/-- Every triple direct sum vector field `G₁ ⊕ G₂ ⊕ 0_{W_d}` on `K.HilbertChain d` arises as
`simplicialCoupling K d fDown fUp` for suitable coupling maps `fDown` and `fUp`. -/
theorem exists_simplicialCoupling_eq_tripleDirectSumVectorField (d : ℕ)
    (G₁ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (G₂ : LinearMap.range (boundaryUp K d).toLinearMap →
      LinearMap.range (boundaryUp K d).toLinearMap) :
    ∃ (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
      (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)),
      simplicialCoupling K d fDown fUp = tripleDirectSumVectorField K d G₁ G₂ :=
  ⟨_, _, simplicialCoupling_realizedInputMap_eq_tripleDirectSumVectorField K d G₁ G₂⟩

/-- Smooth triple direct sum realization: if `G₁` and `G₂` are `C^m` smooth, then `fDown` and
`fUp` can be chosen `C^m` smooth as well. -/
theorem exists_contDiff_simplicialCoupling_eq_tripleDirectSumVectorField {m : WithTop ℕ∞} (d : ℕ)
    {G₁ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap}
    {G₂ : LinearMap.range (boundaryUp K d).toLinearMap →
      LinearMap.range (boundaryUp K d).toLinearMap}
    (hG₁ : ContDiff ℝ m G₁) (hG₂ : ContDiff ℝ m G₂) :
    ∃ (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
      (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)),
      ContDiff ℝ m fDown ∧ ContDiff ℝ m fUp ∧
        simplicialCoupling K d fDown fUp = tripleDirectSumVectorField K d G₁ G₂ := by
  let U := LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap
  let V := LinearMap.range (boundaryUp K d).toLinearMap
  have hG₁ext : ContDiff ℝ m
      (fun z ↦ (G₁ ⟨projDown K d z, projDown_apply_mem_range K d z⟩ : K.HilbertChain d)) := by
    have heq : (fun z ↦ (G₁ ⟨projDown K d z, projDown_apply_mem_range K d z⟩ :
        K.HilbertChain d)) = fun z ↦ U.subtypeL (G₁ (U.orthogonalProjectionOnto z)) := by
      funext z; refine congrArg Subtype.val (congrArg G₁ (Subtype.ext ?_))
      change projDown K d z = ↑(U.orthogonalProjectionOnto z)
      rw [projDown_def, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [heq]; exact U.subtypeL.contDiff.comp (hG₁.comp U.orthogonalProjectionOnto.contDiff)
  have hG₂ext : ContDiff ℝ m
      (fun z ↦ (G₂ ⟨projUp K d z, projUp_apply_mem_range K d z⟩ : K.HilbertChain d)) := by
    have heq : (fun z ↦ (G₂ ⟨projUp K d z, projUp_apply_mem_range K d z⟩ :
        K.HilbertChain d)) = fun z ↦ V.subtypeL (G₂ (V.orthogonalProjectionOnto z)) := by
      funext z; refine congrArg Subtype.val (congrArg G₂ (Subtype.ext ?_))
      change projUp K d z = ↑(V.orthogonalProjectionOnto z)
      rw [projUp_def, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [heq]; exact V.subtypeL.contDiff.comp (hG₂.comp V.orthogonalProjectionOnto.contDiff)
  exact ⟨_, _, contDiff_realizedInputMap _ hG₁ext, contDiff_realizedInputMap _ hG₂ext,
    simplicialCoupling_realizedInputMap_eq_tripleDirectSumVectorField K d G₁ G₂⟩

end TripleDirectSumRealization

/-! ### 4. `(α, β, n)`-vector fields and linear conjugacy classification -/

section ConjugacyClassification

/-- Two vector fields `F : V → V` and `G : W → W` on real vector spaces are linearly conjugate if
there exists a linear isomorphism `M : V ≃ₗ[ℝ] W` intertwining `F` and `G` (`M ∘ F = G ∘ M`). -/
def AreLinearlyConjugate {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (F : V → V) (G : W → W) : Prop :=
  ∃ M : V ≃ₗ[ℝ] W, ∀ x : V, M (F x) = G (M x)

/-- Definitional unfolding of `AreLinearlyConjugate`. -/
theorem areLinearlyConjugate_def {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (F : V → V) (G : W → W) :
    AreLinearlyConjugate F G ↔ ∃ M : V ≃ₗ[ℝ] W, ∀ x : V, M (F x) = G (M x) := Iff.rfl

/-- Characterization of `AreLinearlyConjugate`. -/
@[simp, grind =] theorem areLinearlyConjugate_iff {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {F : V → V} {G : W → W} :
    AreLinearlyConjugate F G ↔ ∃ M : V ≃ₗ[ℝ] W, ∀ x : V, M (F x) = G (M x) := Iff.rfl

/-- Reflexivity of `AreLinearlyConjugate`. -/
@[refl] theorem AreLinearlyConjugate.refl {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V → V) : AreLinearlyConjugate F F := ⟨LinearEquiv.refl ℝ V, fun _ ↦ rfl⟩

/-- Symmetry of `AreLinearlyConjugate`. -/
@[symm] theorem AreLinearlyConjugate.symm {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {F : V → V} {G : W → W} (h : AreLinearlyConjugate F G) :
    AreLinearlyConjugate G F := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M.symm, fun y ↦ ?_⟩
  have h1 := congrArg M.symm (hM (M.symm y))
  rw [M.apply_symm_apply, M.symm_apply_apply] at h1
  exact h1.symm

/-- Transitivity of `AreLinearlyConjugate`. -/
theorem AreLinearlyConjugate.trans {U V W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {F : U → U} {G : V → V} {H : W → W}
    (hFG : AreLinearlyConjugate F G) (hGH : AreLinearlyConjugate G H) :
    AreLinearlyConjugate F H := by
  obtain ⟨M₁, hM₁⟩ := hFG; obtain ⟨M₂, hM₂⟩ := hGH
  exact ⟨M₁.trans M₂, fun x ↦ by simp [hM₁ x, hM₂ (M₁ x)]⟩

private def finThreeSumEquiv {α β n : ℕ} (hαβ : α + β ≤ n) :
    (Fin α ⊕ Fin β ⊕ Fin (n - α - β)) ≃ Fin n where
  toFun
    | Sum.inl i => ⟨i, by omega⟩
    | Sum.inr (Sum.inl j) => ⟨α + j, by omega⟩
    | Sum.inr (Sum.inr k) => ⟨α + β + k, by omega⟩
  invFun i :=
    if h₁ : (i : ℕ) < α then Sum.inl ⟨i, h₁⟩
    else if h₂ : (i : ℕ) < α + β then Sum.inr (Sum.inl ⟨i - α, by omega⟩)
    else Sum.inr (Sum.inr ⟨i - α - β, by omega⟩)
  left_inv x := by
    rcases x with i | (j | k)
    · simp [i.isLt]
    · have h1 : ¬ (α + (j : ℕ) < α) := by omega
      have h2 : α + (j : ℕ) < α + β := by omega
      simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel_left, Fin.eta]
    · have h1 : ¬ (α + β + (k : ℕ) < α) := by omega
      have h2 : ¬ (α + β + (k : ℕ) < α + β) := by omega
      have h3 : α + β + (k : ℕ) - α - β = k := by omega
      simp only [h1, ↓reduceDIte, h2, h3, Fin.eta]
  right_inv i := by
    by_cases h₁ : (i : ℕ) < α
    · simp [h₁]
    · by_cases h₂ : (i : ℕ) < α + β <;> simp only [h₁, ↓reduceDIte, h₂] <;>
        exact Fin.ext (by dsimp only; omega)

/-- Canonical continuous linear block equivalence between
`ℝ^α × ℝ^β × ℝ^(n - α - β)` and `ℝ^n` splitting `i : Fin n` into `i < α`, `α ≤ i < α + β`, and
`α + β ≤ i`. -/
def finThreeBlockEquiv {α β n : ℕ} (hαβ : α + β ≤ n) :
    (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β) ×
      EuclideanSpace ℝ (Fin (n - α - β))) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun uvw ↦ WithLp.toLp 2 fun i : Fin n ↦
        if h₁ : (i : ℕ) < α then uvw.1 ⟨i, h₁⟩
        else if h₂ : (i : ℕ) < α + β then uvw.2.1 ⟨i - α, by omega⟩
        else uvw.2.2 ⟨i - α - β, by omega⟩
      invFun := fun x ↦
        (WithLp.toLp 2 fun i : Fin α ↦ x ⟨i, by omega⟩,
         WithLp.toLp 2 fun j : Fin β ↦ x ⟨α + j, by omega⟩,
         WithLp.toLp 2 fun k : Fin (n - α - β) ↦ x ⟨α + β + k, by omega⟩)
      map_add' := fun _ _ ↦ by
        ext i; by_cases h₁ : (i : ℕ) < α
        · simp [h₁]
        · by_cases h₂ : (i : ℕ) < α + β <;> simp [h₁, h₂]
      map_smul' := fun _ _ ↦ by
        ext i; by_cases h₁ : (i : ℕ) < α
        · simp [h₁]
        · by_cases h₂ : (i : ℕ) < α + β <;> simp [h₁, h₂]
      left_inv := fun ⟨u, v, w⟩ ↦ by
        refine Prod.ext (by ext i; simp [i.isLt]) (Prod.ext ?_ ?_)
        · ext j
          have h1 : ¬ (α + (j : ℕ) < α) := by omega
          have h2 : α + (j : ℕ) < α + β := by omega
          simp [h1, h2]
        · ext k
          have h1 : ¬ (α + β + (k : ℕ) < α) := by omega
          have h2 : ¬ (α + β + (k : ℕ) < α + β) := by omega
          have h3 : α + β + (k : ℕ) - α - β = k := by omega
          simp [h1, h2, h3]
      right_inv := fun x ↦ by
        ext i; by_cases h₁ : (i : ℕ) < α
        · simp [h₁]
        · by_cases h₂ : (i : ℕ) < α + β
          · have heq : (⟨α + ((i : ℕ) - α), by omega⟩ : Fin n) = i :=
              Fin.ext (by dsimp only; omega)
            simp [h₁, h₂, heq]
          · have heq : (⟨α + β + ((i : ℕ) - α - β), by omega⟩ : Fin n) = i :=
              Fin.ext (by dsimp only; omega)
            simp [h₁, h₂, heq] }

/-- Definitional coordinate characterization of `finThreeBlockEquiv`. -/
theorem finThreeBlockEquiv_def {α β n : ℕ} (hαβ : α + β ≤ n)
    (uvw : EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β) ×
      EuclideanSpace ℝ (Fin (n - α - β))) :
    finThreeBlockEquiv hαβ uvw = WithLp.toLp 2 fun i : Fin n ↦
      if h₁ : (i : ℕ) < α then uvw.1 ⟨i, h₁⟩
      else if h₂ : (i : ℕ) < α + β then uvw.2.1 ⟨i - α, by omega⟩
      else uvw.2.2 ⟨i - α - β, by omega⟩ := by rfl

/-- Coordinate evaluation of `finThreeBlockEquiv`. -/
@[simp, grind =] theorem finThreeBlockEquiv_apply {α β n : ℕ} (hαβ : α + β ≤ n)
    (uvw : EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β) ×
      EuclideanSpace ℝ (Fin (n - α - β))) (i : Fin n) :
    finThreeBlockEquiv hαβ uvw i =
      if h₁ : (i : ℕ) < α then uvw.1 ⟨i, h₁⟩
      else if h₂ : (i : ℕ) < α + β then uvw.2.1 ⟨i - α, by omega⟩
      else uvw.2.2 ⟨i - α - β, by omega⟩ := by rfl

/-- First block coordinate of `(finThreeBlockEquiv hαβ).symm`. -/
@[simp, grind =] theorem finThreeBlockEquiv_symm_fst_apply {α β n : ℕ} (hαβ : α + β ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin α) :
    ((finThreeBlockEquiv hαβ).symm x).1 i = x ⟨i, by omega⟩ := by rfl

/-- Second block coordinate of `(finThreeBlockEquiv hαβ).symm`. -/
@[simp, grind =] theorem finThreeBlockEquiv_symm_snd_fst_apply {α β n : ℕ} (hαβ : α + β ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin β) :
    ((finThreeBlockEquiv hαβ).symm x).2.1 j = x ⟨α + j, by omega⟩ := by rfl

/-- Third block coordinate of `(finThreeBlockEquiv hαβ).symm`. -/
@[simp, grind =] theorem finThreeBlockEquiv_symm_snd_snd_apply {α β n : ℕ} (hαβ : α + β ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin (n - α - β)) :
    ((finThreeBlockEquiv hαβ).symm x).2.2 k = x ⟨α + β + k, by omega⟩ := by rfl

/-- Squared Euclidean norm identity for `finThreeBlockEquiv`. -/
theorem norm_sq_finThreeBlockEquiv {α β n : ℕ} (hαβ : α + β ≤ n)
    (u : EuclideanSpace ℝ (Fin α)) (v : EuclideanSpace ℝ (Fin β))
    (w : EuclideanSpace ℝ (Fin (n - α - β))) :
    ‖finThreeBlockEquiv hαβ (u, v, w)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [← (finThreeSumEquiv hαβ).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [finThreeSumEquiv, i.isLt]
  · congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : ¬ (α + (j : ℕ) < α) := by omega
      have h2 : α + (j : ℕ) < α + β := by omega
      simp [finThreeSumEquiv, h1, h2]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : ¬ (α + β + (k : ℕ) < α) := by omega
      have h2 : ¬ (α + β + (k : ℕ) < α + β) := by omega
      have h3 : α + β + (k : ℕ) - α - β = k := by omega
      simp [finThreeSumEquiv, h1, h2, h3]

/-- Canonical `L²` linear isometric equivalence between the `L²` triple product
`ℝ^α ×₂ ℝ^β ×₂ ℝ^(n - α - β)` and `ℝ^n`. -/
def finThreeBlockIsometryEquiv {α β n : ℕ} (hαβ : α + β ≤ n) :
    WithLp 2 (EuclideanSpace ℝ (Fin α) ×
      WithLp 2 (EuclideanSpace ℝ (Fin β) × EuclideanSpace ℝ (Fin (n - α - β)))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ _).trans
      ((LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) (WithLp.linearEquiv 2 ℝ _)).trans
        (finThreeBlockEquiv hαβ).toLinearEquiv)
  norm_map' uvw := by
    obtain ⟨u, vw⟩ := uvw; obtain ⟨v, w⟩ := vw
    have hsq : ‖finThreeBlockEquiv hαβ (u, v, w)‖ ^ 2 =
        ‖(WithLp.toLp 2 (u, WithLp.toLp 2 (v, w)) :
          WithLp 2 (EuclideanSpace ℝ (Fin α) ×
            WithLp 2 (EuclideanSpace ℝ (Fin β) × EuclideanSpace ℝ (Fin (n - α - β)))))‖ ^ 2 := by
      rw [norm_sq_finThreeBlockEquiv, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2, add_assoc]; rfl
    change ‖finThreeBlockEquiv hαβ (u, v, w)‖ = _
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Underlying linear equivalence of `finThreeBlockIsometryEquiv`. -/
theorem finThreeBlockIsometryEquiv_def {α β n : ℕ} (hαβ : α + β ≤ n) :
    (finThreeBlockIsometryEquiv hαβ).toLinearEquiv =
      (WithLp.linearEquiv 2 ℝ _).trans
        ((LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) (WithLp.linearEquiv 2 ℝ _)).trans
          (finThreeBlockEquiv hαβ).toLinearEquiv) := by rfl

/-- Evaluation of `finThreeBlockIsometryEquiv` in terms of `finThreeBlockEquiv`. -/
@[simp, grind =] theorem finThreeBlockIsometryEquiv_apply {α β n : ℕ} (hαβ : α + β ≤ n)
    (uvw : WithLp 2 (EuclideanSpace ℝ (Fin α) ×
      WithLp 2 (EuclideanSpace ℝ (Fin β) × EuclideanSpace ℝ (Fin (n - α - β))))) :
    finThreeBlockIsometryEquiv hαβ uvw =
      finThreeBlockEquiv hαβ ((WithLp.ofLp uvw).1, WithLp.ofLp (WithLp.ofLp uvw).2) := by rfl

/-- Block vector field `H₁ ⊕ H₂ ⊕ 0` on `EuclideanSpace ℝ (Fin n)` for `α + β ≤ n`. -/
def abnBlockVectorField {α β n : ℕ} (hαβ : α + β ≤ n)
    (H₁ : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin α))
    (H₂ : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let uvw := (finThreeBlockEquiv hαβ).symm x
  finThreeBlockEquiv hαβ (H₁ uvw.1, H₂ uvw.2.1, 0)

/-- Definitional unfolding of `abnBlockVectorField`. -/
theorem abnBlockVectorField_def {α β n : ℕ} (hαβ : α + β ≤ n)
    (H₁ : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin α))
    (H₂ : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β)) :
    abnBlockVectorField hαβ H₁ H₂ = fun x ↦
      finThreeBlockEquiv hαβ
        (H₁ ((finThreeBlockEquiv hαβ).symm x).1,
         H₂ ((finThreeBlockEquiv hαβ).symm x).2.1, 0) := by rfl

/-- Evaluation of `abnBlockVectorField` on `x : EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =] theorem abnBlockVectorField_apply {α β n : ℕ} (hαβ : α + β ≤ n)
    (H₁ : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin α))
    (H₂ : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β))
    (x : EuclideanSpace ℝ (Fin n)) :
    abnBlockVectorField hαβ H₁ H₂ x =
      finThreeBlockEquiv hαβ
        (H₁ ((finThreeBlockEquiv hαβ).symm x).1,
         H₂ ((finThreeBlockEquiv hαβ).symm x).2.1, 0) := by rfl

/-- Action of `abnBlockVectorField` on `finThreeBlockEquiv hαβ (u, v, w)`. -/
@[grind =] theorem abnBlockVectorField_finThreeBlockEquiv {α β n : ℕ} (hαβ : α + β ≤ n)
    (H₁ : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin α))
    (H₂ : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β))
    (u : EuclideanSpace ℝ (Fin α)) (v : EuclideanSpace ℝ (Fin β))
    (w : EuclideanSpace ℝ (Fin (n - α - β))) :
    abnBlockVectorField hαβ H₁ H₂ (finThreeBlockEquiv hαβ (u, v, w)) =
      finThreeBlockEquiv hαβ (H₁ u, H₂ v, 0) := by simp

/-- Smoothness preservation for `abnBlockVectorField`. -/
theorem contDiff_abnBlockVectorField {m : WithTop ℕ∞} {α β n : ℕ} (hαβ : α + β ≤ n)
    {H₁ : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin α)}
    {H₂ : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β)}
    (hH₁ : ContDiff ℝ m H₁) (hH₂ : ContDiff ℝ m H₂) :
    ContDiff ℝ m (abnBlockVectorField hαβ H₁ H₂) := by
  rw [abnBlockVectorField_def]
  refine (finThreeBlockEquiv hαβ).contDiff.comp ?_
  exact (hH₁.comp (contDiff_fst.comp (finThreeBlockEquiv hαβ).symm.contDiff)).prodMk
    ((hH₂.comp (contDiff_fst.comp (contDiff_snd.comp
      (finThreeBlockEquiv hαβ).symm.contDiff))).prodMk contDiff_const)

/-- Predicate that `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is an
`(α, β, n)`-vector field (`α + β ≤ n` and `H = H₁ ⊕ H₂ ⊕ 0`). -/
def IsABNVectorField (α β n : ℕ)
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (hαβ : α + β ≤ n) (H₁ : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin α))
    (H₂ : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β)),
    H = abnBlockVectorField hαβ H₁ H₂

/-- Definitional unfolding of `IsABNVectorField`. -/
theorem isABNVectorField_def (α β n : ℕ)
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsABNVectorField α β n H ↔
      ∃ (hαβ : α + β ≤ n) (H₁ : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin α))
        (H₂ : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β)),
        H = abnBlockVectorField hαβ H₁ H₂ := Iff.rfl

/-- Characterization of `IsABNVectorField`. -/
@[simp, grind =] theorem isABNVectorField_iff {α β n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsABNVectorField α β n H ↔
      ∃ (hαβ : α + β ≤ n) (H₁ : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin α))
        (H₂ : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β)),
        H = abnBlockVectorField hαβ H₁ H₂ := Iff.rfl

/-- Every `abnBlockVectorField hαβ H₁ H₂` satisfies `IsABNVectorField α β n`. -/
theorem isABNVectorField_abnBlockVectorField {α β n : ℕ} (hαβ : α + β ≤ n)
    (H₁ : EuclideanSpace ℝ (Fin α) → EuclideanSpace ℝ (Fin α))
    (H₂ : EuclideanSpace ℝ (Fin β) → EuclideanSpace ℝ (Fin β)) :
    IsABNVectorField α β n (abnBlockVectorField hαβ H₁ H₂) := ⟨hαβ, H₁, H₂, rfl⟩

section SimplicialConjugacy

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Coboundary rank `r_d = \mathrm{dim}(\mathrm{im}\,B_d^*)` in degree `d`. -/
def downRank (d : ℕ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)

/-- Definitional unfolding of `downRank`. -/
theorem downRank_def (d : ℕ) :
    downRank K d = Module.finrank ℝ
      (LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) := by rfl

/-- Boundary rank `r_{d + 1} = \mathrm{dim}(\mathrm{im}\,B_{d + 1})` in degree `d`. -/
def upRank (d : ℕ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (boundaryUp K d).toLinearMap)

/-- Definitional unfolding of `upRank`. -/
theorem upRank_def (d : ℕ) :
    upRank K d = Module.finrank ℝ (LinearMap.range (boundaryUp K d).toLinearMap) := by rfl

/-- Equality of `downRank K d` with `finrank ℝ (range B_d)`. -/
theorem downRank_eq_finrank_range_boundaryDown (d : ℕ) :
    downRank K d = Module.finrank ℝ (LinearMap.range (boundaryDown K d).toLinearMap) := by
  let B := boundaryDown K d
  have hClosed : IsClosed (B.range : Set (K.PrevHilbertChain d)) :=
    Submodule.isClosed_of_finiteDimensional B.range
  have horth : (LinearMap.ker B.toLinearMap)ᗮ =
      LinearMap.range (ContinuousLinearMap.adjoint B).toLinearMap := by
    rw [ContinuousLinearMap.orthogonal_ker,
      (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]
  rw [downRank_def, ← horth]
  exact (B.orthogonalKerEquivRange hClosed).toLinearEquiv.finrank_eq

/-- Consistency relation `downRank K (d + 1) = upRank K d` (`\mathrm{rank}\,B_{d + 1}^* =
\mathrm{rank}\,B_{d + 1}`). -/
@[simp, grind =] theorem downRank_succ (d : ℕ) : downRank K (d + 1) = upRank K d := by
  rw [downRank_eq_finrank_range_boundaryDown, boundaryDown_succ, upRank_def]; rfl

/-- Coboundary rank vanishes in degree `0`. -/
@[simp, grind =] theorem downRank_zero : downRank K 0 = 0 := by
  rw [downRank_def, boundaryDown_zero, map_zero, ContinuousLinearMap.toLinearMap_zero,
    LinearMap.range_zero, finrank_bot]

/-- Boundary rank vanishes when there are no `(d + 1)`-cells. -/
@[simp, grind =] theorem upRank_eq_zero_of_isEmpty (d : ℕ)
    [IsEmpty (K.RealizationCell (d + 1))] : upRank K d = 0 := by
  have hzero : boundaryUp K d = 0 := ContinuousLinearMap.ext fun x ↦ by
    rw [show x = 0 from Subsingleton.elim _ _, map_zero, zero_apply]
  rw [upRank_def, hzero, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot]

/-- Dimension decomposition
`downRank K d + upRank K d + finrank (harmonicSpace K d) = faceCount d`. -/
theorem downRank_add_upRank_add_finrank_harmonicSpace (d : ℕ) :
    downRank K d + upRank K d + Module.finrank ℝ (harmonicSpace K d) = K.faceCount d := by
  let U := LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap
  let V := LinearMap.range (boundaryUp K d).toLinearMap
  have hUV : Disjoint U V := (isOrtho_range_adjoint_boundaryDown_range_boundaryUp K d).disjoint
  have hUVW : Disjoint (U ⊔ V) (harmonicSpace K d) :=
    (Submodule.isOrtho_sup_left.mpr
      ⟨isOrtho_range_adjoint_boundaryDown_harmonicSpace K d,
       isOrtho_range_boundaryUp_harmonicSpace K d⟩).disjoint
  have h1 : Module.finrank ℝ ↥(U ⊔ V) = downRank K d + upRank K d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hUV.eq_bot, finrank_bot, add_zero] at h; exact h
  have h2 : Module.finrank ℝ ↥(U ⊔ V ⊔ harmonicSpace K d) =
      Module.finrank ℝ ↥(U ⊔ V) + Module.finrank ℝ (harmonicSpace K d) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ V) (harmonicSpace K d)
    rw [hUVW.eq_bot, finrank_bot, add_zero] at h; exact h
  have htop : Module.finrank ℝ ↥(U ⊔ V ⊔ harmonicSpace K d) = K.faceCount d := by
    rw [sup_triple_subspaces_eq_top K d, finrank_top, finrank_hilbertChain]
  omega

/-- Betti-number dimension formula `downRank K d + upRank K d + bettiNumber ℝ d = faceCount d`. -/
theorem downRank_add_upRank_add_bettiNumber (d : ℕ) :
    downRank K d + upRank K d + K.bettiNumber ℝ d = K.faceCount d := by
  rw [← K.finrank_harmonicSubspace K.isPositiveSimplicialWeight_unitSimplicialWeight d,
    ← harmonicSpace_eq_harmonicSubspace]
  exact downRank_add_upRank_add_finrank_harmonicSpace K d

/-- Rank bound `downRank K d + upRank K d ≤ K.faceCount d`. -/
theorem downRank_add_upRank_le_faceCount (d : ℕ) :
    downRank K d + upRank K d ≤ K.faceCount d := by
  have h := downRank_add_upRank_add_finrank_harmonicSpace K d; omega

/-- Linear equivalence between the three Hodge subspaces and `K.HilbertChain d`. -/
def tripleDecompositionLinearEquiv (d : ℕ) :
    (↥(LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) ×
      ↥(LinearMap.range (boundaryUp K d).toLinearMap) × ↥(harmonicSpace K d)) ≃ₗ[ℝ]
      K.HilbertChain d where
  toFun uvw := (uvw.1 : K.HilbertChain d) + (uvw.2.1 : K.HilbertChain d) +
    (uvw.2.2 : K.HilbertChain d)
  invFun x := (⟨projDown K d x, projDown_apply_mem_range K d x⟩,
    ⟨projUp K d x, projUp_apply_mem_range K d x⟩,
    ⟨projHarmonic K d x, projHarmonic_apply_mem K d x⟩)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add]
  left_inv := fun ⟨u, v, w⟩ ↦ Prod.ext
    (Subtype.ext (projDown_add_triple K d u v w))
    (Prod.ext (Subtype.ext (projUp_add_triple K d u v w))
      (Subtype.ext (projHarmonic_add_triple K d u v w)))
  right_inv x := by
    have hsum := DFunLike.congr_fun (projDown_add_projUp_add_projHarmonic K d) x
    rwa [add_apply, add_apply, one_apply_eq_self] at hsum

/-- Definitional forward formula for `tripleDecompositionLinearEquiv`. -/
theorem tripleDecompositionLinearEquiv_def (d : ℕ)
    (uvw : ↥(LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) ×
      ↥(LinearMap.range (boundaryUp K d).toLinearMap) × ↥(harmonicSpace K d)) :
    tripleDecompositionLinearEquiv K d uvw =
      (uvw.1 : K.HilbertChain d) + (uvw.2.1 : K.HilbertChain d) +
        (uvw.2.2 : K.HilbertChain d) := by rfl

/-- Forward evaluation of `tripleDecompositionLinearEquiv`. -/
@[simp, grind =] theorem tripleDecompositionLinearEquiv_apply (d : ℕ)
    (uvw : ↥(LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) ×
      ↥(LinearMap.range (boundaryUp K d).toLinearMap) × ↥(harmonicSpace K d)) :
    tripleDecompositionLinearEquiv K d uvw =
      (uvw.1 : K.HilbertChain d) + (uvw.2.1 : K.HilbertChain d) +
        (uvw.2.2 : K.HilbertChain d) := by rfl

/-- Inverse evaluation of `tripleDecompositionLinearEquiv`. -/
@[simp, grind =] theorem tripleDecompositionLinearEquiv_symm_apply (d : ℕ)
    (x : K.HilbertChain d) :
    (tripleDecompositionLinearEquiv K d).symm x =
      (⟨projDown K d x, projDown_apply_mem_range K d x⟩,
       ⟨projUp K d x, projUp_apply_mem_range K d x⟩,
       ⟨projHarmonic K d x, projHarmonic_apply_mem K d x⟩) := by rfl

/-- Membership of `downCoupling K d fDown x` in `range B_d^*`. -/
theorem downCoupling_apply_mem_range (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d) (x : K.HilbertChain d) :
    downCoupling K d fDown x ∈
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap := by
  rw [downCoupling_apply]; exact LinearMap.mem_range_self _ _

/-- Membership of `upCoupling K d fUp x` in `range B_{d + 1}`. -/
theorem upCoupling_apply_mem_range (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) (x : K.HilbertChain d) :
    upCoupling K d fUp x ∈ LinearMap.range (boundaryUp K d).toLinearMap := by
  rw [upCoupling_apply]; exact LinearMap.mem_range_self _ _

/-- Every `simplicialCoupling K d fDown fUp` decomposes along the triple decomposition as
`downCoupling|_{\mathrm{im}\,B_d^*} ⊕ upCoupling|_{\mathrm{im}\,B_{d + 1}} ⊕ 0_{W_d}`. -/
theorem simplicialCoupling_eq_tripleDirectSumVectorField (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    simplicialCoupling K d fDown fUp =
      tripleDirectSumVectorField K d
        (fun u ↦ ⟨downCoupling K d fDown u.1, downCoupling_apply_mem_range K d fDown u.1⟩)
        (fun v ↦ ⟨upCoupling K d fUp v.1, upCoupling_apply_mem_range K d fUp v.1⟩) := by
  funext x
  rw [simplicialCoupling_apply, tripleDirectSumVectorField_apply]
  have hd : downCoupling K d fDown x = downCoupling K d fDown (projDown K d x) := by
    have hp := DFunLike.congr_fun (boundaryDown_comp_projDown K d) x
    simp only [ContinuousLinearMap.comp_apply] at hp
    rw [downCoupling_apply, downCoupling_apply, hp]
  have hu : upCoupling K d fUp x = upCoupling K d fUp (projUp K d x) := by
    have hq := DFunLike.congr_fun (adjoint_boundaryUp_comp_projUp K d) x
    simp only [ContinuousLinearMap.comp_apply] at hq
    rw [upCoupling_apply, upCoupling_apply, hq]
  rw [hd, hu]

private def downSubspaceEquiv (d : ℕ) :
    ↥(LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (downRank K d)) :=
  ((stdOrthonormalBasis ℝ _).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (downRank_def K d).symm))).toLinearEquiv

private def upSubspaceEquiv (d : ℕ) :
    ↥(LinearMap.range (boundaryUp K d).toLinearMap) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (upRank K d)) :=
  ((stdOrthonormalBasis ℝ _).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (upRank_def K d).symm))).toLinearEquiv

private theorem finrank_harmonicSpace_eq_sub (d : ℕ) :
    Module.finrank ℝ (harmonicSpace K d) = K.faceCount d - downRank K d - upRank K d := by
  have h := downRank_add_upRank_add_finrank_harmonicSpace K d; omega

private def harmonicSubspaceEquiv (d : ℕ) :
    ↥(harmonicSpace K d) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (K.faceCount d - downRank K d - upRank K d)) :=
  ((stdOrthonormalBasis ℝ _).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (finrank_harmonicSpace_eq_sub K d)))).toLinearEquiv

private def hodgeBlockLinearEquiv (d : ℕ) :
    K.HilbertChain d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (K.faceCount d)) :=
  (tripleDecompositionLinearEquiv K d).symm.trans
    ((LinearEquiv.prodCongr (downSubspaceEquiv K d)
      (LinearEquiv.prodCongr (upSubspaceEquiv K d) (harmonicSubspaceEquiv K d))).trans
      (finThreeBlockEquiv (downRank_add_upRank_le_faceCount K d)).toLinearEquiv)

private theorem hodgeBlockLinearEquiv_intertwine (d : ℕ)
    (G₁ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap)
    (G₂ : LinearMap.range (boundaryUp K d).toLinearMap →
      LinearMap.range (boundaryUp K d).toLinearMap)
    (H₁ : EuclideanSpace ℝ (Fin (downRank K d)) → EuclideanSpace ℝ (Fin (downRank K d)))
    (H₂ : EuclideanSpace ℝ (Fin (upRank K d)) → EuclideanSpace ℝ (Fin (upRank K d)))
    (hH₁ : ∀ u, downSubspaceEquiv K d (G₁ u) = H₁ (downSubspaceEquiv K d u))
    (hH₂ : ∀ v, upSubspaceEquiv K d (G₂ v) = H₂ (upSubspaceEquiv K d v))
    (x : K.HilbertChain d) :
    hodgeBlockLinearEquiv K d (tripleDirectSumVectorField K d G₁ G₂ x) =
      abnBlockVectorField (downRank_add_upRank_le_faceCount K d) H₁ H₂
        (hodgeBlockLinearEquiv K d x) := by
  let u : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap :=
    ⟨projDown K d x, projDown_apply_mem_range K d x⟩
  let v : LinearMap.range (boundaryUp K d).toLinearMap :=
    ⟨projUp K d x, projUp_apply_mem_range K d x⟩
  have hdecomp : tripleDirectSumVectorField K d G₁ G₂ x =
      tripleDecompositionLinearEquiv K d (G₁ u, G₂ v, 0) := by
    simp [tripleDirectSumVectorField_apply, u, v]
  rw [hdecomp]
  simp only [hodgeBlockLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    tripleDecompositionLinearEquiv_symm_apply, LinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, map_zero, abnBlockVectorField_finThreeBlockEquiv]
  rw [hH₁ u, hH₂ v]

/-- Every simplicial coupling vector field `simplicialCoupling K d fDown fUp` is linearly conjugate
to a `(downRank K d, upRank K d, K.faceCount d)`-vector field on `EuclideanSpace ℝ (Fin n_d)`. -/
theorem simplicialCoupling_linearlyConjugate_abn (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    ∃ H : EuclideanSpace ℝ (Fin (K.faceCount d)) → EuclideanSpace ℝ (Fin (K.faceCount d)),
      IsABNVectorField (downRank K d) (upRank K d) (K.faceCount d) H ∧
        AreLinearlyConjugate (simplicialCoupling K d fDown fUp) H := by
  let G₁ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap :=
    fun u ↦ ⟨downCoupling K d fDown u.1, downCoupling_apply_mem_range K d fDown u.1⟩
  let G₂ : LinearMap.range (boundaryUp K d).toLinearMap →
      LinearMap.range (boundaryUp K d).toLinearMap :=
    fun v ↦ ⟨upCoupling K d fUp v.1, upCoupling_apply_mem_range K d fUp v.1⟩
  let H₁ := fun y ↦ downSubspaceEquiv K d (G₁ ((downSubspaceEquiv K d).symm y))
  let H₂ := fun z ↦ upSubspaceEquiv K d (G₂ ((upSubspaceEquiv K d).symm z))
  refine ⟨abnBlockVectorField (downRank_add_upRank_le_faceCount K d) H₁ H₂,
    isABNVectorField_abnBlockVectorField _ H₁ H₂, hodgeBlockLinearEquiv K d, fun x ↦ ?_⟩
  rw [simplicialCoupling_eq_tripleDirectSumVectorField K d fDown fUp]
  exact hodgeBlockLinearEquiv_intertwine K d G₁ G₂ H₁ H₂
    (fun u ↦ by simp [H₁]) (fun v ↦ by simp [H₂]) x

/-- Conversely, every `(downRank K d, upRank K d, K.faceCount d)`-vector field is linearly
conjugate to `simplicialCoupling K d fDown fUp` for suitable coupling maps `fDown` and `fUp`. -/
theorem abn_linearlyConjugate_simplicialCoupling (d : ℕ)
    {H : EuclideanSpace ℝ (Fin (K.faceCount d)) → EuclideanSpace ℝ (Fin (K.faceCount d))}
    (hH : IsABNVectorField (downRank K d) (upRank K d) (K.faceCount d) H) :
    ∃ (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
      (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)),
      AreLinearlyConjugate H (simplicialCoupling K d fDown fUp) := by
  obtain ⟨hαβ, H₁, H₂, rfl⟩ := hH
  have hhαβ : hαβ = downRank_add_upRank_le_faceCount K d := Subsingleton.elim _ _
  subst hhαβ
  let G₁ := fun u ↦ (downSubspaceEquiv K d).symm (H₁ (downSubspaceEquiv K d u))
  let G₂ := fun v ↦ (upSubspaceEquiv K d).symm (H₂ (upSubspaceEquiv K d v))
  obtain ⟨fDown, fUp, hf⟩ := exists_simplicialCoupling_eq_tripleDirectSumVectorField K d G₁ G₂
  refine ⟨fDown, fUp, ?_⟩
  rw [hf]
  exact AreLinearlyConjugate.symm ⟨hodgeBlockLinearEquiv K d, fun x ↦
    hodgeBlockLinearEquiv_intertwine K d G₁ G₂ H₁ H₂
      (fun u ↦ by simp [G₁]) (fun v ↦ by simp [G₂]) x⟩

/-- Full linear conjugacy classification: a vector field `G` on `K.HilbertChain d` is linearly
conjugate to `simplicialCoupling K d fDown fUp` for some `fDown, fUp` if and only if `G` is
linearly conjugate to a `(downRank K d, upRank K d, K.faceCount d)`-vector field. -/
theorem exists_simplicialCoupling_linearlyConjugate_iff (d : ℕ)
    (G : K.HilbertChain d → K.HilbertChain d) :
    (∃ (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
        (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)),
        AreLinearlyConjugate G (simplicialCoupling K d fDown fUp)) ↔
      ∃ H : EuclideanSpace ℝ (Fin (K.faceCount d)) → EuclideanSpace ℝ (Fin (K.faceCount d)),
        IsABNVectorField (downRank K d) (upRank K d) (K.faceCount d) H ∧
          AreLinearlyConjugate G H := by
  refine ⟨fun ⟨fDown, fUp, hG⟩ ↦ ?_, fun ⟨H, hABN, hGH⟩ ↦ ?_⟩
  · obtain ⟨H, hABN, hSH⟩ := simplicialCoupling_linearlyConjugate_abn K d fDown fUp
    exact ⟨H, hABN, hG.trans hSH⟩
  · obtain ⟨fDown, fUp, hHS⟩ := abn_linearlyConjugate_simplicialCoupling K d hABN
    exact ⟨fDown, fUp, hGH.trans hHS⟩

/-- Coordinate-free direct-sum characterization of the conjugacy class of simplicial coupling
vector fields on `K.HilbertChain d`: `G` is linearly conjugate to
`simplicialCoupling K d fDown fUp` for some `fDown, fUp` if and only if `K.HilbertChain d` splits
into an internal direct sum of subspaces `S₁`, `S₂`, `S₃` of dimensions `downRank K d`,
`upRank K d`, and complementary dimension on which `G` acts as `g₁ ⊕ g₂ ⊕ 0`. -/
theorem exists_simplicialCoupling_linearlyConjugate_iff_subspace_decomp (d : ℕ)
    (G : K.HilbertChain d → K.HilbertChain d) :
    (∃ (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
        (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)),
        AreLinearlyConjugate G (simplicialCoupling K d fDown fUp)) ↔
      ∃ (S₁ S₂ S₃ : Submodule ℝ (K.HilbertChain d)),
        Disjoint S₁ S₂ ∧ Disjoint (S₁ ⊔ S₂) S₃ ∧ S₁ ⊔ S₂ ⊔ S₃ = ⊤ ∧
          Module.finrank ℝ S₁ = downRank K d ∧ Module.finrank ℝ S₂ = upRank K d ∧
          ∃ (g₁ : S₁ → S₁) (g₂ : S₂ → S₂),
            ∀ (s₁ : S₁) (s₂ : S₂) (s₃ : S₃),
              G ((s₁ : K.HilbertChain d) + (s₂ : K.HilbertChain d) + (s₃ : K.HilbertChain d)) =
                (g₁ s₁ : K.HilbertChain d) + (g₂ s₂ : K.HilbertChain d) := by
  let U := LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap
  let V := LinearMap.range (boundaryUp K d).toLinearMap
  refine ⟨?_, ?_⟩
  · rintro ⟨fDown, fUp, M, hM⟩
    let S₁ := U.map M.symm.toLinearMap
    let S₂ := V.map M.symm.toLinearMap
    let S₃ := (harmonicSpace K d).map M.symm.toLinearMap
    have hUV : Disjoint U V := (isOrtho_range_adjoint_boundaryDown_range_boundaryUp K d).disjoint
    have hUVW : Disjoint (U ⊔ V) (harmonicSpace K d) :=
      (Submodule.isOrtho_sup_left.mpr
        ⟨isOrtho_range_adjoint_boundaryDown_harmonicSpace K d,
         isOrtho_range_boundaryUp_harmonicSpace K d⟩).disjoint
    have hS₁S₂ : Disjoint S₁ S₂ := by
      rw [Submodule.disjoint_def]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
      have huv : u = v := M.symm.injective heq.symm
      subst huv; rw [hUV.le_bot ⟨hu, hv⟩, map_zero]
    have hS₁₂S₃ : Disjoint (S₁ ⊔ S₂) S₃ := by
      rw [← Submodule.map_sup, Submodule.disjoint_def]; rintro _ ⟨uv, huv, rfl⟩ ⟨w, hw, heq⟩
      have huvw : uv = w := M.symm.injective heq.symm
      subst huvw; rw [hUVW.le_bot ⟨huv, hw⟩, map_zero]
    have htop : S₁ ⊔ S₂ ⊔ S₃ = ⊤ := by
      rw [← Submodule.map_sup, ← Submodule.map_sup, sup_triple_subspaces_eq_top K d,
        Submodule.map_top]
      exact LinearMap.range_eq_top.mpr M.symm.surjective
    refine ⟨S₁, S₂, S₃, hS₁S₂, hS₁₂S₃, htop, M.symm.finrank_map_eq U, M.symm.finrank_map_eq V,
      fun s₁ ↦ ⟨M.symm (downCoupling K d fDown (M s₁.1)),
        ⟨downCoupling K d fDown (M s₁.1), downCoupling_apply_mem_range K d fDown _, rfl⟩⟩,
      fun s₂ ↦ ⟨M.symm (upCoupling K d fUp (M s₂.1)),
        ⟨upCoupling K d fUp (M s₂.1), upCoupling_apply_mem_range K d fUp _, rfl⟩⟩,
      fun s₁ s₂ s₃ ↦ ?_⟩
    obtain ⟨u, hu, hs₁⟩ := s₁.2; obtain ⟨v, hv, hs₂⟩ := s₂.2; obtain ⟨w, hw, hs₃⟩ := s₃.2
    have hMs₁ : M s₁.1 = u := by rw [← hs₁]; exact M.apply_symm_apply u
    have hMs₂ : M s₂.1 = v := by rw [← hs₂]; exact M.apply_symm_apply v
    have hMs₃ : M s₃.1 = w := by rw [← hs₃]; exact M.apply_symm_apply w
    apply M.injective
    rw [hM, map_add, map_add, map_add, M.apply_symm_apply, M.apply_symm_apply,
      hMs₁, hMs₂, hMs₃, simplicialCoupling_eq_tripleDirectSumVectorField K d fDown fUp]
    exact tripleDirectSumVectorField_add_triple K d
      (fun u' ↦ ⟨downCoupling K d fDown u'.1, downCoupling_apply_mem_range K d fDown _⟩)
      (fun v' ↦ ⟨upCoupling K d fUp v'.1, upCoupling_apply_mem_range K d fUp _⟩)
      ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
  · rintro ⟨S₁, S₂, S₃, hS₁S₂, hS₁₂S₃, htop, hdim₁, hdim₂, g₁, g₂, hG⟩
    have hdim₃ : Module.finrank ℝ S₃ = Module.finrank ℝ (harmonicSpace K d) := by
      have h12 := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
      rw [hS₁S₂.eq_bot, finrank_bot, add_zero] at h12
      have h123 := Submodule.finrank_sup_add_finrank_inf_eq (S₁ ⊔ S₂) S₃
      rw [hS₁₂S₃.eq_bot, finrank_bot, add_zero, htop, finrank_top,
        finrank_hilbertChain] at h123
      have hW := downRank_add_upRank_add_finrank_harmonicSpace K d
      omega
    let e₁ : ↥S₁ ≃ₗ[ℝ] ↥U := LinearEquiv.ofFinrankEq S₁ U hdim₁
    let e₂ : ↥S₂ ≃ₗ[ℝ] ↥V := LinearEquiv.ofFinrankEq S₂ V hdim₂
    let e₃ : ↥S₃ ≃ₗ[ℝ] ↥(harmonicSpace K d) :=
      LinearEquiv.ofFinrankEq S₃ (harmonicSpace K d) hdim₃
    let Lsum : (↥S₁ × ↥S₂ × ↥S₃) →ₗ[ℝ] K.HilbertChain d :=
      { toFun := fun s ↦ (s.1 : K.HilbertChain d) + (s.2.1 : K.HilbertChain d) +
          (s.2.2 : K.HilbertChain d)
        map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
        map_smul' := fun _ _ ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add] }
    have hsurj : Function.Surjective Lsum := fun x ↦ by
      obtain ⟨s₁₂, hs₁₂, s₃, hs₃, rfl⟩ := Submodule.mem_sup.mp
        (htop ▸ Submodule.mem_top (x := x))
      obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Submodule.mem_sup.mp hs₁₂
      exact ⟨(⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, ⟨s₃, hs₃⟩), rfl⟩
    have hfin : Module.finrank ℝ (↥S₁ × ↥S₂ × ↥S₃) = Module.finrank ℝ (K.HilbertChain d) := by
      rw [Module.finrank_prod, Module.finrank_prod, hdim₁, hdim₂, hdim₃,
        finrank_hilbertChain, ← downRank_add_upRank_add_finrank_harmonicSpace K d, add_assoc]
    let eS : (↥S₁ × ↥S₂ × ↥S₃) ≃ₗ[ℝ] K.HilbertChain d :=
      LinearEquiv.ofBijective Lsum
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
    let M : K.HilbertChain d ≃ₗ[ℝ] K.HilbertChain d :=
      eS.symm.trans ((LinearEquiv.prodCongr e₁ (LinearEquiv.prodCongr e₂ e₃)).trans
        (tripleDecompositionLinearEquiv K d))
    let G₁ : ↥U → ↥U := fun u ↦ e₁ (g₁ (e₁.symm u))
    let G₂ : ↥V → ↥V := fun v ↦ e₂ (g₂ (e₂.symm v))
    obtain ⟨fDown, fUp, hf⟩ := exists_simplicialCoupling_eq_tripleDirectSumVectorField K d G₁ G₂
    refine ⟨fDown, fUp, M, fun x ↦ ?_⟩
    obtain ⟨⟨s₁, s₂, s₃⟩, rfl⟩ := eS.surjective x
    have hGx : G (eS (s₁, s₂, s₃)) = eS (g₁ s₁, g₂ s₂, 0) := by
      change G ((s₁ : K.HilbertChain d) + s₂ + s₃) = (g₁ s₁ : K.HilbertChain d) + g₂ s₂ + 0
      rw [add_zero, hG s₁ s₂ s₃]
    rw [hGx, hf]
    simp only [M, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply, map_zero]
    rw [tripleDecompositionLinearEquiv_apply, tripleDecompositionLinearEquiv_apply,
      tripleDirectSumVectorField_add_triple]
    simp [G₁, G₂]

/-! ### 5. Special cases of a single coupling term: top-dimensional and vertex flows -/

/-- When there are no `(D + 1)`-cells, the harmonic subspace equals `ker B_D`, reducing the
triple decomposition to the two-term decomposition `range B_D^* ⊕ ker B_D`. -/
theorem harmonicSpace_eq_ker_boundaryDown_of_isEmpty (D : ℕ)
    [IsEmpty (K.RealizationCell (D + 1))] :
    harmonicSpace K D = LinearMap.ker (boundaryDown K D).toLinearMap := by
  have hzero : boundaryUp K D = 0 := ContinuousLinearMap.ext fun x ↦ by
    rw [show x = 0 from Subsingleton.elim _ _, map_zero, zero_apply]
  rw [harmonicSpace_def, hzero, map_zero, ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero,
    inf_top_eq]

/-- Top-dimensional linear conjugacy classification (`IsEmpty (K.RealizationCell (D + 1))`):
vector fields linearly conjugate to `downCoupling K D fDown` are precisely those linearly
conjugate to `(downRank K D, 0, K.faceCount D)`-vector fields. -/
theorem exists_downCoupling_linearlyConjugate_iff_of_isEmpty (D : ℕ)
    [IsEmpty (K.RealizationCell (D + 1))] (G : K.HilbertChain D → K.HilbertChain D) :
    (∃ fDown : K.PrevHilbertChain D → K.PrevHilbertChain D,
        AreLinearlyConjugate G (downCoupling K D fDown)) ↔
      ∃ H : EuclideanSpace ℝ (Fin (K.faceCount D)) → EuclideanSpace ℝ (Fin (K.faceCount D)),
        IsABNVectorField (downRank K D) 0 (K.faceCount D) H ∧ AreLinearlyConjugate G H := by
  have h := exists_simplicialCoupling_linearlyConjugate_iff K D G
  rw [upRank_eq_zero_of_isEmpty K D] at h
  rw [← h]
  refine ⟨fun ⟨fDown, hG⟩ ↦ ⟨fDown, 0, ?_⟩, fun ⟨fDown, fUp, hG⟩ ↦ ⟨fDown, ?_⟩⟩
  · rwa [simplicialCoupling_eq_downCoupling_of_isEmpty K D fDown 0]
  · rwa [simplicialCoupling_eq_downCoupling_of_isEmpty K D fDown fUp] at hG

/-- In degree `0`, the harmonic subspace equals `ker B_1^*`, reducing the triple decomposition to
`range B_1 ⊕ ker B_1^*`. -/
theorem harmonicSpace_zero :
    harmonicSpace K 0 =
      LinearMap.ker (ContinuousLinearMap.adjoint (boundaryUp K 0)).toLinearMap := by
  rw [harmonicSpace_def, boundaryDown_zero, ContinuousLinearMap.toLinearMap_zero,
    LinearMap.ker_zero, top_inf_eq]

/-- In degree `0`, `simplicialCoupling K 0 fDown fUp` reduces to `upCoupling K 0 fUp`. -/
@[simp, grind =] theorem simplicialCoupling_zero
    (fDown : K.PrevHilbertChain 0 → K.PrevHilbertChain 0)
    (fUp : K.HilbertChain 1 → K.HilbertChain 1) :
    simplicialCoupling K 0 fDown fUp = upCoupling K 0 fUp := by
  funext x; rw [simplicialCoupling_apply, downCoupling_zero, Pi.zero_apply, zero_add]

/-- Vertex-level (`d = 0`) linear conjugacy classification: vector fields linearly conjugate to
`upCoupling K 0 fUp` are precisely those linearly conjugate to
`(0, upRank K 0, K.faceCount 0)`-vector fields. -/
theorem exists_upCoupling_zero_linearlyConjugate_iff
    (G : K.HilbertChain 0 → K.HilbertChain 0) :
    (∃ fUp : K.HilbertChain 1 → K.HilbertChain 1,
        AreLinearlyConjugate G (upCoupling K 0 fUp)) ↔
      ∃ H : EuclideanSpace ℝ (Fin (K.faceCount 0)) → EuclideanSpace ℝ (Fin (K.faceCount 0)),
        IsABNVectorField 0 (upRank K 0) (K.faceCount 0) H ∧ AreLinearlyConjugate G H := by
  have h := exists_simplicialCoupling_linearlyConjugate_iff K 0 G
  rw [downRank_zero K] at h
  rw [← h]
  refine ⟨fun ⟨fUp, hG⟩ ↦ ⟨0, fUp, ?_⟩, fun ⟨fDown, fUp, hG⟩ ↦ ⟨fUp, ?_⟩⟩
  · rwa [simplicialCoupling_zero]
  · rwa [simplicialCoupling_zero] at hG

end SimplicialConjugacy

end ConjugacyClassification

end Papers.arxiv_2204_08350
