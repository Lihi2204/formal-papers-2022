module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Polverino, Paolo Santonastaso, John
   Sheekey, Ferdinando Zullo, "Divisible Linear Rank Metric Codes", arXiv:2211.08180,
   https://arxiv.org/abs/2211.08180, DOI: https://doi.org/10.1109/tit.2023.3241780. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Papers.arxiv_2211_08180.Defs
public import Papers.arxiv_2211_08180.ModelsAndSystems
public import Papers.arxiv_2211_08180.VectorIsometries
public import TauCeti.InformationTheory.Coding.Matrix

import PaperLib.LinearAlgebra.LinearSet.Basic
import PaperLib.LinearAlgebra.LinearSet.MinimumSize
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Divisible Linear Rank Metric Codes: Non-Square Preliminaries

Formalizes the structural preliminaries of Subsection 4.2 (Non-square case) of Olga Polverino,
Paolo Santonastaso, John Sheekey, and Ferdinando Zullo, *"Divisible Linear Rank Metric Codes"*,
`arXiv:2211.08180` (IEEE Trans. Inform. Theory, 2023):

1. **Multivariate linearized polynomial codes** (`((ι → E) →ₗ[F] E)`): `mvLinPolyRank`,
   `existsUnique_mvQLinearized_repr`, `IsDivisibleMvLinPolyCode`, `mvPrecompEquiv`, and
   `AreEquivMvLinPolyCodes` (Remark 4.9 bridge to `GL(m, F) × GL(ℓ * m, F)`).
2. **Proposition 4.5**: `mvEvalBasisEquiv`,
   `vectorRankWeight_mvEvalBasisEquiv`, `isGeneratorMatrix_mvEvalBasisEquiv`.
3. **Lemma 4.6**: `finrank_inf_pos_of_add_gt`,
   `exists_submodule_disjoint_of_mul_le`.
4. **Theorem 4.7**:
   `exists_linearIndependent_subfamily_disjoint_kernel`.
5. **Remark 4.8 & Corollary 4.10**: `iInf_ker_eq_bot_iff_isNondegenerateVectorCode`,
   `mvLinPoly_canonical_form_le`, and `mvLinPoly_canonical_form`.

## Source correspondence (`main.tex`, Subsection 4.2)

* Multivariate `q`-polynomial space & Remark 4.9: `mvLinPolyRank`,
  `existsUnique_mvQLinearized_repr`, `IsDivisibleMvLinPolyCode`, `mvPrecompEquiv`,
  `AreEquivMvLinPolyCodes`, `areEquivMvLinPolyCodes_iff_areEquivMatrixCodes_linear`.
* Proposition `\label{prop:ev}`: `mvEvalBasisEquiv`, `vectorRankWeight_mvEvalBasisEquiv`,
  `isGeneratorMatrix_mvEvalBasisEquiv`.
* Lemma `\label{lem:blockset}`: `finrank_inf_pos_of_add_gt`,
  `exists_submodule_disjoint_of_mul_le`.
* Theorem `\label{th:disjointkernel}`: `exists_linearIndependent_subfamily_disjoint_kernel`.
* Remark 4.8 & Corollary 4.10: `iInf_ker_eq_bot_iff_isNondegenerateVectorCode`,
  `mvLinPoly_canonical_form_le`, `mvLinPoly_canonical_form`.
-/

public section

namespace Papers.arxiv_2211_08180

open scoped Matrix

/-! ### 1. Multivariate Linearized Polynomial Codes and Equivalence -/

section MultivariateLinPoly

/-- Rank `rk(f) = dim_F(Im(f))` of a multivariate `F`-linear map `f : (ι → E) →ₗ[F] E`. -/
noncomputable def mvLinPolyRank {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (f : (ι → E) →ₗ[F] E) : ℕ :=
  Module.finrank F (LinearMap.range f)

theorem mvLinPolyRank_def {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (f : (ι → E) →ₗ[F] E) : mvLinPolyRank f = Module.finrank F (LinearMap.range f) := by rfl

@[simp, grind =]
theorem mvLinPolyRank_apply {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (f : (ι → E) →ₗ[F] E) : mvLinPolyRank f = Module.finrank F (LinearMap.range f) := by rfl

/-- Rank–nullity identity `mvLinPolyRank f + dim_F(ker f) = |ι| * [E : F]`. -/
theorem mvLinPolyRank_add_finrank_ker {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [FiniteDimensional F E] (f : (ι → E) →ₗ[F] E) :
    mvLinPolyRank f + Module.finrank F (LinearMap.ker f) =
      Fintype.card ι * Module.finrank F E := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← mvLinPolyRank_def] at h

/-- Unique representation of every `f : (Fin ℓ → E) →ₗ[F] E` by a tuple of `q`-linearized
polynomials `(Polynomial.qLinearizedMap E |F| (g i))` with `deg (g i) < [E : F]`. -/
theorem existsUnique_mvQLinearized_repr {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {ℓ : ℕ} (f : (Fin ℓ → E) →ₗ[F] E) :
    ∃! g : Fin ℓ → Polynomial E,
      (∀ i : Fin ℓ, (g i).degree < Module.finrank F E) ∧
      ∀ x : Fin ℓ → E,
        f x = ∑ i : Fin ℓ, (Polynomial.qLinearizedMap E (Nat.card F) (g i)).eval (x i) := by
  classical
  let _ : Finite E := Module.finite_of_finite F
  let slice : Fin ℓ → (E →ₗ[F] E) := fun i ↦ f.comp (LinearMap.single F (fun _ ↦ E) i)
  have hslice : ∀ i : Fin ℓ, ∃! p : Polynomial E,
      p.degree < Module.finrank F E ∧
      ∀ y : E, slice i y = (Polynomial.qLinearizedMap E (Nat.card F) p).eval y :=
    fun i ↦ LinearMap.existsUnique_qLinearizedMap_eval_eq (slice i)
  let g₀ : Fin ℓ → Polynomial E := fun i ↦ Classical.choose (hslice i)
  have hg₀_spec : ∀ i : Fin ℓ, (g₀ i).degree < Module.finrank F E ∧
      ∀ y : E, slice i y = (Polynomial.qLinearizedMap E (Nat.card F) (g₀ i)).eval y :=
    fun i ↦ (Classical.choose_spec (hslice i)).1
  refine ⟨g₀, ⟨fun i ↦ (hg₀_spec i).1, fun x ↦ ?_⟩, fun g ⟨hdeg, heval⟩ ↦ ?_⟩
  · have hx : x = ∑ i : Fin ℓ, Pi.single i (x i) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hg₀_spec i).2 (x i)
  · ext1 i
    refine (Classical.choose_spec (hslice i)).2 (g i) ⟨hdeg i, fun y ↦ ?_⟩
    change f (Pi.single i y) = _
    rw [heval (Pi.single i y), Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji, Polynomial.eval_zero_qLinearizedMap Finite.one_lt_card]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A multivariate linearized polynomial code `C : Submodule F ((ι → E) →ₗ[F] E)` is `e`-divisible
if `e ∣ mvLinPolyRank f` for every `f ∈ C`. -/
def IsDivisibleMvLinPolyCode {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (e : ℕ) (C : Submodule F ((ι → E) →ₗ[F] E)) : Prop :=
  ∀ f ∈ C, e ∣ mvLinPolyRank f

theorem isDivisibleMvLinPolyCode_def {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (e : ℕ) (C : Submodule F ((ι → E) →ₗ[F] E)) :
    IsDivisibleMvLinPolyCode e C = ∀ f ∈ C, e ∣ mvLinPolyRank f := by rfl

@[simp, grind =]
theorem isDivisibleMvLinPolyCode_iff {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {e : ℕ} {C : Submodule F ((ι → E) →ₗ[F] E)} :
    IsDivisibleMvLinPolyCode e C ↔ ∀ f ∈ C, e ∣ mvLinPolyRank f := by rfl

/-- `E`-linear equivalence on `(ι → E) →ₗ[F] E` induced by precomposing with `φ.symm.toLinearMap`
for an invertible `F`-linear map `φ : (ι → E) ≃ₗ[F] (ι → E)`. -/
def mvPrecompEquiv {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (φ : (ι → E) ≃ₗ[F] (ι → E)) : ((ι → E) →ₗ[F] E) ≃ₗ[E] ((ι → E) →ₗ[F] E) where
  toFun f := f.comp φ.symm.toLinearMap
  invFun f := f.comp φ.toLinearMap
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

theorem mvPrecompEquiv_def {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (φ : (ι → E) ≃ₗ[F] (ι → E)) (f : (ι → E) →ₗ[F] E) :
    mvPrecompEquiv φ f = f.comp φ.symm.toLinearMap := by rfl

@[simp, grind =]
theorem mvPrecompEquiv_apply {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (φ : (ι → E) ≃ₗ[F] (ι → E)) (f : (ι → E) →ₗ[F] E) :
    mvPrecompEquiv φ f = f.comp φ.symm.toLinearMap := by rfl

@[simp, grind =]
theorem mvPrecompEquiv_symm_apply {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (φ : (ι → E) ≃ₗ[F] (ι → E)) (f : (ι → E) →ₗ[F] E) :
    (mvPrecompEquiv φ).symm f = f.comp φ.toLinearMap := by rfl

/-- Linear equivalence of multivariate linearized polynomial codes (`main.tex:649-654`,
Remark 4.9): `C₁` and `C₂` in `(ι → E) →ₗ[F] E` are linearly equivalent if there exist
`g : E ≃ₗ[F] E` and `φ : (ι → E) ≃ₗ[F] (ι → E)` such that `C₁ = {g ∘ f ∘ φ | f ∈ C₂}`. -/
def AreEquivMvLinPolyCodes {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C₁ C₂ : Submodule F ((ι → E) →ₗ[F] E)) : Prop :=
  ∃ (g : E ≃ₗ[F] E) (φ : (ι → E) ≃ₗ[F] (ι → E)),
    (C₁ : Set ((ι → E) →ₗ[F] E)) =
      (fun f : (ι → E) →ₗ[F] E ↦ g.toLinearMap.comp (f.comp φ.toLinearMap)) ''
        (C₂ : Set ((ι → E) →ₗ[F] E))

theorem areEquivMvLinPolyCodes_def {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C₁ C₂ : Submodule F ((ι → E) →ₗ[F] E)) :
    AreEquivMvLinPolyCodes C₁ C₂ =
      ∃ (g : E ≃ₗ[F] E) (φ : (ι → E) ≃ₗ[F] (ι → E)),
        (C₁ : Set ((ι → E) →ₗ[F] E)) =
          (fun f : (ι → E) →ₗ[F] E ↦ g.toLinearMap.comp (f.comp φ.toLinearMap)) ''
            (C₂ : Set ((ι → E) →ₗ[F] E)) := by rfl

@[simp, grind =]
theorem areEquivMvLinPolyCodes_iff {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {C₁ C₂ : Submodule F ((ι → E) →ₗ[F] E)} :
    AreEquivMvLinPolyCodes C₁ C₂ ↔
      ∃ (g : E ≃ₗ[F] E) (φ : (ι → E) ≃ₗ[F] (ι → E)),
        (C₁ : Set ((ι → E) →ₗ[F] E)) =
          (fun f : (ι → E) →ₗ[F] E ↦ g.toLinearMap.comp (f.comp φ.toLinearMap)) ''
            (C₂ : Set ((ι → E) →ₗ[F] E)) := by rfl

theorem areEquivMvLinPolyCodes_refl {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (C : Submodule F ((ι → E) →ₗ[F] E)) : AreEquivMvLinPolyCodes C C :=
  ⟨LinearEquiv.refl F E, LinearEquiv.refl F (ι → E), by ext f; simp⟩

theorem areEquivMvLinPolyCodes_symm {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {C₁ C₂ : Submodule F ((ι → E) →ₗ[F] E)} (h : AreEquivMvLinPolyCodes C₁ C₂) :
    AreEquivMvLinPolyCodes C₂ C₁ := by
  obtain ⟨g, φ, hC₁⟩ := areEquivMvLinPolyCodes_iff.mp h
  refine ⟨g.symm, φ.symm, ?_⟩
  rw [hC₁, Set.image_image]; ext f; simp only [Set.mem_image, SetLike.mem_coe]
  have hid : ∀ f₀ : (ι → E) →ₗ[F] E, g.symm.toLinearMap.comp
      ((g.toLinearMap.comp (f₀.comp φ.toLinearMap)).comp φ.symm.toLinearMap) = f₀ :=
    fun f₀ ↦ by ext x; simp
  exact ⟨fun hf ↦ ⟨f, hf, hid f⟩, fun ⟨f₀, hf₀, heq⟩ ↦ heq ▸ (hid f₀).symm ▸ hf₀⟩

theorem areEquivMvLinPolyCodes_trans {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {C₁ C₂ C₃ : Submodule F ((ι → E) →ₗ[F] E)}
    (h₁₂ : AreEquivMvLinPolyCodes C₁ C₂) (h₂₃ : AreEquivMvLinPolyCodes C₂ C₃) :
    AreEquivMvLinPolyCodes C₁ C₃ := by
  obtain ⟨g₁, φ₁, hC₁⟩ := areEquivMvLinPolyCodes_iff.mp h₁₂
  obtain ⟨g₂, φ₂, hC₂⟩ := areEquivMvLinPolyCodes_iff.mp h₂₃
  refine ⟨g₂.trans g₁, φ₁.trans φ₂, ?_⟩
  rw [hC₁, hC₂, Set.image_image]
  exact Set.image_congr' fun f ↦ by ext x; simp

/-- Setoid of linear equivalence on multivariate linearized polynomial codes. -/
def areEquivMvLinPolyCodesSetoid {F E ι : Type*} [Field F] [Field E] [Algebra F E] :
    Setoid (Submodule F ((ι → E) →ₗ[F] E)) where
  r := AreEquivMvLinPolyCodes
  iseqv := ⟨areEquivMvLinPolyCodes_refl, areEquivMvLinPolyCodes_symm,
    areEquivMvLinPolyCodes_trans⟩

/-- Pre- and post-composition by `F`-linear equivalences preserves `mvLinPolyRank`. -/
theorem mvLinPolyRank_comp_equiv {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (g : E ≃ₗ[F] E) (φ : (ι → E) ≃ₗ[F] (ι → E)) (f : (ι → E) →ₗ[F] E) :
    mvLinPolyRank (g.toLinearMap.comp (f.comp φ.toLinearMap)) = mvLinPolyRank f := by
  rw [mvLinPolyRank_apply, mvLinPolyRank_apply, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]

/-- Equivalent multivariate linearized polynomial codes have identical `e`-divisibility. -/
theorem AreEquivMvLinPolyCodes.isDivisibleMvLinPolyCode_iff {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] {e : ℕ} {C₁ C₂ : Submodule F ((ι → E) →ₗ[F] E)}
    (heq : AreEquivMvLinPolyCodes C₁ C₂) :
    IsDivisibleMvLinPolyCode e C₁ ↔ IsDivisibleMvLinPolyCode e C₂ := by
  obtain ⟨g, φ, hC₁⟩ := areEquivMvLinPolyCodes_iff.mp heq
  refine ⟨fun hdiv f hf ↦ ?_, fun hdiv f₁ hf₁ ↦ ?_⟩
  · have hmem : g.toLinearMap.comp (f.comp φ.toLinearMap) ∈ (C₁ : Set ((ι → E) →ₗ[F] E)) := by
      rw [hC₁]; exact ⟨f, hf, rfl⟩
    rw [← mvLinPolyRank_comp_equiv g φ f]; exact hdiv _ hmem
  · have hmem : f₁ ∈ (C₁ : Set ((ι → E) →ₗ[F] E)) := hf₁
    rw [hC₁] at hmem; obtain ⟨f, hf, rfl⟩ := hmem
    rw [mvLinPolyRank_comp_equiv g φ f]; exact hdiv f hf

end MultivariateLinPoly

/-! ### 2. Proposition 4.5 and Remark 4.9 -/

section EvaluationAndRemark49

/-- **Proposition 4.5 evaluation map `ev_B`** (`\label{prop:ev}`, `main.tex:551-569`): given an
`F`-basis `b : Module.Basis μ F (ι → E)`, `mvEvalBasisEquiv b : ((ι → E) →ₗ[F] E) ≃ₗ[E] (μ → E)`
sends `f` to `fun j ↦ f (b j)`. -/
noncomputable def mvEvalBasisEquiv {F E ι μ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype μ] (b : Module.Basis μ F (ι → E)) : ((ι → E) →ₗ[F] E) ≃ₗ[E] (μ → E) where
  toFun f j := f (b j)
  invFun v := b.constr F v
  left_inv f := b.ext fun j ↦ by classical simp
  right_inv v := funext fun j ↦ by classical simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem mvEvalBasisEquiv_apply {F E ι μ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype μ] (b : Module.Basis μ F (ι → E)) (f : (ι → E) →ₗ[F] E) (j : μ) :
    mvEvalBasisEquiv b f j = f (b j) := by rfl

/-- **`ev_B` preserves rank** (`\label{prop:ev}`, `main.tex:561`):
`RankMetric.vectorRankWeight F (mvEvalBasisEquiv b f) = mvLinPolyRank f`. -/
theorem vectorRankWeight_mvEvalBasisEquiv {F E ι μ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype μ] (b : Module.Basis μ F (ι → E)) (f : (ι → E) →ₗ[F] E) :
    RankMetric.vectorRankWeight F (mvEvalBasisEquiv b f) = mvLinPolyRank f := by
  rw [RankMetric.vectorRankWeight_def, mvLinPolyRank_apply]
  have hrange : LinearMap.range f = Submodule.span F (Set.range (mvEvalBasisEquiv b f)) := by
    rw [← Submodule.map_top f, ← b.span_eq, Submodule.map_span]
    congr 1; ext y; simp
  rw [hrange]

/-- **Generator matrix of `ev_B(C)`** (`\label{prop:ev}`, `main.tex:562-569`): if
`C = Submodule.span E (Set.range f)`, then `Matrix.of fun r j ↦ f r (b j)` is a generator matrix
of `C.map (mvEvalBasisEquiv b).toLinearMap`. -/
theorem isGeneratorMatrix_mvEvalBasisEquiv {F E ι μ ρ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype μ] [Fintype ρ] (b : Module.Basis μ F (ι → E)) (f : ρ → ((ι → E) →ₗ[F] E)) :
    let C : Submodule E ((ι → E) →ₗ[F] E) := Submodule.span E (Set.range f)
    let G : Matrix ρ μ E := Matrix.of fun r j ↦ f r (b j)
    TauCeti.LinearCode.IsGeneratorMatrix (C.map (mvEvalBasisEquiv b).toLinearMap) G := by
  intro C G
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
  dsimp only [C]
  rw [Submodule.map_span]
  congr 1; ext v; simp [G, funext_iff]

/-- Coordinate matrix agreement `(Γ_q ∘ ev_B)(f) = toMatrix bμ bE f`. -/
theorem basisCoordMatrix_mvEvalBasisEquiv {F E ι m μ : Type*} [Field F] [Field E] [Algebra F E]
    [Finite m] [Fintype μ] [DecidableEq μ]
    (bE : Module.Basis m F E) (bμ : Module.Basis μ F (ι → E)) (f : (ι → E) →ₗ[F] E) :
    RankMetric.basisCoordMatrix bE (mvEvalBasisEquiv bμ f) = LinearMap.toMatrix bμ bE f := by
  ext r j; rw [LinearMap.toMatrix_apply]; rfl

private noncomputable def glOfLinearEquiv {F V κ : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ F V) (e : V ≃ₗ[F] V) :
    Matrix.GeneralLinearGroup κ F :=
  let T := LinearMap.toMatrixAlgEquiv b
  ⟨T e.toLinearMap, T e.symm.toLinearMap,
    by rw [← map_mul, show e.toLinearMap * e.symm.toLinearMap = 1 from by ext x; simp, map_one],
    by rw [← map_mul, show e.symm.toLinearMap * e.toLinearMap = 1 from by ext x; simp, map_one]⟩

private noncomputable def linearEquivOfGL {F V κ : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ F V) (X : Matrix.GeneralLinearGroup κ F) :
    V ≃ₗ[F] V :=
  let T := LinearMap.toMatrixAlgEquiv b
  let f : Module.End F V := T.symm X.1
  let g : Module.End F V := T.symm (X⁻¹).1
  { toFun := f, invFun := g, map_add' := f.map_add, map_smul' := f.map_smul,
    left_inv := fun x ↦ congrArg (fun u : Module.End F V ↦ u x)
      (by rw [← map_mul, Units.inv_mul, map_one] : g * f = 1),
    right_inv := fun x ↦ congrArg (fun u : Module.End F V ↦ u x)
      (by rw [← map_mul, Units.mul_inv, map_one] : f * g = 1) }

/-- **Remark 4.9** (`main.tex:649-654`): linear equivalence `AreEquivMvLinPolyCodes` on
`((ι → E) →ₗ[F] E)` corresponds via `LinearMap.toMatrix bμ bE` (equivalently
`Γ_q ∘ ev_B`) to linear matrix-code equivalence under `GL(m, F) × GL(μ, F)`. -/
theorem areEquivMvLinPolyCodes_iff_areEquivMatrixCodes_linear {F E ι m μ : Type*} [Field F]
    [Field E] [Algebra F E] [Fintype m] [DecidableEq m] [Fintype μ] [DecidableEq μ]
    (bE : Module.Basis m F E) (bμ : Module.Basis μ F (ι → E))
    (C₁ C₂ : Submodule F ((ι → E) →ₗ[F] E)) :
    let toMat : ((ι → E) →ₗ[F] E) ≃ₗ[F] Matrix m μ F := LinearMap.toMatrix bμ bE
    AreEquivMvLinPolyCodes C₁ C₂ ↔
      ∃ (X : Matrix.GeneralLinearGroup m F) (Y : Matrix.GeneralLinearGroup μ F),
        ((C₁.map toMat.toLinearMap : Submodule F (Matrix m μ F)) : Set (Matrix m μ F)) =
          (fun A : Matrix m μ F ↦ X.1 * A * Y.1) ''
            ((C₂.map toMat.toLinearMap : Submodule F (Matrix m μ F)) : Set (Matrix m μ F)) := by
  intro toMat
  rw [areEquivMvLinPolyCodes_iff]
  let toMatE := LinearMap.toMatrixAlgEquiv bE
  let toMatμ := LinearMap.toMatrixAlgEquiv bμ
  have hcomp_mat : ∀ (g : E →ₗ[F] E) (f : (ι → E) →ₗ[F] E) (φ : (ι → E) →ₗ[F] (ι → E)),
      toMat (g.comp (f.comp φ)) = toMatE g * toMat f * toMatμ φ := fun g f φ ↦ by
    change LinearMap.toMatrix bμ bE (g.comp (f.comp φ)) =
      LinearMap.toMatrix bE bE g * LinearMap.toMatrix bμ bE f * LinearMap.toMatrix bμ bμ φ
    rw [LinearMap.toMatrix_comp bμ bE bE g (f.comp φ), LinearMap.toMatrix_comp bμ bμ bE f φ,
      Matrix.mul_assoc]
  constructor
  · rintro ⟨g, φ, hC₁⟩
    refine ⟨glOfLinearEquiv bE g, glOfLinearEquiv bμ φ, ?_⟩
    ext A; simp only [SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe, Set.mem_image]
    constructor
    · rintro ⟨f₁, hf₁, rfl⟩
      have hf₁' : f₁ ∈ (C₁ : Set ((ι → E) →ₗ[F] E)) := hf₁
      rw [hC₁] at hf₁'; obtain ⟨f₂, hf₂, rfl⟩ := hf₁'
      exact ⟨toMat f₂, ⟨f₂, hf₂, rfl⟩, (hcomp_mat g.toLinearMap f₂ φ.toLinearMap).symm⟩
    · rintro ⟨_, ⟨f₂, hf₂, rfl⟩, rfl⟩
      refine ⟨g.toLinearMap.comp (f₂.comp φ.toLinearMap), ?_,
        hcomp_mat g.toLinearMap f₂ φ.toLinearMap⟩
      change g.toLinearMap.comp (f₂.comp φ.toLinearMap) ∈ (C₁ : Set ((ι → E) →ₗ[F] E))
      rw [hC₁]; exact ⟨f₂, hf₂, rfl⟩
  · rintro ⟨X, Y, hmat⟩
    let g := linearEquivOfGL bE X; let φ := linearEquivOfGL bμ Y
    have hg0 : toMatE g.toLinearMap = X.1 := toMatE.apply_symm_apply X.1
    have hφ0 : toMatμ φ.toLinearMap = Y.1 := toMatμ.apply_symm_apply Y.1
    refine ⟨g, φ, ?_⟩; ext f₁; simp only [SetLike.mem_coe, Set.mem_image]
    constructor
    · intro hf₁
      have hm : toMat f₁ ∈ ((C₁.map toMat.toLinearMap : Submodule F (Matrix m μ F)) :
          Set (Matrix m μ F)) := ⟨f₁, hf₁, rfl⟩
      rw [hmat] at hm; obtain ⟨_, ⟨f₂, hf₂, rfl⟩, hA⟩ := hm
      exact ⟨f₂, hf₂, toMat.injective (by rw [hcomp_mat, hg0, hφ0]; exact hA)⟩
    · rintro ⟨f₂, hf₂, rfl⟩
      have hm : toMat (g.toLinearMap.comp (f₂.comp φ.toLinearMap)) ∈
          ((C₁.map toMat.toLinearMap : Submodule F (Matrix m μ F)) : Set (Matrix m μ F)) := by
        rw [hmat, hcomp_mat, hg0, hφ0]; exact ⟨toMat f₂, ⟨f₂, hf₂, rfl⟩, rfl⟩
      obtain ⟨f₁, hf₁, hf_eq⟩ := hm; rwa [toMat.injective hf_eq] at hf₁

end EvaluationAndRemark49

/-! ### 3. Lemma 4.6 -/

section Lemma46

/-- **Lemma 4.6, Part 1** (`\label{lem:blockset}`, `main.tex:576, 580-581`): if `U ≤ V` is an
`F`-subspace and `H ≤ V` is an `E`-subspace with `m * r < dim_F U + dim_F H`, then
`0 < dim_F (U ∩ H)`. -/
theorem finrank_inf_pos_of_add_gt {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [FiniteDimensional E V] {U : Submodule F V} {H : Submodule E V}
    (hgt : Module.finrank F E * Module.finrank E V <
      Module.finrank F U + Module.finrank F (H.restrictScalars F)) :
    0 < Module.finrank F ↥(U ⊓ H.restrictScalars F) := by
  have _ : FiniteDimensional F V := FiniteDimensional.trans F E V
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U (H.restrictScalars F)
  have hsup : Module.finrank F ↥(U ⊔ H.restrictScalars F) ≤ Module.finrank F V :=
    Submodule.finrank_le _
  have hdimV : Module.finrank F V = Module.finrank F E * Module.finrank E V :=
    (Module.finrank_mul_finrank F E V).symm
  omega

/-- **Lemma 4.6, Part 2** (`\label{lem:blockset}`, `main.tex:577, 582-590`): over finite fields
`E / F` with `dim_E V = r` and `dim_F E = m`, if `U : Submodule F V` has
`l * m ≤ r * m - dim_F U`, then there exists `S : Submodule E V` with `Module.finrank E S = l`
and `U ⊓ S.restrictScalars F = ⊥`. -/
theorem exists_submodule_disjoint_of_mul_le {F E V : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [FiniteDimensional F E] [AddCommGroup V] [Module F V] [Module E V]
    [IsScalarTower F E V] [FiniteDimensional E V]
    {U : Submodule F V} {l : ℕ}
    (hle : l * Module.finrank F E ≤
      Module.finrank E V * Module.finrank F E - Module.finrank F U) :
    ∃ S : Submodule E V, Module.finrank E S = l ∧ U ⊓ S.restrictScalars F = ⊥ := by
  classical
  have _ : Finite E := Module.finite_of_finite F
  have _ : FiniteDimensional F V := FiniteDimensional.trans F E V
  set m := Module.finrank F E; set r := Module.finrank E V; set n := Module.finrank F U
  have hm_pos : 0 < m := Module.finrank_pos
  have hn_le : n ≤ r * m := by
    have h1 : n ≤ Module.finrank F V := Submodule.finrank_le U
    rwa [← Module.finrank_mul_finrank F E V, mul_comm] at h1
  have hlmn : l * m + n ≤ r * m := by omega
  suffices hstep : ∀ k : ℕ, k ≤ l →
      ∃ S : Submodule E V, Module.finrank E S = k ∧ U ⊓ S.restrictScalars F = ⊥ from
    hstep l le_rfl
  intro k; induction k with
  | zero => intro _; exact ⟨⊥, finrank_bot E V, inf_bot_eq U⟩
  | succ k ih =>
    intro hk_le; obtain ⟨T, hTdim, hTdisj⟩ := ih (by omega)
    have hkr : k < r := by nlinarith
    let Q := V ⧸ T
    have hQdim : Module.finrank E Q = r - k := by
      have hq := Submodule.finrank_quotient_add_finrank T
      change Module.finrank E Q + Module.finrank E T = r at hq; omega
    let π : V →ₗ[E] Q := T.mkQ; let U' : Submodule F Q := U.map (π.restrictScalars F)
    have hπ_inj : Function.Injective ((π.restrictScalars F).domRestrict U) := by
      rw [injective_iff_map_eq_zero]; rintro ⟨u, huU⟩ hu0; change T.mkQ u = 0 at hu0
      have hbot : u ∈ U ⊓ T.restrictScalars F := ⟨huU, (Submodule.Quotient.mk_eq_zero T).mp hu0⟩
      rw [hTdisj, Submodule.mem_bot] at hbot; exact Subtype.ext hbot
    have hU'dim : Module.finrank F U' = n := by
      rw [← show LinearMap.range ((π.restrictScalars F).domRestrict U) = U' by ext q; simp [U'],
        LinearMap.finrank_range_of_inj hπ_inj]
    have hU'le : Module.finrank F U' ≤ (Module.finrank E Q - 1) * m := by
      rw [hU'dim, hQdim]
      have : l ≤ r := by nlinarith
      have hrm : l * m + (r - l) * m = r * m := by rw [← Nat.add_mul, Nat.add_sub_cancel' this]
      exact (show n ≤ (r - l) * m by omega).trans (Nat.mul_le_mul_right m (by omega))
    have hne_univ : Projectivization.linearSet E U' ≠ Set.univ :=
      (Projectivization.linearSet_ne_univ_iff_finrank_le (by omega) U').mpr hU'le
    obtain ⟨P, hP⟩ : ∃ P : Projectivization E Q, P ∉ Projectivization.linearSet E U' := by
      by_contra hall; push Not at hall; exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective T P.rep
    have hv_notMem : v ∉ T :=
      fun hvT ↦ P.rep_ne_zero (hv ▸ (Submodule.Quotient.mk_eq_zero T).mpr hvT)
    let S : Submodule E V := T ⊔ Submodule.span E {v}
    have hinf_span : T ⊓ Submodule.span E {v} = ⊥ := by
      rw [eq_bot_iff]; intro z ⟨hzT, hzspan⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hzspan; obtain ⟨c, rfl⟩ := hzspan
      by_cases hc : c = 0
      · simp [hc]
      · exact False.elim (hv_notMem ((T.smul_mem_iff hc).mp hzT))
    have hSdim : Module.finrank E S = k + 1 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq T (Submodule.span E {v})
      change Module.finrank E S + Module.finrank E ↥(T ⊓ Submodule.span E {v}) = _ at hgrass
      have hv_ne : v ≠ 0 := fun h0 ↦ hv_notMem (h0 ▸ T.zero_mem)
      rw [hinf_span, finrank_bot, add_zero, finrank_span_singleton hv_ne, hTdim] at hgrass
      exact hgrass
    refine ⟨S, hSdim, eq_bot_iff.mpr fun u ⟨huU, huS⟩ ↦ ?_⟩
    have hqP : π u ∈ P.submodule := by
      have huS' : u ∈ T ⊔ Submodule.span E {v} := huS
      obtain ⟨t, htT, _, hzspan, rfl⟩ := Submodule.mem_sup.mp huS'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzspan
      have hqt : π t = 0 := (Submodule.Quotient.mk_eq_zero T).mpr htT
      rw [map_add, hqt, zero_add, map_smul, hv, Projectivization.submodule_eq]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have hPinf : (P.submodule.restrictScalars F) ⊓ U' = ⊥ :=
      not_ne_iff.mp (Projectivization.mem_linearSet_iff_inf_ne_bot.not.mp hP)
    have hq0 : π u = 0 := by
      have hmem : π u ∈ (P.submodule.restrictScalars F) ⊓ U' := ⟨hqP, ⟨u, huU, rfl⟩⟩
      rwa [hPinf, Submodule.mem_bot] at hmem
    have hmem : u ∈ U ⊓ T.restrictScalars F := ⟨huU, (Submodule.Quotient.mk_eq_zero T).mp hq0⟩
    rwa [hTdisj] at hmem

end Lemma46

/-! ### 4. Theorem 4.7, Remark 4.8, and Corollary 4.10 -/

section CanonicalForm

/-- **Theorem 4.7** (`\label{th:disjointkernel}`, `main.tex:594-627`, generalized to `ℓ ≤ k`):
given `f : Fin k → ((Fin ℓ → E) →ₗ[F] E)` spanning `C` of `E`-dimension `k` with trivial common
kernel `⨅ i, LinearMap.ker (f i) = ⊥`, there exists an `E`-linearly independent subfamily
`g : Fin ℓ → ((Fin ℓ → E) →ₗ[F] E)` in `C` with `⨅ i, LinearMap.ker (g i) = ⊥`. -/
theorem exists_linearIndependent_subfamily_disjoint_kernel {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {ℓ k : ℕ}
    (f : Fin k → ((Fin ℓ → E) →ₗ[F] E)) {C : Submodule E ((Fin ℓ → E) →ₗ[F] E)}
    (hspan : C = Submodule.span E (Set.range f)) (hdim : Module.finrank E C = k)
    (hℓk : ℓ ≤ k) (hker : ⨅ i : Fin k, LinearMap.ker (f i) = ⊥) :
    ∃ g : Fin ℓ → ((Fin ℓ → E) →ₗ[F] E),
      (∀ i : Fin ℓ, g i ∈ C) ∧ LinearIndependent E g ∧
      ⨅ i : Fin ℓ, LinearMap.ker (g i) = ⊥ := by
  classical
  have hf_mem : ∀ i : Fin k, f i ∈ C := fun i ↦ hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  let φC : (Fin k → E) →ₗ[E] C := Fintype.linearCombination E (fun i ↦ ⟨f i, hf_mem i⟩)
  have hφC_surj : Function.Surjective φC := fun ⟨y, hy⟩ ↦ by
    rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hy; obtain ⟨c, rfl⟩ := hy
    exact ⟨c, Subtype.ext (by simp [φC, Fintype.linearCombination_apply])⟩
  have hφC_inj : Function.Injective φC :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun, hdim])).mpr hφC_surj
  have hf_li : LinearIndependent E f := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h0 : φC c = 0 := Subtype.ext (by simpa [φC, Fintype.linearCombination_apply] using hc)
    exact congr_fun (hφC_inj (h0.trans (map_zero φC).symm)) i
  let ψ : (Fin ℓ → E) →ₗ[F] (Fin k → E) :=
    { toFun := fun a i ↦ f i a
      map_add' := fun a b ↦ funext fun i ↦ (f i).map_add a b
      map_smul' := fun c a ↦ funext fun i ↦ (f i).map_smul c a }
  have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).mpr fun a ha ↦ by
    have ha' : a ∈ ⨅ i : Fin k, LinearMap.ker (f i) := by
      rw [Submodule.mem_iInf]; intro i; exact congr_fun ha i
    rwa [hker, Submodule.mem_bot] at ha'
  let U : Submodule F (Fin k → E) := LinearMap.range ψ
  have hUdim : Module.finrank F U = ℓ * Module.finrank F E := by
    rw [LinearMap.finrank_range_of_inj hψ_inj, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hle : (k - ℓ) * Module.finrank F E ≤
      Module.finrank E (Fin k → E) * Module.finrank F E - Module.finrank F U := by
    rw [Module.finrank_fin_fun, hUdim]
    have hmul : (k - ℓ) * Module.finrank F E + ℓ * Module.finrank F E =
        k * Module.finrank F E := by rw [← Nat.add_mul, Nat.sub_add_cancel hℓk]
    omega
  obtain ⟨L, hLdim, hLdisj⟩ := exists_submodule_disjoint_of_mul_le (U := U) (l := k - ℓ) hle
  let Q := (Fin k → E) ⧸ L
  have hQdim : Module.finrank E Q = ℓ := by
    have hq := Submodule.finrank_quotient_add_finrank L
    change Module.finrank E Q + Module.finrank E L = Module.finrank E (Fin k → E) at hq
    rw [Module.finrank_fin_fun, hLdim] at hq; omega
  let bQ : Module.Basis (Fin ℓ) E Q := Module.finBasisOfFinrankEq E Q hQdim
  let A : (Fin k → E) →ₗ[E] (Fin ℓ → E) := bQ.equivFun.toLinearMap.comp L.mkQ
  have hA_ker : LinearMap.ker A = L := by
    ext y; change bQ.equivFun (L.mkQ y) = 0 ↔ y ∈ L
    rw [LinearEquiv.map_eq_zero_iff]; exact Submodule.Quotient.mk_eq_zero L
  have hA_surj : Function.Surjective A := bQ.equivFun.surjective.comp (Submodule.mkQ_surjective L)
  let α : Fin ℓ → (Fin k → E) →ₗ[E] E := fun r ↦ (LinearMap.proj r).comp A
  let g : Fin ℓ → ((Fin ℓ → E) →ₗ[F] E) := fun r ↦ ∑ i : Fin k, α r (Pi.single i 1) • f i
  have hg_eval : ∀ (r : Fin ℓ) (a : Fin ℓ → E), g r a = A (ψ a) r := fun r a ↦ by
    have hψa : ψ a = ∑ i : Fin k, (f i a) • Pi.single i (1 : E) := by
      ext i; simp [ψ, Finset.sum_apply, Pi.single_apply]
    simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    change (∑ i : Fin k, α r (Pi.single i 1) * f i a) = α r (ψ a)
    conv_rhs => rw [hψa, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨g, fun r ↦ C.sum_mem fun i _ ↦ C.smul_mem _ (hf_mem i), ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc r₀
    have hc' : ∑ i : Fin k, (∑ r : Fin ℓ, c r * α r (Pi.single i 1)) • f i = 0 := by
      calc ∑ i : Fin k, (∑ r : Fin ℓ, c r * α r (Pi.single i 1)) • f i
          = ∑ i : Fin k, ∑ r : Fin ℓ, c r • (α r (Pi.single i 1) • f i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_smul]
              exact Finset.sum_congr rfl fun r _ ↦ (smul_smul _ _ _).symm
        _ = ∑ r : Fin ℓ, c r • g r := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ (Finset.smul_sum).symm
        _ = 0 := hc
    have hcoeff := Fintype.linearIndependent_iff.mp hf_li _ hc'
    have hall : ∀ y : Fin k → E, ∑ r : Fin ℓ, c r * A y r = 0 := fun y ↦ by
      have hy : y = ∑ i : Fin k, y i • Pi.single i (1 : E) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmul : (∑ r : Fin ℓ, c r * (y i * (A (Pi.single i 1)) r)) =
          y i * ∑ r : Fin ℓ, c r * α r (Pi.single i 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        change c r * (y i * α r (Pi.single i 1)) = _; ring
      rw [hmul, hcoeff i, mul_zero]
    obtain ⟨y, hy⟩ := hA_surj (Pi.single r₀ 1)
    have h0 := hall y; rw [hy] at h0; simpa [Pi.single_apply] using h0
  · refine eq_bot_iff.mpr fun a ha ↦ ?_
    rw [Submodule.mem_iInf] at ha
    have hAa : A (ψ a) = 0 := funext fun r ↦ by rw [← hg_eval r a]; exact ha r
    have hψL : ψ a ∈ L := hA_ker ▸ hAa
    have hψ0 : ψ a = 0 := by
      have hmem : ψ a ∈ U ⊓ L.restrictScalars F := ⟨⟨a, rfl⟩, hψL⟩
      rwa [hLdisj, Submodule.mem_bot] at hmem
    exact hψ_inj (hψ0.trans (map_zero ψ).symm)

/-- **Remark 4.8** (`main.tex:629-647`): for `C = Submodule.span E (Set.range f)` and any
`F`-basis `b : Module.Basis μ F (ι → E)`, trivial common kernel `⨅ i, LinearMap.ker (f i) = ⊥`
holds if and only if `C.map (mvEvalBasisEquiv b).toLinearMap` is a non-degenerate vector code. -/
theorem iInf_ker_eq_bot_iff_isNondegenerateVectorCode {F E ι μ ρ : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype μ] (b : Module.Basis μ F (ι → E))
    (f : ρ → ((ι → E) →ₗ[F] E)) :
    let C : Submodule E ((ι → E) →ₗ[F] E) := Submodule.span E (Set.range f)
    ⨅ i : ρ, LinearMap.ker (f i) = ⊥ ↔
      IsNondegenerateVectorCode F (C.map (mvEvalBasisEquiv b).toLinearMap) := by
  intro C; rw [isNondegenerateVectorCode_iff]
  have heval_sum : ∀ (a : μ → F) (g : (ι → E) →ₗ[F] E),
      (∑ j : μ, algebraMap F E (a j) * (mvEvalBasisEquiv b g) j) = g (∑ j : μ, a j • b j) := by
    intro a g; rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [g.map_smul, mvEvalBasisEquiv_apply, Algebra.smul_def]
  have hker_iff : ∀ v : ι → E, (∀ g ∈ C, g v = 0) ↔ v ∈ ⨅ i : ρ, LinearMap.ker (f i) := by
    intro v; rw [Submodule.mem_iInf]
    refine ⟨fun h i ↦ h (f i) (Submodule.subset_span ⟨i, rfl⟩), fun h g hg ↦ ?_⟩
    change g ∈ Submodule.span E (Set.range f) at hg
    induction hg using Submodule.span_induction with
    | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact h i
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
    | smul c _ _ hg' => simp [hg']
  constructor
  · intro hbot a ha
    have hv0 : (∑ j : μ, a j • b j) = 0 := by
      have hmem := (hker_iff _).mp fun g hg ↦ by rw [← heval_sum a g]; exact ha _ ⟨g, hg, rfl⟩
      rwa [hbot, Submodule.mem_bot] at hmem
    ext j; exact Fintype.linearIndependent_iff.mp b.linearIndependent a hv0 j
  · intro hnd; rw [eq_bot_iff]; intro v hv
    have hvC : ∀ g ∈ C, g v = 0 := (hker_iff v).mpr hv
    let a : μ → F := fun j ↦ b.repr v j
    have hv_eq : ∑ j : μ, a j • b j = v := by simp [a]
    have ha0 : a = 0 := hnd a fun _ ⟨g, hg, hgx⟩ ↦ by
      rw [← hgx]; change (∑ j : μ, algebraMap F E (a j) * (mvEvalBasisEquiv b g) j) = 0
      rw [heval_sum a g, hv_eq]; exact hvC g hg
    rw [← hv_eq, ha0]; simp

/-- **Corollary 4.10** (`main.tex:656-673`, generalized to `ℓ ≤ k`): if
`C = Submodule.span E (Set.range f)` has `Module.finrank E C = k`, `ℓ ≤ k`, and
`⨅ i, LinearMap.ker (f i) = ⊥`, then there exists `φ : (Fin ℓ → E) ≃ₗ[F] (Fin ℓ → E)` such that
`C' = C.map (mvPrecompEquiv φ.symm).toLinearMap` is linearly equivalent to `C`, has `E`-dimension
`k`, contains every coordinate projection `LinearMap.proj i`, and admits an `E`-basis starting
with `LinearMap.proj 0, ..., LinearMap.proj (ℓ - 1)`. -/
theorem mvLinPoly_canonical_form_le {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {ℓ k : ℕ} (f : Fin k → ((Fin ℓ → E) →ₗ[F] E))
    {C : Submodule E ((Fin ℓ → E) →ₗ[F] E)} (hspan : C = Submodule.span E (Set.range f))
    (hdim : Module.finrank E C = k) (hℓk : ℓ ≤ k)
    (hker : ⨅ i : Fin k, LinearMap.ker (f i) = ⊥) :
    ∃ φ : (Fin ℓ → E) ≃ₗ[F] (Fin ℓ → E),
      let C' : Submodule E ((Fin ℓ → E) →ₗ[F] E) := C.map (mvPrecompEquiv φ.symm).toLinearMap
      AreEquivMvLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F) ∧
      Module.finrank E C' = k ∧
      (∀ i : Fin ℓ, (LinearMap.proj (R := F) i : (Fin ℓ → E) →ₗ[F] E) ∈ C') ∧
      ∃ g : Fin k → ((Fin ℓ → E) →ₗ[F] E),
        LinearIndependent E g ∧ C' = Submodule.span E (Set.range g) ∧
        ∀ i : Fin ℓ, g (Fin.castLE hℓk i) = LinearMap.proj (R := F) i := by
  classical
  have _ : Finite E := Module.finite_of_finite F
  obtain ⟨g₀, hg₀C, _, hg₀_ker⟩ :=
    exists_linearIndependent_subfamily_disjoint_kernel f hspan hdim hℓk hker
  let φ₀Lin : (Fin ℓ → E) →ₗ[F] (Fin ℓ → E) :=
    { toFun := fun a i ↦ g₀ i a
      map_add' := fun a b ↦ funext fun i ↦ (g₀ i).map_add a b
      map_smul' := fun c a ↦ funext fun i ↦ (g₀ i).map_smul c a }
  have hφ₀_inj : Function.Injective φ₀Lin := (injective_iff_map_eq_zero φ₀Lin).mpr fun a ha ↦ by
    have ha' : a ∈ ⨅ i : Fin ℓ, LinearMap.ker (g₀ i) := by
      rw [Submodule.mem_iInf]; intro i; exact congr_fun ha i
    rwa [hg₀_ker, Submodule.mem_bot] at ha'
  let φ₀ : (Fin ℓ → E) ≃ₗ[F] (Fin ℓ → E) :=
    LinearEquiv.ofBijective φ₀Lin ⟨hφ₀_inj, LinearMap.injective_iff_surjective.mp hφ₀_inj⟩
  refine ⟨φ₀.symm, ?_⟩
  intro C'
  have hequiv : AreEquivMvLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F) := by
    rw [areEquivMvLinPolyCodes_iff]; refine ⟨LinearEquiv.refl F E, φ₀, ?_⟩
    ext h; simp only [SetLike.mem_coe, Submodule.restrictScalars_mem, Set.mem_image, C',
      Submodule.mem_map, LinearEquiv.coe_coe, mvPrecompEquiv_apply, LinearEquiv.symm_symm]
    constructor
    · intro hh; exact ⟨h.comp φ₀.symm.toLinearMap, ⟨h, hh, rfl⟩, by ext x; simp⟩
    · rintro ⟨_, ⟨h', hh', rfl⟩, rfl⟩
      have heq : (LinearEquiv.refl F E).toLinearMap.comp
          ((h'.comp φ₀.symm.toLinearMap).comp φ₀.toLinearMap) = h' := by ext x; simp
      rwa [heq]
  have hdimC' : Module.finrank E C' = k := by rw [LinearEquiv.finrank_map_eq, hdim]
  have hproj_mem : ∀ i : Fin ℓ, (LinearMap.proj (R := F) i : (Fin ℓ → E) →ₗ[F] E) ∈ C' := by
    intro i; refine ⟨g₀ i, hg₀C i, LinearMap.ext fun x ↦ ?_⟩
    simp only [LinearEquiv.coe_coe, mvPrecompEquiv_apply, LinearEquiv.symm_symm,
      LinearMap.comp_apply, LinearMap.proj_apply]
    change φ₀ (φ₀.symm x) i = x i; rw [φ₀.apply_symm_apply]
  let pC : Fin ℓ → C' := fun i ↦ ⟨LinearMap.proj (R := F) i, hproj_mem i⟩
  have hproj_li : LinearIndependent E pC := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    simpa [pC, Finset.sum_apply, Pi.single_apply] using
      DFunLike.congr_fun (congrArg Subtype.val hc) (Pi.single i 1)
  let S₀ : Submodule E C' := Submodule.span E (Set.range pC)
  obtain ⟨S₁, hcompl⟩ := Submodule.exists_isCompl S₀
  have hS₁dim : Module.finrank E S₁ = k - ℓ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S₀ S₁
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimC',
      finrank_span_eq_card hproj_li, Fintype.card_fin] at hsum; omega
  let b₁ : Module.Basis (Fin (k - ℓ)) E S₁ := Module.finBasisOfFinrankEq E S₁ hS₁dim
  let idxEquiv : Fin ℓ ⊕ Fin (k - ℓ) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hℓk))
  let gC : Fin k → C' := fun j ↦ match idxEquiv.symm j with
    | Sum.inl i => pC i
    | Sum.inr r => (b₁ r : C')
  let g : Fin k → ((Fin ℓ → E) →ₗ[F] E) := fun j ↦ (gC j : (Fin ℓ → E) →ₗ[F] E)
  have hgC_li : LinearIndependent E gC := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    let c₀ : Fin ℓ → E := fun i ↦ c (idxEquiv (Sum.inl i))
    let c₁ : Fin (k - ℓ) → E := fun r ↦ c (idxEquiv (Sum.inr r))
    have hsplit : (∑ i : Fin ℓ, c₀ i • pC i) + (∑ r : Fin (k - ℓ), c₁ r • (b₁ r : C')) = 0 := by
      rw [← Equiv.sum_comp idxEquiv (fun j ↦ c j • gC j), Fintype.sum_sum_type] at hc
      simpa [gC, c₀, c₁] using hc
    have hs₀ : (∑ i : Fin ℓ, c₀ i • pC i) ∈ S₀ :=
      Submodule.sum_mem _ fun i _ ↦ S₀.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hs₁ : (∑ r : Fin (k - ℓ), c₁ r • (b₁ r : C')) ∈ S₁ :=
      Submodule.sum_mem _ fun r _ ↦ S₁.smul_mem _ (b₁ r).2
    have hz₀ : (∑ i : Fin ℓ, c₀ i • pC i) = 0 := (Submodule.mem_bot E).mp
      (hcompl.inf_eq_bot ▸ ⟨hs₀, by rw [eq_neg_of_add_eq_zero_left hsplit]; exact S₁.neg_mem hs₁⟩)
    have hz₁ : (∑ r : Fin (k - ℓ), c₁ r • (b₁ r : C')) = 0 := by
      rwa [hz₀, zero_add] at hsplit
    have hc₀ := Fintype.linearIndependent_iff.mp hproj_li c₀ hz₀
    have hc₁ := Fintype.linearIndependent_iff.mp
      (b₁.linearIndependent.map' S₁.subtype (Submodule.ker_subtype S₁)) c₁ hz₁
    intro j; have hj := idxEquiv.apply_symm_apply j
    cases h : idxEquiv.symm j with
    | inl i => rw [← hj, h]; exact hc₀ i
    | inr r => rw [← hj, h]; exact hc₁ r
  have hgC_span : Submodule.span E (Set.range gC) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ S₀ ⊔ S₁ := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx
    refine Submodule.add_mem _ (Submodule.span_mono ?_ hx₀) ?_
    · rintro _ ⟨i, rfl⟩; exact ⟨idxEquiv (Sum.inl i), by simp [gC]⟩
    · have hx₁' : (⟨x₁, hx₁⟩ : S₁) ∈ (⊤ : Submodule E S₁) := trivial
      rw [← b₁.span_eq, Submodule.mem_span_range_iff_exists_fun] at hx₁'
      obtain ⟨c, hc⟩ := hx₁'
      rw [show x₁ = ∑ r : Fin (k - ℓ), c r • (b₁ r : C') by
        simpa [Subtype.ext_iff] using congrArg Subtype.val hc.symm]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨idxEquiv (Sum.inr r), by simp [gC]⟩)
  have hg_span : C' = Submodule.span E (Set.range g) := by
    rw [← (by simp : (⊤ : Submodule E C').map C'.subtype = C'), ← hgC_span,
      Submodule.map_span, ← Set.range_comp]; rfl
  refine ⟨hequiv, hdimC', hproj_mem, g, hgC_li.map' C'.subtype (Submodule.ker_subtype C'),
    hg_span, fun i ↦ ?_⟩
  have hidx : idxEquiv (Sum.inl i) = Fin.castLE hℓk i := by ext; simp [idxEquiv]
  simp [g, gC, pC, ← hidx]

/-- **Corollary 4.10** (`main.tex:656-673`, `ℓ < k` form): specialization of
`mvLinPoly_canonical_form_le` to `ℓ < k`. -/
theorem mvLinPoly_canonical_form {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {ℓ k : ℕ} (f : Fin k → ((Fin ℓ → E) →ₗ[F] E))
    {C : Submodule E ((Fin ℓ → E) →ₗ[F] E)} (hspan : C = Submodule.span E (Set.range f))
    (hdim : Module.finrank E C = k) (hℓk : ℓ < k)
    (hker : ⨅ i : Fin k, LinearMap.ker (f i) = ⊥) :
    ∃ φ : (Fin ℓ → E) ≃ₗ[F] (Fin ℓ → E),
      let C' : Submodule E ((Fin ℓ → E) →ₗ[F] E) := C.map (mvPrecompEquiv φ.symm).toLinearMap
      AreEquivMvLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F) ∧
      Module.finrank E C' = k ∧
      (∀ i : Fin ℓ, (LinearMap.proj (R := F) i : (Fin ℓ → E) →ₗ[F] E) ∈ C') ∧
      ∃ g : Fin k → ((Fin ℓ → E) →ₗ[F] E),
        LinearIndependent E g ∧ C' = Submodule.span E (Set.range g) ∧
        ∀ i : Fin ℓ, g (Fin.castLE hℓk.le i) = LinearMap.proj (R := F) i :=
  mvLinPoly_canonical_form_le f hspan hdim hℓk.le hker

end CanonicalForm

end Papers.arxiv_2211_08180
