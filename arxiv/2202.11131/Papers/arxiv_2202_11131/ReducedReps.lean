module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Rational twisted series",
   arXiv:2202.11131, https://arxiv.org/abs/2202.11131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2202_11131.Basic
public import Papers.arxiv_2202_11131.Recognizable
public import Papers.arxiv_2202_11131.HadamardAndIdeals
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Reduced `σ`-Linear Representations, `σ`-Similarity, and Non-Surjective Endomorphism Witnesses

This module formalizes Section 5 of Masood Aryapoor's *"Rational twisted series"*
(`arXiv:2202.11131`) under standard Lean axioms, together with concrete witnesses over a field
equipped with a non-surjective endomorphism:

- **Reduced `σ`-linear representations (`Section 5.1`)**: minimality predicate `IsReduced`,
  existence `exists_isReduced_of_isRational`, dimension equality `rank_eq_dim_of_isReduced`,
  kernel characterization `syntacticIdeal_eq_ker_repEval`, surjectivity
  `repEvalMap_surjective_of_isReduced`, and spanning property
  `span_sigmaProd_mul_eq_top_of_isReduced`.
- **`σ`-Similarity (`Section 5.2`)**: similarity relation `SigmaSimilar`, equivalence relation
  properties (`sigmaSimilar_refl`, `sigmaSimilar_symm`, `sigmaSimilar_trans`), preservation of
  represented series (`isRep_of_sigmaSimilar`), and uniqueness up to `σ`-similarity
  (`reduced_reps_sigmaSimilar`).
- **Non-surjective endomorphism witnesses**: concrete nonzero rational twisted series over
  `FractionRing (Polynomial ℚ)` with non-surjective twist `TauCeti.OreExtension.ratFuncSqTwist`,
  together with a `1`-dimensional reduced representation.

## Main declarations

- `Papers.arxiv_2202_11131.IsReduced`: minimal-dimension `σ`-linear representation predicate.
- `Papers.arxiv_2202_11131.exists_isReduced_of_isRational`: every rational series admits a
  reduced `σ`-linear representation.
- `Papers.arxiv_2202_11131.rank_eq_dim_of_isReduced`: equality `seriesNatRank f = m`.
- `Papers.arxiv_2202_11131.syntacticIdeal_eq_ker_repEval`: equality
  `(syntacticIdeal f).restrictScalars K = LinearMap.ker (repEvalMap R)`.
- `Papers.arxiv_2202_11131.repEvalMap_surjective_of_isReduced`,
  `Papers.arxiv_2202_11131.span_sigmaProd_mul_eq_top_of_isReduced`: surjectivity of
  `repEvalMap R` and spanning of `K^{m × 1}`.
- `Papers.arxiv_2202_11131.SigmaSimilar`, `Papers.arxiv_2202_11131.isRep_of_sigmaSimilar`,
  `Papers.arxiv_2202_11131.reduced_reps_sigmaSimilar`: `σ`-similarity and uniqueness of reduced
  representations up to `σ`-similarity.
- `Papers.arxiv_2202_11131.ratFuncAlpha`, `Papers.arxiv_2202_11131.ratFuncWitnessRep`,
  `Papers.arxiv_2202_11131.ratFuncWitnessSeries`,
  `Papers.arxiv_2202_11131.isReduced_ratFuncWitnessRep`,
  `Papers.arxiv_2202_11131.not_surjective_ratFuncSqTwist_ringHom`: concrete reduced
  representation witness for a non-surjective endomorphism.

## Source correspondence

- `RationalTwistedSeries_arxiv.tex` (`arXiv:2202.11131`):
  - Section 5.1 (`L516–544`, , ):
    `IsReduced`, `exists_isReduced_of_isRational`, `rank_eq_dim_of_isReduced`,
    `seriesRank_eq_of_isReduced`, `syntacticIdeal_eq_ker_repEval`,
    `repEvalMap_surjective_of_isReduced`, `span_sigmaProd_mul_eq_top_of_isReduced`.
  - Section 5.2 (`L547–568`, ): `SigmaSimilar`,
    `sigmaSimilar_refl`, `sigmaSimilar_symm`, `sigmaSimilar_trans`, `isRep_of_sigmaSimilar`,
    `reduced_reps_sigmaSimilar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_11131

open MulOpposite
open scoped Papers.arxiv_2202_11131

section ReducedRepresentations

/-- A `σ`-linear representation `R` of `f` is *reduced* if `R` represents `f` and has minimal
dimension among all `σ`-linear representations of `f` (`Section 5`, `L516`). -/
def IsReduced {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) (f : SkewSeries K σ) : Prop :=
  IsRep R f ∧ ∀ (n : ℕ) (R' : SigmaLinearRep σ n), IsRep R' f → m ≤ n

/-- Unfolding formula for `IsReduced`. -/
theorem isReduced_def {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) (f : SkewSeries K σ) :
    IsReduced R f = (IsRep R f ∧ ∀ (n : ℕ) (R' : SigmaLinearRep σ n), IsRep R' f → m ≤ n) := by
  rfl

/-- Characterization of `IsReduced`. -/
@[grind =]
theorem isReduced_iff {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} :
    IsReduced R f ↔ IsRep R f ∧ ∀ (n : ℕ) (R' : SigmaLinearRep σ n), IsRep R' f → m ≤ n := by
  rfl

/-- A reduced `σ`-linear representation of `f` represents `f`. -/
theorem IsReduced.isRep {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsReduced R f) : IsRep R f :=
  hR.1

/-- The dimension of a reduced `σ`-linear representation bounds any representation dimension. -/
theorem IsReduced.dim_le {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsReduced R f) {n : ℕ}
    {R' : SigmaLinearRep σ n} (hR' : IsRep R' f) : m ≤ n :=
  hR.2 n R' hR'

/-- Any two reduced `σ`-linear representations of `f` have the same dimension. -/
theorem IsReduced.dim_eq {K : Type*} [Ring K] {σ : K →+* K} {m₁ m₂ : ℕ}
    {R₁ : SigmaLinearRep σ m₁} {R₂ : SigmaLinearRep σ m₂} {f : SkewSeries K σ}
    (h₁ : IsReduced R₁ f) (h₂ : IsReduced R₂ f) : m₁ = m₂ :=
  le_antisymm (h₁.dim_le h₂.isRep) (h₂.dim_le h₁.isRep)

/-- Every `0`-dimensional `σ`-linear representation represents only the zero series. -/
theorem eq_zero_of_isRep_zero {K : Type*} [Ring K] {σ : K →+* K}
    {R : SigmaLinearRep σ 0} {f : SkewSeries K σ} (hR : IsRep R f) : f = 0 := by
  ext n
  rw [isRep_iff.mp hR n, SigmaLinearRep.evalCoeff_def, Matrix.mul_apply]
  simp

/-- Any `σ`-linear representation of a nonzero series has dimension at least `1`. -/
theorem one_le_dim_of_isRep_ne_zero {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hf : f ≠ 0) (hR : IsRep R f) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  exact hf (eq_zero_of_isRep_zero hR)

/-- Every `σ`-recognizable twisted series admits a reduced `σ`-linear representation. -/
theorem exists_isReduced_of_isRecognizable {K : Type*} [Ring K] {σ : K →+* K}
    {f : SkewSeries K σ} (hf : IsRecognizable f) :
    ∃ (m : ℕ) (R : SigmaLinearRep σ m), IsReduced R f := by
  classical
  have hex : ∃ n : ℕ, ∃ R : SigmaLinearRep σ n, IsRep R f := isRecognizable_iff.mp hf
  let m := Nat.find hex
  obtain ⟨R, hR⟩ := Nat.find_spec hex
  refine ⟨m, R, isReduced_iff.mpr ⟨hR, fun n R' hR' ↦ Nat.find_min' hex ⟨R', hR'⟩⟩⟩

/-- Every rational twisted series admits a reduced `σ`-linear representation (`Section 5`). -/
theorem exists_isReduced_of_isRational {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} (hf : IsRational f) :
    ∃ (m : ℕ) (R : SigmaLinearRep σ m), IsReduced R f :=
  exists_isReduced_of_isRecognizable (isRational_iff_isRecognizable.mp hf)

/-- Lemma `(L)Rankrepresentation` (`L520–524`): the natural-number rank of `f` equals the
dimension of any reduced `σ`-linear representation of `f`. -/
theorem rank_eq_dim_of_isReduced {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsReduced R f) :
    seriesNatRank f = m := by
  have hle : seriesNatRank f ≤ m := seriesNatRank_le_of_isRep hR.isRep
  have hf_rec : IsRecognizable f := isRecognizable_iff.mpr ⟨m, R, hR.isRep⟩
  have hfin : FiniteDimensional Kᵐᵒᵖ (smallestStableSubspace f) :=
    isRecognizable_iff_finiteDimensional_smallestStableSubspace.mp hf_rec
  let b := Module.finBasis Kᵐᵒᵖ (smallestStableSubspace f)
  have hrep_b := sigmaLinearRep_of_basis (isShiftStable_smallestStableSubspace f)
    (mem_smallestStableSubspace_self f) b
  have hge : m ≤ Module.finrank Kᵐᵒᵖ (smallestStableSubspace f) := hR.dim_le hrep_b
  rw [← seriesNatRank_eq_finrank_smallestStableSubspace f] at hge
  exact le_antisymm hle hge

/-- Cardinal form of Lemma `(L)Rankrepresentation` (`L520–524`): `seriesRank f = (m : Cardinal)`
for any reduced `m`-dimensional `σ`-linear representation of `f`. -/
theorem seriesRank_eq_of_isReduced {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsReduced R f) :
    seriesRank f = (m : Cardinal) := by
  have hfin : FiniteDimensional K (SkewPoly K σ ⧸ (syntacticIdeal f).restrictScalars K) :=
    isRational_iff_finiteDimensional_quotSyntacticIdeal.mp
      (isRational_iff_isRecognizable.mpr (isRecognizable_iff.mpr ⟨m, R, hR.isRep⟩))
  rw [seriesRank_def, ← Module.finrank_eq_rank (R := K), ← seriesNatRank_def,
    rank_eq_dim_of_isReduced hR]

private noncomputable def matrixColEquivFun (K : Type*) [Semiring K] (m : ℕ) :
    Matrix (Fin m) (Fin 1) K ≃ₗ[K] (Fin m → K) where
  toFun A i := A i 0
  invFun v i _ := v i
  left_inv A := by ext i j; fin_cases j; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_matrix_col (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (Matrix (Fin m) (Fin 1) K) = m := by
  rw [(matrixColEquivFun K m).finrank_eq, Module.finrank_fin_fun K]

private lemma finiteDimensional_quot_ker_repEval {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) :
    FiniteDimensional K (SkewPoly K σ ⧸ LinearMap.ker (repEvalMap R)) := by
  have _ : FiniteDimensional K (Matrix (Fin m) (Fin 1) K) :=
    (matrixColEquivFun K m).symm.finiteDimensional
  have _ : FiniteDimensional K (LinearMap.range (repEvalMap R)) := inferInstance
  exact (repEvalMap R).quotKerEquivRange.symm.finiteDimensional

/-- Proposition `(P)Idealrepresentation` part 1 (`L527–529`): for any reduced `σ`-linear
representation `R` of `f`, the syntactic left ideal `I_f` equals `ker (repEvalMap R)`. -/
theorem syntacticIdeal_eq_ker_repEval {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsReduced R f) :
    (syntacticIdeal f).restrictScalars K = LinearMap.ker (repEvalMap R) := by
  have hle := ker_repEvalMap_le_syntacticIdeal hR.isRep
  have hfin := finiteDimensional_quot_ker_repEval R
  let φ := Submodule.factor hle
  have hrange : Module.finrank K (LinearMap.range φ) = m := by
    rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective hle), finrank_top,
      ← seriesNatRank_def, rank_eq_dim_of_isReduced hR]
  have hdom : Module.finrank K (SkewPoly K σ ⧸ LinearMap.ker (repEvalMap R)) ≤ m := by
    rw [(repEvalMap R).quotKerEquivRange.finrank_eq]
    exact (Submodule.finrank_le _).trans_eq (finrank_matrix_col K m)
  have hsum := LinearMap.finrank_range_add_finrank_ker φ
  have hker : LinearMap.ker φ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine le_antisymm (fun P hP ↦ ?_) hle
  have hP0 : φ (Submodule.Quotient.mk P) = φ 0 := by
    change Submodule.Quotient.mk P = (0 : SkewPoly K σ ⧸ (syntacticIdeal f).restrictScalars K)
    rw [Submodule.Quotient.mk_eq_zero]
    exact hP
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.ker_eq_bot.mp hker hP0)

/-- Membership form of Proposition `(P)Idealrepresentation` part 1 (`L529`):
`P ∈ syntacticIdeal f ↔ repEvalMap R P = 0` when `R` is a reduced representation of `f`. -/
theorem mem_syntacticIdeal_iff_repEval_eq_zero {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsReduced R f) (P : SkewPoly K σ) :
    P ∈ syntacticIdeal f ↔ repEvalMap R P = 0 := by
  rw [← Submodule.restrictScalars_mem K, syntacticIdeal_eq_ker_repEval hR, LinearMap.mem_ker]

/-- Proposition `(P)Idealrepresentation` part 2 (`L530–543`): for any reduced `σ`-linear
representation `R` of `f`, the evaluation map `repEvalMap R : K[T; σ] →ₗ[K] K^{m × 1}` is
surjective. -/
theorem repEvalMap_surjective_of_isReduced {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsReduced R f) :
    Function.Surjective (repEvalMap R) := by
  have _ : FiniteDimensional K (Matrix (Fin m) (Fin 1) K) :=
    (matrixColEquivFun K m).symm.finiteDimensional
  have hdim_range : Module.finrank K (LinearMap.range (repEvalMap R)) =
      Module.finrank K (Matrix (Fin m) (Fin 1) K) := by
    rw [← (repEvalMap R).quotKerEquivRange.finrank_eq, ← syntacticIdeal_eq_ker_repEval hR,
      ← seriesNatRank_def, rank_eq_dim_of_isReduced hR, finrank_matrix_col]
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim_range)

/-- Spanning form of Proposition `(P)Idealrepresentation` part 2 (`L532`, `L542`):
the column vectors `A σ(A) ⋯ σ^{n-1}(A) σ^n(Y)` span `K^{m × 1}` over `K` when `R` is reduced. -/
theorem span_sigmaProd_mul_eq_top_of_isReduced {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsReduced R f) :
    Submodule.span K (Set.range fun n : ℕ ↦ sigmaProd σ R.A n * R.Y.map (σ^[n])) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨P, rfl⟩ := repEvalMap_surjective_of_isReduced hR v
  rw [repEvalMap_apply]
  refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

end ReducedRepresentations

section SigmaSimilarity

private lemma matrix_map_one {K : Type*} [Semiring K] (σ : K →+* K) (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) K).map σ = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma matrix_map_mul {K : Type*} [Semiring K] (σ : K →+* K) {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) K) (B : Matrix (Fin m) (Fin n) K) :
    (A * B).map σ = A.map σ * B.map σ := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_iterate_mul {K : Type*} [Semiring K] (σ : K →+* K) (k : ℕ)
    {l m n : ℕ} (A : Matrix (Fin l) (Fin m) K) (B : Matrix (Fin m) (Fin n) K) :
    (A * B).map (σ^[k]) = A.map (σ^[k]) * B.map (σ^[k]) := by
  induction k generalizing l m n with
  | zero => simp
  | succ k ih =>
    have hmap : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) K),
        M.map (σ^[k + 1]) = (M.map (σ^[k])).map σ := fun M ↦ by
      ext i j; rw [Matrix.map_apply]; exact Function.iterate_succ_apply' σ k (M i j)
    rw [hmap, ih, matrix_map_mul, ← hmap, ← hmap]

private lemma matrix_map_iterate_one {K : Type*} [Semiring K] (σ : K →+* K) (k m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) K).map (σ^[k]) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Two `m`-dimensional `σ`-linear representations `R₁` and `R₂` are *`σ`-similar* if there exists
an invertible matrix `B : GL (Fin m) K` with `R₂.X = R₁.X * B`, `R₂.A = B⁻¹ * R₁.A * σ(B)`, and
`R₂.Y = B⁻¹ * R₁.Y` (`Section 5.2`, `L548–549`). -/
def SigmaSimilar {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R₁ R₂ : SigmaLinearRep σ m) : Prop :=
  ∃ B : GL (Fin m) K,
    R₂.X = R₁.X * (B : Matrix (Fin m) (Fin m) K) ∧
    R₂.A = (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * R₁.A *
      (B : Matrix (Fin m) (Fin m) K).map σ ∧
    R₂.Y = (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * R₁.Y

/-- Unfolding formula for `SigmaSimilar`. -/
theorem sigmaSimilar_def {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R₁ R₂ : SigmaLinearRep σ m) :
    SigmaSimilar R₁ R₂ =
      ∃ B : GL (Fin m) K,
        R₂.X = R₁.X * (B : Matrix (Fin m) (Fin m) K) ∧
        R₂.A = (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * R₁.A *
          (B : Matrix (Fin m) (Fin m) K).map σ ∧
        R₂.Y = (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * R₁.Y := by
  rfl

/-- Characterization of `SigmaSimilar`. -/
@[grind =]
theorem sigmaSimilar_iff {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R₁ R₂ : SigmaLinearRep σ m} :
    SigmaSimilar R₁ R₂ ↔
      ∃ B : GL (Fin m) K,
        R₂.X = R₁.X * (B : Matrix (Fin m) (Fin m) K) ∧
        R₂.A = (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * R₁.A *
          (B : Matrix (Fin m) (Fin m) K).map σ ∧
        R₂.Y = (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * R₁.Y := by
  rfl

/-- Reflexivity of `SigmaSimilar`. -/
theorem sigmaSimilar_refl {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) : SigmaSimilar R R :=
  ⟨1, by simp, by simp, by simp⟩

/-- Symmetry of `SigmaSimilar`. -/
theorem sigmaSimilar_symm {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R₁ R₂ : SigmaLinearRep σ m} (h : SigmaSimilar R₁ R₂) : SigmaSimilar R₂ R₁ := by
  obtain ⟨B, hX, hA, hY⟩ := h
  refine ⟨B⁻¹, ?_, ?_, ?_⟩
  · rw [hX, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · rw [inv_inv, hA]
    have hmulσ : (B : Matrix (Fin m) (Fin m) K).map σ *
        (↑B⁻¹ : Matrix (Fin m) (Fin m) K).map σ = 1 := by
      rw [← matrix_map_mul, Units.mul_inv, matrix_map_one]
    simp only [Matrix.mul_assoc, hmulσ, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  · rw [inv_inv, hY, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

/-- Transitivity of `SigmaSimilar`. -/
theorem sigmaSimilar_trans {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R₁ R₂ R₃ : SigmaLinearRep σ m} (h₁₂ : SigmaSimilar R₁ R₂) (h₂₃ : SigmaSimilar R₂ R₃) :
    SigmaSimilar R₁ R₃ := by
  obtain ⟨B₁, hX₁, hA₁, hY₁⟩ := h₁₂
  obtain ⟨B₂, hX₂, hA₂, hY₂⟩ := h₂₃
  refine ⟨B₁ * B₂, ?_, ?_, ?_⟩
  · rw [hX₂, hX₁, Units.val_mul, Matrix.mul_assoc]
  · rw [hA₂, hA₁, mul_inv_rev, Units.val_mul, Units.val_mul, matrix_map_mul]
    simp only [Matrix.mul_assoc]
  · rw [hY₂, hY₁, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

private lemma sigmaProd_of_sigmaSimilar {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {A₁ A₂ : Matrix (Fin m) (Fin m) K} (B : GL (Fin m) K)
    (hA : A₂ = (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * A₁ * (B : Matrix (Fin m) (Fin m) K).map σ) :
    ∀ n : ℕ, sigmaProd σ A₂ n =
      (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * sigmaProd σ A₁ n *
        (B : Matrix (Fin m) (Fin m) K).map (σ^[n]) := by
  intro n
  induction n with
  | zero =>
    rw [sigmaProd_zero, sigmaProd_zero, Matrix.mul_one, Function.iterate_zero, Matrix.map_id,
      Units.inv_mul]
  | succ n ih =>
    have hmapA : A₂.map (σ^[n]) = (↑B⁻¹ : Matrix (Fin m) (Fin m) K).map (σ^[n]) *
        A₁.map (σ^[n]) * (B : Matrix (Fin m) (Fin m) K).map (σ^[n + 1]) := by
      rw [hA, matrix_map_iterate_mul, matrix_map_iterate_mul]; congr 1
    have hcancel : (B : Matrix (Fin m) (Fin m) K).map (σ^[n]) *
        (↑B⁻¹ : Matrix (Fin m) (Fin m) K).map (σ^[n]) = 1 := by
      rw [← matrix_map_iterate_mul, Units.mul_inv, matrix_map_iterate_one]
    rw [sigmaProd_succ, ih, hmapA, sigmaProd_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((B : Matrix (Fin m) (Fin m) K).map (σ^[n])), hcancel, Matrix.one_mul]

/-- `σ`-similar representations have identical evaluation coefficients. -/
theorem evalCoeff_eq_of_sigmaSimilar {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R₁ R₂ : SigmaLinearRep σ m} (h : SigmaSimilar R₁ R₂) (n : ℕ) :
    R₂.evalCoeff n = R₁.evalCoeff n := by
  obtain ⟨B, hX, hA, hY⟩ := h
  have hcancel0 : (B : Matrix (Fin m) (Fin m) K) * (↑B⁻¹ : Matrix (Fin m) (Fin m) K) = 1 :=
    Units.mul_inv B
  have hcancel_n : (B : Matrix (Fin m) (Fin m) K).map (σ^[n]) *
      (↑B⁻¹ : Matrix (Fin m) (Fin m) K).map (σ^[n]) = 1 := by
    rw [← matrix_map_iterate_mul, Units.mul_inv, matrix_map_iterate_one]
  rw [SigmaLinearRep.evalCoeff_def, SigmaLinearRep.evalCoeff_def, hX,
    sigmaProd_of_sigmaSimilar B hA n, hY, matrix_map_iterate_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (B : Matrix (Fin m) (Fin m) K), hcancel0, Matrix.one_mul,
    ← Matrix.mul_assoc ((B : Matrix (Fin m) (Fin m) K).map (σ^[n])), hcancel_n, Matrix.one_mul]

/-- `σ`-similar representations generate the same twisted formal power series (`L550`). -/
theorem evalSeries_eq_of_sigmaSimilar {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R₁ R₂ : SigmaLinearRep σ m} (h : SigmaSimilar R₁ R₂) :
    R₂.evalSeries = R₁.evalSeries := by
  ext n
  rw [SigmaLinearRep.coeff_evalSeries, SigmaLinearRep.coeff_evalSeries]
  exact evalCoeff_eq_of_sigmaSimilar h n

/-- `σ`-similar representations represent the same twisted series (`L550`). -/
theorem isRep_of_sigmaSimilar {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R₁ R₂ : SigmaLinearRep σ m} {f : SkewSeries K σ} (h : SigmaSimilar R₁ R₂)
    (h₁ : IsRep R₁ f) : IsRep R₂ f := by
  rw [isRep_iff] at h₁ ⊢
  intro n
  rw [evalCoeff_eq_of_sigmaSimilar h n]
  exact h₁ n

/-- `σ`-similarity preserves reducedness of `σ`-linear representations. -/
theorem isReduced_of_sigmaSimilar {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R₁ R₂ : SigmaLinearRep σ m} {f : SkewSeries K σ} (h : SigmaSimilar R₁ R₂)
    (h₁ : IsReduced R₁ f) : IsReduced R₂ f :=
  isReduced_iff.mpr ⟨isRep_of_sigmaSimilar h h₁.isRep, h₁.2⟩

private lemma exists_unit_one_sub_rep {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) :
    ∃ u : (Matrix (Fin m) (Fin m) (SkewSeries K σ))ˣ,
      (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) =
        1 - R.A.map Ring.SkewFormalPowerSeries.C *
          Matrix.scalar (Fin m) Ring.SkewFormalPowerSeries.X := by
  refine isUnit_one_sub_matrix_of_coeff_zero _ fun i j ↦ ?_
  rw [Matrix.mul_apply, coeff_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp [Matrix.scalar_apply]
  · simp [Matrix.scalar_apply, hkj]

private lemma coeff_zero_repRow {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) {u : (Matrix (Fin m) (Fin m) (SkewSeries K σ))ˣ}
    (hu : (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) =
      1 - R.A.map Ring.SkewFormalPowerSeries.C *
        Matrix.scalar (Fin m) Ring.SkewFormalPowerSeries.X) (j : Fin m) :
    ((R.X.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) *
        (↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ))) 0 j).coeff 0 = R.X 0 j := by
  rw [Matrix.mul_apply, coeff_sum]
  have hterm : ∀ k : Fin m,
      (R.X.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) 0 k *
        (↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ)) k j).coeff 0 =
      if k = j then R.X 0 j else 0 := fun k ↦ by
    rw [Matrix.map_apply, coeff_C_mul', coeff_inv_one_sub_mul_X R.A hu 0 k j, sigmaProd_zero]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  simp_rw [hterm]
  simp

private lemma shift_repRow {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) {u : (Matrix (Fin m) (Fin m) (SkewSeries K σ))ˣ}
    (hu : (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) =
      1 - R.A.map Ring.SkewFormalPowerSeries.C *
        Matrix.scalar (Fin m) Ring.SkewFormalPowerSeries.X) (j : Fin m) :
    let F : Matrix (Fin 1) (Fin m) (SkewSeries K σ) :=
      R.X.map Ring.SkewFormalPowerSeries.C *
        (↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ))
    shift (F 0 j) = ∑ k : Fin m, F 0 k * Ring.SkewFormalPowerSeries.C (R.A k j) := by
  intro F
  ext n
  rw [coeff_shift, coeff_sum]
  simp only [F, Matrix.mul_apply, Matrix.map_apply, coeff_sum, coeff_C_mul']
  simp_rw [coeff_inv_one_sub_mul_X R.A hu (n + 1), sigmaProd_succ, Matrix.mul_apply,
    Matrix.map_apply, coeff_mul_C', coeff_sum, coeff_C_mul',
    coeff_inv_one_sub_mul_X R.A hu n, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Finset.sum_mul, mul_assoc]

private lemma span_repRow_eq_smallestStable {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsReduced R f)
    {u : (Matrix (Fin m) (Fin m) (SkewSeries K σ))ˣ}
    (hu : (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) =
      1 - R.A.map Ring.SkewFormalPowerSeries.C *
        Matrix.scalar (Fin m) Ring.SkewFormalPowerSeries.X) :
    let F : Matrix (Fin 1) (Fin m) (SkewSeries K σ) :=
      R.X.map Ring.SkewFormalPowerSeries.C *
        (↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ))
    smallestStableSubspace f = Submodule.span Kᵐᵒᵖ (Set.range fun j : Fin m ↦ F 0 j) := by
  intro F
  have hst := stableSubmodule_of_rep hR.isRep hu
  have hfinV : FiniteDimensional Kᵐᵒᵖ (Submodule.span Kᵐᵒᵖ (Set.range fun j : Fin m ↦ F 0 j)) :=
    hst.1
  have hle : smallestStableSubspace f ≤
      Submodule.span Kᵐᵒᵖ (Set.range fun j : Fin m ↦ F 0 j) :=
    smallestStableSubspace_le_of_isShiftStable hst.2.1 hst.2.2
  have hdim_small : Module.finrank Kᵐᵒᵖ (smallestStableSubspace f) = m := by
    rw [← seriesNatRank_eq_finrank_smallestStableSubspace f, rank_eq_dim_of_isReduced hR]
  have hdim_le :
      Module.finrank Kᵐᵒᵖ (Submodule.span Kᵐᵒᵖ (Set.range fun j : Fin m ↦ F 0 j)) ≤ m :=
    (finrank_range_le_card (R := Kᵐᵒᵖ) (fun j : Fin m ↦ F 0 j)).trans_eq (Fintype.card_fin m)
  have hdim_eq :
      Module.finrank Kᵐᵒᵖ (smallestStableSubspace f) =
        Module.finrank Kᵐᵒᵖ (Submodule.span Kᵐᵒᵖ (Set.range fun j : Fin m ↦ F 0 j)) :=
    le_antisymm (Submodule.finrank_mono hle) (hdim_le.trans_eq hdim_small.symm)
  exact Submodule.eq_of_le_of_finrank_eq hle hdim_eq

private noncomputable def basisOfReducedRep {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsReduced R f)
    {u : (Matrix (Fin m) (Fin m) (SkewSeries K σ))ˣ}
    (hu : (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) =
      1 - R.A.map Ring.SkewFormalPowerSeries.C *
        Matrix.scalar (Fin m) Ring.SkewFormalPowerSeries.X) :
    Module.Basis (Fin m) Kᵐᵒᵖ (smallestStableSubspace f) :=
  let F : Matrix (Fin 1) (Fin m) (SkewSeries K σ) :=
    R.X.map Ring.SkewFormalPowerSeries.C *
      (↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ))
  have hVeq : smallestStableSubspace f =
      Submodule.span Kᵐᵒᵖ (Set.range fun j : Fin m ↦ F 0 j) :=
    span_repRow_eq_smallestStable hR hu
  have hmem : ∀ j : Fin m, F 0 j ∈ smallestStableSubspace f := fun j ↦ by
    rw [hVeq]; exact Submodule.subset_span ⟨j, rfl⟩
  let vec : Fin m → smallestStableSubspace f := fun j ↦ ⟨F 0 j, hmem j⟩
  have hspan : ⊤ ≤ Submodule.span Kᵐᵒᵖ (Set.range vec) := by
    intro v _
    have hv : v.1 ∈ Submodule.span Kᵐᵒᵖ (Set.range fun j : Fin m ↦ F 0 j) := by
      rw [← hVeq]; exact v.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Kᵐᵒᵖ).mp hv
    have hvec : v = ∑ j : Fin m, c j • vec j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hc.symm
    rw [hvec]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcard : Fintype.card (Fin m) = Module.finrank Kᵐᵒᵖ (smallestStableSubspace f) := by
    rw [Fintype.card_fin, ← seriesNatRank_eq_finrank_smallestStableSubspace f,
      rank_eq_dim_of_isReduced hR]
  basisOfTopLeSpanOfCardEqFinrank vec hspan hcard

private lemma basisOfReducedRep_val {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsReduced R f)
    {u : (Matrix (Fin m) (Fin m) (SkewSeries K σ))ˣ}
    (hu : (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) =
      1 - R.A.map Ring.SkewFormalPowerSeries.C *
        Matrix.scalar (Fin m) Ring.SkewFormalPowerSeries.X) (j : Fin m) :
    ((basisOfReducedRep hR hu j : smallestStableSubspace f) : SkewSeries K σ) =
      (R.X.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) *
        (↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ))) 0 j := by
  dsimp only [basisOfReducedRep]
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

private lemma op_sum {K : Type*} [AddCommMonoid K] {ι : Type*} (s : Finset ι) (f : ι → K) :
    op (∑ i ∈ s, f i) = ∑ i ∈ s, op (f i) :=
  map_sum (MulOpposite.opAddEquiv : K ≃+ Kᵐᵒᵖ) f s

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

private lemma basis_repr_sum_smul {R M : Type*} {m : ℕ} [Semiring R] [AddCommMonoid M]
    [Module R M] (b : Module.Basis (Fin m) R M) (c : Fin m → R) (i : Fin m) :
    b.repr (∑ p : Fin m, c p • b p) i = c i := by
  rw [map_sum, finsupp_finset_sum_apply]
  simp [map_smul, b.repr_self, Finsupp.single_apply]

private lemma basis_op_sum_repr {K : Type*} [Ring K] {V : Type*} [AddCommGroup V]
    [Module Kᵐᵒᵖ V] {m : ℕ} (b₁ b₂ : Module.Basis (Fin m) Kᵐᵒᵖ V) (j : Fin m) :
    b₂ j = ∑ i : Fin m, op ((b₁.repr (b₂ j) i).unop) • b₁ i := by
  conv_lhs => rw [← b₁.sum_repr (b₂ j)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [op_unop]

private lemma basis_change_mul_eq_one {K : Type*} [Ring K] {V : Type*} [AddCommGroup V]
    [Module Kᵐᵒᵖ V] {m : ℕ} (b₁ b₂ : Module.Basis (Fin m) Kᵐᵒᵖ V) :
    (Matrix.of fun i j ↦ (b₁.repr (b₂ j) i).unop) *
      (Matrix.of fun i j ↦ (b₂.repr (b₁ j) i).unop) = 1 := by
  let Bm : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ (b₁.repr (b₂ j) i).unop
  let Binv : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ (b₂.repr (b₁ j) i).unop
  ext i k
  have hk : b₁ k = ∑ p : Fin m, op ((Bm * Binv) p k) • b₁ p := by
    calc
      b₁ k = ∑ j : Fin m, op (Binv j k) • b₂ j := basis_op_sum_repr b₂ b₁ k
      _ = ∑ j : Fin m, op (Binv j k) • ∑ p : Fin m, op (Bm p j) • b₁ p :=
            Finset.sum_congr rfl fun j _ ↦ by rw [basis_op_sum_repr b₁ b₂ j]; rfl
      _ = ∑ j : Fin m, ∑ p : Fin m, op (Bm p j * Binv j k) • b₁ p := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul, ← op_mul]
      _ = ∑ p : Fin m, op ((Bm * Binv) p k) • b₁ p := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.mul_apply, op_sum, Finset.sum_smul]
  have hrep := congrArg (fun v ↦ b₁.repr v i) hk
  rw [b₁.repr_self, Finsupp.single_apply, basis_repr_sum_smul b₁ _ i] at hrep
  by_cases hik : i = k
  · subst hik
    simpa using congrArg unop hrep.symm
  · simpa [hik, Ne.symm hik] using congrArg unop hrep.symm

private lemma sum_series_mul_C_matrix_mul {K : Type*} [Ring K] {σ : K →+* K} {m n : ℕ}
    (F₁ F₂ : Fin m → SkewSeries K σ) (B : Matrix (Fin m) (Fin m) K)
    (M : Matrix (Fin m) (Fin n) K)
    (hF : ∀ j : Fin m, F₂ j = ∑ i : Fin m, F₁ i * Ring.SkewFormalPowerSeries.C (B i j))
    (j : Fin n) :
    ∑ k : Fin m, F₂ k * Ring.SkewFormalPowerSeries.C (M k j) =
      ∑ i : Fin m, F₁ i * Ring.SkewFormalPowerSeries.C ((B * M) i j) := by
  calc
    ∑ k : Fin m, F₂ k * Ring.SkewFormalPowerSeries.C (M k j)
        = ∑ k : Fin m, (∑ i : Fin m, F₁ i * Ring.SkewFormalPowerSeries.C (B i k)) *
            Ring.SkewFormalPowerSeries.C (M k j) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hF k]
    _ = ∑ i : Fin m, F₁ i * Ring.SkewFormalPowerSeries.C ((B * M) i j) := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]

private lemma eq_of_sum_basis_mul_C_eq {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {V : Submodule Kᵐᵒᵖ (SkewSeries K σ)} (b : Module.Basis (Fin m) Kᵐᵒᵖ V)
    (c₁ c₂ : Fin m → K)
    (h : ∑ i : Fin m, (b i : SkewSeries K σ) * Ring.SkewFormalPowerSeries.C (c₁ i) =
      ∑ i : Fin m, (b i : SkewSeries K σ) * Ring.SkewFormalPowerSeries.C (c₂ i))
    (i : Fin m) : c₁ i = c₂ i := by
  have hsub : ∑ p : Fin m, op (c₁ p) • b p = ∑ p : Fin m, op (c₂ p) • b p := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, SetLike.val_smul, op_smul_def] using h
  have hrep := congrArg (fun v ↦ (b.repr v i).unop) hsub
  rw [basis_repr_sum_smul b _ i, basis_repr_sum_smul b _ i, unop_op, unop_op] at hrep
  exact hrep

/-- Theorem `(T)Reducedsimilar` (`L551–567`): any two reduced `σ`-linear representations of a
rational twisted series `f` are `σ`-similar. -/
theorem reduced_reps_sigmaSimilar {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R₁ R₂ : SigmaLinearRep σ m} {f : SkewSeries K σ}
    (h₁ : IsReduced R₁ f) (h₂ : IsReduced R₂ f) : SigmaSimilar R₁ R₂ := by
  obtain ⟨u₁, hu₁⟩ := exists_unit_one_sub_rep R₁
  obtain ⟨u₂, hu₂⟩ := exists_unit_one_sub_rep R₂
  let F₁ : Matrix (Fin 1) (Fin m) (SkewSeries K σ) :=
    R₁.X.map Ring.SkewFormalPowerSeries.C * (↑u₁⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ))
  let F₂ : Matrix (Fin 1) (Fin m) (SkewSeries K σ) :=
    R₂.X.map Ring.SkewFormalPowerSeries.C * (↑u₂⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ))
  let b₁ := basisOfReducedRep h₁ hu₁
  let b₂ := basisOfReducedRep h₂ hu₂
  let Bm : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ (b₁.repr (b₂ j) i).unop
  let Binv : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ (b₂.repr (b₁ j) i).unop
  have hBmBinv : Bm * Binv = 1 := basis_change_mul_eq_one b₁ b₂
  have hBinvBm : Binv * Bm = 1 := basis_change_mul_eq_one b₂ b₁
  let B : GL (Fin m) K := ⟨Bm, Binv, hBmBinv, hBinvBm⟩
  have hF_rel : ∀ j : Fin m,
      F₂ 0 j = ∑ i : Fin m, F₁ 0 i * Ring.SkewFormalPowerSeries.C (Bm i j) := fun j ↦ by
    have hval := congrArg Subtype.val (basis_op_sum_repr b₁ b₂ j)
    simp only [Submodule.coe_sum, SetLike.val_smul, op_smul_def] at hval
    rw [basisOfReducedRep_val h₂ hu₂ j] at hval
    change F₂ 0 j = ∑ x : Fin m, ((b₁ x : smallestStableSubspace f) : SkewSeries K σ) *
      Ring.SkewFormalPowerSeries.C (Bm x j) at hval
    rw [hval]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [basisOfReducedRep_val h₁ hu₁ x]
  have hX : R₂.X = R₁.X * (B : Matrix (Fin m) (Fin m) K) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change R₂.X 0 j = (R₁.X * Bm) 0 j
    rw [← coeff_zero_repRow R₂ hu₂ j]
    change (F₂ 0 j).coeff 0 = (R₁.X * Bm) 0 j
    rw [hF_rel j, coeff_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_mul_C', Function.iterate_zero_apply]
    exact congrArg (· * Bm k j) (coeff_zero_repRow R₁ hu₁ k)
  have hb₁F₁ : ∀ (c : Fin m → K),
      ∑ i : Fin m, ((b₁ i : smallestStableSubspace f) : SkewSeries K σ) *
          Ring.SkewFormalPowerSeries.C (c i) =
        ∑ i : Fin m, F₁ 0 i * Ring.SkewFormalPowerSeries.C (c i) := fun c ↦
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [b₁, F₁]
      rw [basisOfReducedRep_val h₁ hu₁ i]
  have hBmY : Bm * R₂.Y = R₁.Y := by
    have hev₁ := congrArg (fun M : Matrix (Fin 1) (Fin 1) (SkewSeries K σ) ↦ M 0 0)
      (evalSeries_eq_inv_one_sub R₁ hu₁)
    have hev₂ := congrArg (fun M : Matrix (Fin 1) (Fin 1) (SkewSeries K σ) ↦ M 0 0)
      (evalSeries_eq_inv_one_sub R₂ hu₂)
    rw [← isRep_iff_eq_evalSeries.mp h₁.isRep] at hev₁
    rw [← isRep_iff_eq_evalSeries.mp h₂.isRep] at hev₂
    have h00₁ : (F₁ * R₁.Y.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ)) 0 0 = f :=
      hev₁
    have h00₂ : (F₂ * R₂.Y.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ)) 0 0 = f :=
      hev₂
    have hf₁ : f = ∑ i : Fin m, F₁ 0 i * Ring.SkewFormalPowerSeries.C (R₁.Y i 0) := by
      rw [← h00₁, Matrix.mul_apply]; rfl
    have hf₂ : f = ∑ j : Fin m, F₂ 0 j * Ring.SkewFormalPowerSeries.C (R₂.Y j 0) := by
      rw [← h00₂, Matrix.mul_apply]; rfl
    have hsum :
        ∑ i : Fin m, F₁ 0 i * Ring.SkewFormalPowerSeries.C ((Bm * R₂.Y) i 0) =
          ∑ i : Fin m, F₁ 0 i * Ring.SkewFormalPowerSeries.C (R₁.Y i 0) :=
      (sum_series_mul_C_matrix_mul (F₁ 0) (F₂ 0) Bm R₂.Y hF_rel 0).symm.trans
        (hf₂.symm.trans hf₁)
    ext i j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact eq_of_sum_basis_mul_C_eq b₁ _ _ ((hb₁F₁ _).trans (hsum.trans (hb₁F₁ _).symm)) i
  have hY : R₂.Y = (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * R₁.Y := by
    calc R₂.Y = (Binv * Bm) * R₂.Y := by rw [hBinvBm, Matrix.one_mul]
      _ = (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * R₁.Y := by rw [Matrix.mul_assoc, hBmY]; rfl
  have hBmA : Bm * R₂.A = R₁.A * Bm.map σ := by
    ext i j
    have hshift_eq :
        ∑ p : Fin m, F₁ 0 p * Ring.SkewFormalPowerSeries.C ((Bm * R₂.A) p j) =
          ∑ p : Fin m, F₁ 0 p * Ring.SkewFormalPowerSeries.C ((R₁.A * Bm.map σ) p j) := by
      have hlhs : shift (F₂ 0 j) =
          ∑ p : Fin m, F₁ 0 p * Ring.SkewFormalPowerSeries.C ((Bm * R₂.A) p j) := by
        rw [shift_repRow R₂ hu₂ j]
        exact sum_series_mul_C_matrix_mul (F₁ 0) (F₂ 0) Bm R₂.A hF_rel j
      have hrhs : shift (F₂ 0 j) =
          ∑ p : Fin m, F₁ 0 p * Ring.SkewFormalPowerSeries.C ((R₁.A * Bm.map σ) p j) := by
        rw [hF_rel j, ← shiftLinearMap_apply, map_sum]
        simp_rw [shiftLinearMap_apply, shift_mul_C, ← Matrix.map_apply]
        exact sum_series_mul_C_matrix_mul (F₁ 0) (fun k ↦ shift (F₁ 0 k)) R₁.A (Bm.map σ)
          (fun k ↦ shift_repRow R₁ hu₁ k) j
      exact hlhs.symm.trans hrhs
    exact eq_of_sum_basis_mul_C_eq b₁ _ _ ((hb₁F₁ _).trans (hshift_eq.trans (hb₁F₁ _).symm)) i
  have hA : R₂.A = (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * R₁.A *
      (B : Matrix (Fin m) (Fin m) K).map σ := by
    calc R₂.A = (Binv * Bm) * R₂.A := by rw [hBinvBm, Matrix.one_mul]
      _ = (↑B⁻¹ : Matrix (Fin m) (Fin m) K) * R₁.A * (B : Matrix (Fin m) (Fin m) K).map σ := by
          rw [Matrix.mul_assoc, hBmA, ← Matrix.mul_assoc]; rfl
  exact ⟨B, hX, hA, hY⟩

end SigmaSimilarity

section NonSurjectiveWitness

/-- The indeterminate `T` embedded into `FractionRing (Polynomial ℚ)`. -/
noncomputable def ratFuncAlpha : FractionRing (Polynomial ℚ) :=
  algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X

/-- Unfolding formula for `ratFuncAlpha`. -/
theorem ratFuncAlpha_def :
    ratFuncAlpha = algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X := by
  rfl

/-- `ratFuncAlpha` is nonzero in `FractionRing (Polynomial ℚ)`. -/
theorem ratFuncAlpha_ne_zero : ratFuncAlpha ≠ 0 := by
  rw [ratFuncAlpha_def, ne_eq, IsFractionRing.to_map_eq_zero_iff]
  exact Polynomial.X_ne_zero

/-- A concrete `1`-dimensional `σ`-linear representation over `FractionRing (Polynomial ℚ)`
with non-surjective endomorphism `σ = (TauCeti.OreExtension.ratFuncSqTwist : _ →+* _)`. -/
noncomputable def ratFuncWitnessRep :
    SigmaLinearRep
      (TauCeti.OreExtension.ratFuncSqTwist :
        FractionRing (Polynomial ℚ) →+* FractionRing (Polynomial ℚ)) 1 where
  X := ![![1]]
  A := ![![ratFuncAlpha]]
  Y := ![![1]]

/-- Unfolding formula for `ratFuncWitnessRep.X`. -/
theorem ratFuncWitnessRep_X : ratFuncWitnessRep.X = ![![1]] := by rfl

/-- Unfolding formula for `ratFuncWitnessRep.A`. -/
theorem ratFuncWitnessRep_A : ratFuncWitnessRep.A = ![![ratFuncAlpha]] := by rfl

/-- Unfolding formula for `ratFuncWitnessRep.Y`. -/
theorem ratFuncWitnessRep_Y : ratFuncWitnessRep.Y = ![![1]] := by rfl

/-- The concrete nonzero rational twisted series `(1 - C ratFuncAlpha * X)⁻¹` over
`FractionRing (Polynomial ℚ)` with non-surjective twist `ratFuncSqTwist`. -/
noncomputable def ratFuncWitnessSeries :
    SkewSeries (FractionRing (Polynomial ℚ))
      (TauCeti.OreExtension.ratFuncSqTwist :
        FractionRing (Polynomial ℚ) →+* FractionRing (Polynomial ℚ)) :=
  ratFuncWitnessRep.evalSeries

/-- Unfolding formula for `ratFuncWitnessSeries`. -/
theorem ratFuncWitnessSeries_def : ratFuncWitnessSeries = ratFuncWitnessRep.evalSeries := by rfl

/-- `ratFuncWitnessRep` represents `ratFuncWitnessSeries`. -/
theorem isRep_ratFuncWitnessRep : IsRep ratFuncWitnessRep ratFuncWitnessSeries :=
  isRep_iff.mpr fun _ ↦ by rw [ratFuncWitnessSeries_def, SigmaLinearRep.coeff_evalSeries]

private lemma evalCoeff_one_dim_zero {K : Type*} [Ring K] {σ : K →+* K}
    (R : SigmaLinearRep σ 1) (hX : R.X = ![![1]]) (hY : R.Y = ![![1]]) :
    R.evalCoeff 0 = 1 := by
  rw [SigmaLinearRep.evalCoeff_def, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
    Fin.sum_univ_one, sigmaProd_zero, Matrix.one_apply_eq, Matrix.map_apply, hX, hY]
  simp

private lemma evalCoeff_one_dim_one {K : Type*} [Ring K] {σ : K →+* K} (a : K)
    (R : SigmaLinearRep σ 1) (hX : R.X = ![![1]]) (hA : R.A = ![![a]]) (hY : R.Y = ![![1]]) :
    R.evalCoeff 1 = a := by
  rw [SigmaLinearRep.evalCoeff_def, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
    Fin.sum_univ_one, sigmaProd_succ, sigmaProd_zero, Matrix.one_mul, Matrix.map_apply,
    Matrix.map_apply, hX, hA, hY]
  simp

/-- The constant term of `ratFuncWitnessSeries` equals `1`. -/
@[simp]
theorem coeff_zero_ratFuncWitnessSeries : ratFuncWitnessSeries.coeff 0 = 1 := by
  rw [ratFuncWitnessSeries_def, SigmaLinearRep.coeff_evalSeries]
  exact evalCoeff_one_dim_zero ratFuncWitnessRep ratFuncWitnessRep_X ratFuncWitnessRep_Y

/-- The degree-`1` coefficient of `ratFuncWitnessSeries` equals `ratFuncAlpha`. -/
@[simp]
theorem coeff_one_ratFuncWitnessSeries : ratFuncWitnessSeries.coeff 1 = ratFuncAlpha := by
  rw [ratFuncWitnessSeries_def, SigmaLinearRep.coeff_evalSeries]
  exact evalCoeff_one_dim_one ratFuncAlpha ratFuncWitnessRep ratFuncWitnessRep_X
    ratFuncWitnessRep_A ratFuncWitnessRep_Y

/-- `ratFuncWitnessSeries` is nonzero. -/
theorem ratFuncWitnessSeries_ne_zero : ratFuncWitnessSeries ≠ 0 := by
  intro h0
  have h1 := congrArg (fun f : SkewSeries (FractionRing (Polynomial ℚ))
    (TauCeti.OreExtension.ratFuncSqTwist :
      FractionRing (Polynomial ℚ) →+* FractionRing (Polynomial ℚ)) ↦ f.coeff 0) h0
  simp at h1

private lemma one_sub_C_mul_X_mul_evalSeries {K : Type*} [Field K] {σ : K →+* K} (a : K)
    (R : SigmaLinearRep σ 1) (hX : R.X = ![![1]]) (hA : R.A = ![![a]])
    (hY : R.Y = ![![1]]) :
    (1 - Ring.SkewFormalPowerSeries.C a * Ring.SkewFormalPowerSeries.X) * R.evalSeries = 1 ∧
      R.evalSeries * (1 - Ring.SkewFormalPowerSeries.C a * Ring.SkewFormalPowerSeries.X) = 1 := by
  obtain ⟨u, hu⟩ := exists_unit_one_sub_rep R
  have hmap1 : ∀ M : Matrix (Fin 1) (Fin 1) K, M = ![![1]] →
      M.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) = 1 := fun M hM ↦ by
    refine Matrix.ext fun i j ↦ ?_
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    rw [Matrix.map_apply, hM]; simp
  have hmat : R.X.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) *
      (↑u⁻¹ : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) *
      R.Y.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) =
      (↑u⁻¹ : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) := by
    rw [hmap1 R.X hX, hmap1 R.Y hY, Matrix.one_mul, Matrix.mul_one]
  have huinv : (↑u⁻¹ : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) 0 0 = R.evalSeries := by
    have h00 := congrFun (congrFun (evalSeries_eq_inv_one_sub R hu) 0) 0
    have hmat00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (SkewSeries K σ) ↦ M 0 0) hmat
    exact hmat00.symm.trans h00
  have hu00 : (u : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) 0 0 =
      1 - Ring.SkewFormalPowerSeries.C a * Ring.SkewFormalPowerSeries.X := by
    rw [hu, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.map_apply, hA, Matrix.scalar_apply]
    simp
  have hL := congrArg (fun M : Matrix (Fin 1) (Fin 1) (SkewSeries K σ) ↦ M 0 0) u.mul_inv
  have hR := congrArg (fun M : Matrix (Fin 1) (Fin 1) (SkewSeries K σ) ↦ M 0 0) u.inv_mul
  rw [Matrix.mul_apply, Fin.sum_univ_one, hu00, huinv, Matrix.one_apply_eq] at hL
  rw [Matrix.mul_apply, Fin.sum_univ_one, huinv, hu00, Matrix.one_apply_eq] at hR
  exact ⟨hL, hR⟩

/-- Left inverse identity `(1 - C ratFuncAlpha * X) * ratFuncWitnessSeries = 1`. -/
theorem one_sub_C_mul_X_mul_ratFuncWitnessSeries :
    (1 - Ring.SkewFormalPowerSeries.C ratFuncAlpha * Ring.SkewFormalPowerSeries.X) *
      ratFuncWitnessSeries = 1 := by
  rw [ratFuncWitnessSeries_def]
  exact (one_sub_C_mul_X_mul_evalSeries ratFuncAlpha ratFuncWitnessRep
    ratFuncWitnessRep_X ratFuncWitnessRep_A ratFuncWitnessRep_Y).1

/-- Right inverse identity `ratFuncWitnessSeries * (1 - C ratFuncAlpha * X) = 1`. -/
theorem ratFuncWitnessSeries_mul_one_sub_C_mul_X :
    ratFuncWitnessSeries *
      (1 - Ring.SkewFormalPowerSeries.C ratFuncAlpha * Ring.SkewFormalPowerSeries.X) = 1 := by
  rw [ratFuncWitnessSeries_def]
  exact (one_sub_C_mul_X_mul_evalSeries ratFuncAlpha ratFuncWitnessRep
    ratFuncWitnessRep_X ratFuncWitnessRep_A ratFuncWitnessRep_Y).2

private lemma isRational_of_one_sub_C_mul_X_mul_eq_one {K : Type*} [Field K] {σ : K →+* K}
    (a : K) {f : SkewSeries K σ}
    (hf : (1 - Ring.SkewFormalPowerSeries.C a * Ring.SkewFormalPowerSeries.X) * f = 1) :
    IsRational f := by
  let P : SkewPoly K σ := 1 - TauCeti.OreExtension.C a * TauCeti.OreExtension.X
  have hP0 : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : SkewPoly K σ ↦ (polyToSeries K σ p).coeff 0) h0
    simp [P] at hc
  rw [isRational_iff]
  refine ⟨P, 1, hP0, ?_⟩
  simpa [P] using hf

/-- `ratFuncWitnessSeries` is rational over `FractionRing (Polynomial ℚ)` with twist
`ratFuncSqTwist.toRingHom`. -/
theorem isRational_ratFuncWitnessSeries : IsRational ratFuncWitnessSeries :=
  isRational_of_one_sub_C_mul_X_mul_eq_one ratFuncAlpha
    one_sub_C_mul_X_mul_ratFuncWitnessSeries

/-- `ratFuncWitnessSeries` is `σ`-recognizable for `σ = ratFuncSqTwist.toRingHom`. -/
theorem isRecognizable_ratFuncWitnessSeries : IsRecognizable ratFuncWitnessSeries :=
  isRecognizable_iff.mpr ⟨1, ratFuncWitnessRep, isRep_ratFuncWitnessRep⟩

/-- `ratFuncWitnessRep` is a reduced `1`-dimensional `σ`-linear representation of
`ratFuncWitnessSeries`. -/
theorem isReduced_ratFuncWitnessRep : IsReduced ratFuncWitnessRep ratFuncWitnessSeries :=
  isReduced_iff.mpr ⟨isRep_ratFuncWitnessRep,
    fun _ _ hR' ↦ one_le_dim_of_isRep_ne_zero ratFuncWitnessSeries_ne_zero hR'⟩

/-- The rank `seriesNatRank ratFuncWitnessSeries` equals `1`. -/
theorem seriesNatRank_ratFuncWitnessSeries : seriesNatRank ratFuncWitnessSeries = 1 :=
  rank_eq_dim_of_isReduced isReduced_ratFuncWitnessRep

/-- The twist endomorphism `TauCeti.OreExtension.ratFuncSqTwist.toRingHom` is not surjective. -/
theorem not_surjective_ratFuncSqTwist_ringHom :
    ¬ Function.Surjective TauCeti.OreExtension.ratFuncSqTwist.toRingHom :=
  TauCeti.OreExtension.not_surjective_ratFuncSqTwist

end NonSurjectiveWitness

end Papers.arxiv_2202_11131
