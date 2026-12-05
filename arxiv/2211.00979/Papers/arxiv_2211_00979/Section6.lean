module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Geng, Shoumin Liu, Xumin Wang,
   "Characteristic polynomials and finitely dimensional representations of simple Lie Algebras",
   arXiv:2211.00979, https://arxiv.org/abs/2211.00979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.LieCharPoly.BorelSpectral
public import PaperLib.Algebra.LieCharPoly.Sl2CharPoly
public import Mathlib.Algebra.Lie.CartanCriterion
public import Papers.arxiv_2211_00979.Section2
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Basis
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.DiagonalCartan
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Killing
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan

import PaperLib.Algebra.Lie.UnitarySimple
import PaperLib.Algebra.LieCharPoly.Solvable
import PaperLib.Algebra.LieCharPoly.SolvableSplitting
import Mathlib.Algebra.Lie.Semisimple.Basic
import TauCeti.Algebra.Lie.CartanExists

/-!
# Section 6: Borel Subalgebras, Parabolic Subalgebras, and Spectral Matrix

Formalization of Section 6 ("Borel subalgebras, parabolic subalgebras and spectral matrix",
`main.tex`, lines 839–947) of Amin Geng, Shoumin Liu, and
Xumin Wang, *Characteristic polynomials and finitely dimensional representations of simple Lie
Algebras* (`arXiv:2211.00979`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_00979.def6_1_isSpectralMatrix`,
  `Papers.arxiv_2211_00979.def6_1_spectralMatrix`,
  `Papers.arxiv_2211_00979.def6_1_isSpectralMatrix_transpose_rank`,
  `Papers.arxiv_2211_00979.def6_1_exists_isSpectralMatrix_of_isSolvable`,
  `Papers.arxiv_2211_00979.def6_1_isSpectralMatrix_spectralMatrix_of_isSolvable`,
  `Papers.arxiv_2211_00979.def6_1_rank_spectralMatrix_basisChange`:
  spectral matrices of solvable Lie algebras, row vs. column factorizations, existence via
  Hu–Zhang splitting, and basis invariance of spectral-matrix rank.
* `Papers.arxiv_2211_00979.thm6_2_charPoly_borelSubalgebra`,
  `Papers.arxiv_2211_00979.thm6_2_charPoly_borelSubalgebra_adapted`,
  `Papers.arxiv_2211_00979.thm6_2_isBorelSubalgebra`,
  `Papers.arxiv_2211_00979.thm6_2_rank_isSpectralMatrix_borelSubalgebra`,
  `Papers.arxiv_2211_00979.thm6_2_rank_spectralMatrix_borelSubalgebra`,
  `Papers.arxiv_2211_00979.thm6_2_rank_spectralMatrix_of_eq_sup_rootSpace`,
  `Papers.arxiv_2211_00979.thm6_2_rank_spectralMatrix_of_eq_sup_span_rootVectors`,
  `Papers.arxiv_2211_00979.thm6_2_exists_borelSubalgebra_rank_spectralMatrix`:
  adjoint characteristic polynomial and spectral-matrix rank `dim H` of a Borel subalgebra of a
  finite-dimensional simple complex Lie algebra.
* `Papers.arxiv_2211_00979.rem6_3_nilradical_borelSubalgebra`:
  identification of `Nil(B)` with the positive root spaces and equality
  `rank λ_B = dim B - dim Nil(B) = dim (B / Nil(B))`.
* `Papers.arxiv_2211_00979.thm6_4_isBorelSubalgebra_iff_forall_splitsLinear`,
  `Papers.arxiv_2211_00979.thm6_4_isBorelSubalgebra_iff_forall_splitsLinear_univ`,
  `Papers.arxiv_2211_00979.thm6_4_isBorelSubalgebra_iff_splitsLinear_adjoint`,
  `Papers.arxiv_2211_00979.thm6_4_isBorelSubalgebra_iff_splitsLinear_ambient`,
  `Papers.arxiv_2211_00979.thm6_4_isBorelSubalgebra_iff_splitsLinear_of_isFaithful`:
  characterization of Borel subalgebras among parabolic subalgebras of a complex Lie algebra
  (in particular, a complex simple Lie algebra) via linear splitting of characteristic polynomials.
* `Papers.arxiv_2211_00979.typeD4_borelSubalgebra_witness`,
  `Papers.arxiv_2211_00979.typeD4_top_parabolic_nonBorel_witness`,
  `Papers.arxiv_2211_00979.sl2_isSimple`,
  `Papers.arxiv_2211_00979.sl2BorelBasis`,
  `Papers.arxiv_2211_00979.sl2_borelSubalgebra_witness`,
  `Papers.arxiv_2211_00979.sl2_top_parabolic_nonBorel_witness`:
  non-degenerate intended-domain witnesses on `typeD (Fin 4) ℂ` and `sl (Fin 2) ℂ`.

## Source correspondence

In `main.tex` (Section 6, lines 839–947):
* Definition 6.1 (`respro`, lines 842–853): `def6_1_isSpectralMatrix`, `def6_1_spectralMatrix`,
  `def6_1_isSpectralMatrix_transpose_rank`, `def6_1_exists_isSpectralMatrix_of_isSolvable`,
  `def6_1_isSpectralMatrix_spectralMatrix_of_isSolvable`,
  `def6_1_rank_eq_of_isSpectralMatrix`, `def6_1_rank_spectralMatrix_eq_of_isSpectralMatrix`,
  `def6_1_rank_spectralMatrix_basisChange`.
* Theorem 6.2 (`2ton`, lines 858–922): `thm6_2_charPoly_borelSubalgebra`,
  `thm6_2_charPoly_borelSubalgebra_adapted`, `thm6_2_isBorelSubalgebra`,
  `thm6_2_rank_isSpectralMatrix_borelSubalgebra`,
  `thm6_2_rank_isSpectralMatrix_transpose_borelSubalgebra`,
  `thm6_2_rank_isSpectralMatrix_column_borelSubalgebra`,
  `thm6_2_rank_spectralMatrix_borelSubalgebra`, `thm6_2_rank_spectralMatrix_of_eq_sup_rootSpace`,
  `thm6_2_rank_spectralMatrix_of_eq_sup_span_rootVectors`,
  `thm6_2_exists_borelSubalgebra_rank_spectralMatrix`.
* Remark 6.3 (lines 924–927): `rem6_3_nilradical_borelSubalgebra`,
  `rem6_3_rank_isSpectralMatrix_nilradical_quotient`.
* Theorem 6.4 (lines 930–941): `thm6_4_isBorelSubalgebra_iff_forall_splitsLinear`,
  `thm6_4_isBorelSubalgebra_iff_forall_splitsLinear_univ`,
  `thm6_4_isBorelSubalgebra_iff_splitsLinear_adjoint`,
  `thm6_4_isBorelSubalgebra_iff_splitsLinear_ambient`,
  `thm6_4_isBorelSubalgebra_iff_splitsLinear_of_isFaithful`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_00979

open LieAlgebra LieModule
open scoped Matrix

/-! ### 1. Spectral matrix of a solvable Lie algebra (Definition 6.1) -/

section Def6_1

/-- A matrix `M : Matrix ι ι ℂ` is a **spectral matrix** of a finite-dimensional complex Lie
algebra `L` with respect to a basis `B : Module.Basis ι ℂ L` when its rows encode the linear
factors of `def2_1_charPoly L L B`:
`def2_1_charPoly L L B = ∏ i, MvPolynomial.monicLinearPoly (M i)`. -/
def def6_1_isSpectralMatrix {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [Fintype ι] (B : Module.Basis ι ℂ L) (M : Matrix ι ι ℂ) : Prop :=
  LieModule.IsSpectralMatrix B M

/-- Definitional characterization of `def6_1_isSpectralMatrix`. -/
theorem def6_1_isSpectralMatrix_def {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [Fintype ι] (B : Module.Basis ι ℂ L) :
    def6_1_isSpectralMatrix B = LieModule.IsSpectralMatrix B :=
  (rfl)

/-- Unfolding characterization of `def6_1_isSpectralMatrix` in terms of `def2_1_charPoly`. -/
@[simp, grind =]
theorem def6_1_isSpectralMatrix_iff {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [Fintype ι] (B : Module.Basis ι ℂ L) (M : Matrix ι ι ℂ) :
    def6_1_isSpectralMatrix B M ↔
      def2_1_charPoly L L B = ∏ i : ι, MvPolynomial.monicLinearPoly (M i) := by
  rw [def6_1_isSpectralMatrix_def, LieModule.isSpectralMatrix_iff, def2_1_charPoly_def]

/-- Column-vs-row spectral-matrix equivalence: if the columns `fun i ↦ M i j` give the linear
factors `def2_1_charPoly L L B = ∏ j, MvPolynomial.monicLinearPoly (fun i ↦ M i j)`, then `Mᵀ`
is a spectral matrix for `B` and `M.rank = Mᵀ.rank`. -/
theorem def6_1_isSpectralMatrix_transpose_rank {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [Fintype ι] (B : Module.Basis ι ℂ L) (M : Matrix ι ι ℂ)
    (hM : def2_1_charPoly L L B =
      ∏ j : ι, MvPolynomial.monicLinearPoly (fun i ↦ M i j)) :
    def6_1_isSpectralMatrix B Mᵀ ∧ M.rank = Mᵀ.rank := by
  refine ⟨?_, (Matrix.rank_transpose M).symm⟩
  rw [def6_1_isSpectralMatrix_iff]
  exact hM

/-- Column-convention characterization of `def6_1_isSpectralMatrix B Mᵀ`. -/
theorem def6_1_isSpectralMatrix_transpose_iff {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [Fintype ι] (B : Module.Basis ι ℂ L) (M : Matrix ι ι ℂ) :
    def6_1_isSpectralMatrix B Mᵀ ↔
      def2_1_charPoly L L B = ∏ j : ι, MvPolynomial.monicLinearPoly (fun i ↦ M i j) := by
  rw [def6_1_isSpectralMatrix_iff]
  rfl

/-- Canonical choice of a spectral matrix for `L` with respect to a basis `B`, defaulting to `0`
when the adjoint characteristic polynomial does not split linearly. -/
noncomputable def def6_1_spectralMatrix {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [Fintype ι] (B : Module.Basis ι ℂ L) : Matrix ι ι ℂ :=
  LieModule.spectralMatrix B

/-- Definitional characterization of `def6_1_spectralMatrix`. -/
theorem def6_1_spectralMatrix_def {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [Fintype ι] (B : Module.Basis ι ℂ L) :
    def6_1_spectralMatrix B = LieModule.spectralMatrix B :=
  (rfl)

/-- Every finite-dimensional solvable complex Lie algebra admits a spectral matrix with respect to
any basis `B`. -/
theorem def6_1_exists_isSpectralMatrix_of_isSolvable {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSolvable L] [Fintype ι]
    (B : Module.Basis ι ℂ L) :
    ∃ M : Matrix ι ι ℂ, def6_1_isSpectralMatrix B M := by
  have hsplit : MvPolynomial.SplitsLinear (LieModule.charPoly ℂ L L B) :=
    LieModule.splitsLinear_charPoly_of_isSolvable_of_isAlgClosed B
  obtain ⟨M, hM⟩ :=
    (LieModule.splitsLinear_charPoly_adjoint_iff_exists_isSpectralMatrix B).mp hsplit
  exact ⟨M, by rwa [def6_1_isSpectralMatrix_def]⟩

/-- For any finite-dimensional solvable complex Lie algebra `L` with basis `B`, the canonical
matrix `def6_1_spectralMatrix B` is a spectral matrix for `B`. -/
theorem def6_1_isSpectralMatrix_spectralMatrix_of_isSolvable {L ι : Type*} [LieRing L]
    [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSolvable L] [Fintype ι]
    (B : Module.Basis ι ℂ L) :
    def6_1_isSpectralMatrix B (def6_1_spectralMatrix B) := by
  rw [def6_1_isSpectralMatrix_def, def6_1_spectralMatrix_def]
  exact LieModule.isSpectralMatrix_spectralMatrix
    (LieModule.splitsLinear_charPoly_of_isSolvable_of_isAlgClosed B)

/-- Any two spectral matrices of `L` (possibly with respect to different bases `B₁` and `B₂`) have
the same matrix rank. -/
theorem def6_1_rank_eq_of_isSpectralMatrix {L ι₁ ι₂ : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [Fintype ι₁] [Fintype ι₂] {B₁ : Module.Basis ι₁ ℂ L}
    {B₂ : Module.Basis ι₂ ℂ L} {M₁ : Matrix ι₁ ι₁ ℂ} {M₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : def6_1_isSpectralMatrix B₁ M₁) (h₂ : def6_1_isSpectralMatrix B₂ M₂) :
    M₁.rank = M₂.rank := by
  rw [def6_1_isSpectralMatrix_def] at h₁ h₂
  exact LieModule.rank_eq_of_isSpectralMatrix h₁ h₂

/-- Every spectral matrix `M` with respect to `B` has the same rank as
`def6_1_spectralMatrix B`. -/
theorem def6_1_rank_spectralMatrix_eq_of_isSpectralMatrix {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [Fintype ι] {B : Module.Basis ι ℂ L} {M : Matrix ι ι ℂ}
    (hM : def6_1_isSpectralMatrix B M) :
    (def6_1_spectralMatrix B).rank = M.rank := by
  rw [def6_1_spectralMatrix_def]
  rw [def6_1_isSpectralMatrix_def] at hM
  exact LieModule.rank_spectralMatrix_eq_of_isSpectralMatrix hM

/-- Basis invariance of the canonical spectral-matrix rank `(def6_1_spectralMatrix B).rank`. -/
theorem def6_1_rank_spectralMatrix_basisChange {L ι₁ ι₂ : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [Fintype ι₁] [Fintype ι₂]
    (B₁ : Module.Basis ι₁ ℂ L) (B₂ : Module.Basis ι₂ ℂ L) :
    (def6_1_spectralMatrix B₁).rank = (def6_1_spectralMatrix B₂).rank := by
  rw [def6_1_spectralMatrix_def, def6_1_spectralMatrix_def]
  exact LieModule.rank_spectralMatrix_basisChange B₁ B₂

end Def6_1

/-! ### 2. Borel subalgebras: characteristic polynomial, spectral rank, and nilradical -/

section Thm6_2_Rem6_3

/-- Adjoint multivariable characteristic polynomial of the standard Borel subalgebra
`B₀ = TauCeti.borelSubalgebra H b` of a finite-dimensional simple complex Lie algebra `L`:
`z₀^{dim H} ∏_{α ∈ Φ⁺} (z₀ + ∑_i borelCharacter α (B_i) z_i)`. -/
theorem thm6_2_charPoly_borelSubalgebra {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    [Fintype ι] (B : Module.Basis ι ℂ (TauCeti.borelSubalgebra H b)) :
    def2_1_charPoly (TauCeti.borelSubalgebra H b) (TauCeti.borelSubalgebra H b) B =
      MvPolynomial.X none ^ Module.finrank ℂ H *
        ∏ α ∈ TauCeti.posRootsFinset (LieAlgebra.IsKilling.rootSystem H) b,
          MvPolynomial.monicLinearPoly
            (fun i ↦ TauCeti.borelCharacter H b (α : Module.Dual ℂ H) (B i)) := by
  rw [def2_1_charPoly_def]
  exact LieModule.charPoly_borelSubalgebra H b B

/-- Adapted-basis form of `thm6_2_charPoly_borelSubalgebra`: for an ordered basis
`B : Module.Basis (ιH ⊕ ιN) ℂ (TauCeti.borelSubalgebra H b)` extending a basis `bH` of `H` by
elements of `TauCeti.positiveNilradical H b`, only the Cartan variables `some (.inl i)` enter:
`z₀^{dim H} ∏_{α ∈ Φ⁺} (z₀ + ∑_i α(h_i) z_i)`. -/
theorem thm6_2_charPoly_borelSubalgebra_adapted {L ιH ιN : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    [Fintype ιH] [Fintype ιN] (bH : Module.Basis ιH ℂ H)
    (B : Module.Basis (ιH ⊕ ιN) ℂ (TauCeti.borelSubalgebra H b))
    (hB_cartan : ∀ i : ιH, (B (.inl i) : L) = (bH i : L))
    (hB_nil : ∀ j : ιN, (B (.inr j) : L) ∈ TauCeti.positiveNilradical H b) :
    def2_1_charPoly (TauCeti.borelSubalgebra H b) (TauCeti.borelSubalgebra H b) B =
      MvPolynomial.X none ^ Module.finrank ℂ H *
        ∏ α ∈ TauCeti.posRootsFinset (LieAlgebra.IsKilling.rootSystem H) b,
          MvPolynomial.monicLinearPoly
            (Sum.elim (fun i ↦ (α : Module.Dual ℂ H) (bH i)) (fun _ ↦ 0)) := by
  rw [thm6_2_charPoly_borelSubalgebra]
  congr 1
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  congr 1
  funext k
  cases k with
  | inl i =>
    have hmem : ((B (.inl i) : TauCeti.borelSubalgebra H b) : L) ∈ H := by
      rw [hB_cartan i]
      exact (bH i).2
    rw [TauCeti.borelCharacter_apply_of_mem_cartan H b _ hmem, Sum.elim_inl]
    congr 1
    exact Subtype.ext (hB_cartan i)
  | inr j =>
    rw [TauCeti.borelCharacter_apply_of_mem_positiveNilradical H b _ (hB_nil j), Sum.elim_inr]

/-- Every standard Borel subalgebra `TauCeti.borelSubalgebra H b` of a finite-dimensional simple
complex Lie algebra is a Borel subalgebra (maximal solvable Lie subalgebra). -/
theorem thm6_2_isBorelSubalgebra {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) :
    (TauCeti.borelSubalgebra H b).IsBorelSubalgebra ℂ :=
  LieSubalgebra.isBorelSubalgebra_borelSubalgebra H b

/-- Every standard Borel subalgebra `TauCeti.borelSubalgebra H b` of a finite-dimensional simple
complex Lie algebra is solvable. -/
theorem thm6_2_isSolvable_borelSubalgebra {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) :
    LieAlgebra.IsSolvable (TauCeti.borelSubalgebra H b) :=
  (thm6_2_isBorelSubalgebra H b).isSolvable

/-- **Theorem 6.2 (row spectral-matrix convention)**: every spectral matrix `M` of
`TauCeti.borelSubalgebra H b` has rank equal to `Module.finrank ℂ H`. -/
theorem thm6_2_rank_isSpectralMatrix_borelSubalgebra {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    [Fintype ι] {B : Module.Basis ι ℂ (TauCeti.borelSubalgebra H b)}
    {M : Matrix ι ι ℂ} (hM : def6_1_isSpectralMatrix B M) :
    M.rank = Module.finrank ℂ H := by
  rw [def6_1_isSpectralMatrix_def] at hM
  exact LieModule.rank_of_isSpectralMatrix_borelSubalgebra H b hM

/-- **Theorem 6.2 (transpose spectral-matrix convention)**: if `Mᵀ` is a spectral matrix of
`TauCeti.borelSubalgebra H b`, then `M.rank = Module.finrank ℂ H`. -/
theorem thm6_2_rank_isSpectralMatrix_transpose_borelSubalgebra {L ι : Type*} [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    [Fintype ι] {B : Module.Basis ι ℂ (TauCeti.borelSubalgebra H b)}
    {M : Matrix ι ι ℂ} (hM : def6_1_isSpectralMatrix B Mᵀ) :
    M.rank = Module.finrank ℂ H := by
  rw [← Matrix.rank_transpose]
  exact thm6_2_rank_isSpectralMatrix_borelSubalgebra H b hM

/-- **Theorem 6.2 (column spectral-matrix convention)**: if the columns of `M` form the linear
factors of `def2_1_charPoly` on `TauCeti.borelSubalgebra H b`, then `M.rank = Module.finrank ℂ H`.
-/
theorem thm6_2_rank_isSpectralMatrix_column_borelSubalgebra {L ι : Type*} [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    [Fintype ι] {B : Module.Basis ι ℂ (TauCeti.borelSubalgebra H b)}
    {M : Matrix ι ι ℂ}
    (hM : def2_1_charPoly (TauCeti.borelSubalgebra H b) (TauCeti.borelSubalgebra H b) B =
      ∏ j : ι, MvPolynomial.monicLinearPoly (fun i ↦ M i j)) :
    M.rank = Module.finrank ℂ H :=
  thm6_2_rank_isSpectralMatrix_transpose_borelSubalgebra H b
    ((def6_1_isSpectralMatrix_transpose_rank B M hM).1)

/-- **Theorem 6.2 (canonical spectral matrix)**: for every basis `B` of
`TauCeti.borelSubalgebra H b`, `(def6_1_spectralMatrix B).rank = Module.finrank ℂ H`. -/
theorem thm6_2_rank_spectralMatrix_borelSubalgebra {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    [Fintype ι] (B : Module.Basis ι ℂ (TauCeti.borelSubalgebra H b)) :
    (def6_1_spectralMatrix B).rank = Module.finrank ℂ H := by
  rw [def6_1_spectralMatrix_def]
  exact (LieModule.rank_spectralMatrix_borelSubalgebra H b B).1

/-- **Theorem 6.2 (explicit root-space sum)**: any Lie subalgebra `B_sub` of `L` with underlying
subspace `H ⊔ ⨆ α ∈ Φ⁺, L_α` is a Borel subalgebra of `L` whose canonical spectral matrix and every
spectral matrix have rank equal to `Module.finrank ℂ H`. -/
theorem thm6_2_rank_spectralMatrix_of_eq_sup_rootSpace {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) (B_sub : LieSubalgebra ℂ L)
    (hB_eq : (B_sub : Submodule ℂ L) = (H : Submodule ℂ L) ⊔
      ⨆ α ∈ TauCeti.posRootsFinset (LieAlgebra.IsKilling.rootSystem H) b,
        (rootSpace H (α.1 : H → ℂ)).toSubmodule)
    [Fintype ι] (B : Module.Basis ι ℂ B_sub) :
    B_sub.IsBorelSubalgebra ℂ ∧ (def6_1_spectralMatrix B).rank = Module.finrank ℂ H ∧
      ∀ {M : Matrix ι ι ℂ}, def6_1_isSpectralMatrix B M → M.rank = Module.finrank ℂ H := by
  have hnil : (⨆ α ∈ TauCeti.posRootsFinset (LieAlgebra.IsKilling.rootSystem H) b,
      (rootSpace H (α.1 : H → ℂ)).toSubmodule) =
      (TauCeti.positiveNilradical H b : Submodule ℂ L) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun α ↦ iSup_le fun hα x hx ↦ ?_
      exact TauCeti.mem_positiveNilradical_of_mem_rootSpace H b
        ((TauCeti.mem_posRootsFinset (LieAlgebra.IsKilling.rootSystem H) b α).mp hα) hx
    · intro x hx
      change x ∈ TauCeti.positiveNilradical H b at hx
      rw [TauCeti.mem_positiveNilradical, TauCeti.rootSpaceSpan_eq_iSup] at hx
      have hx' : x ∈ (⨆ α : TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem H) b,
          rootSpace H ((α : H.root) : H → ℂ)).toSubmodule := hx
      rw [LieSubmodule.iSup_toSubmodule] at hx'
      exact (IsConcreteLE.le_iff.mp (iSup_le fun α : TauCeti.posRoots
        (LieAlgebra.IsKilling.rootSystem H) b ↦ le_iSup₂ (f := fun (β : H.root)
          (_ : β ∈ TauCeti.posRootsFinset (LieAlgebra.IsKilling.rootSystem H) b) ↦
          (rootSpace H (β.1 : H → ℂ)).toSubmodule) α.1
          ((TauCeti.mem_posRootsFinset (LieAlgebra.IsKilling.rootSystem H) b α.1).mpr α.2))) hx'
  rw [hnil, ← TauCeti.borelSubalgebra_toSubmodule] at hB_eq
  have hB_sub : B_sub = TauCeti.borelSubalgebra H b := LieSubalgebra.toSubmodule_injective hB_eq
  subst hB_sub
  exact ⟨thm6_2_isBorelSubalgebra H b, thm6_2_rank_spectralMatrix_borelSubalgebra H b B,
    fun hM ↦ thm6_2_rank_isSpectralMatrix_borelSubalgebra H b hM⟩

/-- **Theorem 6.2 (explicit root-vector span)**: any Lie subalgebra `B_sub` of `L` with
underlying subspace `H ⊔ ⨆ α ∈ Φ⁺, ℂ E_α` for nonzero root vectors `E_α ∈ L_α` is a Borel
subalgebra of `L` whose canonical spectral matrix and every spectral matrix have rank equal to
`Module.finrank ℂ H`. -/
theorem thm6_2_rank_spectralMatrix_of_eq_sup_span_rootVectors {L ι : Type*} [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (E : TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem H) b → L)
    (hE : ∀ α, E α ∈ rootSpace H (α.1.1 : H → ℂ) ∧ E α ≠ 0)
    (B_sub : LieSubalgebra ℂ L)
    (hB_eq : (B_sub : Submodule ℂ L) = (H : Submodule ℂ L) ⊔
      ⨆ α : TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem H) b, Submodule.span ℂ {E α})
    [Fintype ι] (B : Module.Basis ι ℂ B_sub) :
    B_sub.IsBorelSubalgebra ℂ ∧ (def6_1_spectralMatrix B).rank = Module.finrank ℂ H ∧
      ∀ {M : Matrix ι ι ℂ}, def6_1_isSpectralMatrix B M → M.rank = Module.finrank ℂ H := by
  have hspan : ∀ α : TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem H) b,
      Submodule.span ℂ {E α} = (rootSpace H (α.1.1 : H → ℂ)).toSubmodule := fun α ↦ by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hE α).1)) ?_
    rw [finrank_span_singleton (hE α).2, LieSubmodule.finrank_toSubmodule]
    exact (IsKilling.finrank_rootSpace_eq_one α.1.1 (H.isNonZero_coe_root α.1)).symm
  have hsup : (⨆ α : TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem H) b,
      Submodule.span ℂ {E α}) =
      ⨆ α ∈ TauCeti.posRootsFinset (LieAlgebra.IsKilling.rootSystem H) b,
        (rootSpace H (α.1 : H → ℂ)).toSubmodule := by
    simp_rw [hspan]
    refine le_antisymm ?_ ?_
    · exact iSup_le fun α ↦ le_iSup₂ (f := fun (β : H.root)
        (_ : β ∈ TauCeti.posRootsFinset (LieAlgebra.IsKilling.rootSystem H) b) ↦
        (rootSpace H (β.1 : H → ℂ)).toSubmodule) α.1
        ((TauCeti.mem_posRootsFinset (LieAlgebra.IsKilling.rootSystem H) b α.1).mpr α.2)
    · exact iSup₂_le fun α hα ↦ le_iSup (fun β : TauCeti.posRoots
        (LieAlgebra.IsKilling.rootSystem H) b ↦ (rootSpace H (β.1.1 : H → ℂ)).toSubmodule)
        ⟨α, (TauCeti.mem_posRootsFinset (LieAlgebra.IsKilling.rootSystem H) b α).mp hα⟩
  rw [hsup] at hB_eq
  exact thm6_2_rank_spectralMatrix_of_eq_sup_rootSpace H b B_sub hB_eq B

/-- **Existence form of Theorem 6.2**: every finite-dimensional simple complex Lie algebra `L`
admits a Cartan subalgebra `H`, base `b`, and Borel subalgebra `B₀ = TauCeti.borelSubalgebra H b`
whose spectral matrix rank equals `Module.finrank ℂ H` in every basis. -/
theorem thm6_2_exists_borelSubalgebra_rank_spectralMatrix.{u, v} (L : Type u) [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L] :
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (b : (LieAlgebra.IsKilling.rootSystem H).Base),
      let B₀ := TauCeti.borelSubalgebra H b
      B₀.IsBorelSubalgebra ℂ ∧
        (∀ {ι : Type v} [Fintype ι] (B : Module.Basis ι ℂ B₀),
          (def6_1_spectralMatrix B).rank = Module.finrank ℂ H) ∧
        (∀ {ι : Type v} [Fintype ι] {B : Module.Basis ι ℂ B₀} {M : Matrix ι ι ℂ},
          def6_1_isSpectralMatrix B M → M.rank = Module.finrank ℂ H) := by
  obtain ⟨H, hH, ⟨b⟩⟩ := TauCeti.exists_isCartanSubalgebra_base ℂ L
  exact ⟨H, hH, b, thm6_2_isBorelSubalgebra H b,
    fun B ↦ thm6_2_rank_spectralMatrix_borelSubalgebra H b B,
    fun hM ↦ thm6_2_rank_isSpectralMatrix_borelSubalgebra H b hM⟩

/-- **Remark 6.3**: for a Borel subalgebra `B₀ = TauCeti.borelSubalgebra H b`, its nilradical
`Nil(B₀)` is the pullback of the positive root-space span `TauCeti.positiveNilradical H b`, its
dimension is the number of positive roots, and
`rank λ_{B₀} = dim B₀ - dim Nil(B₀) = dim (B₀ / Nil(B₀))`. -/
theorem rem6_3_nilradical_borelSubalgebra {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    [Fintype ι] (B : Module.Basis ι ℂ (TauCeti.borelSubalgebra H b)) :
    (TauCeti.LieAlgebra.nilradical ℂ (TauCeti.borelSubalgebra H b) :
        LieSubalgebra ℂ (TauCeti.borelSubalgebra H b)) =
      (TauCeti.positiveNilradical H b).comap (TauCeti.borelSubalgebra H b).incl ∧
    Module.finrank ℂ (TauCeti.LieAlgebra.nilradical ℂ (TauCeti.borelSubalgebra H b)) =
      (TauCeti.posRoots (LieAlgebra.IsKilling.rootSystem H) b).ncard ∧
    (def6_1_spectralMatrix B).rank =
      Module.finrank ℂ (TauCeti.borelSubalgebra H b) -
        Module.finrank ℂ (TauCeti.LieAlgebra.nilradical ℂ (TauCeti.borelSubalgebra H b)) ∧
    (def6_1_spectralMatrix B).rank =
      Module.finrank ℂ
        (TauCeti.borelSubalgebra H b ⧸
          TauCeti.LieAlgebra.nilradical ℂ (TauCeti.borelSubalgebra H b)) := by
  let B₀ := TauCeti.borelSubalgebra H b
  let N := TauCeti.LieAlgebra.nilradical ℂ B₀
  have hadd : Module.finrank ℂ (B₀ ⧸ N) + Module.finrank ℂ N.toSubmodule =
      Module.finrank ℂ B₀ :=
    Submodule.finrank_quotient_add_finrank N.toSubmodule
  have hrank : (def6_1_spectralMatrix B).rank = Module.finrank ℂ B₀ - Module.finrank ℂ N := by
    rw [def6_1_spectralMatrix_def]
    exact (LieModule.rank_spectralMatrix_borelSubalgebra H b B).2
  have hN : Module.finrank ℂ N.toSubmodule = Module.finrank ℂ N := rfl
  refine ⟨LieSubalgebra.nilradical_borelSubalgebra H b,
    LieSubalgebra.finrank_nilradical_borelSubalgebra H b, hrank, ?_⟩
  change (def6_1_spectralMatrix B).rank = Module.finrank ℂ (B₀ ⧸ N)
  omega

/-- General spectral-matrix version of Remark 6.3: for any spectral matrix `M` of
`TauCeti.borelSubalgebra H b`, `M.rank = dim (B₀ / Nil(B₀)) = dim B₀ - dim Nil(B₀)`. -/
theorem rem6_3_rank_isSpectralMatrix_nilradical_quotient {L ι : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    [Fintype ι] {B : Module.Basis ι ℂ (TauCeti.borelSubalgebra H b)} {M : Matrix ι ι ℂ}
    (hM : def6_1_isSpectralMatrix B M) :
    M.rank = Module.finrank ℂ
        (TauCeti.borelSubalgebra H b ⧸
          TauCeti.LieAlgebra.nilradical ℂ (TauCeti.borelSubalgebra H b)) ∧
      M.rank = Module.finrank ℂ (TauCeti.borelSubalgebra H b) -
        Module.finrank ℂ (TauCeti.LieAlgebra.nilradical ℂ (TauCeti.borelSubalgebra H b)) := by
  let B₀ := TauCeti.borelSubalgebra H b
  let N := TauCeti.LieAlgebra.nilradical ℂ B₀
  have hadd : Module.finrank ℂ (B₀ ⧸ N) + Module.finrank ℂ N.toSubmodule =
      Module.finrank ℂ B₀ :=
    Submodule.finrank_quotient_add_finrank N.toSubmodule
  have hsub : M.rank = Module.finrank ℂ B₀ - Module.finrank ℂ N := by
    rw [def6_1_isSpectralMatrix_def] at hM
    exact LieModule.rank_of_isSpectralMatrix_borelSubalgebra_eq_sub H b hM
  have hN : Module.finrank ℂ N.toSubmodule = Module.finrank ℂ N := rfl
  change M.rank = Module.finrank ℂ (B₀ ⧸ N) ∧ M.rank = Module.finrank ℂ B₀ - Module.finrank ℂ N
  exact ⟨by omega, hsub⟩

end Thm6_2_Rem6_3

/-! ### 3. Characterization of Borel subalgebras among parabolic subalgebras (Theorem 6.4) -/

section Thm6_4

/-- **Theorem 6.4 (universal representation-family form)**: a parabolic subalgebra `P` of a
finite-dimensional complex Lie algebra `L` (in particular, a complex simple Lie algebra) is a
Borel subalgebra if and only if the characteristic polynomial `def2_1_charPoly P V BP` of every
finite-dimensional `P`-representation `V` splits into linear factors over `ℂ`. -/
theorem thm6_4_isBorelSubalgebra_iff_forall_splitsLinear.{u} {L : Type u} {ι : Type*}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {P : LieSubalgebra ℂ L} (hP : P.IsParabolicSubalgebra ℂ)
    [Fintype ι] (BP : Module.Basis ι ℂ P) :
    P.IsBorelSubalgebra ℂ ↔
      ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [LieRingModule P V] [LieModule ℂ P V]
        [FiniteDimensional ℂ V],
        MvPolynomial.SplitsLinear (def2_1_charPoly P V BP) := by
  simpa only [def2_1_charPoly_def, Algebra.algebraMap_self, MvPolynomial.map_id] using
    LieModule.isBorelSubalgebra_iff_forall_splitsLinear_of_isParabolicSubalgebra
      (E := ℂ) hP BP

/-- **Theorem 6.4 (universe-polymorphic universal representation-family form)**: for any
universes `u, v`, a parabolic subalgebra `P` of a finite-dimensional complex Lie algebra
`L : Type u` is a Borel subalgebra if and only if `def2_1_charPoly P V BP` splits linearly over
`ℂ` for every finite-dimensional `P`-representation `V : Type v`. -/
theorem thm6_4_isBorelSubalgebra_iff_forall_splitsLinear_univ.{u, v} {L : Type u} {ι : Type*}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {P : LieSubalgebra ℂ L} (hP : P.IsParabolicSubalgebra ℂ)
    [Fintype ι] (BP : Module.Basis ι ℂ P) :
    P.IsBorelSubalgebra ℂ ↔
      ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [LieRingModule P V] [LieModule ℂ P V]
        [FiniteDimensional ℂ V],
        MvPolynomial.SplitsLinear (def2_1_charPoly P V BP) := by
  refine ⟨fun hB V _ _ _ _ _ ↦ ?_, fun h ↦ ?_⟩
  · have _ : LieAlgebra.IsSolvable P := hB.isSolvable
    rw [def2_1_charPoly_def]
    exact LieModule.splitsLinear_charPoly_of_isSolvable_of_isAlgClosed BP
  · rw [LieModule.isBorelSubalgebra_iff_splitsLinear_map_charPoly_of_isParabolicSubalgebra
      (E := ℂ) hP BP]
    simp only [Algebra.algebraMap_self, MvPolynomial.map_id]
    let V : Type v := ULift.{v} (Fin (Fintype.card ι) → ℂ)
    let e : V ≃ₗ[ℂ] P :=
      ULift.moduleEquiv.trans (BP.reindex (Fintype.equivFin ι)).equivFun.symm
    let _ : LieRing (Module.End ℂ V) := LieRing.ofAssociativeRing
    let φ : P →ₗ⁅ℂ⁆ Module.End ℂ V :=
      { toFun := fun x ↦ e.symm.toLinearMap.comp ((LieModule.toEnd ℂ P P x).comp e.toLinearMap)
        map_add' := fun x y ↦ LinearMap.ext fun w ↦ by simp
        map_smul' := fun c x ↦ LinearMap.ext fun w ↦ by simp
        map_lie' := fun {x y} ↦ LinearMap.ext fun w ↦ by
          change e.symm ⁅⁅x, y⁆, e w⁆ =
            e.symm ⁅x, e (e.symm ⁅y, e w⁆)⁆ - e.symm ⁅y, e (e.symm ⁅x, e w⁆)⁆
          rw [e.apply_symm_apply, e.apply_symm_apply, ← map_sub, lie_lie] }
    let instR : LieRingModule P V := LieRingModule.compLieHom V φ
    let instM : LieModule ℂ P V := LieModule.compLieHom V φ
    let _ := instR
    let _ := instM
    have _ : FiniteDimensional ℂ V := LinearEquiv.finiteDimensional e.symm
    let eLie : V ≃ₗ⁅ℂ,P⁆ P :=
      { e with
        map_lie' := fun {x w} ↦ by
          change e (φ x w) = ⁅x, e w⁆
          simp [φ] }
    have hcongr : def2_1_charPoly P V BP = def2_1_charPoly P P BP := by
      rw [def2_1_charPoly_def, def2_1_charPoly_def]
      exact LieModule.charPoly_congr BP eLie
    rw [← def2_1_charPoly_def, ← hcongr]
    exact h V

/-- **Theorem 6.4 (adjoint representation form)**: a parabolic subalgebra `P` of a
finite-dimensional complex Lie algebra `L` (in particular, a complex simple Lie algebra) is a
Borel subalgebra if and only if its adjoint characteristic polynomial `def2_1_charPoly P P BP`
splits linearly over `ℂ`. -/
theorem thm6_4_isBorelSubalgebra_iff_splitsLinear_adjoint {L ι : Type*}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {P : LieSubalgebra ℂ L} (hP : P.IsParabolicSubalgebra ℂ)
    [Fintype ι] (BP : Module.Basis ι ℂ P) :
    P.IsBorelSubalgebra ℂ ↔ MvPolynomial.SplitsLinear (def2_1_charPoly P P BP) := by
  simpa only [def2_1_charPoly_def, Algebra.algebraMap_self, MvPolynomial.map_id] using
    LieModule.isBorelSubalgebra_iff_splitsLinear_map_charPoly_of_isParabolicSubalgebra
      (E := ℂ) hP BP

/-- **Theorem 6.4 (ambient representation form)**: a parabolic subalgebra `P` of a
finite-dimensional complex Lie algebra `L` (in particular, a complex simple Lie algebra) is a
Borel subalgebra if and only if its ambient characteristic polynomial `def2_1_charPoly P L BP`
splits linearly over `ℂ`. -/
theorem thm6_4_isBorelSubalgebra_iff_splitsLinear_ambient {L ι : Type*}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {P : LieSubalgebra ℂ L} (hP : P.IsParabolicSubalgebra ℂ)
    [Fintype ι] (BP : Module.Basis ι ℂ P) :
    P.IsBorelSubalgebra ℂ ↔ MvPolynomial.SplitsLinear (def2_1_charPoly P L BP) := by
  simpa only [def2_1_charPoly_def, Algebra.algebraMap_self, MvPolynomial.map_id] using
    LieModule.isBorelSubalgebra_iff_splitsLinear_ambient_of_isParabolicSubalgebra
      (E := ℂ) hP BP

/-- **Theorem 6.4 (faithful representation form)**: a parabolic subalgebra `P` (with finite basis
`BP`) of a complex Lie algebra `L` (in particular, a finite-dimensional complex simple Lie algebra)
is a Borel subalgebra if and only if the characteristic polynomial `def2_1_charPoly P V BP` of any
fixed faithful finite-dimensional `P`-representation `V` splits linearly over `ℂ`. -/
theorem thm6_4_isBorelSubalgebra_iff_splitsLinear_of_isFaithful {L V ι : Type*}
    [LieRing L] [LieAlgebra ℂ L]
    {P : LieSubalgebra ℂ L} (hP : P.IsParabolicSubalgebra ℂ)
    [AddCommGroup V] [Module ℂ V] [LieRingModule P V] [LieModule ℂ P V]
    [FiniteDimensional ℂ V] [LieModule.IsFaithful ℂ P V]
    [Fintype ι] (BP : Module.Basis ι ℂ P) :
    P.IsBorelSubalgebra ℂ ↔ MvPolynomial.SplitsLinear (def2_1_charPoly P V BP) := by
  rw [LieSubalgebra.isBorelSubalgebra_iff_isSolvable_of_isParabolicSubalgebra hP,
    def2_1_charPoly_def]
  exact LieModule.isSolvable_iff_splitsLinear_charPoly_of_isFaithful BP

end Thm6_4

/-! ### 4. Non-degenerate intended-domain witnesses (`typeD (Fin 4) ℂ` and `sl (Fin 2) ℂ`) -/

section Witnesses

section TrivialComplexModule

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem exists_isTrivial_complex (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    ∃ (_ : LieRingModule L ℂ) (_ : LieModule ℂ L ℂ), LieModule.IsTrivial L ℂ := by
  let instR := LieRingModule.compLieHom ℂ (0 : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
  let instM := LieModule.compLieHom ℂ (0 : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
  let _ := instR
  let _ := instM
  exact ⟨instR, instM, ⟨fun _ _ ↦ rfl⟩⟩

end TrivialComplexModule

private theorem not_isSolvable_of_isSimple {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSimple ℂ L] :
    ¬ LieAlgebra.IsSolvable L := by
  intro hsolv
  have htop : LieAlgebra.radical ℂ L = ⊤ := LieAlgebra.radical_eq_top_of_isSolvable ℂ L
  have hbot : LieAlgebra.radical ℂ L = ⊥ := LieAlgebra.HasTrivialRadical.radical_eq_bot
  have htop_bot : (⊤ : LieIdeal ℂ L) = ⊥ := htop.symm.trans hbot
  have _ : Subsingleton L :=
    (LieSubmodule.subsingleton_iff ℂ L L).mp (subsingleton_of_top_eq_bot htop_bot)
  exact LieAlgebra.not_isSimple_of_subsingleton ℂ L inferInstance

section TypeD4Witness

open LieAlgebra.Orthogonal TauCeti.TypeDStd

/-- **Witness 1 (`typeD (Fin 4) ℂ` Borel subalgebra)**: on the rank-`4` simple Lie algebra
`so₈(ℂ) = typeD (Fin 4) ℂ`, the standard Borel subalgebra attached to `typeDDiagonalCartan`
and `(TypeDStd.lieBasis 4 _).base` is a proper nontrivial Borel and parabolic subalgebra whose
adjoint characteristic polynomial splits linearly and whose spectral matrix has rank `4`. -/
theorem typeD4_borelSubalgebra_witness :
    let _ : LieAlgebra.IsSimple ℂ (typeD (Fin 4) ℂ) := isSimple_typeD 4 (by omega)
    let H := TauCeti.typeDDiagonalCartan ℂ (Fin 4)
    let b := (lieBasis (K := ℂ) 4 (by omega)).base
    let B₀ := TauCeti.borelSubalgebra H b
    let B := Module.finBasis ℂ B₀
    B₀ ≠ ⊥ ∧ B₀ ≠ ⊤ ∧ B₀.IsBorelSubalgebra ℂ ∧ B₀.IsParabolicSubalgebra ℂ ∧
      MvPolynomial.SplitsLinear (def2_1_charPoly B₀ B₀ B) ∧
      Module.finrank ℂ H = 4 ∧
      (def6_1_spectralMatrix B).rank = 4 ∧
      (def6_1_spectralMatrix B).rank =
        Module.finrank ℂ (B₀ ⧸ TauCeti.LieAlgebra.nilradical ℂ B₀) := by
  let _ : LieAlgebra.IsSimple ℂ (typeD (Fin 4) ℂ) := isSimple_typeD 4 (by omega)
  let H := TauCeti.typeDDiagonalCartan ℂ (Fin 4)
  let b := (lieBasis (K := ℂ) 4 (by omega)).base
  let B₀ := TauCeti.borelSubalgebra H b
  let B := Module.finBasis ℂ B₀
  have hdimH : Module.finrank ℂ H = 4 := by
    simpa [H] using TauCeti.finrank_typeDDiagonalCartan (K := ℂ) (ι := Fin 4)
  have hB₀_ne_bot : B₀ ≠ ⊥ := by
    intro hbot
    have hdim0 : Module.finrank ℂ H = 0 := by
      have hle : H ≤ (⊥ : LieSubalgebra ℂ (typeD (Fin 4) ℂ)) :=
        hbot ▸ TauCeti.le_borelSubalgebra H b
      have hsub : H = ⊥ := le_bot_iff.mp hle
      rw [hsub]
      exact finrank_bot ℂ (typeD (Fin 4) ℂ)
    omega
  have hB₀_ne_top : B₀ ≠ ⊤ := by
    intro htop
    have hsolvB : LieAlgebra.IsSolvable B₀ := thm6_2_isSolvable_borelSubalgebra H b
    have hsolvL : LieAlgebra.IsSolvable (typeD (Fin 4) ℂ) := by
      rw [htop] at hsolvB
      exact (LieAlgebra.solvable_iff_equiv_solvable LieSubalgebra.topEquiv (R := ℂ)).mp hsolvB
    exact not_isSolvable_of_isSimple hsolvL
  have hBorel : B₀.IsBorelSubalgebra ℂ := thm6_2_isBorelSubalgebra H b
  have hPara : B₀.IsParabolicSubalgebra ℂ :=
    LieSubalgebra.isParabolicSubalgebra_of_isBorelSubalgebra hBorel
  have hSplit : MvPolynomial.SplitsLinear (def2_1_charPoly B₀ B₀ B) := by
    rw [def2_1_charPoly_def]
    exact LieModule.splitsLinear_charPoly_borelSubalgebra H b B
  have hrank : (def6_1_spectralMatrix B).rank = 4 := by
    rw [thm6_2_rank_spectralMatrix_borelSubalgebra H b B, hdimH]
  have hquot : (def6_1_spectralMatrix B).rank =
      Module.finrank ℂ (B₀ ⧸ TauCeti.LieAlgebra.nilradical ℂ B₀) :=
    (rem6_3_nilradical_borelSubalgebra H b B).2.2.2
  exact ⟨hB₀_ne_bot, hB₀_ne_top, hBorel, hPara, hSplit, hdimH, hrank, hquot⟩

/-- **Witness 2 (`typeD (Fin 4) ℂ` non-Borel parabolic and single-representation sharpness)**:
on `typeD (Fin 4) ℂ`, `P := ⊤` is parabolic (containing the Borel subalgebra of
`typeDDiagonalCartan`) and is not a Borel subalgebra, so its adjoint and ambient characteristic
polynomials fail to split linearly over `ℂ` (`Theorem 6.4`), whereas the `1`-dimensional trivial
`P`-representation `ℂ` still has characteristic polynomial `z₀` which splits linearly—demonstrating
why Theorem 6.4 requires quantifying over all finite-dimensional representations (or restricting to
a faithful/adjoint representation). -/
theorem typeD4_top_parabolic_nonBorel_witness :
    let _ : LieAlgebra.IsSimple ℂ (typeD (Fin 4) ℂ) := isSimple_typeD 4 (by omega)
    let P : LieSubalgebra ℂ (typeD (Fin 4) ℂ) := ⊤
    let BP := Module.finBasis ℂ P
    P.IsParabolicSubalgebra ℂ ∧ ¬ P.IsBorelSubalgebra ℂ ∧
      ¬ MvPolynomial.SplitsLinear (def2_1_charPoly P P BP) ∧
      ¬ MvPolynomial.SplitsLinear (def2_1_charPoly P (typeD (Fin 4) ℂ) BP) ∧
      (∀ [LieRingModule P ℂ] [LieModule ℂ P ℂ] [LieModule.IsTrivial P ℂ],
        def2_1_charPoly P ℂ BP = MvPolynomial.X none ∧
          MvPolynomial.SplitsLinear (def2_1_charPoly P ℂ BP)) ∧
      ∃ (_ : LieRingModule P ℂ) (_ : LieModule ℂ P ℂ),
        LieModule.IsTrivial P ℂ := by
  let _ : LieAlgebra.IsSimple ℂ (typeD (Fin 4) ℂ) := isSimple_typeD 4 (by omega)
  let H := TauCeti.typeDDiagonalCartan ℂ (Fin 4)
  let b := (lieBasis (K := ℂ) 4 (by omega)).base
  let P : LieSubalgebra ℂ (typeD (Fin 4) ℂ) := ⊤
  let BP := Module.finBasis ℂ P
  have hPara : P.IsParabolicSubalgebra ℂ :=
    LieSubalgebra.isParabolicSubalgebra_of_borelSubalgebra_le H b le_top
  have hNotBorel : ¬ P.IsBorelSubalgebra ℂ := by
    intro hB
    have hsolvL : LieAlgebra.IsSolvable (typeD (Fin 4) ℂ) :=
      (LieAlgebra.solvable_iff_equiv_solvable LieSubalgebra.topEquiv (R := ℂ)).mp hB.isSolvable
    exact not_isSolvable_of_isSimple hsolvL
  have hNotAdj : ¬ MvPolynomial.SplitsLinear (def2_1_charPoly P P BP) := by
    rwa [← thm6_4_isBorelSubalgebra_iff_splitsLinear_adjoint hPara BP]
  have hNotAmb : ¬ MvPolynomial.SplitsLinear (def2_1_charPoly P (typeD (Fin 4) ℂ) BP) := by
    rwa [← thm6_4_isBorelSubalgebra_iff_splitsLinear_ambient hPara BP]
  have hAllTriv : ∀ [LieRingModule P ℂ] [LieModule ℂ P ℂ] [LieModule.IsTrivial P ℂ],
      def2_1_charPoly P ℂ BP = MvPolynomial.X none ∧
        MvPolynomial.SplitsLinear (def2_1_charPoly P ℂ BP) := by
    intro _ _ _
    have htriv : def2_1_charPoly P ℂ BP = MvPolynomial.X none := by
      rw [def2_1_charPoly_def, LieModule.charPoly_of_isTrivial BP, Module.finrank_self, pow_one]
    exact ⟨htriv, htriv ▸ MvPolynomial.splitsLinear_X none⟩
  exact ⟨hPara, hNotBorel, hNotAdj, hNotAmb, hAllTriv, exists_isTrivial_complex P⟩

end TypeD4Witness

section Sl2Witness

open LieAlgebra.SpecialLinear

/-- Simplicity of `sl (Fin 2) ℂ`. -/
theorem sl2_isSimple : LieAlgebra.IsSimple ℂ (sl (Fin 2) ℂ) := isSimple_sl_fin_two ℂ

private theorem finrank_slTwoDiagonalCartan_eq_one :
    Module.finrank ℂ (TauCeti.slTwoDiagonalCartan ℂ) = 1 := by
  let b : Module.Basis (Fin 1) ℂ (TauCeti.slTwoDiagonalCartan ℂ) :=
    Module.Basis.ofEquivFun
      { toFun := fun x _ ↦ x.val.val 0 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ c 0 • TauCeti.slTwoCartanGenerator ℂ
        left_inv := fun x ↦ (TauCeti.eq_smul_slTwoCartanGenerator x).symm
        right_inv := fun c ↦ by
          funext i
          rw [Subsingleton.elim i 0]
          have hgen := TauCeti.slTwoRoot_slTwoCartanGenerator (K := ℂ)
          rw [TauCeti.slTwoRoot_apply] at hgen
          have h1 : (TauCeti.slTwoCartanGenerator ℂ).val.val 0 0 = 1 :=
            mul_left_cancel₀ two_ne_zero (by rw [hgen, mul_one])
          change c 0 * (TauCeti.slTwoCartanGenerator ℂ).val.val 0 0 = c 0
          rw [h1, mul_one] }
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

private theorem ncard_posRoots_slTwoPositiveBase :
    (TauCeti.posRoots (IsKilling.rootSystem (TauCeti.slTwoDiagonalCartan ℂ))
      (TauCeti.slTwoPositiveBase ℂ)).ncard = 1 := by
  have hset : TauCeti.posRoots (IsKilling.rootSystem (TauCeti.slTwoDiagonalCartan ℂ))
      (TauCeti.slTwoPositiveBase ℂ) =
      ({TauCeti.slTwoRootIndex ℂ} : Finset _) := by
    ext α
    rw [← TauCeti.mem_posRootsFinset, TauCeti.posRootsFinset_slTwoPositiveBase]
    rfl
  rw [hset, Set.ncard_coe_finset, Finset.card_singleton]

/-- Explicit `2`-element ordered basis `(h₀, e₀)` of the standard upper-triangular Borel subalgebra
`TauCeti.borelSubalgebra (TauCeti.slTwoDiagonalCartan ℂ) (TauCeti.slTwoPositiveBase ℂ)` of
`sl (Fin 2) ℂ`. -/
noncomputable def sl2BorelBasis :
    Module.Basis (Fin 2) ℂ
      (TauCeti.borelSubalgebra (TauCeti.slTwoDiagonalCartan ℂ)
        (TauCeti.slTwoPositiveBase ℂ)) := by
  let H := TauCeti.slTwoDiagonalCartan ℂ
  let b := TauCeti.slTwoPositiveBase ℂ
  let B₀ := TauCeti.borelSubalgebra H b
  have he_root : sl2StandardBasis ℂ 1 ∈
      rootSpace H (((TauCeti.slTwoRootIndex ℂ : H.root) : Weight ℂ H (sl (Fin 2) ℂ)) : H → ℂ) := by
    rw [sl2StandardBasis_one, TauCeti.coe_slTwoRootIndex]
    exact TauCeti.single_zero_one_mem_rootSpace_slTwoRoot 1
  have he_pos : sl2StandardBasis ℂ 1 ∈ TauCeti.positiveNilradical H b :=
    TauCeti.mem_positiveNilradical_of_mem_rootSpace H b
      (TauCeti.support_subset_posRoots (IsKilling.rootSystem H) b
        TauCeti.slTwoRootIndex_mem_support)
      he_root
  let v : Fin 2 → B₀ := ![
    ⟨(TauCeti.slTwoCartanGenerator ℂ : sl (Fin 2) ℂ),
      TauCeti.le_borelSubalgebra H b (TauCeti.slTwoCartanGenerator ℂ).2⟩,
    ⟨sl2StandardBasis ℂ 1, TauCeti.positiveNilradical_le_borelSubalgebra H b he_pos⟩]
  have hli : LinearIndependent ℂ v := by
    refine LinearIndependent.of_comp B₀.toSubmodule.subtype ?_
    let f : Fin 2 → Fin 3 := ![0, 1]
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hcomp : B₀.toSubmodule.subtype ∘ v = (sl2StandardBasis ℂ) ∘ f := by
      funext i
      rw [Function.comp_apply, Function.comp_apply]
      fin_cases i
      · change (TauCeti.slTwoCartanGenerator ℂ : sl (Fin 2) ℂ) = sl2StandardBasis ℂ 0
        rw [TauCeti.coe_slTwoCartanGenerator, sl2StandardBasis_zero]
      · rfl
    rw [hcomp]
    exact (sl2StandardBasis ℂ).linearIndependent.comp f hf
  have hdim : Module.finrank ℂ B₀ = 2 := by
    rw [LieSubalgebra.finrank_borelSubalgebra H b, finrank_slTwoDiagonalCartan_eq_one,
      ncard_posRoots_slTwoPositiveBase]
  exact basisOfLinearIndependentOfCardEqFinrank hli ((Fintype.card_fin 2).trans hdim.symm)

/-- The `0`-th element of `sl2BorelBasis` coerces to the standard Cartan element `h₀`. -/
@[simp]
theorem coe_sl2BorelBasis_zero :
    ((sl2BorelBasis 0 : TauCeti.borelSubalgebra (TauCeti.slTwoDiagonalCartan ℂ)
        (TauCeti.slTwoPositiveBase ℂ)) : sl (Fin 2) ℂ) = sl2StandardBasis ℂ 0 := by
  simp only [sl2BorelBasis, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero]
  rw [TauCeti.coe_slTwoCartanGenerator, sl2StandardBasis_zero]

/-- The `1`-st element of `sl2BorelBasis` coerces to the standard raising element `e₀`. -/
@[simp]
theorem coe_sl2BorelBasis_one :
    ((sl2BorelBasis 1 : TauCeti.borelSubalgebra (TauCeti.slTwoDiagonalCartan ℂ)
        (TauCeti.slTwoPositiveBase ℂ)) : sl (Fin 2) ℂ) = sl2StandardBasis ℂ 1 := by
  simp only [sl2BorelBasis, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

/-- **Witness 3 (`sl (Fin 2) ℂ` Borel subalgebra with explicit polynomial and spectral matrix)**:
for the upper-triangular Borel subalgebra `B₀ = ℂ h₀ ⊕ ℂ e₀` of `sl (Fin 2) ℂ`:
`dim H = 1`, `dim Nil(B₀) = 1`, `dim B₀ = 2`, `dim (B₀ / Nil(B₀)) = 1`,
`def2_1_charPoly B₀ B₀ sl2BorelBasis = z₀ (z₀ + 2 z₁)`, `Matrix.of ![![0, 0], ![2, 0]]` is a
spectral matrix of rank `1`, and `(def6_1_spectralMatrix sl2BorelBasis).rank = 1`. -/
theorem sl2_borelSubalgebra_witness :
    let H := TauCeti.slTwoDiagonalCartan ℂ
    let b := TauCeti.slTwoPositiveBase ℂ
    let B₀ := TauCeti.borelSubalgebra H b
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![2, 0]]
    B₀ ≠ ⊥ ∧ B₀ ≠ ⊤ ∧ B₀.IsBorelSubalgebra ℂ ∧ B₀.IsParabolicSubalgebra ℂ ∧
      Module.finrank ℂ H = 1 ∧
      Module.finrank ℂ (TauCeti.LieAlgebra.nilradical ℂ B₀) = 1 ∧
      Module.finrank ℂ B₀ = 2 ∧
      Module.finrank ℂ (B₀ ⧸ TauCeti.LieAlgebra.nilradical ℂ B₀) = 1 ∧
      def2_1_charPoly B₀ B₀ sl2BorelBasis =
        MvPolynomial.X none * MvPolynomial.monicLinearPoly ![(2 : ℂ), 0] ∧
      def6_1_isSpectralMatrix sl2BorelBasis M ∧
      M.rank = 1 ∧
      (def6_1_spectralMatrix sl2BorelBasis).rank = 1 := by
  let H := TauCeti.slTwoDiagonalCartan ℂ
  let b := TauCeti.slTwoPositiveBase ℂ
  let B₀ := TauCeti.borelSubalgebra H b
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![2, 0]]
  have hdimH : Module.finrank ℂ H = 1 := finrank_slTwoDiagonalCartan_eq_one
  have hdimNil : Module.finrank ℂ (TauCeti.LieAlgebra.nilradical ℂ B₀) = 1 := by
    rw [LieSubalgebra.finrank_nilradical_borelSubalgebra H b, ncard_posRoots_slTwoPositiveBase]
  have hdimB : Module.finrank ℂ B₀ = 2 := by
    rw [LieSubalgebra.finrank_borelSubalgebra H b, hdimH, ncard_posRoots_slTwoPositiveBase]
  have hBorel : B₀.IsBorelSubalgebra ℂ := LieSubalgebra.isBorelSubalgebra_borelSubalgebra H b
  have hPara : B₀.IsParabolicSubalgebra ℂ :=
    LieSubalgebra.isParabolicSubalgebra_of_isBorelSubalgebra hBorel
  have hB₀_ne_bot : B₀ ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank ℂ B₀ = 0 := by
      have hB : B₀.toSubmodule = ⊥ := congrArg LieSubalgebra.toSubmodule hbot
      change Module.finrank ℂ B₀.toSubmodule = 0
      rw [hB, finrank_bot]
    omega
  have hB₀_ne_top : B₀ ≠ ⊤ := by
    intro htop
    have hsolvB : LieAlgebra.IsSolvable B₀ := hBorel.isSolvable
    have hsolvL : LieAlgebra.IsSolvable (sl (Fin 2) ℂ) := by
      rw [htop] at hsolvB
      exact (LieAlgebra.solvable_iff_equiv_solvable LieSubalgebra.topEquiv (R := ℂ)).mp hsolvB
    exact @not_isSolvable_of_isSimple _ _ _ sl2_isSimple hsolvL
  have hchar : def2_1_charPoly B₀ B₀ sl2BorelBasis =
      MvPolynomial.X none * MvPolynomial.monicLinearPoly ![(2 : ℂ), 0] := by
    rw [def2_1_charPoly_def, LieModule.charPoly_borelSubalgebra H b sl2BorelBasis, hdimH, pow_one,
      TauCeti.posRootsFinset_slTwoPositiveBase, Finset.prod_singleton]
    congr 2
    funext i
    rcases i with ⟨_ | _ | _, hi⟩
    · have hmem : ((sl2BorelBasis 0 : B₀) : sl (Fin 2) ℂ) ∈ H := by
        rw [coe_sl2BorelBasis_zero, sl2StandardBasis_zero, ← TauCeti.coe_slTwoCartanGenerator]
        exact (TauCeti.slTwoCartanGenerator ℂ).2
      change TauCeti.borelCharacter H b
        ((TauCeti.slTwoRootIndex ℂ : Weight ℂ H (sl (Fin 2) ℂ)) : Module.Dual ℂ H)
        (sl2BorelBasis 0) = 2
      rw [TauCeti.borelCharacter_apply_of_mem_cartan H b _ hmem]
      have harg : (⟨((sl2BorelBasis 0 : B₀) : sl (Fin 2) ℂ), hmem⟩ : H) =
          TauCeti.slTwoCartanGenerator ℂ := by
        apply Subtype.ext
        rw [coe_sl2BorelBasis_zero, sl2StandardBasis_zero, TauCeti.coe_slTwoCartanGenerator]
      rw [harg, Weight.toLinear_apply, TauCeti.coe_slTwoRootIndex,
        TauCeti.slTwoRoot_slTwoCartanGenerator]
    · have hmem_root : ((sl2BorelBasis 1 : B₀) : sl (Fin 2) ℂ) ∈
          rootSpace H
            (((TauCeti.slTwoRootIndex ℂ : H.root) : Weight ℂ H (sl (Fin 2) ℂ)) : H → ℂ) := by
        rw [coe_sl2BorelBasis_one, sl2StandardBasis_one, TauCeti.coe_slTwoRootIndex]
        exact TauCeti.single_zero_one_mem_rootSpace_slTwoRoot 1
      have hmem : ((sl2BorelBasis 1 : B₀) : sl (Fin 2) ℂ) ∈ TauCeti.positiveNilradical H b :=
        TauCeti.mem_positiveNilradical_of_mem_rootSpace H b
          (TauCeti.support_subset_posRoots (IsKilling.rootSystem H) b
            TauCeti.slTwoRootIndex_mem_support)
          hmem_root
      exact TauCeti.borelCharacter_apply_of_mem_positiveNilradical H b _ hmem
    · omega
  have hM : def6_1_isSpectralMatrix sl2BorelBasis M := by
    rw [def6_1_isSpectralMatrix_iff, hchar, Fin.prod_univ_two]
    have hrow0 : M 0 = 0 := by ext i; fin_cases i <;> simp [M]
    have hrow1 : M 1 = ![2, 0] := by ext i; fin_cases i <;> simp [M]
    rw [hrow0, hrow1, MvPolynomial.monicLinearPoly_zero]
  have hrankM : M.rank = 1 := by
    rw [def6_1_isSpectralMatrix_def] at hM
    rw [LieModule.rank_of_isSpectralMatrix_borelSubalgebra H b hM, hdimH]
  have hrankCan : (def6_1_spectralMatrix sl2BorelBasis).rank = 1 := by
    rw [def6_1_spectralMatrix_def, (LieModule.rank_spectralMatrix_borelSubalgebra H b _).1, hdimH]
  have hquot : Module.finrank ℂ (B₀ ⧸ TauCeti.LieAlgebra.nilradical ℂ B₀) = 1 := by
    let N := TauCeti.LieAlgebra.nilradical ℂ B₀
    have hadd : Module.finrank ℂ (B₀ ⧸ N) + Module.finrank ℂ N.toSubmodule =
        Module.finrank ℂ B₀ :=
      Submodule.finrank_quotient_add_finrank N.toSubmodule
    have hN : Module.finrank ℂ N.toSubmodule = 1 := hdimNil
    rw [hN, hdimB] at hadd
    change Module.finrank ℂ (B₀ ⧸ N) = 1
    omega
  exact ⟨hB₀_ne_bot, hB₀_ne_top, hBorel, hPara, hdimH, hdimNil, hdimB, hquot, hchar, hM, hrankM,
    hrankCan⟩

/-- **Witness 4 (`sl (Fin 2) ℂ` non-Borel parabolic and single-representation sharpness)**:
on `sl (Fin 2) ℂ`, `P := ⊤` is parabolic and not Borel, so `def2_1_charPoly P P BP` fails to
split linearly (`Theorem 6.4`), while the `1`-dimensional trivial `P`-representation `ℂ` splits
linearly. -/
theorem sl2_top_parabolic_nonBorel_witness :
    let _ : LieAlgebra.IsSimple ℂ (sl (Fin 2) ℂ) := sl2_isSimple
    let P : LieSubalgebra ℂ (sl (Fin 2) ℂ) := ⊤
    let BP := Module.finBasis ℂ P
    P.IsParabolicSubalgebra ℂ ∧ ¬ P.IsBorelSubalgebra ℂ ∧
      ¬ MvPolynomial.SplitsLinear (def2_1_charPoly P P BP) ∧
      (∀ [LieRingModule P ℂ] [LieModule ℂ P ℂ] [LieModule.IsTrivial P ℂ],
        def2_1_charPoly P ℂ BP = MvPolynomial.X none ∧
          MvPolynomial.SplitsLinear (def2_1_charPoly P ℂ BP)) ∧
      ∃ (_ : LieRingModule P ℂ) (_ : LieModule ℂ P ℂ),
        LieModule.IsTrivial P ℂ := by
  let _ : LieAlgebra.IsSimple ℂ (sl (Fin 2) ℂ) := sl2_isSimple
  let H := TauCeti.slTwoDiagonalCartan ℂ
  let b := TauCeti.slTwoPositiveBase ℂ
  let P : LieSubalgebra ℂ (sl (Fin 2) ℂ) := ⊤
  let BP := Module.finBasis ℂ P
  have hPara : P.IsParabolicSubalgebra ℂ :=
    LieSubalgebra.isParabolicSubalgebra_of_borelSubalgebra_le H b le_top
  have hNotBorel : ¬ P.IsBorelSubalgebra ℂ := by
    intro hB
    have hsolvL : LieAlgebra.IsSolvable (sl (Fin 2) ℂ) :=
      (LieAlgebra.solvable_iff_equiv_solvable LieSubalgebra.topEquiv (R := ℂ)).mp hB.isSolvable
    exact not_isSolvable_of_isSimple hsolvL
  have hNotAdj : ¬ MvPolynomial.SplitsLinear (def2_1_charPoly P P BP) := by
    rwa [← thm6_4_isBorelSubalgebra_iff_splitsLinear_adjoint hPara BP]
  have hAllTriv : ∀ [LieRingModule P ℂ] [LieModule ℂ P ℂ] [LieModule.IsTrivial P ℂ],
      def2_1_charPoly P ℂ BP = MvPolynomial.X none ∧
        MvPolynomial.SplitsLinear (def2_1_charPoly P ℂ BP) := by
    intro _ _ _
    have htriv : def2_1_charPoly P ℂ BP = MvPolynomial.X none := by
      rw [def2_1_charPoly_def, LieModule.charPoly_of_isTrivial BP, Module.finrank_self, pow_one]
    exact ⟨htriv, htriv ▸ MvPolynomial.splitsLinear_X none⟩
  exact ⟨hPara, hNotBorel, hNotAdj, hAllTriv, exists_isTrivial_complex P⟩

end Sl2Witness

end Witnesses

end Papers.arxiv_2211_00979

end
