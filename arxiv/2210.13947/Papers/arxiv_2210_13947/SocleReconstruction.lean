module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Movasati, "Computing the lines of a
   smooth cubic surface", arXiv:2210.13947, https://arxiv.org/abs/2210.13947, DOI:
   https://doi.org/10.4310/arkiv.2025.v63.n2.a7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Gorenstein.QuadricSocle
public import PaperLib.RingTheory.Gorenstein.SocleIdeal
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Artinian Gorenstein Socle-2 Ideal and Line Reconstruction (Proposition 1)

Formalization under standard Lean axioms of Section 2 (`\label{aima2017}`) and Proposition 1
(`\label{18102022}`) of `main.tex`:

- the Artinian Gorenstein socle-`2` ideal `periodSocleIdeal Λ` and quotient algebra associated to a
  degree-`2` period functional `Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ`,
  together with its graded-piece characterizations in degrees `0`, `1`, `2`, and `≥ 3`;
- the Griffiths–Jacobian degree-`2` submodule `jacobianPieceTwo F hF`, the line-vanishing degree-`2`
  submodule `lineVanishingPieceTwo L`, and their sum `linePeriodKernel F hF L`;
- the quadric splitting `F = f₁ g₁ + f₂ g₂` for any line `L = {f₁ = f₂ = 0} ⊆ V_+(F)`, the
  equality `linePeriodKernel F hF L = ⟨f₁, f₂, g₁, g₂⟩₂`, and the existence and uniqueness up to
  nonzero scalar of the canonical Griffiths–Jacobian line-period functional
  `canonicalLinePeriodFunctional` and its `4 × 4` period matrix `canonicalLinePeriodMatrix`;
- the binder-free Proposition 1 (`proposition_18102022`) proving rank `2`, kernel recovery
  `ker A = span {coeffVec f₁, coeffVec f₂}`, projective line reconstruction, and universality over
  all nonzero Griffiths–Jacobian line-period functionals.

## Main declarations

- **Artinian Gorenstein socle-2 ideal and algebra**:
  `Papers.«arxiv-2210.13947».periodSoclePiece`,
  `Papers.«arxiv-2210.13947».periodSocleIdeal`,
  `Papers.«arxiv-2210.13947».periodGramMatrix`,
  `Papers.«arxiv-2210.13947».periodSocleAlgebra_isGorenstein`,
  `Papers.«arxiv-2210.13947».nontrivial_periodSocleAlgebra`,
  `Papers.«arxiv-2210.13947».periodSoclePiece_zero_eq_bot`,
  `Papers.«arxiv-2210.13947».mem_periodSoclePiece_iff`,
  `Papers.«arxiv-2210.13947».periodSoclePiece_of_three_le`.
- **Griffiths–Jacobian kernel & canonical line-period functional**:
  `Papers.«arxiv-2210.13947».jacobianPieceTwo`,
  `Papers.«arxiv-2210.13947».lineVanishingPieceTwo`,
  `Papers.«arxiv-2210.13947».linePeriodKernel`,
  `Papers.«arxiv-2210.13947».exists_quadric_split_of_line_subset_cubic`,
  `Papers.«arxiv-2210.13947».mem_linePeriodKernel_iff_mem_span_quadric_ci`,
  `Papers.«arxiv-2210.13947».lineIdeal_eq_periodSocleIdeal`,
  `Papers.«arxiv-2210.13947».exists_unique_linePeriodFunctional`,
  `Papers.«arxiv-2210.13947».canonicalLinePeriodFunctional`,
  `Papers.«arxiv-2210.13947».canonicalLinePeriodMatrix`,
  `Papers.«arxiv-2210.13947».proposition_18102022`.

## Source correspondence

In `main.tex`:

- Section 2 (`\label{aima2017}`, lines 406–445): `periodSoclePiece`, `periodSocleIdeal`,
  `periodGramMatrix`, `jacobianPieceTwo`, `lineVanishingPieceTwo`, `linePeriodKernel`,
  `periodSocleAlgebra_isGorenstein`, `nontrivial_periodSocleAlgebra`,
  `periodSoclePiece_zero_eq_bot`, `mem_periodSoclePiece_iff`, `periodSoclePiece_of_three_le`,
  `exists_quadric_split_of_line_subset_cubic`, `lineIdeal_eq_periodSocleIdeal`,
  `exists_unique_linePeriodFunctional`, `canonicalLinePeriodFunctional`,
  `canonicalLinePeriodMatrix`.
- Proposition `\label{18102022}` (lines 417–445): `proposition_18102022`.

## Formalization notes

See `Papers.«arxiv-2210.13947».FermatSeries` and
`Papers.«arxiv-2210.13947».MainTheorem` for Errata 1–3.
-/

@[expose] public section

namespace Papers.arxiv_2210_13947

open scoped LinearAlgebra.Projectivization Matrix

/-! ### Part 1: Artinian Gorenstein Socle-2 Ideal and Gram Matrix -/

section SocleTwoIdeal

/-- The degree-`a` graded Macaulay socle piece associated to a quadratic period functional
`Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ`. -/
noncomputable def periodSoclePiece
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ) (a : ℕ) :
    Submodule ℂ (MvPolynomial (Fin 4) ℂ) :=
  MvPolynomial.gradedSoclePiece Λ a

/-- Definitional unfolding of `periodSoclePiece`. -/
theorem periodSoclePiece_def
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ) (a : ℕ) :
    periodSoclePiece Λ a = MvPolynomial.gradedSoclePiece Λ a := rfl

/-- The Artinian Gorenstein socle-`2` ideal `I(Λ) ⊆ ℂ[x₀, x₁, x₂, x₃]` associated to a quadratic
period functional `Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ`. -/
noncomputable def periodSocleIdeal
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ) :
    Ideal (MvPolynomial (Fin 4) ℂ) :=
  MvPolynomial.gradedSocleIdeal Λ

/-- Definitional unfolding of `periodSocleIdeal`. -/
theorem periodSocleIdeal_def
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ) :
    periodSocleIdeal Λ = MvPolynomial.gradedSocleIdeal Λ := rfl

/-- The symmetric `4 × 4` quadratic Gram matrix `(Λ(x_i x_j))_{0 ≤ i, j ≤ 3}` of `Λ`. -/
noncomputable def periodGramMatrix
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  MvPolynomial.quadraticGramMatrix Λ

/-- Definitional unfolding of `periodGramMatrix`. -/
theorem periodGramMatrix_def
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ) :
    periodGramMatrix Λ = MvPolynomial.quadraticGramMatrix Λ := rfl

/-- Entrywise evaluation of `periodGramMatrix Λ`. -/
@[simp, grind =]
theorem periodGramMatrix_apply
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ) (i j : Fin 4) :
    periodGramMatrix Λ i j =
      Λ ⟨MvPolynomial.X i * MvPolynomial.X j,
        (MvPolynomial.isHomogeneous_X ℂ i).mul (MvPolynomial.isHomogeneous_X ℂ j)⟩ := rfl

/-- For every quadratic functional `Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ`,
the quotient algebra `MvPolynomial (Fin 4) ℂ ⧸ periodSocleIdeal Λ` is Artinian Gorenstein. -/
theorem periodSocleAlgebra_isGorenstein
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ) :
    Algebra.IsGorenstein ℂ (MvPolynomial (Fin 4) ℂ ⧸ periodSocleIdeal Λ) :=
  MvPolynomial.isGorenstein_quotient_gradedSocleIdeal Λ

/-- When `Λ ≠ 0`, the quotient algebra `MvPolynomial (Fin 4) ℂ ⧸ periodSocleIdeal Λ` is
nontrivial. -/
theorem nontrivial_periodSocleAlgebra
    {Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ} (hΛ : Λ ≠ 0) :
    Nontrivial (MvPolynomial (Fin 4) ℂ ⧸ periodSocleIdeal Λ) :=
  MvPolynomial.nontrivial_quotient_gradedSocleIdeal_of_ne_zero hΛ

/-- When `Λ ≠ 0`, the degree-`0` graded piece `periodSoclePiece Λ 0` vanishes (`= ⊥`). -/
theorem periodSoclePiece_zero_eq_bot
    {Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ} (hΛ : Λ ≠ 0) :
    periodSoclePiece Λ 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro Q hQ
  obtain ⟨hc1, hc2⟩ :=
    (MvPolynomial.mem_gradedSoclePiece_iff_of_le Λ (by decide : 0 ≤ 2)).mp hQ
  rw [MvPolynomial.mem_homogeneousSubmodule, ← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hc1
  by_contra hne
  have hc0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hne (by rw [hc1, h0, map_zero])
  apply hΛ; ext ⟨P, hP⟩
  have hQhom : Q ∈ MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 0 := by
    rw [hc1]; exact MvPolynomial.isHomogeneous_C _ (Q.coeff 0)
  have hP0 := hc2 P hP (hP.mul hQhom)
  have hsm : (⟨P * Q, hP.mul hQhom⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) =
      Q.coeff 0 • ⟨P, hP⟩ := by
    apply Subtype.ext; dsimp only
    conv_lhs => rw [hc1, mul_comm, ← MvPolynomial.smul_eq_C_mul]
    rfl
  rw [hsm, map_smul, smul_eq_mul] at hP0
  exact (mul_eq_zero.mp hP0).resolve_left hc0

/-- For `a ≤ 2`, a degree-`a` homogeneous polynomial `Q` lies in `periodSoclePiece Λ a` iff
`Λ ⟨P * Q, _⟩ = 0` for all `P ∈ MvPolynomial.homogeneousSubmodule (Fin 4) ℂ (2 - a)`. -/
theorem mem_periodSoclePiece_iff
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ) {a : ℕ} (ha : a ≤ 2)
    {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q ∈ MvPolynomial.homogeneousSubmodule (Fin 4) ℂ a) :
    Q ∈ periodSoclePiece Λ a ↔
      ∀ (P : MvPolynomial (Fin 4) ℂ) (hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin 4) ℂ (2 - a)),
        Λ ⟨P * Q, Nat.sub_add_cancel ha ▸ MvPolynomial.IsHomogeneous.mul hP hQ⟩ = 0 :=
  MvPolynomial.mem_gradedSoclePiece_iff_of_mem Λ ha hQ

/-- For `3 ≤ a`, `periodSoclePiece Λ a` equals the full degree-`a` homogeneous component
`MvPolynomial.homogeneousSubmodule (Fin 4) ℂ a`. -/
theorem periodSoclePiece_of_three_le
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ) {a : ℕ} (ha : 3 ≤ a) :
    periodSoclePiece Λ a = MvPolynomial.homogeneousSubmodule (Fin 4) ℂ a :=
  MvPolynomial.gradedSoclePiece_of_gt Λ (by omega)

end SocleTwoIdeal

/-! ### Part 2: Griffiths–Jacobian Submodule and Line-Vanishing Kernel -/

section GriffithsJacobianKernel

/-- The degree-`2` piece of the Jacobian ideal `J(F) = ⟨∂F/∂x₀, ∂F/∂x₁, ∂F/∂x₂, ∂F/∂x₃⟩` inside
`MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2`, for a homogeneous cubic form `F`. -/
noncomputable def jacobianPieceTwo (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 3) :
    Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) :=
  Submodule.span ℂ (Set.range fun s : Fin 4 ↦
    (⟨MvPolynomial.pderiv s F, hF.pderiv⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2))

/-- Definitional unfolding of `jacobianPieceTwo`. -/
theorem jacobianPieceTwo_def (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 3) :
    jacobianPieceTwo F hF =
      Submodule.span ℂ (Set.range fun s : Fin 4 ↦
        (⟨MvPolynomial.pderiv s F, hF.pderiv⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2)) :=
  rfl

/-- Every partial derivative `∂F/∂x_s` lies in `jacobianPieceTwo F hF`. -/
theorem pderiv_mem_jacobianPieceTwo (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 3)
    (s : Fin 4) :
    (⟨MvPolynomial.pderiv s F, hF.pderiv⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) ∈
      jacobianPieceTwo F hF :=
  Submodule.subset_span ⟨s, rfl⟩

/-- The degree-`2` homogeneous polynomials in `ℂ[x₀, x₁, x₂, x₃]` vanishing at every point of a
projective subset `L ⊆ ℙ³(ℂ)`. -/
noncomputable def lineVanishingPieceTwo (L : Set (ℙ ℂ (Fin 4 → ℂ))) :
    Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) where
  carrier := { P | ∀ p ∈ L, MvPolynomial.eval p.rep P.1 = 0 }
  add_mem' ha hb p hp := by simp [ha p hp, hb p hp]
  zero_mem' _ _ := by simp
  smul_mem' _ _ ha p hp := by simp [ha p hp]

/-- Membership characterization of `lineVanishingPieceTwo`. -/
@[simp, grind =]
theorem mem_lineVanishingPieceTwo_iff (L : Set (ℙ ℂ (Fin 4 → ℂ)))
    (P : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) :
    P ∈ lineVanishingPieceTwo L ↔ ∀ p ∈ L, MvPolynomial.eval p.rep P.1 = 0 :=
  Iff.rfl

/-- The canonical degree-`2` Griffiths–Jacobian line-period kernel `J(F)₂ + I(L)₂` inside
`MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2`, depending only on the cubic form `F` and the
projective line `L`. -/
noncomputable def linePeriodKernel (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 3)
    (L : Set (ℙ ℂ (Fin 4 → ℂ))) :
    Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) :=
  jacobianPieceTwo F hF ⊔ lineVanishingPieceTwo L

/-- Definitional unfolding of `linePeriodKernel`. -/
theorem linePeriodKernel_def (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 3)
    (L : Set (ℙ ℂ (Fin 4 → ℂ))) :
    linePeriodKernel F hF L = jacobianPieceTwo F hF ⊔ lineVanishingPieceTwo L := rfl

end GriffithsJacobianKernel

/-! ### Part 3: Quadric Complete-Intersection Reconstruction -/

section QuadricReconstruction

private lemma isHomogeneous_C_mul_X_soc (c : ℂ) (i : Fin 4) :
    (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := by
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) c).mul (MvPolynomial.isHomogeneous_X ℂ i)

private lemma mem_span_X0_X1_deg3 {d : ℕ} {P : MvPolynomial (Fin 4) ℂ}
    (hP : P.IsHomogeneous d)
    (hproj : MvPolynomial.aeval ![0, 0, (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.X 1] P = 0) :
    ∃ Q₀ Q₁ : MvPolynomial (Fin 4) ℂ,
      Q₀.IsHomogeneous (d - 1) ∧ Q₁.IsHomogeneous (d - 1) ∧
        P = MvPolynomial.X 0 * Q₀ + MvPolynomial.X 1 * Q₁ := by
  classical
  let π : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![0, 0, MvPolynomial.X 0, MvPolynomial.X 1]
  have hvan : ∀ m ∈ P.support, 0 < m 0 ∨ 0 < m 1 := by
    intro m hm; by_contra hboth; simp only [not_or, not_lt, Nat.le_zero] at hboth
    let m₂ : Fin 2 →₀ ℕ := Finsupp.single 0 (m 2) + Finsupp.single 1 (m 3)
    have hπ_zero : ∀ s : Fin 4 →₀ ℕ, s 0 = 0 → s 1 = 0 →
        π (MvPolynomial.monomial s (P.coeff s)) =
          MvPolynomial.monomial (Finsupp.single 0 (s 2) + Finsupp.single 1 (s 3))
            (P.coeff s) := fun s hs0 hs1 ↦ by
      simp only [π, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      rw [Finset.prod_subset (Finset.subset_univ s.support)
        (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, hs0, hs1,
        pow_zero, one_mul, Matrix.cons_val]
      rw [← mul_assoc, MvPolynomial.C_mul_X_pow_eq_monomial,
        ← one_mul ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ s 3), ← MvPolynomial.C_1,
        MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    have hcoeff : (π P).coeff m₂ = P.coeff m := by
      conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [hπ_zero m hboth.1 hboth.2, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro s _ hs; by_cases hs01 : s 0 = 0 ∧ s 1 = 0
        · rw [hπ_zero s hs01.1 hs01.2, MvPolynomial.coeff_monomial]
          refine ite_eq_right fun hEq ↦ hs (Finsupp.ext fun i ↦ ?_)
          fin_cases i <;>
            [exact hs01.1.trans hboth.1.symm; exact hs01.2.trans hboth.2.symm;
             simpa [m₂, Finsupp.single_apply] using DFunLike.congr_fun hEq 0;
             simpa [m₂, Finsupp.single_apply] using DFunLike.congr_fun hEq 1]
        · have hπs : π (MvPolynomial.monomial s (P.coeff s)) = 0 := by
            simp only [π, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
            rw [Finset.prod_subset (Finset.subset_univ s.support)
              (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
            rw [not_and_or] at hs01; rcases hs01 with h0 | h1 <;>
              simp [Fin.prod_univ_four, zero_pow (by assumption)]
          simp [hπs]
      · intro hm'; exact absurd hm hm'
    have hcoeff0 : (π P).coeff m₂ = 0 := by rw [hproj]; rfl
    rw [hcoeff0] at hcoeff; exact (MvPolynomial.mem_support_iff.mp hm) hcoeff.symm
  let s₀ := P.support.filter fun m : Fin 4 →₀ ℕ ↦ 0 < m 0
  let s₁ := P.support.filter fun m : Fin 4 →₀ ℕ ↦ m 0 = 0 ∧ 0 < m 1
  have hhom_sub : ∀ (idx : Fin 4) (s : Finset (Fin 4 →₀ ℕ))
      (hs : ∀ m ∈ s, m ∈ P.support ∧ 1 ≤ m idx),
      (∑ m ∈ s, MvPolynomial.monomial (m - Finsupp.single idx 1) (P.coeff m)).IsHomogeneous
        (d - 1) :=
    fun idx s hs ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦
      MvPolynomial.isHomogeneous_monomial _ (by
        obtain ⟨hmp, h1⟩ := hs m hm
        have hdeg : m.degree = d := by
          rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hmp)
        have hadd : (m - Finsupp.single idx 1) + Finsupp.single idx 1 = m :=
          Finsupp.ext fun i ↦ by by_cases hi : i = idx <;> simp [hi]; omega
        have := congrArg Finsupp.degree hadd; rw [map_add, Finsupp.degree_single] at this; omega)
  refine ⟨_, _, hhom_sub 0 s₀ fun m hm ↦ Finset.mem_filter.mp hm,
    hhom_sub 1 s₁ fun m hm ↦ ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.2⟩, ?_⟩
  have hmul_sub : ∀ (idx : Fin 4) (s : Finset (Fin 4 →₀ ℕ)) (hs : ∀ m ∈ s, 1 ≤ m idx),
      MvPolynomial.X idx *
          ∑ m ∈ s, MvPolynomial.monomial (m - Finsupp.single idx 1) (P.coeff m) =
        ∑ m ∈ s, MvPolynomial.monomial m (P.coeff m) := fun idx s hs ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_; have h1 := hs m hm
    rw [← pow_one (MvPolynomial.X idx), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun e ↦ MvPolynomial.monomial e (P.coeff m))
      (Finsupp.ext fun i ↦ by by_cases hi : i = idx <;> simp [hi]; omega)
  rw [hmul_sub 0 s₀ fun m hm ↦ (Finset.mem_filter.mp hm).2,
    hmul_sub 1 s₁ fun m hm ↦ (Finset.mem_filter.mp hm).2.2,
    ← Finset.sum_union (Finset.disjoint_filter.mpr fun m _ h1 h2 ↦ Nat.ne_of_gt h1 h2.1)]
  have hun : s₀ ∪ s₁ = P.support := by
    ext m; simp only [s₀, s₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hm ↦ ?_⟩
    rcases hvan m hm with h0 | h1
    · exact Or.inl ⟨hm, h0⟩
    · by_cases h0 : m 0 = 0
      · exact Or.inr ⟨hm, h0, h1⟩
      · exact Or.inl ⟨hm, Nat.pos_of_ne_zero h0⟩
  rw [hun]; exact P.as_sum

private lemma exists_linear_split_of_line_subset {d : ℕ} (hd : 1 ≤ d)
    {F f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hF : F.IsHomogeneous d) (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1)
    (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hsub : Projectivization.zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus) :
    ∃ g₁ g₂ : MvPolynomial (Fin 4) ℂ,
      g₁.IsHomogeneous (d - 1) ∧ g₂.IsHomogeneous (d - 1) ∧ F = f₁ * g₁ + f₂ * g₂ := by
  classical
  let evalMap : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun x := ![MvPolynomial.coeffVec f₁ ⬝ᵥ x, MvPolynomial.coeffVec f₂ ⬝ᵥ x]
      map_add' _ _ := by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' _ _ := by ext i; fin_cases i <;> simp [dotProduct_smul] }
  let A : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of ![MvPolynomial.coeffVec f₁, MvPolynomial.coeffVec f₂]
  have hsurj : Function.Surjective evalMap := by
    have hA : evalMap = A.mulVecLin := by
      ext x i; fin_cases i <;> simp [evalMap, A, Matrix.mulVec]
    exact hA ▸ (MvPolynomial.linearIndependent_coeffVec hf₁ hf₂ hfli).mulVec_surjective
  have hker_fr : Module.finrank ℂ (LinearMap.ker evalMap) = 2 := by
    have hr := LinearMap.finrank_range_add_finrank_ker evalMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hr
    omega
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker evalMap) hker_fr
  let u := (b 0).1; let w := (b 1).1
  obtain ⟨u₀, hu₀⟩ := hsurj ![1, 0]; obtain ⟨u₁, hu₁⟩ := hsurj ![0, 1]
  have hli_B : LinearIndependent ℂ ![u, w, u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hev := congrArg evalMap hc
    have hbu : evalMap u = 0 := (b 0).2
    have hbw : evalMap w = 0 := (b 1).2
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      hbu, hbw, smul_zero, zero_add, hu₀, hu₁, map_zero, Matrix.cons_val] at hev
    have hc2 : c 2 = 0 := by simpa using congrFun hev 0
    have hc3 : c 3 = 0 := by simpa using congrFun hev 1
    have hsub0 : (c 0 • b 0 + c 1 • b 1).1 = 0 := by
      simpa [Fin.sum_univ_four, hc2, hc3, u, w] using hc
    have hbc := Fintype.linearIndependent_iff.mp b.linearIndependent ![c 0, c 1]
      (by simpa [Fin.sum_univ_two] using Subtype.ext hsub0)
    intro i; fin_cases i <;> [exact hbc 0; exact hbc 1; exact hc2; exact hc3]
  let B := basisOfLinearIndependentOfCardEqFinrank hli_B (by simp)
  let L₁ : MvPolynomial (Fin 4) ℂ :=
    ∑ i : Fin 4, MvPolynomial.C (B.coord 0 (Pi.single i 1)) * MvPolynomial.X i
  let L₂ : MvPolynomial (Fin 4) ℂ :=
    ∑ i : Fin 4, MvPolynomial.C (B.coord 1 (Pi.single i 1)) * MvPolynomial.X i
  have hL₁ : L₁.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X_soc _ i
  have hL₂ : L₂.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X_soc _ i
  have hev_L : ∀ (k : Fin 4) (x : Fin 4 → ℂ),
      MvPolynomial.eval x
          (∑ i : Fin 4, MvPolynomial.C (B.coord k (Pi.single i 1)) * MvPolynomial.X i) =
        B.coord k x := fun k x ↦ by
    have hx : x = ∑ i : Fin 4, x i • Pi.single i (1 : ℂ) := by ext j; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp [mul_comm]
  have hBu : B 0 = u := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hBw : B 1 = w := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hBu0 : B 2 = u₀ := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hBu1 : B 3 = u₁ := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hBc : ∀ (k m : Fin 4), B.coord k (B m) = if m = k then 1 else 0 := fun k m ↦ by
    rw [B.coord_apply, B.repr_self, Finsupp.single_apply]
  have hLvals : MvPolynomial.eval u L₁ = 1 ∧ MvPolynomial.eval w L₁ = 0 ∧
      MvPolynomial.eval u₀ L₁ = 0 ∧ MvPolynomial.eval u₁ L₁ = 0 ∧
      MvPolynomial.eval u L₂ = 0 ∧ MvPolynomial.eval w L₂ = 1 ∧
      MvPolynomial.eval u₀ L₂ = 0 ∧ MvPolynomial.eval u₁ L₂ = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      [rw [hev_L 0, ← hBu]; rw [hev_L 0, ← hBw]; rw [hev_L 0, ← hBu0]; rw [hev_L 0, ← hBu1];
       rw [hev_L 1, ← hBu]; rw [hev_L 1, ← hBw]; rw [hev_L 1, ← hBu0]; rw [hev_L 1, ← hBu1]] <;>
      simp [hBc]
  have hvals : MvPolynomial.eval u f₁ = 0 ∧ MvPolynomial.eval w f₁ = 0 ∧
      MvPolynomial.eval u f₂ = 0 ∧ MvPolynomial.eval w f₂ = 0 ∧
      MvPolynomial.eval u₀ f₁ = 1 ∧ MvPolynomial.eval u₀ f₂ = 0 ∧
      MvPolynomial.eval u₁ f₁ = 0 ∧ MvPolynomial.eval u₁ f₂ = 1 :=
    ⟨by rw [MvPolynomial.eval_eq_dotProduct_coeffVec hf₁]; exact congrFun (b 0).2 0,
     by rw [MvPolynomial.eval_eq_dotProduct_coeffVec hf₁]; exact congrFun (b 1).2 0,
     by rw [MvPolynomial.eval_eq_dotProduct_coeffVec hf₂]; exact congrFun (b 0).2 1,
     by rw [MvPolynomial.eval_eq_dotProduct_coeffVec hf₂]; exact congrFun (b 1).2 1,
     by rw [MvPolynomial.eval_eq_dotProduct_coeffVec hf₁]; exact congrFun hu₀ 0,
     by rw [MvPolynomial.eval_eq_dotProduct_coeffVec hf₂]; exact congrFun hu₀ 1,
     by rw [MvPolynomial.eval_eq_dotProduct_coeffVec hf₁]; exact congrFun hu₁ 0,
     by rw [MvPolynomial.eval_eq_dotProduct_coeffVec hf₂]; exact congrFun hu₁ 1⟩
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![MvPolynomial.coeffVec f₁, MvPolynomial.coeffVec f₂,
      MvPolynomial.coeffVec L₁, MvPolynomial.coeffVec L₂]
  let N : Matrix (Fin 4) (Fin 4) ℂ := (Matrix.of ![u₀, u₁, u, w])ᵀ
  have hMN : M * N = 1 := by
    ext a b_idx
    have hdot : (M * N) a b_idx =
        MvPolynomial.eval (![u₀, u₁, u, w] b_idx) (![f₁, f₂, L₁, L₂] a) := by
      change M.row a ⬝ᵥ N.col b_idx = _
      fin_cases a <;> fin_cases b_idx <;>
        simp [M, N, MvPolynomial.eval_eq_dotProduct_coeffVec, hf₁, hf₂, hL₁, hL₂] <;>
        rfl
    rw [hdot]; fin_cases a <;> fin_cases b_idx <;> simp [hvals, hLvals]
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  let eHom : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.aeval ![f₁, f₂, L₁, L₂]
  let eInv : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.aeval (fun i : Fin 4 ↦ ∑ j : Fin 4, MvPolynomial.C (N i j) * MvPolynomial.X j)
  have hmat_alg : ∀ (P Q : Matrix (Fin 4) (Fin 4) ℂ) (hPQ : P * Q = 1)
      (g h : Fin 4 → MvPolynomial (Fin 4) ℂ)
      (hg : ∀ a, g a = ∑ i : Fin 4, MvPolynomial.C (P a i) * MvPolynomial.X i)
      (hh : ∀ i, h i = ∑ j : Fin 4, MvPolynomial.C (Q i j) * MvPolynomial.X j),
      (MvPolynomial.aeval h).comp (MvPolynomial.aeval g) = AlgHom.id ℂ _ :=
    fun P Q hPQ g h hg hh ↦ by
      apply MvPolynomial.algHom_ext; intro a
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply, hg a, map_sum,
        map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hh, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ j : Fin 4, ∑ i : Fin 4,
              MvPolynomial.C (P a i) * (MvPolynomial.C (Q i j) * MvPolynomial.X j)
          = ∑ j : Fin 4, (∑ i : Fin 4, MvPolynomial.C (P a i * Q i j)) * MvPolynomial.X j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← mul_assoc, ← map_mul]
        _ = ∑ j : Fin 4, MvPolynomial.C ((P * Q) a j) * MvPolynomial.X j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← map_sum, Matrix.mul_apply]
        _ = MvPolynomial.X a := by simp [hPQ, Matrix.one_apply]
  have hM_rows : ∀ a : Fin 4,
      ![f₁, f₂, L₁, L₂] a = ∑ i : Fin 4, MvPolynomial.C (M a i) * MvPolynomial.X i := fun a ↦ by
    fin_cases a <;>
      [exact (MvPolynomial.linearForm_coeffVec hf₁).symm;
       exact (MvPolynomial.linearForm_coeffVec hf₂).symm;
       exact (MvPolynomial.linearForm_coeffVec hL₁).symm;
       exact (MvPolynomial.linearForm_coeffVec hL₂).symm]
  let e := AlgEquiv.ofAlgHom eHom eInv
    (hmat_alg N M hNM _ ![f₁, f₂, L₁, L₂] (fun _ ↦ rfl) hM_rows)
    (hmat_alg M N hMN ![f₁, f₂, L₁, L₂] _ hM_rows fun _ ↦ rfl)
  have he_hom : ∀ d p, p.IsHomogeneous d → (e p).IsHomogeneous d := fun d p hp ↦ by
    have hhom : ∀ k : Fin 4, (![f₁, f₂, L₁, L₂] k).IsHomogeneous 1 := fun k ↦ by
      fin_cases k <;> assumption
    simpa [e, eHom, one_mul] using hp.aeval ![f₁, f₂, L₁, L₂] hhom
  have he_symm_hom : ∀ d p, p.IsHomogeneous d → (e.symm p).IsHomogeneous d := fun d p hp ↦ by
    have hhom : ∀ i : Fin 4,
        (∑ j : Fin 4, MvPolynomial.C (N i j) * MvPolynomial.X j).IsHomogeneous 1 := fun i ↦
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X_soc (N i j) j
    simpa [e, eInv, one_mul] using
      hp.aeval (fun i ↦ ∑ j : Fin 4, MvPolynomial.C (N i j) * MvPolynomial.X j) hhom
  have hP3 : (e.symm F).IsHomogeneous d := he_symm_hom d F hF
  let π : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![0, 0, MvPolynomial.X 0, MvPolynomial.X 1]
  have hli_uw : LinearIndependent ℂ ![u, w] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c
      (Subtype.ext (by simpa [Fin.sum_univ_two, u, w] using hc))
  have hproj : π (e.symm F) = 0 := by
    apply MvPolynomial.funext; intro st
    simp only [map_zero]
    let v : Fin 4 → ℂ := st 0 • u + st 1 • w
    have hev_π : MvPolynomial.eval st (π (e.symm F)) = MvPolynomial.eval v F := by
      have h1 : ∀ r : Fin 4, MvPolynomial.eval st (π (MvPolynomial.X r)) =
          MvPolynomial.eval v (e (MvPolynomial.X r)) := fun r ↦ by
        have he0 : e (MvPolynomial.X 0) = f₁ := by simp [e, eHom]
        have he1 : e (MvPolynomial.X 1) = f₂ := by simp [e, eHom]
        have he2 : e (MvPolynomial.X 2) = L₁ := by simp [e, eHom]
        have he3 : e (MvPolynomial.X 3) = L₂ := by simp [e, eHom]
        fin_cases r
        · change MvPolynomial.eval st (π (MvPolynomial.X 0)) =
              MvPolynomial.eval v (e (MvPolynomial.X 0))
          have hpi : π (MvPolynomial.X 0) = 0 := by simp [π]
          rw [hpi, map_zero, he0, MvPolynomial.eval_eq_dotProduct_coeffVec hf₁]
          dsimp only [v]
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul,
            ← MvPolynomial.eval_eq_dotProduct_coeffVec hf₁,
            ← MvPolynomial.eval_eq_dotProduct_coeffVec hf₁, hvals.1, hvals.2.1, smul_zero,
            smul_zero, add_zero]
        · change MvPolynomial.eval st (π (MvPolynomial.X 1)) =
              MvPolynomial.eval v (e (MvPolynomial.X 1))
          have hpi : π (MvPolynomial.X 1) = 0 := by simp [π]
          rw [hpi, map_zero, he1, MvPolynomial.eval_eq_dotProduct_coeffVec hf₂]
          dsimp only [v]
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul,
            ← MvPolynomial.eval_eq_dotProduct_coeffVec hf₂,
            ← MvPolynomial.eval_eq_dotProduct_coeffVec hf₂, hvals.2.2.1, hvals.2.2.2.1, smul_zero,
            smul_zero, add_zero]
        · change MvPolynomial.eval st (π (MvPolynomial.X 2)) =
              MvPolynomial.eval v (e (MvPolynomial.X 2))
          have hpi : π (MvPolynomial.X 2) = MvPolynomial.X 0 := by simp [π]
          rw [hpi, MvPolynomial.eval_X, he2, MvPolynomial.eval_eq_dotProduct_coeffVec hL₁]
          dsimp only [v]
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul,
            ← MvPolynomial.eval_eq_dotProduct_coeffVec hL₁,
            ← MvPolynomial.eval_eq_dotProduct_coeffVec hL₁, hLvals.1, hLvals.2.1, smul_eq_mul,
            smul_eq_mul, mul_one, mul_zero, add_zero]
        · change MvPolynomial.eval st (π (MvPolynomial.X 3)) =
              MvPolynomial.eval v (e (MvPolynomial.X 3))
          have hpi : π (MvPolynomial.X 3) = MvPolynomial.X 1 := by simp [π]
          rw [hpi, MvPolynomial.eval_X, he3, MvPolynomial.eval_eq_dotProduct_coeffVec hL₂]
          dsimp only [v]
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul,
            ← MvPolynomial.eval_eq_dotProduct_coeffVec hL₂,
            ← MvPolynomial.eval_eq_dotProduct_coeffVec hL₂, hLvals.2.2.2.2.1,
            hLvals.2.2.2.2.2.1, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add]
      have hhom_comp :
          (MvPolynomial.aeval st).comp π = (MvPolynomial.aeval v).comp e.toAlgHom := by
        apply MvPolynomial.algHom_ext; intro r
        simpa [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using h1 r
      have hres := congrArg (fun φ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ℂ ↦ φ (e.symm F)) hhom_comp
      simpa [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using hres
    rw [hev_π]
    by_cases hv0 : v = 0
    · rw [hv0]; simpa [zero_pow (by omega : d ≠ 0)] using hF.eval_smul (0 : ℂ) 0
    · have hvf1 : MvPolynomial.eval v f₁ = 0 := by
        rw [MvPolynomial.eval_eq_dotProduct_coeffVec hf₁, dotProduct_add, dotProduct_smul,
          dotProduct_smul, ← MvPolynomial.eval_eq_dotProduct_coeffVec hf₁,
          ← MvPolynomial.eval_eq_dotProduct_coeffVec hf₁, hvals.1, hvals.2.1, smul_zero,
          smul_zero, add_zero]
      have hvf2 : MvPolynomial.eval v f₂ = 0 := by
        rw [MvPolynomial.eval_eq_dotProduct_coeffVec hf₂, dotProduct_add, dotProduct_smul,
          dotProduct_smul, ← MvPolynomial.eval_eq_dotProduct_coeffVec hf₂,
          ← MvPolynomial.eval_eq_dotProduct_coeffVec hf₂, hvals.2.2.1, hvals.2.2.2.1, smul_zero,
          smul_zero, add_zero]
      have hv_mem : Projectivization.mk ℂ v hv0 ∈ Projectivization.zeroLocus ![f₁, f₂] := by
        have hhom : ∀ i : Fin 2, (![f₁, f₂] i).IsHomogeneous 1 := fun i ↦ by
          fin_cases i <;> assumption
        rw [Projectivization.mk_mem_zeroLocus_iff hhom, Fin.forall_fin_two]
        exact ⟨hvf1, hvf2⟩
      exact (MvPolynomial.mk_mem_hypersurfaceLocus_iff hF v hv0).mp (hsub hv_mem)
  obtain ⟨R₀, R₁, hR₀, hR₁, hR⟩ := mem_span_X0_X1_deg3 hP3 hproj
  have he0 : e (MvPolynomial.X 0) = f₁ := by simp [e, eHom]
  have he1 : e (MvPolynomial.X 1) = f₂ := by simp [e, eHom]
  exact ⟨e R₀, e R₁, he_hom _ R₀ hR₀, he_hom _ R₁ hR₁,
    by simpa [map_add, map_mul, he0, he1] using congrArg e hR⟩

/-- A homogeneous cubic polynomial `F` vanishing identically on the projective line
`Projectivization.zeroLocus ![f₁, f₂]` (with `f₁, f₂` linearly independent degree-`1` forms)
splits as `F = f₁ * g₁ + f₂ * g₂` for homogeneous degree-`2` polynomials `g₁, g₂`. -/
theorem exists_quadric_split_of_line_subset_cubic {F f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hF : F.IsHomogeneous 3) (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1)
    (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hsub : Projectivization.zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus) :
    ∃ g₁ g₂ : MvPolynomial (Fin 4) ℂ,
      g₁.IsHomogeneous 2 ∧ g₂.IsHomogeneous 2 ∧ F = f₁ * g₁ + f₂ * g₂ :=
  exists_linear_split_of_line_subset (by decide : 1 ≤ 3) hF hf₁ hf₂ hfli hsub

private lemma eval_zero_of_mem_zeroLocus_pair {f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1)
    {p : ℙ ℂ (Fin 4 → ℂ)} (hp : p ∈ Projectivization.zeroLocus ![f₁, f₂]) :
    MvPolynomial.eval p.rep f₁ = 0 ∧ MvPolynomial.eval p.rep f₂ = 0 := by
  have hhom : ∀ i : Fin 2, (![f₁, f₂] i).IsHomogeneous 1 := fun i ↦ by fin_cases i <;> assumption
  rw [← p.mk_rep, Projectivization.mk_mem_zeroLocus_iff hhom, Fin.forall_fin_two] at hp
  exact hp

/-- A degree-`2` homogeneous polynomial lies in `lineVanishingPieceTwo (zeroLocus ![f₁, f₂])` iff
it splits as `f₁ * Q₁ + f₂ * Q₂` with homogeneous degree-`1` forms `Q₁, Q₂`. -/
theorem mem_lineVanishingPieceTwo_iff_exists_linear_split {f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (P : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) :
    P ∈ lineVanishingPieceTwo (Projectivization.zeroLocus ![f₁, f₂]) ↔
      ∃ Q₁ Q₂ : MvPolynomial (Fin 4) ℂ,
        Q₁.IsHomogeneous 1 ∧ Q₂.IsHomogeneous 1 ∧ P.1 = f₁ * Q₁ + f₂ * Q₂ := by
  refine ⟨fun hP ↦ ?_, fun ⟨Q₁, Q₂, _, _, hEq⟩ p hp ↦ ?_⟩
  · refine exists_linear_split_of_line_subset (by decide : 1 ≤ 2) P.2 hf₁ hf₂ hfli ?_
    intro p hp
    rw [← p.mk_rep, MvPolynomial.mk_mem_hypersurfaceLocus_iff P.2 p.rep p.rep_ne_zero]
    exact hP p hp
  · obtain ⟨h1, h2⟩ := eval_zero_of_mem_zeroLocus_pair hf₁ hf₂ hp
    rw [hEq, map_add, map_mul, map_mul, h1, h2, zero_mul, zero_mul, add_zero]

private lemma pderiv_linearForm_eq_C {f : MvPolynomial (Fin 4) ℂ} (hf : f.IsHomogeneous 1)
    (s : Fin 4) : MvPolynomial.pderiv s f = MvPolynomial.C (MvPolynomial.coeffVec f s) := by
  conv_lhs => rw [← MvPolynomial.linearForm_coeffVec hf]
  rw [map_sum]
  calc ∑ j : Fin 4, MvPolynomial.pderiv s (MvPolynomial.C (MvPolynomial.coeffVec f j) *
          MvPolynomial.X j)
      = ∑ j : Fin 4, MvPolynomial.C (MvPolynomial.coeffVec f j) *
          (if j = s then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    _ = MvPolynomial.C (MvPolynomial.coeffVec f s) := by simp

private lemma homogeneousComponent_mul_of_isHomogeneous {n k : ℕ} (hk : k ≤ n)
    (p q : MvPolynomial (Fin 4) ℂ) (hq : q.IsHomogeneous k) :
    MvPolynomial.homogeneousComponent n (p * q) =
      MvPolynomial.homogeneousComponent (n - k) p * q := by
  classical
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hq0 : q.coeff x.2 = 0
    · simp [hq0]
    · have hx2 : x.2.degree = k := by
        rw [Finsupp.degree_eq_weight_one]; exact hq hq0
      have hx12 : x.1.degree + x.2.degree = d.degree := by
        rw [← map_add, Finset.mem_antidiagonal.mp hx]
      have hx1 : x.1.degree = n - k := by omega
      simp [hx1]
  · symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hq0 : q.coeff x.2 = 0
    · simp [hq0]
    · have hx2 : x.2.degree = k := by
        rw [Finsupp.degree_eq_weight_one]; exact hq hq0
      have hx12 : x.1.degree + x.2.degree = d.degree := by
        rw [← map_add, Finset.mem_antidiagonal.mp hx]
      have hne : x.1.degree ≠ n - k := by omega
      simp [hne]

private lemma homogeneousComponent_zero_eq_C (p : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial.homogeneousComponent 0 p = MvPolynomial.C (p.coeff 0) := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · have hdeg : d.degree ≠ 0 := fun h0 ↦ hd <| Finsupp.ext fun i ↦ by
      by_cases hi : i ∈ d.support
      · exact Nat.eq_zero_of_le_zero (h0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
      · exact Finsupp.notMem_support_iff.mp hi
    simp [hd, hdeg, eq_comm]

private lemma mem_linePeriodKernel_of_quadric_split {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 4) ℂ}
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hg₁ : g₁.IsHomogeneous 2) (hg₂ : g₂.IsHomogeneous 2)
    (hF : (f₁ * g₁ + f₂ * g₂).IsHomogeneous 3) :
    (⟨g₁, hg₁⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) ∈
        linePeriodKernel (f₁ * g₁ + f₂ * g₂) hF (Projectivization.zeroLocus ![f₁, f₂]) ∧
      (⟨g₂, hg₂⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) ∈
        linePeriodKernel (f₁ * g₁ + f₂ * g₂) hF (Projectivization.zeroLocus ![f₁, f₂]) := by
  let A : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of ![MvPolynomial.coeffVec f₁, MvPolynomial.coeffVec f₂]
  have hsurj : Function.Surjective A.mulVec :=
    (MvPolynomial.linearIndependent_coeffVec hf₁ hf₂ hfli).mulVec_surjective
  have hbuild : ∀ (u : Fin 4 → ℂ),
      (∑ s : Fin 4, u s * MvPolynomial.coeffVec f₁ s) •
          (⟨g₁, hg₁⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) +
        (∑ s : Fin 4, u s * MvPolynomial.coeffVec f₂ s) •
          (⟨g₂, hg₂⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) ∈
        linePeriodKernel (f₁ * g₁ + f₂ * g₂) hF (Projectivization.zeroLocus ![f₁, f₂]) := by
    intro u
    let J : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 :=
      ∑ s : Fin 4, u s • ⟨MvPolynomial.pderiv s (f₁ * g₁ + f₂ * g₂), hF.pderiv⟩
    have hJ : J ∈ linePeriodKernel (f₁ * g₁ + f₂ * g₂) hF (Projectivization.zeroLocus ![f₁, f₂]) :=
      Submodule.mem_sup_left <| Submodule.sum_mem _ fun s _ ↦
        Submodule.smul_mem _ _ (pderiv_mem_jacobianPieceTwo _ hF s)
    let Q₁ : MvPolynomial (Fin 4) ℂ :=
      ∑ s : Fin 4, MvPolynomial.C (u s) * MvPolynomial.pderiv s g₁
    let Q₂ : MvPolynomial (Fin 4) ℂ :=
      ∑ s : Fin 4, MvPolynomial.C (u s) * MvPolynomial.pderiv s g₂
    have hQ₁ : Q₁.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (u s)).mul hg₁.pderiv
    have hQ₂ : Q₂.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (u s)).mul hg₂.pderiv
    let V : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 :=
      ⟨f₁ * Q₁ + f₂ * Q₂, (hf₁.mul hQ₁).add (hf₂.mul hQ₂)⟩
    have hV : V ∈ linePeriodKernel (f₁ * g₁ + f₂ * g₂) hF (Projectivization.zeroLocus ![f₁, f₂]) :=
      Submodule.mem_sup_right <|
        (mem_lineVanishingPieceTwo_iff_exists_linear_split hf₁ hf₂ hfli V).mpr
          ⟨Q₁, Q₂, hQ₁, hQ₂, rfl⟩
    have heq : (∑ s : Fin 4, u s * MvPolynomial.coeffVec f₁ s) •
          (⟨g₁, hg₁⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) +
        (∑ s : Fin 4, u s * MvPolynomial.coeffVec f₂ s) •
          (⟨g₂, hg₂⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) = J - V := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul, J, V, Q₁, Q₂,
        Submodule.coe_sum, MvPolynomial.smul_eq_C_mul, map_add, MvPolynomial.pderiv_mul,
        pderiv_linearForm_eq_C hf₁, pderiv_linearForm_eq_C hf₂, map_sum, map_mul,
        Finset.sum_mul, Finset.mul_sum]
      simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib]
      have h1 : ∀ s : Fin 4, MvPolynomial.C (u s) * MvPolynomial.C (MvPolynomial.coeffVec f₁ s) *
            g₁ = MvPolynomial.C (u s) * MvPolynomial.C (MvPolynomial.coeffVec f₁ s) * g₁ :=
        fun _ ↦ rfl
      have hm1 : ∀ s : Fin 4, MvPolynomial.C (u s) * f₁ * MvPolynomial.pderiv s g₁ =
          f₁ * MvPolynomial.C (u s) * MvPolynomial.pderiv s g₁ := fun s ↦ by ring
      have hm2 : ∀ s : Fin 4, MvPolynomial.C (u s) * f₂ * MvPolynomial.pderiv s g₂ =
          f₂ * MvPolynomial.C (u s) * MvPolynomial.pderiv s g₂ := fun s ↦ by ring
      simp_rw [hm1, hm2]
      ring
    rw [heq]; exact Submodule.sub_mem _ hJ hV
  obtain ⟨u₀, hu₀⟩ := hsurj ![1, 0]
  obtain ⟨u₁, hu₁⟩ := hsurj ![0, 1]
  have hu₀0 : ∑ s : Fin 4, u₀ s * MvPolynomial.coeffVec f₁ s = 1 := by
    have h := congrFun hu₀ 0
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using h
  have hu₀1 : ∑ s : Fin 4, u₀ s * MvPolynomial.coeffVec f₂ s = 0 := by
    have h := congrFun hu₀ 1
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using h
  have hu₁0 : ∑ s : Fin 4, u₁ s * MvPolynomial.coeffVec f₁ s = 0 := by
    have h := congrFun hu₁ 0
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using h
  have hu₁1 : ∑ s : Fin 4, u₁ s * MvPolynomial.coeffVec f₂ s = 1 := by
    have h := congrFun hu₁ 1
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using h
  refine ⟨?_, ?_⟩
  · have h := hbuild u₀; rw [hu₀0, hu₀1, one_smul, zero_smul, add_zero] at h; exact h
  · have h := hbuild u₁; rw [hu₁0, hu₁1, zero_smul, one_smul, zero_add] at h; exact h

/-- For any cubic splitting `F = f₁ * g₁ + f₂ * g₂` along a line `L = zeroLocus ![f₁, f₂]`,
the canonical Griffiths–Jacobian line-period kernel `linePeriodKernel F hF L` coincides with
the degree-`2` piece of the ideal `⟨f₁, f₂, g₁, g₂⟩`. -/
theorem mem_linePeriodKernel_iff_mem_span_quadric_ci {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 4) ℂ}
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hg₁ : g₁.IsHomogeneous 2) (hg₂ : g₂.IsHomogeneous 2)
    (hF : (f₁ * g₁ + f₂ * g₂).IsHomogeneous 3)
    (P : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) :
    P ∈ linePeriodKernel (f₁ * g₁ + f₂ * g₂) hF (Projectivization.zeroLocus ![f₁, f₂]) ↔
      P.1 ∈ Ideal.span {f₁, f₂, g₁, g₂} := by
  let I : Ideal (MvPolynomial (Fin 4) ℂ) := Ideal.span {f₁, f₂, g₁, g₂}
  have hf₁I : f₁ ∈ I := Ideal.subset_span (by simp)
  have hf₂I : f₂ ∈ I := Ideal.subset_span (by simp)
  have hg₁I : g₁ ∈ I := Ideal.subset_span (by simp)
  have hg₂I : g₂ ∈ I := Ideal.subset_span (by simp)
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · have hle : linePeriodKernel (f₁ * g₁ + f₂ * g₂) hF (Projectivization.zeroLocus ![f₁, f₂]) ≤
        (I.restrictScalars ℂ).comap (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2).subtype := by
      rw [linePeriodKernel_def, sup_le_iff]
      refine ⟨Submodule.span_le.mpr ?_, fun Q hQ ↦ ?_⟩
      · rintro _ ⟨s, rfl⟩
        change MvPolynomial.pderiv s (f₁ * g₁ + f₂ * g₂) ∈ I
        rw [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
        exact I.add_mem
          (I.add_mem (I.mul_mem_left _ hg₁I) (I.mul_mem_right _ hf₁I))
          (I.add_mem (I.mul_mem_left _ hg₂I) (I.mul_mem_right _ hf₂I))
      · obtain ⟨Q₁, Q₂, _, _, hEq⟩ :=
          (mem_lineVanishingPieceTwo_iff_exists_linear_split hf₁ hf₂ hfli Q).mp hQ
        change Q.1 ∈ I
        rw [hEq]
        exact I.add_mem (I.mul_mem_right _ hf₁I) (I.mul_mem_right _ hf₂I)
    exact hle hP
  · have hmem := hP
    rw [Ideal.mem_span_insert] at hmem
    obtain ⟨a₁, r₁, hr₁, hEq1⟩ := hmem
    rw [Ideal.mem_span_insert] at hr₁
    obtain ⟨a₂, r₂, hr₂, hEq2⟩ := hr₁
    rw [Ideal.mem_span_insert] at hr₂
    obtain ⟨b₁, r₃, hr₃, hEq3⟩ := hr₂
    rw [Ideal.mem_span_singleton] at hr₃
    obtain ⟨b₂, hEq4⟩ := hr₃
    have hP_eq : P.1 = a₁ * f₁ + a₂ * f₂ + b₁ * g₁ + b₂ * g₂ := by
      rw [hEq1, hEq2, hEq3, hEq4]; ring
    have hP_hom : MvPolynomial.homogeneousComponent 2 P.1 = P.1 := by
      ext d; rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hd : d.degree = 2
      · simp [hd]
      · simp only [hd, ↓reduceIte]; symm
        by_contra hne
        exact hd (by rw [Finsupp.degree_eq_weight_one]; exact P.2 hne)
    have hcomp := congrArg (MvPolynomial.homogeneousComponent 2) hP_eq
    rw [hP_hom, map_add, map_add, map_add,
      homogeneousComponent_mul_of_isHomogeneous (by decide : 1 ≤ 2) a₁ f₁ hf₁,
      homogeneousComponent_mul_of_isHomogeneous (by decide : 1 ≤ 2) a₂ f₂ hf₂,
      homogeneousComponent_mul_of_isHomogeneous (by decide : 2 ≤ 2) b₁ g₁ hg₁,
      homogeneousComponent_mul_of_isHomogeneous (by decide : 2 ≤ 2) b₂ g₂ hg₂,
      Nat.sub_self, homogeneousComponent_zero_eq_C, homogeneousComponent_zero_eq_C] at hcomp
    let q₁ := MvPolynomial.homogeneousComponent 1 a₁
    let q₂ := MvPolynomial.homogeneousComponent 1 a₂
    have hq₁ : q₁.IsHomogeneous 1 := MvPolynomial.homogeneousComponent_isHomogeneous 1 a₁
    have hq₂ : q₂.IsHomogeneous 1 := MvPolynomial.homogeneousComponent_isHomogeneous 1 a₂
    let V : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 :=
      ⟨f₁ * q₁ + f₂ * q₂, (hf₁.mul hq₁).add (hf₂.mul hq₂)⟩
    have hV : V ∈ linePeriodKernel (f₁ * g₁ + f₂ * g₂) hF (Projectivization.zeroLocus ![f₁, f₂]) :=
      Submodule.mem_sup_right <|
        (mem_lineVanishingPieceTwo_iff_exists_linear_split hf₁ hf₂ hfli V).mpr
          ⟨q₁, q₂, hq₁, hq₂, rfl⟩
    obtain ⟨hg1K, hg2K⟩ := mem_linePeriodKernel_of_quadric_split hf₁ hf₂ hfli hg₁ hg₂ hF
    have hdecomp : P = V + b₁.coeff 0 • ⟨g₁, hg₁⟩ + b₂.coeff 0 • ⟨g₂, hg₂⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add, SetLike.val_smul, MvPolynomial.smul_eq_C_mul, V]
      rw [hcomp]; ring
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.add_mem _ hV (Submodule.smul_mem _ _ hg1K))
      (Submodule.smul_mem _ _ hg2K)

/-- The canonical Griffiths–Jacobian line-period kernel `linePeriodKernel F hF L` is a proper
submodule of `MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2` (in fact of codimension `1`). -/
theorem linePeriodKernel_lt_top {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 4) ℂ}
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hg₁ : g₁.IsHomogeneous 2) (hg₂ : g₂.IsHomogeneous 2)
    (hF : (f₁ * g₁ + f₂ * g₂).IsHomogeneous 3) :
    linePeriodKernel (f₁ * g₁ + f₂ * g₂) hF (Projectivization.zeroLocus ![f₁, f₂]) < ⊤ := by
  classical
  let A : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of ![MvPolynomial.coeffVec f₁, MvPolynomial.coeffVec f₂]
  have hsurj : Function.Surjective A.mulVecLin :=
    (MvPolynomial.linearIndependent_coeffVec hf₁ hf₂ hfli).mulVec_surjective
  have hker_fr : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 2 := by
    have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hr
    omega
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker A.mulVecLin) hker_fr
  let u : Fin 4 → ℂ := (b 0).1
  let w : Fin 4 → ℂ := (b 1).1
  have hli_uw : LinearIndependent ℂ ![u, w] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c
      (Subtype.ext (by simpa [Fin.sum_univ_two, u, w] using hc))
  let M : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of ![u, w]
  have hMsurj : Function.Surjective M.mulVec := hli_uw.mulVec_surjective
  obtain ⟨c₁, hc₁⟩ := hMsurj ![1, 0]
  obtain ⟨c₂, hc₂⟩ := hMsurj ![0, 1]
  let L₁ : MvPolynomial (Fin 4) ℂ := ∑ i : Fin 4, MvPolynomial.C (c₁ i) * MvPolynomial.X i
  let L₂ : MvPolynomial (Fin 4) ℂ := ∑ i : Fin 4, MvPolynomial.C (c₂ i) * MvPolynomial.X i
  have hL₁ : L₁.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X_soc _ i
  have hL₂ : L₂.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X_soc _ i
  let φ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.C (u i) * MvPolynomial.X 0 +
      MvPolynomial.C (w i) * MvPolynomial.X 1)
  have hφ_eval : ∀ (c : Fin 4 → ℂ),
      φ (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i) =
        MvPolynomial.C (u ⬝ᵥ c) * MvPolynomial.X 0 +
          MvPolynomial.C (w ⬝ᵥ c) * MvPolynomial.X 1 := fun c ↦ by
    simp only [φ, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, mul_add, Finset.sum_add_distrib, dotProduct]
    congr 1 <;> (rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring)
  have hφL₁ : φ L₁ = MvPolynomial.X 0 := by
    have h1 : u ⬝ᵥ c₁ = 1 := by simpa [M, Matrix.mulVec] using congrFun hc₁ 0
    have h2 : w ⬝ᵥ c₁ = 0 := by simpa [M, Matrix.mulVec] using congrFun hc₁ 1
    rw [hφ_eval c₁, h1, h2]; simp
  have hφL₂ : φ L₂ = MvPolynomial.X 1 := by
    have h1 : u ⬝ᵥ c₂ = 0 := by simpa [M, Matrix.mulVec] using congrFun hc₂ 0
    have h2 : w ⬝ᵥ c₂ = 1 := by simpa [M, Matrix.mulVec] using congrFun hc₂ 1
    rw [hφ_eval c₂, h1, h2]; simp
  have hφf₁ : φ f₁ = 0 := by
    rw [← MvPolynomial.linearForm_coeffVec hf₁, hφ_eval]
    have h1 : u ⬝ᵥ MvPolynomial.coeffVec f₁ = 0 := by
      rw [dotProduct_comm]; exact congrFun (b 0).2 0
    have h2 : w ⬝ᵥ MvPolynomial.coeffVec f₁ = 0 := by
      rw [dotProduct_comm]; exact congrFun (b 1).2 0
    rw [h1, h2]; simp
  have hφf₂ : φ f₂ = 0 := by
    rw [← MvPolynomial.linearForm_coeffVec hf₂, hφ_eval]
    have h1 : u ⬝ᵥ MvPolynomial.coeffVec f₂ = 0 := by
      rw [dotProduct_comm]; exact congrFun (b 0).2 1
    have h2 : w ⬝ᵥ MvPolynomial.coeffVec f₂ = 0 := by
      rw [dotProduct_comm]; exact congrFun (b 1).2 1
    rw [h1, h2]; simp
  have hrest_eq : ∀ P : MvPolynomial (Fin 4) ℂ, ∀ j : Fin 3,
      MvPolynomial.restrictQuadric u w P j =
        (φ P).coeff (Finsupp.single 0 (2 - j.1) + Finsupp.single 1 j.1) := fun _ _ ↦ rfl
  have hrest_f₁ (Q : MvPolynomial (Fin 4) ℂ) : MvPolynomial.restrictQuadric u w (f₁ * Q) = 0 := by
    ext j; rw [hrest_eq, map_mul, hφf₁, zero_mul]; rfl
  have hrest_f₂ (Q : MvPolynomial (Fin 4) ℂ) : MvPolynomial.restrictQuadric u w (f₂ * Q) = 0 := by
    ext j; rw [hrest_eq, map_mul, hφf₂, zero_mul]; rfl
  let S : Submodule ℂ (Fin 3 → ℂ) :=
    Submodule.span ℂ {MvPolynomial.restrictQuadric u w g₁, MvPolynomial.restrictQuadric u w g₂}
  have hS_lt : S < ⊤ := by
    have hle : Module.finrank ℂ S ≤ 2 := by
      have hrg : ({MvPolynomial.restrictQuadric u w g₁, MvPolynomial.restrictQuadric u w g₂} :
          Set (Fin 3 → ℂ)) = Set.range ![MvPolynomial.restrictQuadric u w g₁,
            MvPolynomial.restrictQuadric u w g₂] := by
        rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
          Set.singleton_union]
      have hSe : S = Submodule.span ℂ (Set.range ![MvPolynomial.restrictQuadric u w g₁,
          MvPolynomial.restrictQuadric u w g₂]) := congrArg (Submodule.span ℂ) hrg
      rw [hSe]
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
    rw [lt_top_iff_ne_top]; intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle
    omega
  obtain ⟨ψ, hψ_ne, hψ_ker⟩ := Submodule.exists_le_ker_of_lt_top S hS_lt
  have hψ_nonzero : ∃ q : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2,
      ψ (MvPolynomial.restrictQuadric u w q.1) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hψ_ne; ext j
    have hbasis : ∀ j : Fin 3, ∃ q : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2,
        MvPolynomial.restrictQuadric u w q.1 = Pi.single j 1 := by
      intro j
      fin_cases j
      · refine ⟨⟨L₁ * L₁, hL₁.mul hL₁⟩, funext fun k ↦ ?_⟩
        rw [hrest_eq, map_mul, hφL₁, ← sq, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial]
        fin_cases k <;> simp [Finsupp.ext_iff, Fin.forall_fin_two]
      · refine ⟨⟨L₁ * L₂, hL₁.mul hL₂⟩, funext fun k ↦ ?_⟩
        rw [hrest_eq, map_mul, hφL₁, hφL₂, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
        fin_cases k <;> simp [Finsupp.ext_iff, Fin.forall_fin_two]
      · refine ⟨⟨L₂ * L₂, hL₂.mul hL₂⟩, funext fun k ↦ ?_⟩
        rw [hrest_eq, map_mul, hφL₂, ← sq, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial]
        fin_cases k <;> simp [Finsupp.ext_iff, Fin.forall_fin_two]
    obtain ⟨q, hq⟩ := hbasis j
    simpa [hq] using hall q
  obtain ⟨q, hq_ne⟩ := hψ_nonzero
  rw [lt_top_iff_ne_top]
  intro htop
  have hq_mem :
      q ∈ linePeriodKernel (f₁ * g₁ + f₂ * g₂) hF (Projectivization.zeroLocus ![f₁, f₂]) :=
    htop ▸ trivial
  have hq_span : MvPolynomial.restrictQuadric u w q.1 ∈ S := by
    have hI := (mem_linePeriodKernel_iff_mem_span_quadric_ci hf₁ hf₂ hfli hg₁ hg₂ hF q).mp hq_mem
    rw [Ideal.mem_span_insert] at hI; obtain ⟨a₁, r₁, hr₁, hEq1⟩ := hI
    rw [Ideal.mem_span_insert] at hr₁; obtain ⟨a₂, r₂, hr₂, hEq2⟩ := hr₁
    rw [Ideal.mem_span_insert] at hr₂; obtain ⟨b₁, r₃, hr₃, hEq3⟩ := hr₂
    rw [Ideal.mem_span_singleton] at hr₃; obtain ⟨b₂, hEq4⟩ := hr₃
    have hP_eq : q.1 = a₁ * f₁ + a₂ * f₂ + b₁ * g₁ + b₂ * g₂ := by
      rw [hEq1, hEq2, hEq3, hEq4]; ring
    have hq_hom : MvPolynomial.homogeneousComponent 2 q.1 = q.1 := by
      ext d; rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hd : d.degree = 2
      · simp [hd]
      · simp only [hd, ↓reduceIte]; symm; by_contra hne
        exact hd (by rw [Finsupp.degree_eq_weight_one]; exact q.2 hne)
    have hcomp := congrArg (MvPolynomial.homogeneousComponent 2) hP_eq
    rw [hq_hom, map_add, map_add, map_add,
      homogeneousComponent_mul_of_isHomogeneous (by decide : 1 ≤ 2) a₁ f₁ hf₁,
      homogeneousComponent_mul_of_isHomogeneous (by decide : 1 ≤ 2) a₂ f₂ hf₂,
      homogeneousComponent_mul_of_isHomogeneous (by decide : 2 ≤ 2) b₁ g₁ hg₁,
      homogeneousComponent_mul_of_isHomogeneous (by decide : 2 ≤ 2) b₂ g₂ hg₂,
      Nat.sub_self, homogeneousComponent_zero_eq_C, homogeneousComponent_zero_eq_C] at hcomp
    rw [hcomp, map_add, map_add, map_add, mul_comm _ f₁, mul_comm _ f₂, hrest_f₁, hrest_f₂,
      zero_add, zero_add, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
      map_smul, map_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact hq_ne (hψ_ker hq_span)

private lemma no_common_nonzero_zero_algClosed {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 4) ℂ}
    (hs : MvPolynomial.IsSmoothHypersurfaceForm 3 (f₁ * g₁ + f₂ * g₂)) :
    ∀ v : Fin 4 → AlgebraicClosure ℂ, v ≠ 0 →
      MvPolynomial.eval v (MvPolynomial.map (algebraMap ℂ (AlgebraicClosure ℂ)) f₁) = 0 →
      MvPolynomial.eval v (MvPolynomial.map (algebraMap ℂ (AlgebraicClosure ℂ)) f₂) = 0 →
      MvPolynomial.eval v (MvPolynomial.map (algebraMap ℂ (AlgebraicClosure ℂ)) g₁) = 0 →
      MvPolynomial.eval v (MvPolynomial.map (algebraMap ℂ (AlgebraicClosure ℂ)) g₂) = 0 →
      False := by
  let φ : AlgebraicClosure ℂ →ₐ[ℂ] ℂ := IsAlgClosed.lift
  have hcomp : φ.toRingHom.comp (algebraMap ℂ (AlgebraicClosure ℂ)) = RingHom.id ℂ := by
    ext c; simp
  have hφ_eval (p : MvPolynomial (Fin 4) ℂ) (v : Fin 4 → AlgebraicClosure ℂ) :
      MvPolynomial.eval (φ ∘ v) p =
        φ (MvPolynomial.eval v (MvPolynomial.map (algebraMap ℂ (AlgebraicClosure ℂ)) p)) := by
    rw [MvPolynomial.eval_map]
    change MvPolynomial.eval₂ (RingHom.id ℂ) (φ.toRingHom ∘ v) p =
      φ.toRingHom (MvPolynomial.eval₂ (algebraMap ℂ (AlgebraicClosure ℂ)) v p)
    rw [MvPolynomial.eval₂_comp_left φ.toRingHom (algebraMap ℂ (AlgebraicClosure ℂ)) v p, hcomp]
  intro v hv hf₁ hf₂ hg₁ hg₂
  have hφv : φ ∘ v ≠ 0 := fun h0 ↦
    hv (funext fun i ↦ φ.toRingHom.injective (by simpa using congrFun h0 i))
  exact MvPolynomial.no_common_nonzero_zero_of_isSmoothHypersurfaceForm_add_mul hs hφv
    (by rw [hφ_eval, hf₁, map_zero]) (by rw [hφ_eval, hf₂, map_zero])
    (by rw [hφ_eval, hg₁, map_zero]) (by rw [hφ_eval, hg₂, map_zero])

private lemma vanishing_quadric_ci_of_linePeriodKernel_le_ker
    {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 4) ℂ}
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hg₁ : g₁.IsHomogeneous 2) (hg₂ : g₂.IsHomogeneous 2)
    (hF : (f₁ * g₁ + f₂ * g₂).IsHomogeneous 3)
    {Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ}
    (hker : linePeriodKernel (f₁ * g₁ + f₂ * g₂) hF (Projectivization.zeroLocus ![f₁, f₂]) ≤
      LinearMap.ker Λ) :
    (∀ P (hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 1), Λ ⟨f₁ * P, hf₁.mul hP⟩ = 0) ∧
      (∀ P (hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 1), Λ ⟨f₂ * P, hf₂.mul hP⟩ = 0) ∧
      Λ ⟨g₁, hg₁⟩ = 0 ∧ Λ ⟨g₂, hg₂⟩ = 0 := by
  have hmem := mem_linePeriodKernel_iff_mem_span_quadric_ci hf₁ hf₂ hfli hg₁ hg₂ hF
  refine ⟨fun P hP ↦ ?_, fun P hP ↦ ?_, ?_, ?_⟩
  · exact hker ((hmem ⟨f₁ * P, hf₁.mul hP⟩).mpr
      (Ideal.mul_mem_right P _ (Ideal.subset_span (by simp))))
  · exact hker ((hmem ⟨f₂ * P, hf₂.mul hP⟩).mpr
      (Ideal.mul_mem_right P _ (Ideal.subset_span (by simp))))
  · exact hker ((hmem ⟨g₁, hg₁⟩).mpr (Ideal.subset_span (by simp)))
  · exact hker ((hmem ⟨g₂, hg₂⟩).mpr (Ideal.subset_span (by simp)))

/-- For a line `L = {f₁ = f₂ = 0}` on a smooth cubic surface `F = f₁ g₁ + f₂ g₂` and any nonzero
quadratic functional `Λ` vanishing on `linePeriodKernel F hF L` (i.e., descending to the
Griffiths–Jacobian ring `ℂ[x]₂ / J(F)₂` and vanishing on quadrics vanishing on `L`), the ideal
`⟨f₁, f₂, g₁, g₂⟩` equals `periodSocleIdeal Λ`, `ker Λ = linePeriodKernel F hF L`, and a linear
form lies in `periodSocleIdeal Λ` iff it belongs to `Submodule.span ℂ {f₁, f₂}`. -/
theorem lineIdeal_eq_periodSocleIdeal {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 4) ℂ}
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hg₁ : g₁.IsHomogeneous 2) (hg₂ : g₂.IsHomogeneous 2)
    (hs : MvPolynomial.IsSmoothHypersurfaceForm 3 (f₁ * g₁ + f₂ * g₂))
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ) (hΛ : Λ ≠ 0)
    (hker : linePeriodKernel (f₁ * g₁ + f₂ * g₂) hs.isHomogeneous
      (Projectivization.zeroLocus ![f₁, f₂]) ≤ LinearMap.ker Λ) :
    Ideal.span {f₁, f₂, g₁, g₂} = periodSocleIdeal Λ ∧
      LinearMap.ker Λ =
        linePeriodKernel (f₁ * g₁ + f₂ * g₂) hs.isHomogeneous
          (Projectivization.zeroLocus ![f₁, f₂]) ∧
      ∀ Q, Q.IsHomogeneous 1 → (Q ∈ periodSocleIdeal Λ ↔ Q ∈ Submodule.span ℂ {f₁, f₂}) := by
  obtain ⟨hΛf₁, hΛf₂, hΛg₁, hΛg₂⟩ :=
    vanishing_quadric_ci_of_linePeriodKernel_le_ker hf₁ hf₂ hfli hg₁ hg₂ hs.isHomogeneous hker
  have hideal : Ideal.span {f₁, f₂, g₁, g₂} = periodSocleIdeal Λ :=
    MvPolynomial.gradedSocleIdeal_eq_span_quadric_ci hf₁ hf₂ hfli hg₁ hg₂
      (no_common_nonzero_zero_algClosed hs) Λ hΛ hΛf₁ hΛf₂ hΛg₁ hΛg₂
  refine ⟨hideal, le_antisymm (fun P hP ↦ ?_) hker,
    fun _ hQ ↦ MvPolynomial.mem_gradedSocleIdeal_one_iff_mem_span_quadric_ci hf₁ hf₂ hfli hg₁ hg₂
      (no_common_nonzero_zero_algClosed hs) Λ hΛ hΛf₁ hΛf₂ hΛg₁ hΛg₂ hQ⟩
  rw [mem_linePeriodKernel_iff_mem_span_quadric_ci hf₁ hf₂ hfli hg₁ hg₂ hs.isHomogeneous, hideal]
  rw [periodSocleIdeal_def, MvPolynomial.mem_gradedSocleIdeal_iff_of_homogeneous Λ (le_refl 2) P.2]
  intro Q hQ
  have hQ0 : Q = MvPolynomial.C (Q.coeff 0) := by
    obtain ⟨y, rfl⟩ : ∃ y, MvPolynomial.C y = Q := by
      simpa [MvPolynomial.mem_homogeneousSubmodule] using hQ
    simp
  have hQP : (Q * P.1).IsHomogeneous 2 := by simpa using hQ.mul P.2
  have hsub : (⟨Q * P.1, hQP⟩ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) = Q.coeff 0 • P := by
    apply Subtype.ext
    rw [SetLike.val_smul, MvPolynomial.smul_eq_C_mul, ← hQ0]
  have h0 : Λ ⟨Q * P.1, hQP⟩ = 0 := by rw [hsub, map_smul, hP, smul_zero]
  exact h0

private lemma exists_smul_eq_of_ker_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Λ₁ Λ₂ : V →ₗ[ℂ] ℂ} (h1 : Λ₁ ≠ 0) (hker : LinearMap.ker Λ₁ = LinearMap.ker Λ₂) :
    ∃ c : ℂ, c ≠ 0 ∧ Λ₂ = c • Λ₁ := by
  have hex : ∃ x : V, Λ₁ x ≠ 0 := by
    by_contra hall; push Not at hall; exact h1 (LinearMap.ext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  have hx₀' : Λ₂ x₀ ≠ 0 := fun h0 ↦ hx₀ <|
    LinearMap.mem_ker.mp (hker.symm ▸ LinearMap.mem_ker.mpr h0)
  refine ⟨Λ₂ x₀ / Λ₁ x₀, div_ne_zero hx₀' hx₀, LinearMap.ext fun x ↦ ?_⟩
  have hmem : x - (Λ₁ x / Λ₁ x₀) • x₀ ∈ LinearMap.ker Λ₁ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx₀, sub_self]
  have hmem2 : Λ₂ (x - (Λ₁ x / Λ₁ x₀) • x₀) = 0 :=
    LinearMap.mem_ker.mp (hker ▸ hmem)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hmem2
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [hmem2]; ring

/-- **Existence and uniqueness up to nonzero scalar**: for any smooth cubic surface `F` and line
`L = zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus`, there exists a nonzero functional `Λ` vanishing
on `linePeriodKernel F hs.isHomogeneous L` (factoring through the Griffiths–Jacobian ring
`ℂ[x]₂ / J(F)₂` and vanishing on quadrics vanishing on `L`), and every other such nonzero
functional is a nonzero scalar multiple of `Λ`. -/
theorem exists_unique_linePeriodFunctional {F f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hs : MvPolynomial.IsSmoothHypersurfaceForm 3 F)
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hsub : Projectivization.zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus) :
    ∃ Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ,
      Λ ≠ 0 ∧
      linePeriodKernel F hs.isHomogeneous (Projectivization.zeroLocus ![f₁, f₂]) ≤
        LinearMap.ker Λ ∧
      ∀ Λ' : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ,
        Λ' ≠ 0 →
        linePeriodKernel F hs.isHomogeneous (Projectivization.zeroLocus ![f₁, f₂]) ≤
          LinearMap.ker Λ' →
        ∃ c : ℂ, c ≠ 0 ∧ Λ' = c • Λ := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hF⟩ :=
    exists_quadric_split_of_line_subset_cubic hs.isHomogeneous hf₁ hf₂ hfli hsub
  have hs' : MvPolynomial.IsSmoothHypersurfaceForm 3 (f₁ * g₁ + f₂ * g₂) := by rwa [← hF]
  have hlt : linePeriodKernel F hs.isHomogeneous (Projectivization.zeroLocus ![f₁, f₂]) < ⊤ := by
    subst hF; exact linePeriodKernel_lt_top hf₁ hf₂ hfli hg₁ hg₂ hs'.isHomogeneous
  obtain ⟨Λ, hΛ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  refine ⟨Λ, hΛ, hker, fun Λ' hΛ' hker' ↦ ?_⟩
  subst hF
  have hk1 := (lineIdeal_eq_periodSocleIdeal hf₁ hf₂ hfli hg₁ hg₂ hs' Λ hΛ hker).2.1
  have hk2 := (lineIdeal_eq_periodSocleIdeal hf₁ hf₂ hfli hg₁ hg₂ hs' Λ' hΛ' hker').2.1
  exact exists_smul_eq_of_ker_eq hΛ (hk1.trans hk2.symm)

/-- The canonical (unique up to nonzero scalar) Griffiths–Jacobian line-period functional on
`MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2` attached to a line `L = zeroLocus ![f₁, f₂]` on a
smooth cubic surface `F`. -/
noncomputable def canonicalLinePeriodFunctional {F f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hs : MvPolynomial.IsSmoothHypersurfaceForm 3 F)
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hsub : Projectivization.zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus) :
    MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ :=
  (exists_unique_linePeriodFunctional hs hf₁ hf₂ hfli hsub).choose

/-- `canonicalLinePeriodFunctional` is nonzero. -/
theorem canonicalLinePeriodFunctional_ne_zero {F f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hs : MvPolynomial.IsSmoothHypersurfaceForm 3 F)
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hsub : Projectivization.zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus) :
    canonicalLinePeriodFunctional hs hf₁ hf₂ hfli hsub ≠ 0 :=
  (exists_unique_linePeriodFunctional hs hf₁ hf₂ hfli hsub).choose_spec.1

/-- `canonicalLinePeriodFunctional` vanishes on `linePeriodKernel F hs.isHomogeneous L`. -/
theorem linePeriodKernel_le_ker_canonicalLinePeriodFunctional {F f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hs : MvPolynomial.IsSmoothHypersurfaceForm 3 F)
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hsub : Projectivization.zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus) :
    linePeriodKernel F hs.isHomogeneous (Projectivization.zeroLocus ![f₁, f₂]) ≤
      LinearMap.ker (canonicalLinePeriodFunctional hs hf₁ hf₂ hfli hsub) :=
  (exists_unique_linePeriodFunctional hs hf₁ hf₂ hfli hsub).choose_spec.2.1

/-- Every nonzero functional vanishing on `linePeriodKernel F hs.isHomogeneous L` is a nonzero
scalar multiple of `canonicalLinePeriodFunctional`. -/
theorem exists_smul_canonicalLinePeriodFunctional {F f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hs : MvPolynomial.IsSmoothHypersurfaceForm 3 F)
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hsub : Projectivization.zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus)
    {Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ} (hΛ : Λ ≠ 0)
    (hker : linePeriodKernel F hs.isHomogeneous (Projectivization.zeroLocus ![f₁, f₂]) ≤
      LinearMap.ker Λ) :
    ∃ c : ℂ, c ≠ 0 ∧ Λ = c • canonicalLinePeriodFunctional hs hf₁ hf₂ hfli hsub :=
  (exists_unique_linePeriodFunctional hs hf₁ hf₂ hfli hsub).choose_spec.2.2 Λ hΛ hker

/-- The canonical `4 × 4` quadratic period matrix attached to a line `L = zeroLocus ![f₁, f₂]` on
a smooth cubic surface `F`. -/
noncomputable def canonicalLinePeriodMatrix {F f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hs : MvPolynomial.IsSmoothHypersurfaceForm 3 F)
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hsub : Projectivization.zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  periodGramMatrix (canonicalLinePeriodFunctional hs hf₁ hf₂ hfli hsub)

/-- Definitional unfolding of `canonicalLinePeriodMatrix`. -/
theorem canonicalLinePeriodMatrix_def {F f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hs : MvPolynomial.IsSmoothHypersurfaceForm 3 F)
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hsub : Projectivization.zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus) :
    canonicalLinePeriodMatrix hs hf₁ hf₂ hfli hsub =
      periodGramMatrix (canonicalLinePeriodFunctional hs hf₁ hf₂ hfli hsub) :=
  rfl

private lemma zeroLocus_linearForms_eq_of_span_eq {f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hfli : LinearIndependent ℂ ![f₁, f₂])
    {a₁ a₂ : Fin 4 → ℂ} (hali : LinearIndependent ℂ ![a₁, a₂])
    (ha₁ : (∑ j : Fin 4, MvPolynomial.C (a₁ j) * MvPolynomial.X j) ∈ Submodule.span ℂ {f₁, f₂})
    (ha₂ : (∑ j : Fin 4, MvPolynomial.C (a₂ j) * MvPolynomial.X j) ∈ Submodule.span ℂ {f₁, f₂}) :
    Projectivization.zeroLocus
      ![∑ j : Fin 4, MvPolynomial.C (a₁ j) * MvPolynomial.X j,
        ∑ j : Fin 4, MvPolynomial.C (a₂ j) * MvPolynomial.X j] =
      Projectivization.zeroLocus ![f₁, f₂] := by
  let L₁ : MvPolynomial (Fin 4) ℂ := ∑ j : Fin 4, MvPolynomial.C (a₁ j) * MvPolynomial.X j
  let L₂ : MvPolynomial (Fin 4) ℂ := ∑ j : Fin 4, MvPolynomial.C (a₂ j) * MvPolynomial.X j
  have hLli : LinearIndependent ℂ ![L₁, L₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    apply Fintype.linearIndependent_iff.mp hali c
    have hcv := congrArg MvPolynomial.coeffVec hc
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_zero, L₁, L₂, MvPolynomial.coeffVec_linearForm] using hcv
  have _ : FiniteDimensional ℂ (Submodule.span ℂ {f₁, f₂}) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  have hfrL : Module.finrank ℂ (Submodule.span ℂ {L₁, L₂}) = 2 := by
    have hrg : ({L₁, L₂} : Set (MvPolynomial (Fin 4) ℂ)) = Set.range ![L₁, L₂] := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union]
    rw [hrg, finrank_span_eq_card hLli, Fintype.card_fin]
  have hfrf : Module.finrank ℂ (Submodule.span ℂ {f₁, f₂}) = 2 := by
    have hrg : ({f₁, f₂} : Set (MvPolynomial (Fin 4) ℂ)) = Set.range ![f₁, f₂] := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union]
    rw [hrg, finrank_span_eq_card hfli, Fintype.card_fin]
  have hspan_sub : Submodule.span ℂ {L₁, L₂} = Submodule.span ℂ {f₁, f₂} :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨ha₁, Set.singleton_subset_iff.mpr ha₂⟩))
      (hfrL.trans hfrf.symm)
  have hspan_ideal : Ideal.span (Set.range ![L₁, L₂]) = Ideal.span (Set.range ![f₁, f₂]) := by
    have hL_mem : ∀ i : Fin 2, ![L₁, L₂] i ∈ Ideal.span (Set.range ![f₁, f₂]) := fun i ↦ by
      have hi : ![L₁, L₂] i ∈ Submodule.span ℂ {f₁, f₂} :=
        hspan_sub ▸ Submodule.subset_span (by fin_cases i <;> simp)
      obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hi
      rw [← huv, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    have hf_mem : ∀ i : Fin 2, ![f₁, f₂] i ∈ Ideal.span (Set.range ![L₁, L₂]) := fun i ↦ by
      have hi : ![f₁, f₂] i ∈ Submodule.span ℂ {L₁, L₂} :=
        hspan_sub.symm ▸ Submodule.subset_span (by fin_cases i <;> simp)
      obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hi
      rw [← huv, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    exact le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr hL_mem))
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf_mem))
  exact Projectivization.zeroLocus_eq_of_span_eq hspan_ideal

/-- **Proposition 1 (Line Reconstruction from the Period Matrix)**: for any smooth cubic surface
`F` and any projective line `L = Projectivization.zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus`,
the canonical `4 × 4` Griffiths–Jacobian line-period matrix `A = canonicalLinePeriodMatrix` has
rank `2`, its kernel equals `Submodule.span ℂ {coeffVec f₁, coeffVec f₂}`, any two linearly
independent kernel vectors cut out `L`, there is a quadric splitting `F = f₁ * g₁ + f₂ * g₂`
with `Ideal.span {f₁, f₂, g₁, g₂} = periodSocleIdeal (canonicalLinePeriodFunctional ...)`, and
every nonzero Griffiths–Jacobian line-period functional `Λ` vanishing on `linePeriodKernel F L`
is a nonzero scalar multiple of `canonicalLinePeriodFunctional` with the exact same socle ideal,
rank `2`, and kernel. -/
theorem proposition_18102022 {F f₁ f₂ : MvPolynomial (Fin 4) ℂ}
    (hs : MvPolynomial.IsSmoothHypersurfaceForm 3 F)
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent ℂ ![f₁, f₂])
    (hsub : Projectivization.zeroLocus ![f₁, f₂] ⊆ F.hypersurfaceLocus) :
    Matrix.rank (canonicalLinePeriodMatrix hs hf₁ hf₂ hfli hsub) = 2 ∧
      LinearMap.ker (canonicalLinePeriodMatrix hs hf₁ hf₂ hfli hsub).mulVecLin =
        Submodule.span ℂ {MvPolynomial.coeffVec f₁, MvPolynomial.coeffVec f₂} ∧
      (∀ (a₁ a₂ : Fin 4 → ℂ),
        a₁ ∈ LinearMap.ker (canonicalLinePeriodMatrix hs hf₁ hf₂ hfli hsub).mulVecLin →
        a₂ ∈ LinearMap.ker (canonicalLinePeriodMatrix hs hf₁ hf₂ hfli hsub).mulVecLin →
        LinearIndependent ℂ ![a₁, a₂] →
        Projectivization.zeroLocus
          ![∑ j : Fin 4, MvPolynomial.C (a₁ j) * MvPolynomial.X j,
            ∑ j : Fin 4, MvPolynomial.C (a₂ j) * MvPolynomial.X j] =
          Projectivization.zeroLocus ![f₁, f₂]) ∧
      (∃ g₁ g₂ : MvPolynomial (Fin 4) ℂ,
        g₁.IsHomogeneous 2 ∧ g₂.IsHomogeneous 2 ∧ F = f₁ * g₁ + f₂ * g₂ ∧
        Ideal.span {f₁, f₂, g₁, g₂} =
          periodSocleIdeal (canonicalLinePeriodFunctional hs hf₁ hf₂ hfli hsub)) ∧
      (∀ (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ),
        Λ ≠ 0 →
        linePeriodKernel F hs.isHomogeneous (Projectivization.zeroLocus ![f₁, f₂]) ≤
          LinearMap.ker Λ →
        (∃ c : ℂ, c ≠ 0 ∧ Λ = c • canonicalLinePeriodFunctional hs hf₁ hf₂ hfli hsub) ∧
        periodSocleIdeal Λ =
          periodSocleIdeal (canonicalLinePeriodFunctional hs hf₁ hf₂ hfli hsub) ∧
        Matrix.rank (periodGramMatrix Λ) = 2 ∧
        LinearMap.ker (periodGramMatrix Λ).mulVecLin =
          Submodule.span ℂ {MvPolynomial.coeffVec f₁, MvPolynomial.coeffVec f₂}) := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hF⟩ :=
    exists_quadric_split_of_line_subset_cubic hs.isHomogeneous hf₁ hf₂ hfli hsub
  have hs' : MvPolynomial.IsSmoothHypersurfaceForm 3 (f₁ * g₁ + f₂ * g₂) := by rwa [← hF]
  have hno := no_common_nonzero_zero_algClosed hs'
  have hfor_any : ∀ (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ),
      Λ ≠ 0 →
      linePeriodKernel F hs.isHomogeneous (Projectivization.zeroLocus ![f₁, f₂]) ≤
        LinearMap.ker Λ →
      Ideal.span {f₁, f₂, g₁, g₂} = periodSocleIdeal Λ ∧
        Matrix.rank (periodGramMatrix Λ) = 2 ∧
        LinearMap.ker (periodGramMatrix Λ).mulVecLin =
          Submodule.span ℂ {MvPolynomial.coeffVec f₁, MvPolynomial.coeffVec f₂} ∧
        (∀ Q, Q.IsHomogeneous 1 → (Q ∈ periodSocleIdeal Λ ↔ Q ∈ Submodule.span ℂ {f₁, f₂})) := by
    intro Λ hΛ hker
    have hker' : linePeriodKernel (f₁ * g₁ + f₂ * g₂) hs'.isHomogeneous
        (Projectivization.zeroLocus ![f₁, f₂]) ≤ LinearMap.ker Λ := by
      simpa [hF] using hker
    obtain ⟨hΛf₁, hΛf₂, hΛg₁, hΛg₂⟩ :=
      vanishing_quadric_ci_of_linePeriodKernel_le_ker hf₁ hf₂ hfli hg₁ hg₂ hs'.isHomogeneous hker'
    have hli := lineIdeal_eq_periodSocleIdeal hf₁ hf₂ hfli hg₁ hg₂ hs' Λ hΛ hker'
    exact ⟨hli.1,
      MvPolynomial.rank_quadraticGramMatrix_quadric_ci hf₁ hf₂ hfli hg₁ hg₂ hno Λ hΛ hΛf₁ hΛf₂
        hΛg₁ hΛg₂,
      MvPolynomial.ker_mulVecLin_quadraticGramMatrix_quadric_ci hf₁ hf₂ hfli hg₁ hg₂ hno Λ hΛ
        hΛf₁ hΛf₂ hΛg₁ hΛg₂,
      hli.2.2⟩
  let Λ₀ := canonicalLinePeriodFunctional hs hf₁ hf₂ hfli hsub
  have hΛ₀_ne := canonicalLinePeriodFunctional_ne_zero hs hf₁ hf₂ hfli hsub
  have hΛ₀_ker := linePeriodKernel_le_ker_canonicalLinePeriodFunctional hs hf₁ hf₂ hfli hsub
  obtain ⟨h0_ideal, h0_rank, h0_ker, h0_deg1⟩ := hfor_any Λ₀ hΛ₀_ne hΛ₀_ker
  refine ⟨h0_rank, h0_ker, ?_, ⟨g₁, g₂, hg₁, hg₂, hF, h0_ideal⟩, fun Λ hΛ hker ↦ ?_⟩
  · intro a₁ a₂ ha₁ ha₂ hali
    have hhom (a : Fin 4 → ℂ) :
        (∑ j : Fin 4, MvPolynomial.C (a j) * MvPolynomial.X j).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X_soc (a j) j
    have hm1 :
        (∑ j : Fin 4, MvPolynomial.C (a₁ j) * MvPolynomial.X j) ∈ Submodule.span ℂ {f₁, f₂} :=
      (h0_deg1 _ (hhom a₁)).mp
        ((MvPolynomial.mem_ker_mulVecLin_quadraticGramMatrix_iff Λ₀ a₁).mp ha₁)
    have hm2 :
        (∑ j : Fin 4, MvPolynomial.C (a₂ j) * MvPolynomial.X j) ∈ Submodule.span ℂ {f₁, f₂} :=
      (h0_deg1 _ (hhom a₂)).mp
        ((MvPolynomial.mem_ker_mulVecLin_quadraticGramMatrix_iff Λ₀ a₂).mp ha₂)
    exact zeroLocus_linearForms_eq_of_span_eq hfli hali hm1 hm2
  · obtain ⟨hΛ_ideal, hΛ_rank, hΛ_ker, _⟩ := hfor_any Λ hΛ hker
    exact ⟨exists_smul_canonicalLinePeriodFunctional hs hf₁ hf₂ hfli hsub hΛ hker,
      hΛ_ideal.symm.trans h0_ideal, hΛ_rank, hΛ_ker⟩

end QuadricReconstruction

end Papers.arxiv_2210_13947
