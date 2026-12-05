module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junze Zhang, "Complex structures on
   stratified Lie algebras", arXiv:2202.02111v1, https://arxiv.org/abs/2202.02111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.TransferInstance
public import Papers.arxiv_2202_02111.StepThreeComplex

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.DirectSum.Internal

/-!
# Finite-Dimensional Step-3 and Step-4 Stratified Lie Algebra Witnesses

Concrete finite-dimensional real stratified Lie algebra counterexamples and intended-domain
non-vacuity witnesses for Sections 3.1 and 3.3 of *Complex structures on stratified Lie algebras*
by Junze Zhang (`arXiv:2202.02111v1`, 2022).

## Main declarations

- `Papers.arxiv_2202_02111.StepThreeCounterexample`,
  `Papers.arxiv_2202_02111.stepThreeCounterexample_refutes_step_three`: 8-dimensional step-3
  stratified Lie algebra with `J n_3 = n_3` where `J` has nilpotency step `4` (not `3`).
- `Papers.arxiv_2202_02111.DimEightStepThreeWitness`,
  `Papers.arxiv_2202_02111.dimEightStepThreeWitness_step_four_and_jInvDescending_two_eq`:
  8-dimensional step-3 stratified Lie algebra with `2 dim n_3 = dim c_1 = 4`, `J n_3 ≠ n_3`, and
  `dim z = 3`, jointly witnessing `step_four_and_jInvDescending_two_eq_of_dim_eight_step_three`.
- `Papers.arxiv_2202_02111.StepFourDimSixWitness`,
  `Papers.arxiv_2202_02111.not_isStrataPreserving_stepFourDimSixWitnessComplex`: 6-dimensional
  step-4 stratified Lie algebra with `dim n_1 = 2` admitting a complex structure.

## Source correspondence & errata

-  (L396–402): `StepFourDimSixWitness`,
  `not_isStrataPreserving_stepFourDimSixWitnessComplex`.
- Unlabeled Proposition 3.15 (L549–557, erratum): `StepThreeCounterexample` has step `3` and
  `J n_3 = n_3` yet `p_3(J) ≠ 0`, so `J` has nilpotency step `4`
  (`isNilpotentComplexOfStep_four_stepThreeCounterexampleComplex`).
- Unlabeled Proposition 3.16 (L560–575): `DimEightStepThreeWitness`,
  `dimEightStepThreeWitness_step_four_and_jInvDescending_two_eq`.
-/

public section

namespace Papers.arxiv_2202_02111

open LieModule LieAlgebra

/-! ### 0. Shared Weighted-Basis Stratification and Complex-Structure Helpers -/

section BasisStrataHelpers

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {d : ℕ}

private noncomputable def basisFiberSpan (b : Module.Basis (Fin d) ℝ L) (w : Fin d → ℕ)
    (c : ℕ) : Submodule ℝ L :=
  Submodule.span ℝ (b '' {i : Fin d | w i = c})

private lemma basis_mem_basisFiberSpan (b : Module.Basis (Fin d) ℝ L) (w : Fin d → ℕ)
    {i : Fin d} {c : ℕ} (hi : w i = c) : b i ∈ basisFiberSpan b w c :=
  Submodule.subset_span ⟨i, hi, rfl⟩

private lemma mem_basisFiberSpan_iff (b : Module.Basis (Fin d) ℝ L) (w : Fin d → ℕ)
    (c : ℕ) (x : L) :
    x ∈ basisFiberSpan b w c ↔ ∀ i : Fin d, w i ≠ c → b.repr x i = 0 := by
  rw [basisFiberSpan, b.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq]
  exact ⟨fun h i hi ↦ by_contra fun hne ↦ hi (h i hne),
    fun h i hne ↦ by_contra fun hi ↦ hne (h i hi)⟩

private lemma finrank_basisFiberSpan (b : Module.Basis (Fin d) ℝ L) (w : Fin d → ℕ) (c : ℕ) :
    Module.finrank ℝ (basisFiberSpan b w c) = Fintype.card {i : Fin d // w i = c} := by
  let f : {i : Fin d // w i = c} → L := fun j ↦ b j.1
  have hset : b '' {i : Fin d | w i = c} = Set.range f := by ext x; simp [f]
  have hlin : LinearIndependent ℝ f := b.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [basisFiberSpan, hset, finrank_span_eq_card hlin]

private lemma mem_lieBracketSpan_of_lie_eq {b : Module.Basis (Fin d) ℝ L} {w : Fin d → ℕ}
    {i j l : Fin d} (hi : w i = 1) (hj : w j = w l - 1) (heq : ⁅b i, b j⁆ = b l) :
    b l ∈ Submodule.lieBracketSpan (basisFiberSpan b w 1) (basisFiberSpan b w (w l - 1)) :=
  heq ▸ Submodule.lie_mem_lieBracketSpan
    (basis_mem_basisFiberSpan b w hi) (basis_mem_basisFiberSpan b w hj)

private lemma mem_lieBracketSpan_of_neg_lie_eq {b : Module.Basis (Fin d) ℝ L} {w : Fin d → ℕ}
    {i j l : Fin d} (hi : w i = 1) (hj : w j = w l - 1) (heq : -⁅b i, b j⁆ = b l) :
    b l ∈ Submodule.lieBracketSpan (basisFiberSpan b w 1) (basisFiberSpan b w (w l - 1)) :=
  heq ▸ Submodule.neg_mem _ (Submodule.lie_mem_lieBracketSpan
    (basis_mem_basisFiberSpan b w hi) (basis_mem_basisFiberSpan b w hj))

private lemma isStepStratification_basisFiberSpan (b : Module.Basis (Fin d) ℝ L) (w : Fin d → ℕ)
    {s : ℕ} (hs : 1 ≤ s) (hw_pos : ∀ i, 1 ≤ w i) (hw_le : ∀ i, w i ≤ s) (htop : ∃ i, w i = s)
    (hbr : ∀ (k : ℕ) (u v : L), (∀ i, w i ≠ 1 → b.repr u i = 0) →
      (∀ i, w i ≠ k → b.repr v i = 0) → ∀ r, w r ≠ k + 1 → b.repr ⁅u, v⁆ r = 0)
    (hgen : ∀ l : Fin d, 2 ≤ w l →
      b l ∈ Submodule.lieBracketSpan (basisFiberSpan b w 1) (basisFiberSpan b w (w l - 1))) :
    IsStepStratification (basisFiberSpan b w) s := by
  refine isStepStratification_iff.mpr ⟨hs, ?_, LieAlgebra.isCarnotStratification_iff.mpr
    ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := htop
    exact fun hbot ↦ b.ne_zero i ((Submodule.mem_bot ℝ).mp (hbot ▸ basis_mem_basisFiberSpan b w hi))
  · refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, hi : w i = 0, rfl⟩; have := hw_pos i; omega
  · intro k hk
    refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, hi : w i = k, rfl⟩; have := hw_le i; omega
  · intro k _
    refine le_antisymm ?_ (Submodule.lieBracketSpan_le.mpr fun u hu v hv ↦ ?_)
    · rw [basisFiberSpan, Submodule.span_le]
      rintro _ ⟨l, hl : w l = k + 1, rfl⟩
      rw [show k = w l - 1 by omega]; exact hgen l (by omega)
    · rw [mem_basisFiberSpan_iff] at hu hv ⊢; exact hbr k u v hu hv

private lemma isComplexLieStructure_of_comp_and_torsion {J : Module.End ℝ L}
    (hJ2 : ∀ u : L, J (J u) = -u)
    (hN : ∀ u v : L, ⁅J u, J v⁆ - J ⁅J u, v⁆ - J ⁅u, J v⁆ - ⁅u, v⁆ = 0) :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J := by
  have hsq : J ∘ₗ J = -LinearMap.id := LinearMap.ext hJ2
  refine ⟨hsq, LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_⟩
  rw [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ hsq]
  simpa only [LieAlgebra.lieBracket_apply, LinearMap.zero_apply] using hN u v

end BasisStrataHelpers

/-! ### 1. Eight-Dimensional Step-3 Counterexample to Unlabeled Proposition 3.15 -/

/-- Dedicated 8-dimensional real Lie algebra carrier wrapping `Fin 8 → ℝ` in coordinates
`(x₁, x₂, x₃, y₁, y₂, y₃, z₁, z₂)` with `[x₂, x₃] = y₁`, `[x₃, x₁] = y₂`, `[x₁, x₂] = y₃`,
`[x₃, y₁] = z₁`, and `[x₃, y₂] = z₂`. -/
@[ext]
structure StepThreeCounterexample where
  /-- Coordinate function in `Fin 8 → ℝ`. -/
  coords : Fin 8 → ℝ

/-- Additive commutative group structure on `StepThreeCounterexample`. -/
instance instAddCommGroupStepThreeCounterexample : AddCommGroup StepThreeCounterexample :=
  (⟨StepThreeCounterexample.coords, StepThreeCounterexample.mk,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : StepThreeCounterexample ≃ (Fin 8 → ℝ)).addCommGroup

/-- Real vector space structure on `StepThreeCounterexample`. -/
instance instModuleStepThreeCounterexample : Module ℝ StepThreeCounterexample :=
  AddEquiv.module ℝ (⟨⟨StepThreeCounterexample.coords, StepThreeCounterexample.mk,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : StepThreeCounterexample ≃+ (Fin 8 → ℝ))

@[simp] private lemma ce_zero_coords : (0 : StepThreeCounterexample).coords = 0 := rfl
@[simp] private lemma ce_add_coords (u v) :
    (u + v : StepThreeCounterexample).coords = u.coords + v.coords := rfl
@[simp] private lemma ce_neg_coords (u : StepThreeCounterexample) : (-u).coords = -u.coords := rfl
@[simp] private lemma ce_sub_coords (u v) :
    (u - v : StepThreeCounterexample).coords = u.coords - v.coords := rfl
@[simp] private lemma ce_smul_coords (c : ℝ) (u : StepThreeCounterexample) :
    (c • u).coords = c • u.coords := rfl

/-- Coordinate linear equivalence `StepThreeCounterexample ≃ₗ[ℝ] (Fin 8 → ℝ)`. -/
def stepThreeCounterexampleEquiv : StepThreeCounterexample ≃ₗ[ℝ] (Fin 8 → ℝ) :=
  { toFun := StepThreeCounterexample.coords, invFun := StepThreeCounterexample.mk,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Finite-dimensionality of `StepThreeCounterexample`. -/
instance instFiniteDimensionalStepThreeCounterexample :
    FiniteDimensional ℝ StepThreeCounterexample :=
  Module.Finite.equiv stepThreeCounterexampleEquiv.symm

/-- Standard coordinate basis of `StepThreeCounterexample`. -/
noncomputable def stepThreeCounterexampleBasis :
    Module.Basis (Fin 8) ℝ StepThreeCounterexample :=
  (Pi.basisFun ℝ (Fin 8)).map stepThreeCounterexampleEquiv.symm

private lemma ce_basis_coords (i : Fin 8) :
    (stepThreeCounterexampleBasis i).coords = Pi.single i (1 : ℝ) := by
  simp [stepThreeCounterexampleBasis, stepThreeCounterexampleEquiv]
private lemma ce_basis_repr (u : StepThreeCounterexample) (i : Fin 8) :
    stepThreeCounterexampleBasis.repr u i = u.coords i := by
  simp [stepThreeCounterexampleBasis, stepThreeCounterexampleEquiv]

/-- `StepThreeCounterexample` has real dimension `8`. -/
theorem finrank_stepThreeCounterexample : Module.finrank ℝ StepThreeCounterexample = 8 :=
  stepThreeCounterexampleEquiv.finrank_eq.trans (Module.finrank_fin_fun ℝ)

/-- Lie bracket on `StepThreeCounterexample`: `[x₂, x₃] = y₁`, `[x₃, x₁] = y₂`, `[x₁, x₂] = y₃`,
`[x₃, y₁] = z₁`, and `[x₃, y₂] = z₂`. -/
instance instBracketStepThreeCounterexample :
    Bracket StepThreeCounterexample StepThreeCounterexample where
  bracket u v := ⟨fun
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => u.coords 1 * v.coords 2 - u.coords 2 * v.coords 1
    | ⟨4, _⟩ => u.coords 2 * v.coords 0 - u.coords 0 * v.coords 2
    | ⟨5, _⟩ => u.coords 0 * v.coords 1 - u.coords 1 * v.coords 0
    | ⟨6, _⟩ => u.coords 2 * v.coords 3 - u.coords 3 * v.coords 2
    | ⟨7, _⟩ => u.coords 2 * v.coords 4 - u.coords 4 * v.coords 2⟩

/-- `LieRing` structure on `StepThreeCounterexample`. -/
instance instLieRingStepThreeCounterexample : LieRing StepThreeCounterexample where
  add_lie x y z := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring
  lie_add x y z := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring
  lie_self x := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring
  leibniz_lie x y z := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring

/-- `LieAlgebra ℝ` structure on `StepThreeCounterexample`. -/
instance instLieAlgebraStepThreeCounterexample : LieAlgebra ℝ StepThreeCounterexample where
  lie_smul t x y := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring

/-- Homogeneous degree weights `(1, 1, 1, 2, 2, 2, 3, 3)` on `Fin 8`. -/
def stepThreeCounterexampleWeight : Fin 8 → ℕ
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 1
  | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => 2
  | ⟨6, _⟩ | ⟨7, _⟩ => 3

/-- Step-3 Carnot strata of `StepThreeCounterexample` spanned by coordinate basis fibers. -/
noncomputable def stepThreeCounterexampleStrata (c : ℕ) : Submodule ℝ StepThreeCounterexample :=
  Submodule.span ℝ (stepThreeCounterexampleBasis '' {i | stepThreeCounterexampleWeight i = c})

/-- `stepThreeCounterexampleStrata` forms an internal direct sum decomposition. -/
theorem isInternal_stepThreeCounterexampleStrata :
    DirectSum.IsInternal stepThreeCounterexampleStrata :=
  stepThreeCounterexampleBasis.isInternal_span_image_fiber stepThreeCounterexampleWeight

/-- `stepThreeCounterexampleStrata` is an exact step-3 Carnot stratification. -/
theorem isStepStratification_stepThreeCounterexampleStrata :
    IsStepStratification stepThreeCounterexampleStrata 3 := by
  let b := stepThreeCounterexampleBasis
  let w := stepThreeCounterexampleWeight
  refine isStepStratification_basisFiberSpan b w (by omega)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) ⟨6, rfl⟩ ?_ ?_
  · intro k u v hu hv r hr
    have hu' : ∀ i : Fin 8, w i ≠ 1 → u.coords i = 0 := fun i hi ↦ by
      simpa [b, ce_basis_repr] using hu i hi
    have hv' : ∀ i : Fin 8, w i ≠ k → v.coords i = 0 := fun i hi ↦ by
      simpa [b, ce_basis_repr] using hv i hi
    let hk (i : Fin 8) (h : w r = w i + 1) : w i ≠ k := fun heq ↦ hr (heq ▸ h)
    rw [ce_basis_repr]; fin_cases r
    · rfl
    · rfl
    · rfl
    · dsimp [Bracket.bracket]; rw [hv' 1 (hk 1 rfl), hv' 2 (hk 2 rfl)]; ring
    · dsimp [Bracket.bracket]; rw [hv' 0 (hk 0 rfl), hv' 2 (hk 2 rfl)]; ring
    · dsimp [Bracket.bracket]; rw [hv' 0 (hk 0 rfl), hv' 1 (hk 1 rfl)]; ring
    · dsimp [Bracket.bracket]; rw [hu' 3 (by decide), hv' 3 (hk 3 rfl)]; ring
    · dsimp [Bracket.bracket]; rw [hu' 4 (by decide), hv' 4 (hk 4 rfl)]; ring
  · intro l hl; fin_cases l
    · exfalso; revert hl; decide
    · exfalso; revert hl; decide
    · exfalso; revert hl; decide
    · exact mem_lieBracketSpan_of_lie_eq (i := 1) (j := 2) rfl rfl
        (by ext r; fin_cases r <;> simp [b, ce_basis_coords, Bracket.bracket])
    · exact mem_lieBracketSpan_of_lie_eq (i := 2) (j := 0) rfl rfl
        (by ext r; fin_cases r <;> simp [b, ce_basis_coords, Bracket.bracket])
    · exact mem_lieBracketSpan_of_lie_eq (i := 0) (j := 1) rfl rfl
        (by ext r; fin_cases r <;> simp [b, ce_basis_coords, Bracket.bracket])
    · exact mem_lieBracketSpan_of_lie_eq (i := 2) (j := 3) rfl rfl
        (by ext r; fin_cases r <;> simp [b, ce_basis_coords, Bracket.bracket])
    · exact mem_lieBracketSpan_of_lie_eq (i := 2) (j := 4) rfl rfl
        (by ext r; fin_cases r <;> simp [b, ce_basis_coords, Bracket.bracket])

/-- `GradedLieAlgebra` instance on `StepThreeCounterexample`. -/
noncomputable instance instGradedLieAlgebraStepThreeCounterexampleStrata :
    GradedLieAlgebra stepThreeCounterexampleStrata where
  toGradedBracket := gradedBracket_of_isCarnotStratification
    (isStepStratification_iff.mp isStepStratification_stepThreeCounterexampleStrata).2.2
  toDecomposition := isInternal_stepThreeCounterexampleStrata.chooseDecomposition

/-- Complex structure `J` on `StepThreeCounterexample` with `J x₁ = x₂`, `J x₃ = y₃`,
`J y₁ = y₂`, and `J z₁ = z₂`. -/
def stepThreeCounterexampleComplex : Module.End ℝ StepThreeCounterexample where
  toFun u := ⟨fun
    | ⟨0, _⟩ => -u.coords 1
    | ⟨1, _⟩ => u.coords 0
    | ⟨2, _⟩ => -u.coords 5
    | ⟨3, _⟩ => -u.coords 4
    | ⟨4, _⟩ => u.coords 3
    | ⟨5, _⟩ => u.coords 2
    | ⟨6, _⟩ => -u.coords 7
    | ⟨7, _⟩ => u.coords 6⟩
  map_add' u v := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> dsimp <;> ring

/-- `stepThreeCounterexampleComplex` is an integrable complex structure. -/
theorem isComplexLieStructure_stepThreeCounterexampleComplex :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ StepThreeCounterexample)
      stepThreeCounterexampleComplex := by
  refine isComplexLieStructure_of_comp_and_torsion (fun u ↦ ?_) (fun u v ↦ ?_)
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> dsimp [stepThreeCounterexampleComplex, Bracket.bracket] <;> ring

/-- The top stratum `stepThreeCounterexampleStrata 3 = span {z₁, z₂}` is `J`-invariant. -/
theorem stepThreeCounterexampleStrata_three_invt :
    stepThreeCounterexampleStrata 3 ∈ Module.End.invtSubmodule stepThreeCounterexampleComplex := by
  intro u hu; rw [Submodule.mem_comap]
  change u ∈ basisFiberSpan stepThreeCounterexampleBasis stepThreeCounterexampleWeight 3 at hu
  change stepThreeCounterexampleComplex u ∈
    basisFiberSpan stepThreeCounterexampleBasis stepThreeCounterexampleWeight 3
  rw [mem_basisFiberSpan_iff] at hu ⊢
  have hu' : ∀ i : Fin 8, stepThreeCounterexampleWeight i ≠ 3 → u.coords i = 0 := fun i hi ↦ by
    simpa [ce_basis_repr] using hu i hi
  intro i hi; rw [ce_basis_repr]; fin_cases i
  · dsimp [stepThreeCounterexampleComplex]; rw [hu' 1 (by decide)]; ring
  · exact hu' 0 (by decide)
  · dsimp [stepThreeCounterexampleComplex]; rw [hu' 5 (by decide)]; ring
  · dsimp [stepThreeCounterexampleComplex]; rw [hu' 4 (by decide)]; ring
  · exact hu' 3 (by decide)
  · exact hu' 2 (by decide)
  · exact absurd rfl hi
  · exact absurd rfl hi

/-- On `StepThreeCounterexample`, `pSeries stepThreeCounterexampleComplex 3 ≠ ⊥` (`z₁ ∈ p_3`). -/
theorem pSeries_three_stepThreeCounterexampleComplex_ne_bot :
    pSeries stepThreeCounterexampleComplex 3 ≠ ⊥ := by
  let b := stepThreeCounterexampleBasis
  let J := stepThreeCounterexampleComplex
  have hy3 : b 5 ∈ pSeries J 1 := by
    have heq : ⁅b 0, b 1⁆ = b 5 := by
      ext r; fin_cases r <;> simp [b, ce_basis_coords, Bracket.bracket]
    rw [pSeries_one_eq_lowerCentralSeries_one, lowerCentralSeries_one_eq_top_lie_top, ← heq]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have hx3_map : b 2 ∈ (pSeries J 1).toSubmodule.map J :=
    ⟨-b 5, (pSeries J 1).neg_mem hy3, by
      ext r; fin_cases r <;> simp [b, J, ce_basis_coords, stepThreeCounterexampleComplex]⟩
  have hy1_neg : -b 3 ∈ (pSeries J 2).toSubmodule := by
    have heq : ⁅b 2, b 1⁆ = -b 3 := by
      ext r; fin_cases r <;> simp [b, ce_basis_coords, Bracket.bracket]
    exact heq ▸ lieBracketSpan_map_pSeries_le_pSeries_succ J 1
      (Submodule.lie_mem_lieBracketSpan hx3_map trivial)
  have hz1 : b 6 ∈ pSeries J 3 := by
    have heq : ⁅-b 3, b 2⁆ = b 6 := by
      ext r; fin_cases r <;> simp [b, ce_basis_coords, Bracket.bracket]
    exact heq ▸ lie_pSeries_le_pSeries_succ J 2
      (LieSubmodule.lie_mem_lie hy1_neg (LieSubmodule.mem_top _))
  intro hbot
  rw [hbot, LieSubmodule.mem_bot] at hz1
  exact b.ne_zero 6 hz1

/-- `stepThreeCounterexampleComplex` is not nilpotent of step `3`. -/
theorem not_isNilpotentComplexOfStep_three_stepThreeCounterexampleComplex :
    ¬ IsNilpotentComplexOfStep isComplexLieStructure_stepThreeCounterexampleComplex 3 := fun h3 ↦
  pSeries_three_stepThreeCounterexampleComplex_ne_bot
    (((isNilpotentComplexOfStep_iff_pSeries_eq_bot
      isComplexLieStructure_stepThreeCounterexampleComplex 3).mp h3).1)

/-- `stepThreeCounterexampleComplex` is nilpotent of step `4`. -/
theorem isNilpotentComplexOfStep_four_stepThreeCounterexampleComplex :
    IsNilpotentComplexOfStep isComplexLieStructure_stepThreeCounterexampleComplex 4 :=
  (isNilpotentComplexOfStep_three_or_four_of_invt_stratum_three
    isStepStratification_stepThreeCounterexampleStrata
    isComplexLieStructure_stepThreeCounterexampleComplex
    stepThreeCounterexampleStrata_three_invt).resolve_left
    not_isNilpotentComplexOfStep_three_stepThreeCounterexampleComplex

/-- Packaged counterexample showing that `J`-invariance of the top stratum `𝒱 3` on a step-3
stratified Lie algebra does not force step-3 nilpotency of `J` (step `4` occurs). -/
theorem stepThreeCounterexample_refutes_step_three :
    IsStepStratification stepThreeCounterexampleStrata 3 ∧
      stepThreeCounterexampleStrata 3 ∈
        Module.End.invtSubmodule stepThreeCounterexampleComplex ∧
      IsNilpotentComplexOfStep isComplexLieStructure_stepThreeCounterexampleComplex 4 ∧
      ¬ IsNilpotentComplexOfStep isComplexLieStructure_stepThreeCounterexampleComplex 3 :=
  ⟨isStepStratification_stepThreeCounterexampleStrata,
    stepThreeCounterexampleStrata_three_invt,
    isNilpotentComplexOfStep_four_stepThreeCounterexampleComplex,
    not_isNilpotentComplexOfStep_three_stepThreeCounterexampleComplex⟩

/-! ### 2. Eight-Dimensional Intended-Domain Witness for Unlabeled Proposition 3.16 -/

/-- Dedicated 8-dimensional real Lie algebra carrier wrapping `Fin 8 → ℝ` in coordinates
`(e₁, e₂, e₃, e₄, f₁, f₂, g₁, g₂)` with the five nonzero basis brackets `[e₁, e₃] = f₁`,
`[e₂, e₄] = -f₁`, `[e₁, e₂] = f₂`, `[e₁, f₂] = -g₁`, and `[e₂, f₂] = -g₂`. -/
@[ext]
structure DimEightStepThreeWitness where
  /-- Coordinate function in `Fin 8 → ℝ`. -/
  coords : Fin 8 → ℝ

/-- Additive commutative group structure on `DimEightStepThreeWitness`. -/
instance instAddCommGroupDimEightStepThreeWitness : AddCommGroup DimEightStepThreeWitness :=
  (⟨DimEightStepThreeWitness.coords, DimEightStepThreeWitness.mk,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : DimEightStepThreeWitness ≃ (Fin 8 → ℝ)).addCommGroup

/-- Real vector space structure on `DimEightStepThreeWitness`. -/
instance instModuleDimEightStepThreeWitness : Module ℝ DimEightStepThreeWitness :=
  AddEquiv.module ℝ (⟨⟨DimEightStepThreeWitness.coords, DimEightStepThreeWitness.mk,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : DimEightStepThreeWitness ≃+ (Fin 8 → ℝ))

@[simp] private lemma w8_zero_coords : (0 : DimEightStepThreeWitness).coords = 0 := rfl
@[simp] private lemma w8_add_coords (u v) :
    (u + v : DimEightStepThreeWitness).coords = u.coords + v.coords := rfl
@[simp] private lemma w8_neg_coords (u : DimEightStepThreeWitness) : (-u).coords = -u.coords := rfl
@[simp] private lemma w8_sub_coords (u v) :
    (u - v : DimEightStepThreeWitness).coords = u.coords - v.coords := rfl
@[simp] private lemma w8_smul_coords (c : ℝ) (u : DimEightStepThreeWitness) :
    (c • u).coords = c • u.coords := rfl

/-- Coordinate linear equivalence `DimEightStepThreeWitness ≃ₗ[ℝ] (Fin 8 → ℝ)`. -/
def dimEightStepThreeWitnessEquiv : DimEightStepThreeWitness ≃ₗ[ℝ] (Fin 8 → ℝ) :=
  { toFun := DimEightStepThreeWitness.coords, invFun := DimEightStepThreeWitness.mk,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Finite-dimensionality of `DimEightStepThreeWitness`. -/
instance instFiniteDimensionalDimEightStepThreeWitness :
    FiniteDimensional ℝ DimEightStepThreeWitness :=
  Module.Finite.equiv dimEightStepThreeWitnessEquiv.symm

/-- Standard coordinate basis of `DimEightStepThreeWitness`. -/
noncomputable def dimEightStepThreeWitnessBasis :
    Module.Basis (Fin 8) ℝ DimEightStepThreeWitness :=
  (Pi.basisFun ℝ (Fin 8)).map dimEightStepThreeWitnessEquiv.symm

private lemma w8_basis_coords (i : Fin 8) :
    (dimEightStepThreeWitnessBasis i).coords = Pi.single i (1 : ℝ) := by
  simp [dimEightStepThreeWitnessBasis, dimEightStepThreeWitnessEquiv]
private lemma w8_basis_repr (u : DimEightStepThreeWitness) (i : Fin 8) :
    dimEightStepThreeWitnessBasis.repr u i = u.coords i := by
  simp [dimEightStepThreeWitnessBasis, dimEightStepThreeWitnessEquiv]

/-- `DimEightStepThreeWitness` has real dimension `8`. -/
theorem finrank_dimEightStepThreeWitness : Module.finrank ℝ DimEightStepThreeWitness = 8 :=
  dimEightStepThreeWitnessEquiv.finrank_eq.trans (Module.finrank_fin_fun ℝ)

/-- Lie bracket on `DimEightStepThreeWitness`: `[e₁, e₃] = f₁`, `[e₂, e₄] = -f₁`, `[e₁, e₂] = f₂`,
`[e₁, f₂] = -g₁`, and `[e₂, f₂] = -g₂`. -/
instance instBracketDimEightStepThreeWitness :
    Bracket DimEightStepThreeWitness DimEightStepThreeWitness where
  bracket u v := ⟨fun
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => (u.coords 0 * v.coords 2 - u.coords 2 * v.coords 0) -
        (u.coords 1 * v.coords 3 - u.coords 3 * v.coords 1)
    | ⟨5, _⟩ => u.coords 0 * v.coords 1 - u.coords 1 * v.coords 0
    | ⟨6, _⟩ => -(u.coords 0 * v.coords 5 - u.coords 5 * v.coords 0)
    | ⟨7, _⟩ => -(u.coords 1 * v.coords 5 - u.coords 5 * v.coords 1)⟩

/-- `LieRing` structure on `DimEightStepThreeWitness`. -/
instance instLieRingDimEightStepThreeWitness : LieRing DimEightStepThreeWitness where
  add_lie x y z := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring
  lie_add x y z := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring
  lie_self x := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring
  leibniz_lie x y z := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring

/-- `LieAlgebra ℝ` structure on `DimEightStepThreeWitness`. -/
instance instLieAlgebraDimEightStepThreeWitness : LieAlgebra ℝ DimEightStepThreeWitness where
  lie_smul t x y := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring

/-- Homogeneous degree weights `(1, 1, 1, 1, 2, 2, 3, 3)` on `Fin 8`. -/
def dimEightStepThreeWitnessWeight : Fin 8 → ℕ
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => 1
  | ⟨4, _⟩ | ⟨5, _⟩ => 2
  | ⟨6, _⟩ | ⟨7, _⟩ => 3

/-- Step-3 Carnot strata of `DimEightStepThreeWitness` spanned by coordinate basis fibers. -/
noncomputable def dimEightStepThreeWitnessStrata (c : ℕ) : Submodule ℝ DimEightStepThreeWitness :=
  Submodule.span ℝ (dimEightStepThreeWitnessBasis '' {i | dimEightStepThreeWitnessWeight i = c})

/-- `dimEightStepThreeWitnessStrata` forms an internal direct sum decomposition. -/
theorem isInternal_dimEightStepThreeWitnessStrata :
    DirectSum.IsInternal dimEightStepThreeWitnessStrata :=
  dimEightStepThreeWitnessBasis.isInternal_span_image_fiber dimEightStepThreeWitnessWeight

/-- `dimEightStepThreeWitnessStrata` is an exact step-3 Carnot stratification. -/
theorem isStepStratification_dimEightStepThreeWitnessStrata :
    IsStepStratification dimEightStepThreeWitnessStrata 3 := by
  let b := dimEightStepThreeWitnessBasis
  let w := dimEightStepThreeWitnessWeight
  refine isStepStratification_basisFiberSpan b w (by omega)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) ⟨6, rfl⟩ ?_ ?_
  · intro k u v hu hv r hr
    have hu' : ∀ i : Fin 8, w i ≠ 1 → u.coords i = 0 := fun i hi ↦ by
      simpa [b, w8_basis_repr] using hu i hi
    have hv' : ∀ i : Fin 8, w i ≠ k → v.coords i = 0 := fun i hi ↦ by
      simpa [b, w8_basis_repr] using hv i hi
    let hk (i : Fin 8) (h : w r = w i + 1) : w i ≠ k := fun heq ↦ hr (heq ▸ h)
    rw [w8_basis_repr]; fin_cases r
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp [Bracket.bracket]
      rw [hv' 0 (hk 0 rfl), hv' 1 (hk 1 rfl), hv' 2 (hk 2 rfl), hv' 3 (hk 3 rfl)]; ring
    · dsimp [Bracket.bracket]; rw [hv' 0 (hk 0 rfl), hv' 1 (hk 1 rfl)]; ring
    · dsimp [Bracket.bracket]; rw [hu' 5 (by decide), hv' 5 (hk 5 rfl)]; ring
    · dsimp [Bracket.bracket]; rw [hu' 5 (by decide), hv' 5 (hk 5 rfl)]; ring
  · intro l hl; fin_cases l
    · exfalso; revert hl; decide
    · exfalso; revert hl; decide
    · exfalso; revert hl; decide
    · exfalso; revert hl; decide
    · exact mem_lieBracketSpan_of_lie_eq (i := 0) (j := 2) rfl rfl
        (by ext r; fin_cases r <;> simp [b, w8_basis_coords, Bracket.bracket])
    · exact mem_lieBracketSpan_of_lie_eq (i := 0) (j := 1) rfl rfl
        (by ext r; fin_cases r <;> simp [b, w8_basis_coords, Bracket.bracket])
    · exact mem_lieBracketSpan_of_neg_lie_eq (i := 0) (j := 5) rfl rfl
        (by ext r; fin_cases r <;> simp [b, w8_basis_coords, Bracket.bracket])
    · exact mem_lieBracketSpan_of_neg_lie_eq (i := 1) (j := 5) rfl rfl
        (by ext r; fin_cases r <;> simp [b, w8_basis_coords, Bracket.bracket])

/-- `GradedLieAlgebra` instance on `DimEightStepThreeWitness`. -/
noncomputable instance instGradedLieAlgebraDimEightStepThreeWitnessStrata :
    GradedLieAlgebra dimEightStepThreeWitnessStrata where
  toGradedBracket := gradedBracket_of_isCarnotStratification
    (isStepStratification_iff.mp isStepStratification_dimEightStepThreeWitnessStrata).2.2
  toDecomposition := isInternal_dimEightStepThreeWitnessStrata.chooseDecomposition

private lemma finrank_w8_strata_two : Module.finrank ℝ (dimEightStepThreeWitnessStrata 2) = 2 := by
  change Module.finrank ℝ
    (basisFiberSpan dimEightStepThreeWitnessBasis dimEightStepThreeWitnessWeight 2) = 2
  rw [finrank_basisFiberSpan]; decide

/-- The top stratum `dimEightStepThreeWitnessStrata 3` has real dimension `2`. -/
theorem finrank_dimEightStepThreeWitnessStrata_three :
    Module.finrank ℝ (dimEightStepThreeWitnessStrata 3) = 2 := by
  change Module.finrank ℝ
    (basisFiberSpan dimEightStepThreeWitnessBasis dimEightStepThreeWitnessWeight 3) = 2
  rw [finrank_basisFiberSpan]; decide

/-- The derived ideal of `DimEightStepThreeWitness` has real dimension `4`. -/
theorem finrank_lcs_one_dimEightStepThreeWitness :
    Module.finrank ℝ
      (lowerCentralSeries ℝ DimEightStepThreeWitness DimEightStepThreeWitness 1) = 4 := by
  rw [finrank_lowerCentralSeries_eq_sum_Icc isStepStratification_dimEightStepThreeWitnessStrata 1]
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc, Finset.sum_pair (by decide), finrank_w8_strata_two,
    finrank_dimEightStepThreeWitnessStrata_three]

/-- Complex structure `J` on `DimEightStepThreeWitness` with `J e₁ = e₂`, `J e₃ = f₂`,
`J e₄ = e₃ + g₂`, `J f₁ = e₄ + f₂ - g₁`, `J g₁ = f₁ + g₂`, and `J g₂ = -e₄ - f₂`. -/
def dimEightStepThreeWitnessComplex : Module.End ℝ DimEightStepThreeWitness where
  toFun u := ⟨fun
    | ⟨0, _⟩ => -u.coords 1
    | ⟨1, _⟩ => u.coords 0
    | ⟨2, _⟩ => -u.coords 5 + u.coords 3
    | ⟨3, _⟩ => u.coords 4 - u.coords 7
    | ⟨4, _⟩ => u.coords 6
    | ⟨5, _⟩ => u.coords 2 + u.coords 4 - u.coords 7
    | ⟨6, _⟩ => -u.coords 4
    | ⟨7, _⟩ => u.coords 3 + u.coords 6⟩
  map_add' u v := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> dsimp <;> ring

/-- `dimEightStepThreeWitnessComplex` is an integrable complex structure. -/
theorem isComplexLieStructure_dimEightStepThreeWitnessComplex :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ DimEightStepThreeWitness)
      dimEightStepThreeWitnessComplex := by
  refine isComplexLieStructure_of_comp_and_torsion (fun u ↦ ?_) (fun u v ↦ ?_)
  · ext i; fin_cases i <;> dsimp [dimEightStepThreeWitnessComplex] <;> ring
  · ext i; fin_cases i <;> dsimp [dimEightStepThreeWitnessComplex, Bracket.bracket] <;> ring

/-- The top stratum `dimEightStepThreeWitnessStrata 3` is not `J`-invariant
(`J g₁ = f₁ + g₂ ∉ 𝒱 3`). -/
theorem dimEightStepThreeWitnessStrata_three_not_invt :
    dimEightStepThreeWitnessStrata 3 ∉
      Module.End.invtSubmodule dimEightStepThreeWitnessComplex := by
  intro hinv
  have hJg1 : dimEightStepThreeWitnessComplex (dimEightStepThreeWitnessBasis 6) ∈
      basisFiberSpan dimEightStepThreeWitnessBasis dimEightStepThreeWitnessWeight 3 :=
    hinv (basis_mem_basisFiberSpan _ _ rfl)
  have h0 := (mem_basisFiberSpan_iff _ _ _ _).mp hJg1 4 (by decide)
  rw [w8_basis_repr] at h0
  have h1 : (dimEightStepThreeWitnessComplex (dimEightStepThreeWitnessBasis 6)).coords 4 = 1 := by
    simp [dimEightStepThreeWitnessComplex, w8_basis_coords]
  linarith

private def dimEightCenterFlag : Fin 8 → ℕ | ⟨4, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => 1 | _ => 0

/-- The center of `DimEightStepThreeWitness` (`span {f₁, g₁, g₂}`) has real dimension `3`. -/
theorem finrank_center_dimEightStepThreeWitness :
    Module.finrank ℝ (LieAlgebra.center ℝ DimEightStepThreeWitness) = 3 := by
  let b := dimEightStepThreeWitnessBasis
  have hce : (LieAlgebra.center ℝ DimEightStepThreeWitness).toSubmodule =
      basisFiberSpan b dimEightCenterFlag 1 := by
    ext z
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule, mem_basisFiberSpan_iff]
    constructor
    · intro hz i hi; rw [w8_basis_repr]
      have hb0 := congrArg DimEightStepThreeWitness.coords (hz (b 0))
      have hb1 := congrArg DimEightStepThreeWitness.coords (hz (b 1))
      fin_cases i <;> dsimp
      · simpa [b, w8_basis_coords, Bracket.bracket] using congrFun hb1 5
      · simpa [b, w8_basis_coords, Bracket.bracket] using congrFun hb0 5
      · simpa [b, w8_basis_coords, Bracket.bracket] using congrFun hb0 4
      · simpa [b, w8_basis_coords, Bracket.bracket] using congrFun hb1 4
      · exact absurd rfl hi
      · simpa [b, w8_basis_coords, Bracket.bracket] using congrFun hb0 6
      · exact absurd rfl hi
      · exact absurd rfl hi
    · intro hz x
      have hz' : ∀ i : Fin 8, dimEightCenterFlag i ≠ 1 → z.coords i = 0 := fun i hi ↦ by
        simpa [b, w8_basis_repr] using hz i hi
      ext r; fin_cases r <;> dsimp [Bracket.bracket] <;>
        simp [hz' 0 (by decide), hz' 1 (by decide), hz' 2 (by decide),
          hz' 3 (by decide), hz' 5 (by decide)]
  change Module.finrank ℝ (LieAlgebra.center ℝ DimEightStepThreeWitness).toSubmodule = 3
  rw [hce, finrank_basisFiberSpan]; decide

/-- Joint intended-domain non-vacuity witness applying
`step_four_and_jInvDescending_two_eq_of_dim_eight_step_three` directly to
`DimEightStepThreeWitness`: `J` is nilpotent of step `4`, `n_3` and `J n_3` are disjoint, and
`d_2 = n_3 ⊔ J n_3`. -/
theorem dimEightStepThreeWitness_step_four_and_jInvDescending_two_eq :
    IsNilpotentComplexOfStep isComplexLieStructure_dimEightStepThreeWitnessComplex 4 ∧
      Disjoint (dimEightStepThreeWitnessStrata 3)
        ((dimEightStepThreeWitnessStrata 3).map dimEightStepThreeWitnessComplex) ∧
      (jInvDescending dimEightStepThreeWitnessComplex
        isComplexLieStructure_dimEightStepThreeWitnessComplex.1 2).toSubmodule =
        dimEightStepThreeWitnessStrata 3 ⊔
          (dimEightStepThreeWitnessStrata 3).map dimEightStepThreeWitnessComplex :=
  step_four_and_jInvDescending_two_eq_of_dim_eight_step_three
    isStepStratification_dimEightStepThreeWitnessStrata
    finrank_dimEightStepThreeWitness
    (by rw [finrank_dimEightStepThreeWitnessStrata_three])
    finrank_lcs_one_dimEightStepThreeWitness
    isComplexLieStructure_dimEightStepThreeWitnessComplex
    dimEightStepThreeWitnessStrata_three_not_invt
    finrank_center_dimEightStepThreeWitness.le

/-! ### 3. Six-Dimensional Step-4 Intended-Domain Witness for Proposition 3.4 -/

/-- Dedicated 6-dimensional real Lie algebra carrier wrapping `Fin 6 → ℝ` in coordinates
`(e₁, e₂, e₃, e₄, e₅, e₆)` with `[e₁, e₂] = e₃`, `[e₁, e₃] = e₄`, `[e₂, e₃] = e₅`,
`[e₁, e₄] = e₆`, and `[e₂, e₅] = e₆`. -/
@[ext]
structure StepFourDimSixWitness where
  /-- Coordinate function in `Fin 6 → ℝ`. -/
  coords : Fin 6 → ℝ

/-- Additive commutative group structure on `StepFourDimSixWitness`. -/
instance instAddCommGroupStepFourDimSixWitness : AddCommGroup StepFourDimSixWitness :=
  (⟨StepFourDimSixWitness.coords, StepFourDimSixWitness.mk,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : StepFourDimSixWitness ≃ (Fin 6 → ℝ)).addCommGroup

/-- Real vector space structure on `StepFourDimSixWitness`. -/
instance instModuleStepFourDimSixWitness : Module ℝ StepFourDimSixWitness :=
  AddEquiv.module ℝ (⟨⟨StepFourDimSixWitness.coords, StepFourDimSixWitness.mk,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : StepFourDimSixWitness ≃+ (Fin 6 → ℝ))

@[simp] private lemma w6_zero_coords : (0 : StepFourDimSixWitness).coords = 0 := rfl
@[simp] private lemma w6_add_coords (u v) :
    (u + v : StepFourDimSixWitness).coords = u.coords + v.coords := rfl
@[simp] private lemma w6_neg_coords (u : StepFourDimSixWitness) : (-u).coords = -u.coords := rfl
@[simp] private lemma w6_sub_coords (u v) :
    (u - v : StepFourDimSixWitness).coords = u.coords - v.coords := rfl
@[simp] private lemma w6_smul_coords (c : ℝ) (u : StepFourDimSixWitness) :
    (c • u).coords = c • u.coords := rfl

/-- Coordinate linear equivalence `StepFourDimSixWitness ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
def stepFourDimSixWitnessEquiv : StepFourDimSixWitness ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  { toFun := StepFourDimSixWitness.coords, invFun := StepFourDimSixWitness.mk,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Finite-dimensionality of `StepFourDimSixWitness`. -/
instance instFiniteDimensionalStepFourDimSixWitness :
    FiniteDimensional ℝ StepFourDimSixWitness :=
  Module.Finite.equiv stepFourDimSixWitnessEquiv.symm

/-- Standard coordinate basis of `StepFourDimSixWitness`. -/
noncomputable def stepFourDimSixWitnessBasis :
    Module.Basis (Fin 6) ℝ StepFourDimSixWitness :=
  (Pi.basisFun ℝ (Fin 6)).map stepFourDimSixWitnessEquiv.symm

private lemma w6_basis_coords (i : Fin 6) :
    (stepFourDimSixWitnessBasis i).coords = Pi.single i (1 : ℝ) := by
  simp [stepFourDimSixWitnessBasis, stepFourDimSixWitnessEquiv]
private lemma w6_basis_repr (u : StepFourDimSixWitness) (i : Fin 6) :
    stepFourDimSixWitnessBasis.repr u i = u.coords i := by
  simp [stepFourDimSixWitnessBasis, stepFourDimSixWitnessEquiv]

/-- `StepFourDimSixWitness` has real dimension `6`. -/
theorem finrank_stepFourDimSixWitness : Module.finrank ℝ StepFourDimSixWitness = 6 :=
  stepFourDimSixWitnessEquiv.finrank_eq.trans (Module.finrank_fin_fun ℝ)

/-- Lie bracket on `StepFourDimSixWitness`: `[e₁, e₂] = e₃`, `[e₁, e₃] = e₄`, `[e₂, e₃] = e₅`,
`[e₁, e₄] = e₆`, and `[e₂, e₅] = e₆`. -/
instance instBracketStepFourDimSixWitness :
    Bracket StepFourDimSixWitness StepFourDimSixWitness where
  bracket u v := ⟨fun
    | ⟨0, _⟩ | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => u.coords 0 * v.coords 1 - u.coords 1 * v.coords 0
    | ⟨3, _⟩ => u.coords 0 * v.coords 2 - u.coords 2 * v.coords 0
    | ⟨4, _⟩ => u.coords 1 * v.coords 2 - u.coords 2 * v.coords 1
    | ⟨5, _⟩ => (u.coords 0 * v.coords 3 - u.coords 3 * v.coords 0) +
        (u.coords 1 * v.coords 4 - u.coords 4 * v.coords 1)⟩

/-- `LieRing` structure on `StepFourDimSixWitness`. -/
instance instLieRingStepFourDimSixWitness : LieRing StepFourDimSixWitness where
  add_lie x y z := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring
  lie_add x y z := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring
  lie_self x := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring
  leibniz_lie x y z := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring

/-- `LieAlgebra ℝ` structure on `StepFourDimSixWitness`. -/
instance instLieAlgebraStepFourDimSixWitness : LieAlgebra ℝ StepFourDimSixWitness where
  lie_smul t x y := by ext i; fin_cases i <;> dsimp [Bracket.bracket] <;> ring

/-- Homogeneous degree weights `(1, 1, 2, 3, 3, 4)` on `Fin 6`. -/
def stepFourDimSixWitnessWeight : Fin 6 → ℕ
  | ⟨0, _⟩ | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 4

/-- Step-4 Carnot strata of `StepFourDimSixWitness` spanned by coordinate basis fibers. -/
noncomputable def stepFourDimSixWitnessStrata (c : ℕ) : Submodule ℝ StepFourDimSixWitness :=
  Submodule.span ℝ (stepFourDimSixWitnessBasis '' {i | stepFourDimSixWitnessWeight i = c})

/-- `stepFourDimSixWitnessStrata` forms an internal direct sum decomposition. -/
theorem isInternal_stepFourDimSixWitnessStrata :
    DirectSum.IsInternal stepFourDimSixWitnessStrata :=
  stepFourDimSixWitnessBasis.isInternal_span_image_fiber stepFourDimSixWitnessWeight

/-- `stepFourDimSixWitnessStrata` is an exact step-4 Carnot stratification. -/
theorem isStepStratification_stepFourDimSixWitnessStrata :
    IsStepStratification stepFourDimSixWitnessStrata 4 := by
  let b := stepFourDimSixWitnessBasis
  let w := stepFourDimSixWitnessWeight
  refine isStepStratification_basisFiberSpan b w (by omega)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) ⟨5, rfl⟩ ?_ ?_
  · intro k u v hu hv r hr
    have hu' : ∀ i : Fin 6, w i ≠ 1 → u.coords i = 0 := fun i hi ↦ by
      simpa [b, w6_basis_repr] using hu i hi
    have hv' : ∀ i : Fin 6, w i ≠ k → v.coords i = 0 := fun i hi ↦ by
      simpa [b, w6_basis_repr] using hv i hi
    let hk (i : Fin 6) (h : w r = w i + 1) : w i ≠ k := fun heq ↦ hr (heq ▸ h)
    rw [w6_basis_repr]; fin_cases r
    · rfl
    · rfl
    · dsimp [Bracket.bracket]; rw [hv' 0 (hk 0 rfl), hv' 1 (hk 1 rfl)]; ring
    · dsimp [Bracket.bracket]; rw [hu' 2 (by decide), hv' 2 (hk 2 rfl)]; ring
    · dsimp [Bracket.bracket]; rw [hu' 2 (by decide), hv' 2 (hk 2 rfl)]; ring
    · dsimp [Bracket.bracket]
      rw [hu' 3 (by decide), hu' 4 (by decide), hv' 3 (hk 3 rfl), hv' 4 (hk 4 rfl)]; ring
  · intro l hl; fin_cases l
    · exfalso; revert hl; decide
    · exfalso; revert hl; decide
    · exact mem_lieBracketSpan_of_lie_eq (i := 0) (j := 1) rfl rfl
        (by ext r; fin_cases r <;> simp [b, w6_basis_coords, Bracket.bracket])
    · exact mem_lieBracketSpan_of_lie_eq (i := 0) (j := 2) rfl rfl
        (by ext r; fin_cases r <;> simp [b, w6_basis_coords, Bracket.bracket])
    · exact mem_lieBracketSpan_of_lie_eq (i := 1) (j := 2) rfl rfl
        (by ext r; fin_cases r <;> simp [b, w6_basis_coords, Bracket.bracket])
    · exact mem_lieBracketSpan_of_lie_eq (i := 0) (j := 3) rfl rfl
        (by ext r; fin_cases r <;> simp [b, w6_basis_coords, Bracket.bracket])

/-- `GradedLieAlgebra` instance on `StepFourDimSixWitness`. -/
noncomputable instance instGradedLieAlgebraStepFourDimSixWitnessStrata :
    GradedLieAlgebra stepFourDimSixWitnessStrata where
  toGradedBracket := gradedBracket_of_isCarnotStratification
    (isStepStratification_iff.mp isStepStratification_stepFourDimSixWitnessStrata).2.2
  toDecomposition := isInternal_stepFourDimSixWitnessStrata.chooseDecomposition

/-- The horizontal stratum `stepFourDimSixWitnessStrata 1` has real dimension `2`. -/
theorem finrank_stepFourDimSixWitnessStrata_one :
    Module.finrank ℝ (stepFourDimSixWitnessStrata 1) = 2 := by
  change Module.finrank ℝ
    (basisFiberSpan stepFourDimSixWitnessBasis stepFourDimSixWitnessWeight 1) = 2
  rw [finrank_basisFiberSpan]; decide

/-- Complex structure `J` on `StepFourDimSixWitness` with `J e₁ = -e₂`, `J e₃ = -e₆`, and
`J e₄ = -e₅`. -/
def stepFourDimSixWitnessComplex : Module.End ℝ StepFourDimSixWitness where
  toFun u := ⟨fun
    | ⟨0, _⟩ => u.coords 1
    | ⟨1, _⟩ => -u.coords 0
    | ⟨2, _⟩ => u.coords 5
    | ⟨3, _⟩ => u.coords 4
    | ⟨4, _⟩ => -u.coords 3
    | ⟨5, _⟩ => -u.coords 2⟩
  map_add' u v := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> dsimp <;> ring

/-- `stepFourDimSixWitnessComplex` is an integrable complex structure. -/
theorem isComplexLieStructure_stepFourDimSixWitnessComplex :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ StepFourDimSixWitness)
      stepFourDimSixWitnessComplex := by
  refine isComplexLieStructure_of_comp_and_torsion (fun u ↦ ?_) (fun u v ↦ ?_)
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> dsimp [stepFourDimSixWitnessComplex, Bracket.bracket] <;> ring

/-- No complex structure on `StepFourDimSixWitness` preserves `stepFourDimSixWitnessStrata`. -/
theorem not_isStrataPreserving_stepFourDimSixWitness (J : Module.End ℝ StepFourDimSixWitness)
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ StepFourDimSixWitness) J) :
    ¬ IsStrataPreserving stepFourDimSixWitnessStrata J :=
  not_isStrataPreserving_of_finrank_one_eq_two isStepStratification_stepFourDimSixWitnessStrata
    (by omega) finrank_stepFourDimSixWitnessStrata_one hJ

/-- Intended-domain non-vacuity witness: `stepFourDimSixWitnessComplex` is a complex structure on
the step-4 stratified Lie algebra `StepFourDimSixWitness` (`dim n_1 = 2`), and is not
strata-preserving. -/
theorem not_isStrataPreserving_stepFourDimSixWitnessComplex :
    ¬ IsStrataPreserving stepFourDimSixWitnessStrata stepFourDimSixWitnessComplex :=
  not_isStrataPreserving_stepFourDimSixWitness stepFourDimSixWitnessComplex
    isComplexLieStructure_stepFourDimSixWitnessComplex

end Papers.arxiv_2202_02111
