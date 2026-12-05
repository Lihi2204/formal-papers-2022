module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Omar, "Sets Avoiding Full-Rank
   Three-Point Patterns in $(\mathbb{F}_q^n)^k$ Are Exponentially Small", arXiv:2208.14266,
   https://arxiv.org/abs/2208.14266. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Full-Rank Three-Point Patterns and Slice Rank

This module defines the algebraic, combinatorial, analytic, and finite-field geometric objects
used in the formalization of Mohamed Omar, *Sets Avoiding Full-Rank Three-Point Patterns in
$(\mathbb{F}_q^n)^k$ Are Exponentially Small* (`arXiv:2208.14266v1`), proved under standard Lean
axioms:

1. **Order-`k` Tensor Slice Rank**: `IsSlice`, `HasSliceRankLeK`, `enatSliceRank`, and
   `sliceRank`, together with finite slice-decomposition existence for `1 ≤ k` and basic
   monotonicity/subadditivity lemmas.
2. **Matrix-Generated `r`-Point and Three-Point Patterns**: coordinatewise left action
   `matrixAction` of `Matrix (Fin k) (Fin k) R` on `Fin k → Fin n → R`, general `(m + 1)`-point
   patterns (`IsRPointPattern`, `AvoidsRPointPattern`, `IsFullRankPattern`), and specialized
   three-point patterns (`IsThreePointPattern`, `AvoidsThreePointPattern`,
   `IsFullRankThreePointPattern`).
3. **Slice-Rank Exponential Base**: `sliceRankObj` and `sliceRankConst` representing
   $c_q = \inf_{0 < x < 1} \frac{1 - x^q}{x^{(q-1)/3} (1 - x)}$, with `Nonempty` and `BddBelow`
   safeguards on `Set.Ioo (0 : ℝ) 1`.
4. **Finite-Field Plane Quadratic Geometry**: dot product `planeDot`, squared distance
   `planeDistSq`, right-angled isosceles triples (`IsRightIsoscelesTriple`,
   `AvoidsRightIsosceles`), equilateral triangles (`IsEquilateralTriangle`,
   `AvoidsEquilateralTriangles`), and square-root-free vector spread `planeSpread` on
   `Fin 2 → Fin n → F`.

## Main declarations

* `Papers.arxiv_2208_14266.IsSlice`
* `Papers.arxiv_2208_14266.HasSliceRankLeK`
* `Papers.arxiv_2208_14266.enatSliceRank`
* `Papers.arxiv_2208_14266.sliceRank`
* `Papers.arxiv_2208_14266.matrixAction`
* `Papers.arxiv_2208_14266.IsRPointPattern`
* `Papers.arxiv_2208_14266.AvoidsRPointPattern`
* `Papers.arxiv_2208_14266.IsFullRankPattern`
* `Papers.arxiv_2208_14266.IsThreePointPattern`
* `Papers.arxiv_2208_14266.AvoidsThreePointPattern`
* `Papers.arxiv_2208_14266.IsFullRankThreePointPattern`
* `Papers.arxiv_2208_14266.sliceRankObj`
* `Papers.arxiv_2208_14266.sliceRankConst`
* `Papers.arxiv_2208_14266.lowDegreeMonomialCount`
* `Papers.arxiv_2208_14266.planeDot`
* `Papers.arxiv_2208_14266.planeDistSq`
* `Papers.arxiv_2208_14266.IsRightIsoscelesTriple`
* `Papers.arxiv_2208_14266.AvoidsRightIsosceles`
* `Papers.arxiv_2208_14266.IsEquilateralTriangle`
* `Papers.arxiv_2208_14266.AvoidsEquilateralTriangles`
* `Papers.arxiv_2208_14266.planeSpread`

## Source correspondence

* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 112–123: `matrixAction`,
  `IsRPointPattern`, `AvoidsRPointPattern`, `IsFullRankPattern`, `IsThreePointPattern`,
  `AvoidsThreePointPattern`, `IsFullRankThreePointPattern`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 135–138: `IsSlice`, `HasSliceRankLeK`,
  `enatSliceRank`, `sliceRank`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 160–167: `lowDegreeMonomialCount`,
  `sliceRankObj`, `sliceRankConst`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 170–201: `planeDot`, `planeDistSq`,
  `IsRightIsoscelesTriple`, `AvoidsRightIsosceles`, `IsEquilateralTriangle`,
  `AvoidsEquilateralTriangles`, `planeSpread`.

## Formalization Notes

See `README.md#formalization-notes` regarding the extraneous square roots in the illustrative
spread denominator on line 186; `planeSpread` uses the standard square-root-free quadratic
definition from the cited reference of Lund and Pham (2018).
-/

public section

namespace Papers.arxiv_2208_14266

/-! ### 1. Order-`k` Tensor Slice Rank -/

section SliceRankDefs

/-- A function `T : ((i : Fin k) → X i) → F` over a commutative semiring `F` is a *slice* if it
factors as `T x = f (x i) * g (fun j ↦ x j.1)` for some coordinate `i : Fin k`, unary factor
`f : X i → F`, and complementary factor `g : ((j : {j : Fin k // j ≠ i}) → X j.1) → F`. -/
def IsSlice {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    (T : ((i : Fin k) → X i) → F) : Prop :=
  ∃ (i : Fin k) (f : X i → F) (g : ((j : {j : Fin k // j ≠ i}) → X j.1) → F),
    ∀ x : (i : Fin k) → X i, T x = f (x i) * g (fun j ↦ x j.1)

theorem isSlice_def {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    (T : ((i : Fin k) → X i) → F) :
    IsSlice T =
      ∃ (i : Fin k) (f : X i → F) (g : ((j : {j : Fin k // j ≠ i}) → X j.1) → F),
        ∀ x : (i : Fin k) → X i, T x = f (x i) * g (fun j ↦ x j.1) := by
  rfl

@[simp, grind =]
theorem isSlice_iff {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    (T : ((i : Fin k) → X i) → F) :
    IsSlice T ↔
      ∃ (i : Fin k) (f : X i → F) (g : ((j : {j : Fin k // j ≠ i}) → X j.1) → F),
        ∀ x : (i : Fin k) → X i, T x = f (x i) * g (fun j ↦ x j.1) := by
  rfl

/-- For `1 ≤ k`, the zero tensor is a slice. -/
theorem isSlice_zero {k : ℕ} (hk : 1 ≤ k) {X : Fin k → Type*} {F : Type*} [CommSemiring F] :
    IsSlice (0 : ((i : Fin k) → X i) → F) :=
  ⟨⟨0, hk⟩, 0, 0, fun _ ↦ by simp⟩

/-- Scalar multiples of a slice are slices. -/
theorem IsSlice.smul {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    {T : ((i : Fin k) → X i) → F} (c : F) (hT : IsSlice T) :
    IsSlice (c • T) := by
  rcases hT with ⟨i, f, g, hfg⟩
  exact ⟨i, fun u ↦ c * f u, g, fun x ↦ by simp [Pi.smul_apply, hfg x, mul_assoc]⟩

/-- A tensor `T : ((i : Fin k) → X i) → F` has slice rank at most `r` if it can be written as a
sum of `r` slices. -/
def HasSliceRankLeK {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    (T : ((i : Fin k) → X i) → F) (r : ℕ) : Prop :=
  ∃ S : Fin r → (((i : Fin k) → X i) → F),
    (∀ a : Fin r, IsSlice (S a)) ∧ T = ∑ a : Fin r, S a

theorem hasSliceRankLeK_def {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    (T : ((i : Fin k) → X i) → F) (r : ℕ) :
    HasSliceRankLeK T r =
      ∃ S : Fin r → (((i : Fin k) → X i) → F),
        (∀ a : Fin r, IsSlice (S a)) ∧ T = ∑ a : Fin r, S a := by
  rfl

@[simp, grind =]
theorem hasSliceRankLeK_iff {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    (T : ((i : Fin k) → X i) → F) (r : ℕ) :
    HasSliceRankLeK T r ↔
      ∃ S : Fin r → (((i : Fin k) → X i) → F),
        (∀ a : Fin r, IsSlice (S a)) ∧ T = ∑ a : Fin r, S a := by
  rfl

/-- A tensor has slice rank at most `0` if and only if it is identically zero. -/
theorem hasSliceRankLeK_zero_iff {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    (T : ((i : Fin k) → X i) → F) :
    HasSliceRankLeK T 0 ↔ T = 0 := by
  constructor
  · rintro ⟨S, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨Fin.elim0, fun a ↦ a.elim0, by simp⟩

/-- A tensor has slice rank at most `1` if and only if it is a slice. -/
theorem hasSliceRankLeK_one_iff {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    (T : ((i : Fin k) → X i) → F) :
    HasSliceRankLeK T 1 ↔ IsSlice T := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    simpa using hS 0
  · intro hT
    exact ⟨fun _ ↦ T, fun _ ↦ hT, by simp⟩

/-- Monotonicity of `HasSliceRankLeK` in `r` when `1 ≤ k` (padding by zero slices). -/
theorem HasSliceRankLeK.mono {k : ℕ} (hk : 1 ≤ k) {X : Fin k → Type*} {F : Type*}
    [CommSemiring F] {T : ((i : Fin k) → X i) → F} {r s : ℕ}
    (h : HasSliceRankLeK T r) (hrs : r ≤ s) : HasSliceRankLeK T s := by
  induction hrs with
  | refl => exact h
  | @step m _ ih =>
    rcases ih with ⟨S, hS, rfl⟩
    refine ⟨Fin.snoc S 0, fun a ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun b ↦ ?_) a
      · simpa using isSlice_zero hk
      · simpa using hS b
    · rw [Fin.sum_univ_castSucc]
      simp

/-- Subadditivity of `HasSliceRankLeK` under addition of tensors. -/
theorem HasSliceRankLeK.add {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    {T₁ T₂ : ((i : Fin k) → X i) → F} {r₁ r₂ : ℕ}
    (h₁ : HasSliceRankLeK T₁ r₁) (h₂ : HasSliceRankLeK T₂ r₂) :
    HasSliceRankLeK (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨S₁, hS₁, rfl⟩
  rcases h₂ with ⟨S₂, hS₂, rfl⟩
  refine ⟨Fin.append S₁ S₂, fun a ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
    · simpa using hS₁ i
    · simpa using hS₂ j
  · rw [Fin.sum_univ_add]
    simp

/-- Finite sum closure for `HasSliceRankLeK`. -/
theorem HasSliceRankLeK.sum {k : ℕ} {X : Fin k → Type*} {F ι : Type*} [CommSemiring F]
    (s : Finset ι) {T : ι → (((i : Fin k) → X i) → F)} {r : ι → ℕ}
    (h : ∀ i ∈ s, HasSliceRankLeK (T i) (r i)) :
    HasSliceRankLeK (∑ i ∈ s, T i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Every tensor on finite domains of positive arity `1 ≤ k` admits a slice decomposition into at
most `Fintype.card (X i₀)` slices along any chosen coordinate `i₀ : Fin k`. -/
theorem hasSliceRankLeK_card_coord {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    (i₀ : Fin k) [Fintype (X i₀)] (T : ((i : Fin k) → X i) → F) :
    HasSliceRankLeK T (Fintype.card (X i₀)) := by
  classical
  let e : Fin (Fintype.card (X i₀)) ≃ X i₀ := (Fintype.equivFin (X i₀)).symm
  let f : Fin (Fintype.card (X i₀)) → X i₀ → F :=
    fun a u ↦ if u = e a then 1 else 0
  let g : Fin (Fintype.card (X i₀)) → (((j : {j : Fin k // j ≠ i₀}) → X j.1) → F) :=
    fun a y ↦ T (fun j ↦ if h : j = i₀ then h ▸ e a else y ⟨j, h⟩)
  refine ⟨fun a x ↦ f a (x i₀) * g a (fun j ↦ x j.1),
    fun a ↦ ⟨i₀, f a, g a, fun _ ↦ rfl⟩, ?_⟩
  ext x
  simp only [Finset.sum_apply, f, g]
  rw [Finset.sum_eq_single (e.symm (x i₀))]
  · have hx : e (e.symm (x i₀)) = x i₀ := e.apply_symm_apply (x i₀)
    simp only [hx, ↓reduceIte, one_mul]
    congr 1
    ext j
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hj]
  · intro a _ ha
    have hne : x i₀ ≠ e a := fun heq ↦ ha (e.injective (by simp [heq]))
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Extended-natural slice rank `sInf ((↑) '' {r : ℕ | HasSliceRankLeK T r}) : ℕ∞`, defined
without finiteness or arity assumptions (`⊤` when no finite slice decomposition exists). -/
noncomputable def enatSliceRank {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    (T : ((i : Fin k) → X i) → F) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {r : ℕ | HasSliceRankLeK T r})

theorem enatSliceRank_def {k : ℕ} {X : Fin k → Type*} {F : Type*} [CommSemiring F]
    (T : ((i : Fin k) → X i) → F) :
    enatSliceRank T = sInf ((Nat.cast : ℕ → ℕ∞) '' {r : ℕ | HasSliceRankLeK T r}) := by
  rfl

/-- Natural-number slice rank of a tensor: the minimum number `r` of slices whose sum equals `T`
(guarded on all evaluation/characterization lemmas by `[∀ i, Finite (X i)]` and `1 ≤ k`; see
`enatSliceRank` for the extended `ℕ∞`-valued form). -/
noncomputable def sliceRank {k : ℕ} {X : Fin k → Type*} {F : Type*}
    [CommSemiring F] (T : ((i : Fin k) → X i) → F) : ℕ :=
  sInf {r : ℕ | HasSliceRankLeK T r}

theorem sliceRank_def {k : ℕ} {X : Fin k → Type*} {F : Type*}
    [CommSemiring F] (T : ((i : Fin k) → X i) → F) :
    sliceRank T = sInf {r : ℕ | HasSliceRankLeK T r} := by
  rfl

/-- For `1 ≤ k` on finite domains, `T` decomposes into `sliceRank T` slices. -/
theorem hasSliceRankLeK_sliceRank {k : ℕ} (hk : 1 ≤ k) {X : Fin k → Type*} [∀ i, Finite (X i)]
    {F : Type*} [CommSemiring F] (T : ((i : Fin k) → X i) → F) :
    HasSliceRankLeK T (sliceRank T) := by
  cases nonempty_fintype (X ⟨0, hk⟩)
  rw [sliceRank_def]
  exact @Nat.sInf_mem {r : ℕ | HasSliceRankLeK T r}
    ⟨Fintype.card (X ⟨0, hk⟩), hasSliceRankLeK_card_coord ⟨0, hk⟩ T⟩

/-- For `1 ≤ k` on finite domains, `sliceRank T ≤ r` if and only if `HasSliceRankLeK T r`. -/
@[simp]
theorem sliceRank_le_iff {k : ℕ} (hk : 1 ≤ k) {X : Fin k → Type*} [∀ i, Finite (X i)]
    {F : Type*} [CommSemiring F] {T : ((i : Fin k) → X i) → F} {r : ℕ} :
    sliceRank T ≤ r ↔ HasSliceRankLeK T r := by
  refine ⟨fun hle ↦ (hasSliceRankLeK_sliceRank hk T).mono hk hle, fun hr ↦ ?_⟩
  rw [sliceRank_def]
  exact Nat.sInf_le hr

/-- On finite domains with `1 ≤ k`, `enatSliceRank` agrees with the coercion of `sliceRank`. -/
theorem enatSliceRank_eq_coe_sliceRank {k : ℕ} (hk : 1 ≤ k) {X : Fin k → Type*}
    [∀ i, Finite (X i)] {F : Type*} [CommSemiring F] (T : ((i : Fin k) → X i) → F) :
    enatSliceRank T = (sliceRank T : ℕ∞) := by
  cases nonempty_fintype (X ⟨0, hk⟩)
  rw [enatSliceRank_def]
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _)
      ⟨sliceRank T, hasSliceRankLeK_sliceRank hk T, rfl⟩
  · refine le_csInf ⟨(Fintype.card (X ⟨0, hk⟩) : ℕ∞), Fintype.card (X ⟨0, hk⟩),
        hasSliceRankLeK_card_coord ⟨0, hk⟩ T, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact Nat.cast_le.mpr ((sliceRank_le_iff hk).mpr hr)

end SliceRankDefs

/-! ### 2. Matrix Action and `r`-Point / Three-Point Patterns in `(Fin n → R)^k` -/

section MatrixPatterns

/-- Coordinatewise left action of a `k × k` matrix `M` over `R` on `d : Fin k → Fin n → R`,
defined by `(matrixAction M d j) ℓ = ∑ s : Fin k, M j s * d s ℓ`. -/
def matrixAction {k n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin k) (Fin k) R) (d : Fin k → Fin n → R) : Fin k → Fin n → R :=
  fun j ℓ ↦ ∑ s : Fin k, M j s * d s ℓ

theorem matrixAction_def {k n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin k) (Fin k) R) (d : Fin k → Fin n → R) :
    matrixAction M d = fun j ℓ ↦ ∑ s : Fin k, M j s * d s ℓ := by
  rfl

@[simp, grind =]
theorem matrixAction_apply {k n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin k) (Fin k) R) (d : Fin k → Fin n → R) (j : Fin k) (ℓ : Fin n) :
    matrixAction M d j ℓ = ∑ s : Fin k, M j s * d s ℓ := by
  rfl

@[simp]
theorem matrixAction_zero_left {k n : ℕ} {R : Type*} [Semiring R] (d : Fin k → Fin n → R) :
    matrixAction (0 : Matrix (Fin k) (Fin k) R) d = 0 := by
  ext j ℓ; simp

@[simp]
theorem matrixAction_zero_right {k n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin k) (Fin k) R) :
    matrixAction M (0 : Fin k → Fin n → R) = 0 := by
  ext j ℓ; simp

@[simp]
theorem matrixAction_one {k n : ℕ} {R : Type*} [Semiring R] (d : Fin k → Fin n → R) :
    matrixAction (1 : Matrix (Fin k) (Fin k) R) d = d := by
  ext j ℓ
  simp [Matrix.one_apply]

theorem matrixAction_add_left {k n : ℕ} {R : Type*} [Semiring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) (d : Fin k → Fin n → R) :
    matrixAction (M₁ + M₂) d = matrixAction M₁ d + matrixAction M₂ d := by
  ext j ℓ
  simp [add_mul, Finset.sum_add_distrib]

theorem matrixAction_add_right {k n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin k) (Fin k) R) (d₁ d₂ : Fin k → Fin n → R) :
    matrixAction M (d₁ + d₂) = matrixAction M d₁ + matrixAction M d₂ := by
  ext j ℓ
  simp [mul_add, Finset.sum_add_distrib]

theorem matrixAction_sub_left {k n : ℕ} {R : Type*} [Ring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) (d : Fin k → Fin n → R) :
    matrixAction (M₁ - M₂) d = matrixAction M₁ d - matrixAction M₂ d := by
  ext j ℓ
  simp [sub_mul, Finset.sum_sub_distrib]

theorem matrixAction_sub_right {k n : ℕ} {R : Type*} [Ring R]
    (M : Matrix (Fin k) (Fin k) R) (d₁ d₂ : Fin k → Fin n → R) :
    matrixAction M (d₁ - d₂) = matrixAction M d₁ - matrixAction M d₂ := by
  ext j ℓ
  simp [mul_sub, Finset.sum_sub_distrib]

theorem matrixAction_mul {k n : ℕ} {R : Type*} [Semiring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) (d : Fin k → Fin n → R) :
    matrixAction (M₁ * M₂) d = matrixAction M₁ (matrixAction M₂ d) := by
  ext j ℓ
  simp only [matrixAction_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- An invertible matrix acts with trivial kernel on `Fin k → Fin n → R`. -/
theorem matrixAction_eq_zero_iff_of_isUnit {k n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin k) (Fin k) R} (hM : IsUnit M) (d : Fin k → Fin n → R) :
    matrixAction M d = 0 ↔ d = 0 := by
  constructor
  · intro hd
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    calc d = matrixAction 1 d := (matrixAction_one d).symm
      _ = matrixAction (M⁻¹ * M) d := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = matrixAction M⁻¹ (matrixAction M d) := matrixAction_mul M⁻¹ M d
      _ = 0 := by rw [hd, matrixAction_zero_right]
  · rintro rfl
    exact matrixAction_zero_right M

/-- An `(m + 1)`-tuple `v : Fin (m + 1) → (Fin k → Fin n → R)` belongs to the `(m + 1)`-point
pattern generated by `M : Fin m → Matrix (Fin k) (Fin k) R` if its entries are pairwise distinct
and of the form `v 0 = x`, `v i.succ = x + matrixAction (M i) d` for some `x, d`. -/
def IsRPointPattern {m k n : ℕ} {R : Type*} [Semiring R]
    (M : Fin m → Matrix (Fin k) (Fin k) R) (v : Fin (m + 1) → (Fin k → Fin n → R)) : Prop :=
  Function.Injective v ∧
    ∃ x d : Fin k → Fin n → R, v 0 = x ∧ ∀ i : Fin m, v i.succ = x + matrixAction (M i) d

theorem isRPointPattern_def {m k n : ℕ} {R : Type*} [Semiring R]
    (M : Fin m → Matrix (Fin k) (Fin k) R) (v : Fin (m + 1) → (Fin k → Fin n → R)) :
    IsRPointPattern M v =
      (Function.Injective v ∧
        ∃ x d : Fin k → Fin n → R, v 0 = x ∧ ∀ i : Fin m, v i.succ = x + matrixAction (M i) d) := by
  rfl

@[simp, grind =]
theorem isRPointPattern_iff {m k n : ℕ} {R : Type*} [Semiring R]
    (M : Fin m → Matrix (Fin k) (Fin k) R) (v : Fin (m + 1) → (Fin k → Fin n → R)) :
    IsRPointPattern M v ↔
      Function.Injective v ∧
        ∃ x d : Fin k → Fin n → R, v 0 = x ∧ ∀ i : Fin m, v i.succ = x + matrixAction (M i) d := by
  rfl

/-- A finite subset `A ⊆ (Fin n → R)^k` avoids the `(m + 1)`-point pattern generated by `M` if no
tuple in `A^(m + 1)` belongs to `IsRPointPattern M`. -/
def AvoidsRPointPattern {m k n : ℕ} {R : Type*} [Semiring R]
    (M : Fin m → Matrix (Fin k) (Fin k) R) (A : Finset (Fin k → Fin n → R)) : Prop :=
  ∀ v : Fin (m + 1) → (Fin k → Fin n → R), (∀ i, v i ∈ A) → ¬ IsRPointPattern M v

theorem avoidsRPointPattern_def {m k n : ℕ} {R : Type*} [Semiring R]
    (M : Fin m → Matrix (Fin k) (Fin k) R) (A : Finset (Fin k → Fin n → R)) :
    AvoidsRPointPattern M A =
      (∀ v : Fin (m + 1) → (Fin k → Fin n → R), (∀ i, v i ∈ A) → ¬ IsRPointPattern M v) := by
  rfl

@[simp, grind =]
theorem avoidsRPointPattern_iff {m k n : ℕ} {R : Type*} [Semiring R]
    (M : Fin m → Matrix (Fin k) (Fin k) R) (A : Finset (Fin k → Fin n → R)) :
    AvoidsRPointPattern M A ↔
      ∀ v : Fin (m + 1) → (Fin k → Fin n → R), (∀ i, v i ∈ A) → ¬ IsRPointPattern M v := by
  rfl

/-- Generating matrices `M : Fin m → Matrix (Fin k) (Fin k) R` form a *full-rank* pattern if each
`M i` is invertible and `M i - M j` is invertible for all `j < i`. -/
def IsFullRankPattern {m k : ℕ} {R : Type*} [Ring R]
    (M : Fin m → Matrix (Fin k) (Fin k) R) : Prop :=
  (∀ i : Fin m, IsUnit (M i)) ∧ ∀ i j : Fin m, j < i → IsUnit (M i - M j)

theorem isFullRankPattern_def {m k : ℕ} {R : Type*} [Ring R]
    (M : Fin m → Matrix (Fin k) (Fin k) R) :
    IsFullRankPattern M =
      ((∀ i : Fin m, IsUnit (M i)) ∧ ∀ i j : Fin m, j < i → IsUnit (M i - M j)) := by
  rfl

@[simp, grind =]
theorem isFullRankPattern_iff {m k : ℕ} {R : Type*} [Ring R]
    (M : Fin m → Matrix (Fin k) (Fin k) R) :
    IsFullRankPattern M ↔
      (∀ i : Fin m, IsUnit (M i)) ∧ ∀ i j : Fin m, j < i → IsUnit (M i - M j) := by
  rfl

/-- Three vectors `v₁, v₂, v₃ ∈ (Fin n → R)^k` form a nontrivial three-point pattern generated by
`M₁, M₂` if they are pairwise distinct and `(v₁, v₂, v₃) = (x, x + M₁ d, x + M₂ d)` for some
`x, d`. -/
def IsThreePointPattern {k n : ℕ} {R : Type*} [Semiring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) (v₁ v₂ v₃ : Fin k → Fin n → R) : Prop :=
  (v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃) ∧
    ∃ x d : Fin k → Fin n → R,
      v₁ = x ∧ v₂ = x + matrixAction M₁ d ∧ v₃ = x + matrixAction M₂ d

theorem isThreePointPattern_def {k n : ℕ} {R : Type*} [Semiring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) (v₁ v₂ v₃ : Fin k → Fin n → R) :
    IsThreePointPattern M₁ M₂ v₁ v₂ v₃ =
      ((v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃) ∧
        ∃ x d : Fin k → Fin n → R,
          v₁ = x ∧ v₂ = x + matrixAction M₁ d ∧ v₃ = x + matrixAction M₂ d) := by
  rfl

@[simp, grind =]
theorem isThreePointPattern_iff {k n : ℕ} {R : Type*} [Semiring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) (v₁ v₂ v₃ : Fin k → Fin n → R) :
    IsThreePointPattern M₁ M₂ v₁ v₂ v₃ ↔
      (v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃) ∧
        ∃ x d : Fin k → Fin n → R,
          v₁ = x ∧ v₂ = x + matrixAction M₁ d ∧ v₃ = x + matrixAction M₂ d := by
  rfl

/-- A finite subset `A ⊆ (Fin n → R)^k` avoids the three-point pattern generated by `M₁, M₂` if it
contains no nontrivial triple `(x, x + M₁ d, x + M₂ d)`. -/
def AvoidsThreePointPattern {k n : ℕ} {R : Type*} [Semiring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) (A : Finset (Fin k → Fin n → R)) : Prop :=
  ∀ v₁ ∈ A, ∀ v₂ ∈ A, ∀ v₃ ∈ A, ¬ IsThreePointPattern M₁ M₂ v₁ v₂ v₃

theorem avoidsThreePointPattern_def {k n : ℕ} {R : Type*} [Semiring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) (A : Finset (Fin k → Fin n → R)) :
    AvoidsThreePointPattern M₁ M₂ A =
      (∀ v₁ ∈ A, ∀ v₂ ∈ A, ∀ v₃ ∈ A, ¬ IsThreePointPattern M₁ M₂ v₁ v₂ v₃) := by
  rfl

@[simp, grind =]
theorem avoidsThreePointPattern_iff {k n : ℕ} {R : Type*} [Semiring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) (A : Finset (Fin k → Fin n → R)) :
    AvoidsThreePointPattern M₁ M₂ A ↔
      ∀ v₁ ∈ A, ∀ v₂ ∈ A, ∀ v₃ ∈ A, ¬ IsThreePointPattern M₁ M₂ v₁ v₂ v₃ := by
  rfl

/-- Matrices `M₁, M₂ : Matrix (Fin k) (Fin k) R` generate a *full-rank* three-point pattern if
`M₁`, `M₂`, and `M₁ - M₂` are all invertible. -/
def IsFullRankThreePointPattern {k : ℕ} {R : Type*} [Ring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) : Prop :=
  IsUnit M₁ ∧ IsUnit M₂ ∧ IsUnit (M₁ - M₂)

theorem isFullRankThreePointPattern_def {k : ℕ} {R : Type*} [Ring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) :
    IsFullRankThreePointPattern M₁ M₂ = (IsUnit M₁ ∧ IsUnit M₂ ∧ IsUnit (M₁ - M₂)) := by
  rfl

@[simp, grind =]
theorem isFullRankThreePointPattern_iff {k : ℕ} {R : Type*} [Ring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) :
    IsFullRankThreePointPattern M₁ M₂ ↔ IsUnit M₁ ∧ IsUnit M₂ ∧ IsUnit (M₁ - M₂) := by
  rfl

/-- Compatibility between three-point patterns and general `(m + 1)`-point patterns at `m = 2`. -/
theorem isRPointPattern_pair_iff {k n : ℕ} {R : Type*} [Semiring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) (v₁ v₂ v₃ : Fin k → Fin n → R) :
    IsRPointPattern ![M₁, M₂] ![v₁, v₂, v₃] ↔ IsThreePointPattern M₁ M₂ v₁ v₂ v₃ := by
  simp only [isRPointPattern_iff, isThreePointPattern_iff]
  refine and_congr ?_ (exists_congr fun x ↦ exists_congr fun d ↦ ?_)
  · constructor
    · intro hinj
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · exact absurd (@hinj 0 1 (by simpa using h)) (by decide)
      · exact absurd (@hinj 0 2 (by simpa using h)) (by decide)
      · exact absurd (@hinj 1 2 (by simpa using h)) (by decide)
    · rintro ⟨h12, h13, h23⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  · simp [Fin.forall_fin_two]

/-- Compatibility between `AvoidsRPointPattern` at `m = 2` and `AvoidsThreePointPattern`. -/
theorem avoidsRPointPattern_pair_iff {k n : ℕ} {R : Type*} [Semiring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) (A : Finset (Fin k → Fin n → R)) :
    AvoidsRPointPattern ![M₁, M₂] A ↔ AvoidsThreePointPattern M₁ M₂ A := by
  constructor
  · intro h v₁ hv₁ v₂ hv₂ v₃ hv₃ hpat
    refine h ![v₁, v₂, v₃] (fun i ↦ ?_) ((isRPointPattern_pair_iff M₁ M₂ v₁ v₂ v₃).mpr hpat)
    fin_cases i <;> assumption
  · intro h v hv hpat
    have htrip : IsThreePointPattern M₁ M₂ (v 0) (v 1) (v 2) := by
      have heq : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
      exact (isRPointPattern_pair_iff M₁ M₂ (v 0) (v 1) (v 2)).mp (heq.symm ▸ hpat)
    exact h (v 0) (hv 0) (v 1) (hv 1) (v 2) (hv 2) htrip

/-- Compatibility between `IsFullRankPattern` at `m = 2` and `IsFullRankThreePointPattern`. -/
theorem isFullRankPattern_pair_iff {k : ℕ} {R : Type*} [Ring R]
    (M₁ M₂ : Matrix (Fin k) (Fin k) R) :
    IsFullRankPattern ![M₁, M₂] ↔ IsFullRankThreePointPattern M₁ M₂ := by
  simp only [isFullRankPattern_iff, isFullRankThreePointPattern_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨h1, h2⟩, hdiff⟩
    have h21 : IsUnit (M₂ - M₁) := by simpa using hdiff.2.1
    refine ⟨h1, h2, ?_⟩
    have hneg : M₁ - M₂ = -(M₂ - M₁) := by abel
    rw [hneg]
    exact h21.neg
  · rintro ⟨h1, h2, h12⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    have h21 : IsUnit (M₂ - M₁) := by
      have hneg : M₂ - M₁ = -(M₁ - M₂) := by abel
      rw [hneg]
      exact h12.neg
    simp [h21]

/-- Under `IsFullRankThreePointPattern M₁ M₂`, three vectors `(x, x + M₁ d, x + M₂ d)` are
pairwise distinct if and only if `d ≠ 0`. -/
theorem fullRankThreePoint_distinct_iff_ne_zero {k n : ℕ} {R : Type*} [CommRing R]
    {M₁ M₂ : Matrix (Fin k) (Fin k) R} (hfr : IsFullRankThreePointPattern M₁ M₂)
    (x d : Fin k → Fin n → R) :
    (x ≠ x + matrixAction M₁ d ∧ x ≠ x + matrixAction M₂ d ∧
      x + matrixAction M₁ d ≠ x + matrixAction M₂ d) ↔ d ≠ 0 := by
  rcases hfr with ⟨hM₁, hM₂, hM₁₂⟩
  constructor
  · rintro ⟨h1, _, _⟩ rfl
    simp at h1
  · intro hd
    refine ⟨fun h ↦ hd ?_, fun h ↦ hd ?_, fun h ↦ hd ?_⟩
    · have h0 : matrixAction M₁ d = 0 := by
        have := congrArg (fun y ↦ y - x) h.symm
        simpa using this
      exact (matrixAction_eq_zero_iff_of_isUnit hM₁ d).mp h0
    · have h0 : matrixAction M₂ d = 0 := by
        have := congrArg (fun y ↦ y - x) h.symm
        simpa using this
      exact (matrixAction_eq_zero_iff_of_isUnit hM₂ d).mp h0
    · have h0 : matrixAction (M₁ - M₂) d = 0 := by
        rw [matrixAction_sub_left, sub_eq_zero]
        exact add_left_cancel h
      exact (matrixAction_eq_zero_iff_of_isUnit hM₁₂ d).mp h0

end MatrixPatterns

/-! ### 3. Slice-Rank Exponential Base `c_q` -/

section SliceRankConstant

/-- The Chernoff objective `(1 - x ^ q) / (x ^ ((q - 1) / 3) * (1 - x))` for `x ∈ (0, 1)`. -/
noncomputable def sliceRankObj (q : ℕ) (x : ℝ) : ℝ :=
  (1 - x ^ q) / (x ^ (((q : ℝ) - 1) / 3) * (1 - x))

theorem sliceRankObj_def (q : ℕ) (x : ℝ) :
    sliceRankObj q x = (1 - x ^ q) / (x ^ (((q : ℝ) - 1) / 3) * (1 - x)) := by
  rfl

@[simp, grind =]
theorem sliceRankObj_apply (q : ℕ) (x : ℝ) :
    sliceRankObj q x = (1 - x ^ q) / (x ^ (((q : ℝ) - 1) / 3) * (1 - x)) := by
  rfl

/-- The slice-rank exponential base
`c_q = inf_{0 < x < 1} (1 - x ^ q) / (x ^ ((q - 1) / 3) * (1 - x))`. -/
noncomputable def sliceRankConst (q : ℕ) : ℝ :=
  sInf (sliceRankObj q '' Set.Ioo 0 1)

theorem sliceRankConst_def (q : ℕ) :
    sliceRankConst q = sInf (sliceRankObj q '' Set.Ioo 0 1) := by
  rfl

/-- On `Set.Ioo (0 : ℝ) 1`, `sliceRankObj q` is nonnegative for every `q : ℕ`. -/
theorem sliceRankObj_nonneg (q : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ sliceRankObj q x := by
  rcases hx with ⟨hx0, hx1⟩
  rw [sliceRankObj_apply]
  have hpow : x ^ q ≤ 1 := pow_le_one₀ hx0.le hx1.le
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hrpow : 0 < x ^ (((q : ℝ) - 1) / 3) := Real.rpow_pos_of_pos hx0 _
  exact div_nonneg (sub_nonneg.mpr hpow) (mul_pos hrpow h1x).le

/-- The image `sliceRankObj q '' Set.Ioo 0 1` is bounded below by `0`. -/
theorem bddBelow_image_sliceRankObj (q : ℕ) :
    BddBelow (sliceRankObj q '' Set.Ioo (0 : ℝ) 1) :=
  ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact sliceRankObj_nonneg q hx⟩

/-- The image `sliceRankObj q '' Set.Ioo 0 1` is nonempty. -/
theorem nonempty_image_sliceRankObj (q : ℕ) :
    (sliceRankObj q '' Set.Ioo (0 : ℝ) 1).Nonempty :=
  ⟨sliceRankObj q (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- `sliceRankConst q` is bounded above by `sliceRankObj q x` for every `x ∈ (0, 1)`. -/
theorem sliceRankConst_le_of_mem_Ioo (q : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    sliceRankConst q ≤ sliceRankObj q x :=
  csInf_le (bddBelow_image_sliceRankObj q) ⟨x, hx, rfl⟩

/-- A lower bound `c ≤ sliceRankConst q` holds iff `c ≤ sliceRankObj q x` for all `x ∈ (0, 1)`. -/
theorem le_sliceRankConst_iff (q : ℕ) {c : ℝ} :
    c ≤ sliceRankConst q ↔ ∀ x ∈ Set.Ioo (0 : ℝ) 1, c ≤ sliceRankObj q x := by
  rw [sliceRankConst_def, le_csInf_iff (bddBelow_image_sliceRankObj q)
    (nonempty_image_sliceRankObj q)]
  constructor
  · intro h x hx
    exact h (sliceRankObj q x) ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-- `sliceRankConst q` is nonnegative for every `q : ℕ`. -/
theorem sliceRankConst_nonneg (q : ℕ) : 0 ≤ sliceRankConst q :=
  (le_sliceRankConst_iff q).mpr fun _ hx ↦ sliceRankObj_nonneg q hx

/-- Number of `N`-variable exponent tuples `e : Fin N → Fin q` (with individual degrees in
`{0, …, q - 1}`) whose total degree `∑ t, (e t : ℕ)` is at most `B`. -/
def lowDegreeMonomialCount (q N B : ℕ) : ℕ :=
  (Finset.univ.filter fun e : Fin N → Fin q ↦ (∑ t : Fin N, (e t : ℕ)) ≤ B).card

theorem lowDegreeMonomialCount_def (q N B : ℕ) :
    lowDegreeMonomialCount q N B =
      (Finset.univ.filter fun e : Fin N → Fin q ↦ (∑ t : Fin N, (e t : ℕ)) ≤ B).card := by
  rfl

end SliceRankConstant

/-! ### 4. Finite-Field Plane Quadratic Geometry on `Fin 2 → Fin n → R` -/

section PlaneGeometry

/-- Standard symmetric bilinear dot product on `(Fin n → R)^2`, equal to
`u 0 ⬝ᵥ v 0 + u 1 ⬝ᵥ v 1`. -/
def planeDot {n : ℕ} {R : Type*} [Semiring R] (u v : Fin 2 → Fin n → R) : R :=
  dotProduct (u 0) (v 0) + dotProduct (u 1) (v 1)

theorem planeDot_def {n : ℕ} {R : Type*} [Semiring R] (u v : Fin 2 → Fin n → R) :
    planeDot u v = dotProduct (u 0) (v 0) + dotProduct (u 1) (v 1) := by
  rfl

@[simp, grind =]
theorem planeDot_apply {n : ℕ} {R : Type*} [Semiring R] (u v : Fin 2 → Fin n → R) :
    planeDot u v = dotProduct (u 0) (v 0) + dotProduct (u 1) (v 1) := by
  rfl

/-- Squared quadratic length between `p` and `q` in `(Fin n → R)^2`, equal to
`(p 0 - q 0) ⬝ᵥ (p 0 - q 0) + (p 1 - q 1) ⬝ᵥ (p 1 - q 1)`. -/
def planeDistSq {n : ℕ} {R : Type*} [Ring R] (p q : Fin 2 → Fin n → R) : R :=
  planeDot (p - q) (p - q)

theorem planeDistSq_def {n : ℕ} {R : Type*} [Ring R] (p q : Fin 2 → Fin n → R) :
    planeDistSq p q = planeDot (p - q) (p - q) := by
  rfl

@[simp, grind =]
theorem planeDistSq_apply {n : ℕ} {R : Type*} [Ring R] (p q : Fin 2 → Fin n → R) :
    planeDistSq p q =
      dotProduct (p 0 - q 0) (p 0 - q 0) + dotProduct (p 1 - q 1) (p 1 - q 1) := by
  rfl

/-- Symmetry of `planeDistSq`. -/
theorem planeDistSq_comm {n : ℕ} {R : Type*} [CommRing R] (p q : Fin 2 → Fin n → R) :
    planeDistSq p q = planeDistSq q p := by
  simp only [planeDistSq_apply, dotProduct, Pi.sub_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ ?_)
    (Finset.sum_congr rfl fun _ _ ↦ ?_) <;> ring

/-- Three vectors `p₁, p₂, p₃ ∈ (Fin n → R)^2` form a right-angled isosceles configuration of the
Kovač form if they are pairwise distinct and equal `![a, b]`, `![a + u, b + v]`,
`![a - v, b + u]` for some `a, b, u, v : Fin n → R`. -/
def IsRightIsoscelesTriple {n : ℕ} {R : Type*} [Ring R]
    (p₁ p₂ p₃ : Fin 2 → Fin n → R) : Prop :=
  (p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
    ∃ a b u v : Fin n → R,
      p₁ = ![a, b] ∧ p₂ = ![a + u, b + v] ∧ p₃ = ![a - v, b + u]

theorem isRightIsoscelesTriple_def {n : ℕ} {R : Type*} [Ring R]
    (p₁ p₂ p₃ : Fin 2 → Fin n → R) :
    IsRightIsoscelesTriple p₁ p₂ p₃ =
      ((p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
        ∃ a b u v : Fin n → R,
          p₁ = ![a, b] ∧ p₂ = ![a + u, b + v] ∧ p₃ = ![a - v, b + u]) := by
  rfl

@[simp, grind =]
theorem isRightIsoscelesTriple_iff {n : ℕ} {R : Type*} [Ring R]
    (p₁ p₂ p₃ : Fin 2 → Fin n → R) :
    IsRightIsoscelesTriple p₁ p₂ p₃ ↔
      (p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
        ∃ a b u v : Fin n → R,
          p₁ = ![a, b] ∧ p₂ = ![a + u, b + v] ∧ p₃ = ![a - v, b + u] := by
  rfl

/-- A finite subset `A ⊆ (Fin n → R)^2` avoids right-angled isosceles triples if it contains no
triple satisfying `IsRightIsoscelesTriple`. -/
def AvoidsRightIsosceles {n : ℕ} {R : Type*} [Ring R]
    (A : Finset (Fin 2 → Fin n → R)) : Prop :=
  ∀ p₁ ∈ A, ∀ p₂ ∈ A, ∀ p₃ ∈ A, ¬ IsRightIsoscelesTriple p₁ p₂ p₃

theorem avoidsRightIsosceles_def {n : ℕ} {R : Type*} [Ring R]
    (A : Finset (Fin 2 → Fin n → R)) :
    AvoidsRightIsosceles A =
      (∀ p₁ ∈ A, ∀ p₂ ∈ A, ∀ p₃ ∈ A, ¬ IsRightIsoscelesTriple p₁ p₂ p₃) := by
  rfl

@[simp, grind =]
theorem avoidsRightIsosceles_iff {n : ℕ} {R : Type*} [Ring R]
    (A : Finset (Fin 2 → Fin n → R)) :
    AvoidsRightIsosceles A ↔
      ∀ p₁ ∈ A, ∀ p₂ ∈ A, ∀ p₃ ∈ A, ¬ IsRightIsoscelesTriple p₁ p₂ p₃ := by
  rfl

/-- Three points `p₁, p₂, p₃ ∈ (Fin n → R)^2` form an *equilateral triangle* if they are pairwise
distinct and all three pairwise squared distances `planeDistSq` coincide. -/
def IsEquilateralTriangle {n : ℕ} {R : Type*} [Ring R]
    (p₁ p₂ p₃ : Fin 2 → Fin n → R) : Prop :=
  (p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
    planeDistSq p₁ p₂ = planeDistSq p₁ p₃ ∧ planeDistSq p₁ p₃ = planeDistSq p₂ p₃

theorem isEquilateralTriangle_def {n : ℕ} {R : Type*} [Ring R]
    (p₁ p₂ p₃ : Fin 2 → Fin n → R) :
    IsEquilateralTriangle p₁ p₂ p₃ =
      ((p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
        planeDistSq p₁ p₂ = planeDistSq p₁ p₃ ∧ planeDistSq p₁ p₃ = planeDistSq p₂ p₃) := by
  rfl

@[simp, grind =]
theorem isEquilateralTriangle_iff {n : ℕ} {R : Type*} [Ring R]
    (p₁ p₂ p₃ : Fin 2 → Fin n → R) :
    IsEquilateralTriangle p₁ p₂ p₃ ↔
      (p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
        planeDistSq p₁ p₂ = planeDistSq p₁ p₃ ∧ planeDistSq p₁ p₃ = planeDistSq p₂ p₃ := by
  rfl

/-- A finite subset `A ⊆ (Fin n → R)^2` contains no equilateral triangle if no triple in `A`
satisfies `IsEquilateralTriangle`. -/
def AvoidsEquilateralTriangles {n : ℕ} {R : Type*} [Ring R]
    (A : Finset (Fin 2 → Fin n → R)) : Prop :=
  ∀ p₁ ∈ A, ∀ p₂ ∈ A, ∀ p₃ ∈ A, ¬ IsEquilateralTriangle p₁ p₂ p₃

theorem avoidsEquilateralTriangles_def {n : ℕ} {R : Type*} [Ring R]
    (A : Finset (Fin 2 → Fin n → R)) :
    AvoidsEquilateralTriangles A =
      (∀ p₁ ∈ A, ∀ p₂ ∈ A, ∀ p₃ ∈ A, ¬ IsEquilateralTriangle p₁ p₂ p₃) := by
  rfl

@[simp, grind =]
theorem avoidsEquilateralTriangles_iff {n : ℕ} {R : Type*} [Ring R]
    (A : Finset (Fin 2 → Fin n → R)) :
    AvoidsEquilateralTriangles A ↔
      ∀ p₁ ∈ A, ∀ p₂ ∈ A, ∀ p₃ ∈ A, ¬ IsEquilateralTriangle p₁ p₂ p₃ := by
  rfl

/-- Finite-field spread `1 - (planeDot u v)^2 / (planeDot u u * planeDot v v)` between two
non-isotropic vectors `u, v ∈ (Fin n → F)^2` (all theorems on `planeSpread` guard
`planeDot u u ≠ 0` and `planeDot v v ≠ 0`). -/
def planeSpread {n : ℕ} {F : Type*} [Field F] (u v : Fin 2 → Fin n → F) : F :=
  1 - (planeDot u v) ^ 2 / (planeDot u u * planeDot v v)

theorem planeSpread_def {n : ℕ} {F : Type*} [Field F] (u v : Fin 2 → Fin n → F) :
    planeSpread u v = 1 - (planeDot u v) ^ 2 / (planeDot u u * planeDot v v) := by
  rfl

@[simp, grind =]
theorem planeSpread_apply {n : ℕ} {F : Type*} [Field F] (u v : Fin 2 → Fin n → F) :
    planeSpread u v = 1 - (planeDot u v) ^ 2 / (planeDot u u * planeDot v v) := by
  rfl

end PlaneGeometry

end Papers.arxiv_2208_14266
