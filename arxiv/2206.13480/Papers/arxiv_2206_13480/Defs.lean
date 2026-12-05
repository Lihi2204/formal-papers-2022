module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tereso del Río, Matthew England, "New
   heuristic to choose a cylindrical algebraic decomposition variable ordering motivated by
   complexity analysis", arXiv:2206.13480, https://arxiv.org/abs/2206.13480, DOI:
   https://doi.org/10.1007/978-3-031-14788-3_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Card
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import TauCeti.Geometry.RealAlgebraic.Projection.Collins
public import TauCeti.Geometry.RealAlgebraic.Stack.Delineation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for CAD Variable Ordering Heuristics (`arXiv:2206.13480`)

This module defines the polynomial features, CAD variable orderings, projection chains,
complexity-motivated scoring functions (`sotd`, `mods`, `gmods`, `logmods`), Brown heuristic
features, and evaluation metrics (`rawMarkup`, `markup`) studied in Tereso del Río and Matthew
England, *New heuristic to choose a cylindrical algebraic decomposition variable ordering motivated
by complexity analysis* (`arXiv:2206.13480`).

## Main definitions

* `Papers.arxiv_2206_13480.degreeSum`: the degree sum `D_x(S) = ∑_{p ∈ S} d_x(p)` (Eq. 1,
  `eq:degreesum`, `main.tex:155-157`).
* `Papers.arxiv_2206_13480.maxVarDegree`, `maxTotalDegreeContaining`, `numTermsContaining`,
  `brownKey`: the three lexicographic features of the Brown heuristic (`subsec:brown`,
  `main.tex:103-110`).
* `Papers.arxiv_2206_13480.sotdPoly`, `sotdSet`, `sotdChain`: sum of total degrees across all
  monomials (`subsec:sotd`, `main.tex:126`).
* `Papers.arxiv_2206_13480.IsCADForOrdering`: a `TauCeti.IsCAD` of `ℝ ^ n` relative to a
  variable ordering `π : Equiv.Perm (Fin n)` (`main.tex:51`).
* `Papers.arxiv_2206_13480.ProjChain`, `collinsStep`, `collinsLevel`, `collinsProjChain`,
  `IsDelineableChain`: CAD projection chains and Collins projection chains (`main.tex:58, 160`).
* `Papers.arxiv_2206_13480.maxCellsBound`, `modsScore`, `logmodsScore`, `logmodsScoreBase`:
  the cell upper bound (Eq. 2), dominant `mods` term (Eq. 3), and expected-cell `logmods`
  objective (Eq. 4) (`main.tex:165-175, 202-205`).
* `Papers.arxiv_2206_13480.rawMarkup`, `markup`, `timeoutPenalizedTime`: evaluation metrics
  for variable-ordering heuristics (`subsec:metrics`, `main.tex:251-280`).
-/

public section

open scoped BigOperators
open MvPolynomial Set

namespace Papers.arxiv_2206_13480

/-! ### Polynomial Degree Features -/

section PolyFeatures

variable {σ R : Type*} [CommSemiring R]

/-- The total degree `∑ v, m v` of a monomial exponent vector `m : σ →₀ ℕ`. -/
def monomialTotalDegree (m : σ →₀ ℕ) : ℕ :=
  m.sum fun _ e ↦ e

@[simp]
theorem monomialTotalDegree_zero : monomialTotalDegree (0 : σ →₀ ℕ) = 0 := by
  simp [monomialTotalDegree]

@[simp]
theorem monomialTotalDegree_single (x : σ) (e : ℕ) :
    monomialTotalDegree (Finsupp.single x e) = e := by
  simp [monomialTotalDegree]

theorem monomialTotalDegree_add (m₁ m₂ : σ →₀ ℕ) :
    monomialTotalDegree (m₁ + m₂) = monomialTotalDegree m₁ + monomialTotalDegree m₂ := by
  classical
  simpa [monomialTotalDegree] using
    Finsupp.sum_add_index' (f := m₁) (g := m₂) (h := fun _ e ↦ e) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- The **degree sum** `D_x(S) = ∑_{p ∈ S} d_x(p)` of a variable `x` in a finite set of polynomials
`S` (Eq. 1, `eq:degreesum`, `main.tex:155-157`). -/
noncomputable def degreeSum (x : σ) (S : Finset (MvPolynomial σ R)) : ℕ :=
  ∑ p ∈ S, p.degreeOf x

/-- Characterization of `degreeSum` as the sum of individual variable degrees. -/
theorem sum_degreeOf_eq_degreeSum (x : σ) (S : Finset (MvPolynomial σ R)) :
    ∑ p ∈ S, p.degreeOf x = degreeSum x S := by
  rfl

@[simp]
theorem degreeSum_empty (x : σ) : degreeSum x (∅ : Finset (MvPolynomial σ R)) = 0 := by
  simp [degreeSum]

@[simp]
theorem degreeSum_singleton (x : σ) (p : MvPolynomial σ R) :
    degreeSum x {p} = p.degreeOf x := by
  simp [degreeSum]

/-- Inserting a fresh polynomial adds its variable degree to `degreeSum`. -/
theorem degreeSum_insert [DecidableEq (MvPolynomial σ R)] (x : σ) {p : MvPolynomial σ R}
    {S : Finset (MvPolynomial σ R)} (hp : p ∉ S) :
    degreeSum x (insert p S) = p.degreeOf x + degreeSum x S := by
  simp [degreeSum, Finset.sum_insert hp]

/-- `degreeSum` is monotone in the polynomial set. -/
@[gcongr]
theorem degreeSum_mono {x : σ} {S T : Finset (MvPolynomial σ R)} (hST : S ⊆ T) :
    degreeSum x S ≤ degreeSum x T :=
  Finset.sum_le_sum_of_subset hST

/-- `degreeSum` on a union of two polynomial sets is bounded by the sum of their degree sums. -/
theorem degreeSum_union_le [DecidableEq (MvPolynomial σ R)] (x : σ)
    (S T : Finset (MvPolynomial σ R)) :
    degreeSum x (S ∪ T) ≤ degreeSum x S + degreeSum x T := by
  unfold degreeSum
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := MvPolynomial.degreeOf x)
  omega

/-- Renaming variables by an equivalence `e` preserves `degreeSum`. -/
theorem degreeSum_image_rename {τ : Type*} [DecidableEq (MvPolynomial τ R)]
    (e : σ ≃ τ) (x : σ) (S : Finset (MvPolynomial σ R)) :
    degreeSum (e x) (S.image (MvPolynomial.rename e)) = degreeSum x S := by
  classical
  unfold degreeSum
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact MvPolynomial.degreeOf_rename_of_injective (p := p) e.injective x
  · intro p _ q _ hpq
    exact MvPolynomial.rename_injective e e.injective hpq

/-- Feature 1 of the Brown heuristic (`subsec:brown`, `main.tex:106`): highest degree of variable
`x` among polynomials in `S`. -/
noncomputable def maxVarDegree (x : σ) (S : Finset (MvPolynomial σ R)) : ℕ :=
  S.sup (MvPolynomial.degreeOf x)

@[simp]
theorem maxVarDegree_empty (x : σ) : maxVarDegree x (∅ : Finset (MvPolynomial σ R)) = 0 := by
  simp [maxVarDegree]

@[simp]
theorem maxVarDegree_singleton (x : σ) (p : MvPolynomial σ R) :
    maxVarDegree x {p} = p.degreeOf x := by
  simp [maxVarDegree]

/-- Inserting a polynomial into `S` takes the maximum with its degree in `x`. -/
theorem maxVarDegree_insert [DecidableEq (MvPolynomial σ R)] (x : σ) (p : MvPolynomial σ R)
    (S : Finset (MvPolynomial σ R)) :
    maxVarDegree x (insert p S) = p.degreeOf x ⊔ maxVarDegree x S := by
  simp [maxVarDegree]

/-- Every polynomial's degree in `x` is bounded above by `maxVarDegree x S`. -/
theorem degreeOf_le_maxVarDegree {x : σ} {p : MvPolynomial σ R}
    {S : Finset (MvPolynomial σ R)} (hp : p ∈ S) : p.degreeOf x ≤ maxVarDegree x S :=
  Finset.le_sup (f := MvPolynomial.degreeOf x) hp

/-- `maxVarDegree` never exceeds `degreeSum`. -/
theorem maxVarDegree_le_degreeSum (x : σ) (S : Finset (MvPolynomial σ R)) :
    maxVarDegree x S ≤ degreeSum x S := by
  refine Finset.sup_le fun p hp ↦ ?_
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp

/-- `degreeSum` is at most `S.card * maxVarDegree x S`. -/
theorem degreeSum_le_card_mul_maxVarDegree (x : σ) (S : Finset (MvPolynomial σ R)) :
    degreeSum x S ≤ S.card * maxVarDegree x S := by
  calc
    degreeSum x S = ∑ p ∈ S, p.degreeOf x := rfl
    _ ≤ ∑ _p ∈ S, maxVarDegree x S := Finset.sum_le_sum fun p hp ↦ degreeOf_le_maxVarDegree hp
    _ = S.card * maxVarDegree x S := by simp

/-- Feature 2 of the Brown heuristic (`subsec:brown`, `main.tex:107`): highest total degree among
all terms (monomials) in `S` in which the variable `x` appears. -/
def maxTotalDegreeContaining (x : σ) (S : Finset (MvPolynomial σ R)) : ℕ :=
  S.sup fun p ↦ (p.support.filter fun m ↦ 0 < m x).sup monomialTotalDegree

@[simp]
theorem maxTotalDegreeContaining_empty (x : σ) :
    maxTotalDegreeContaining x (∅ : Finset (MvPolynomial σ R)) = 0 := by
  simp [maxTotalDegreeContaining]

@[simp]
theorem maxTotalDegreeContaining_singleton (x : σ) (p : MvPolynomial σ R) :
    maxTotalDegreeContaining x {p} =
      (p.support.filter fun m ↦ 0 < m x).sup monomialTotalDegree := by
  simp [maxTotalDegreeContaining]

/-- Inserting a polynomial takes the supremum over its terms containing `x`. -/
theorem maxTotalDegreeContaining_insert [DecidableEq (MvPolynomial σ R)] (x : σ)
    (p : MvPolynomial σ R) (S : Finset (MvPolynomial σ R)) :
    maxTotalDegreeContaining x (insert p S) =
      ((p.support.filter fun m ↦ 0 < m x).sup monomialTotalDegree) ⊔
        maxTotalDegreeContaining x S := by
  simp [maxTotalDegreeContaining]

/-- Feature 3 of the Brown heuristic (`subsec:brown`, `main.tex:108`): total number of terms across
all polynomials in `S` that contain the variable `x`. -/
def numTermsContaining (x : σ) (S : Finset (MvPolynomial σ R)) : ℕ :=
  ∑ p ∈ S, (p.support.filter fun m ↦ 0 < m x).card

@[simp]
theorem numTermsContaining_empty (x : σ) :
    numTermsContaining x (∅ : Finset (MvPolynomial σ R)) = 0 := by
  simp [numTermsContaining]

@[simp]
theorem numTermsContaining_singleton (x : σ) (p : MvPolynomial σ R) :
    numTermsContaining x {p} = (p.support.filter fun m ↦ 0 < m x).card := by
  simp [numTermsContaining]

/-- Inserting a fresh polynomial adds its count of terms containing `x`. -/
theorem numTermsContaining_insert [DecidableEq (MvPolynomial σ R)] (x : σ)
    {p : MvPolynomial σ R} {S : Finset (MvPolynomial σ R)} (hp : p ∉ S) :
    numTermsContaining x (insert p S) =
      (p.support.filter fun m ↦ 0 < m x).card + numTermsContaining x S := by
  simp [numTermsContaining, Finset.sum_insert hp]

/-- Variant of Brown feature 3 matching the prose walkthrough in `main.tex:116`: number of terms
containing `x` that attain the highest total degree `maxTotalDegreeContaining x S`. -/
def numMaxTotalDegreeTermsContaining (x : σ) (S : Finset (MvPolynomial σ R)) : ℕ :=
  ∑ p ∈ S,
    (p.support.filter fun m ↦
      0 < m x ∧ monomialTotalDegree m = maxTotalDegreeContaining x S).card

/-- Formula for `numMaxTotalDegreeTermsContaining` as a sum over polynomials in `S`. -/
theorem numMaxTotalDegreeTermsContaining_eq_sum (x : σ) (S : Finset (MvPolynomial σ R)) :
    numMaxTotalDegreeTermsContaining x S =
      ∑ p ∈ S,
        (p.support.filter fun m ↦
          0 < m x ∧ monomialTotalDegree m = maxTotalDegreeContaining x S).card := by
  rfl

/-- The lexicographic triple of Brown heuristic features for variable `x` in `S`
(`subsec:brown`, `main.tex:106-108`). -/
noncomputable def brownKey (x : σ) (S : Finset (MvPolynomial σ R)) : ℕ × ℕ × ℕ :=
  (maxVarDegree x S, maxTotalDegreeContaining x S, numTermsContaining x S)

/-- Component characterization of `brownKey`. -/
theorem brownKey_eq (x : σ) (S : Finset (MvPolynomial σ R)) :
    brownKey x S = (maxVarDegree x S, maxTotalDegreeContaining x S, numTermsContaining x S) := by
  rfl

/-- Sum of total degrees of all monomials appearing in a single polynomial `p`
(`subsec:sotd`, `main.tex:126`). -/
def sotdPoly (p : MvPolynomial σ R) : ℕ :=
  ∑ m ∈ p.support, monomialTotalDegree m

/-- Characterization of `sotdPoly` as the sum over `p.support`. -/
theorem sotdPoly_eq_sum (p : MvPolynomial σ R) :
    sotdPoly p = ∑ m ∈ p.support, monomialTotalDegree m := by
  rfl

@[simp]
theorem sotdPoly_zero : sotdPoly (0 : MvPolynomial σ R) = 0 := by
  simp [sotdPoly]

@[simp]
theorem sotdPoly_C (c : R) : sotdPoly (C c : MvPolynomial σ R) = 0 := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · rw [sotdPoly, MvPolynomial.C_apply, MvPolynomial.support_monomial, ite_eq_right hc]
    simp

/-- Sum of total degrees of all monomials across a finite set of polynomials `S`
(`subsec:sotd`, `main.tex:126`). -/
def sotdSet (S : Finset (MvPolynomial σ R)) : ℕ :=
  ∑ p ∈ S, sotdPoly p

@[simp]
theorem sotdSet_empty : sotdSet (∅ : Finset (MvPolynomial σ R)) = 0 := by
  simp [sotdSet]

@[simp]
theorem sotdSet_singleton (p : MvPolynomial σ R) : sotdSet {p} = sotdPoly p := by
  simp [sotdSet]

/-- Inserting a fresh polynomial adds its `sotdPoly` to `sotdSet`. -/
theorem sotdSet_insert [DecidableEq (MvPolynomial σ R)] {p : MvPolynomial σ R}
    {S : Finset (MvPolynomial σ R)} (hp : p ∉ S) :
    sotdSet (insert p S) = sotdPoly p + sotdSet S := by
  simp [sotdSet, Finset.sum_insert hp]

/-- `sotdSet` is monotone in the polynomial set. -/
@[gcongr]
theorem sotdSet_mono {S T : Finset (MvPolynomial σ R)} (hST : S ⊆ T) :
    sotdSet S ≤ sotdSet T :=
  Finset.sum_le_sum_of_subset hST

end PolyFeatures

/-! ### Variable-Ordered CADs -/

section OrderedCAD

variable {n : ℕ}

/-- A cylindrical algebraic decomposition of `ℝ ^ n` with respect to a variable ordering
`π : Equiv.Perm (Fin n)` (representing `x_{π 0} ≻ x_{π 1} ≻ ⋯ ≻ x_{π (n - 1)}`), meaning the
coordinate-reindexed decomposition is a `TauCeti.IsCAD`. -/
def IsCADForOrdering (π : Equiv.Perm (Fin n)) (𝒞 : Set (Set (Fin n → ℝ))) : Prop :=
  TauCeti.IsCAD n ((fun E ↦ (fun x : Fin n → ℝ ↦ x ∘ π) '' E) '' 𝒞)

/-- Characterization of `IsCADForOrdering` in terms of `TauCeti.IsCAD`. -/
theorem isCADForOrdering_iff (π : Equiv.Perm (Fin n)) (𝒞 : Set (Set (Fin n → ℝ))) :
    IsCADForOrdering π 𝒞 ↔
      TauCeti.IsCAD n ((fun E ↦ (fun x : Fin n → ℝ ↦ x ∘ π) '' E) '' 𝒞) := by
  rfl

@[simp]
theorem isCADForOrdering_refl_iff (𝒞 : Set (Set (Fin n → ℝ))) :
    IsCADForOrdering (Equiv.refl (Fin n)) 𝒞 ↔ TauCeti.IsCAD n 𝒞 := by
  simp [IsCADForOrdering]

/-- Coordinate reindexing `E ↦ (x ↦ x ∘ π) '' E` is injective on subsets of `ℝ ^ n`. -/
theorem image_comp_perm_injective (π : Equiv.Perm (Fin n)) :
    Function.Injective (fun E : Set (Fin n → ℝ) ↦ (fun x : Fin n → ℝ ↦ x ∘ π) '' E) := by
  have hinj : Function.Injective (fun x : Fin n → ℝ ↦ x ∘ π) := by
    intro x y h
    funext i
    simpa using congrFun h (π.symm i)
  exact Set.image_injective.mpr hinj

/-- Coordinate reindexing `x ↦ x ∘ π` followed by `x ↦ x ∘ π.symm` is the identity on subsets. -/
theorem image_comp_perm_symm (π : Equiv.Perm (Fin n)) (E : Set (Fin n → ℝ)) :
    (fun x : Fin n → ℝ ↦ x ∘ π) '' ((fun x : Fin n → ℝ ↦ x ∘ π.symm) '' E) = E := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have : (z ∘ π.symm) ∘ π = z := by
      funext i
      simp
    rwa [this]
  · intro hx
    refine ⟨x ∘ π.symm, ⟨x, hx, rfl⟩, ?_⟩
    funext i
    simp

/-- Pulling back a `TauCeti.IsCAD` along a variable permutation `π` yields an `IsCADForOrdering π`
with identical cardinality and sign-invariance transferred to the original variables. -/
theorem isCADForOrdering_pullback {π : Equiv.Perm (Fin n)} {𝒟 : Set (Set (Fin n → ℝ))}
    (h𝒟 : TauCeti.IsCAD n 𝒟) :
    let 𝒞 := (fun E' ↦ (fun x : Fin n → ℝ ↦ x ∘ π.symm) '' E') '' 𝒟
    IsCADForOrdering π 𝒞 ∧ 𝒞.ncard = 𝒟.ncard := by
  intro 𝒞
  constructor
  · rw [isCADForOrdering_iff]
    have hEq : (fun E ↦ (fun x : Fin n → ℝ ↦ x ∘ π) '' E) '' 𝒞 = 𝒟 := by
      ext E'
      simp only [𝒞, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨E, hE, rfl⟩, rfl⟩
        rwa [image_comp_perm_symm]
      · intro hE'
        exact ⟨_, ⟨E', hE', rfl⟩, image_comp_perm_symm π E'⟩
    rwa [hEq]
  · exact Set.ncard_image_of_injective 𝒟 (image_comp_perm_injective π.symm)

/-- Transfer of sign-invariance under variable-ordering pullback. -/
theorem signInvariant_pullback {π : Equiv.Perm (Fin n)} {f : MvPolynomial (Fin n) ℝ}
    {E' : Set (Fin n → ℝ)}
    (h : TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x (MvPolynomial.rename π.symm f)) E') :
    TauCeti.SignInvariant (fun y ↦ MvPolynomial.eval y f)
      ((fun x : Fin n → ℝ ↦ x ∘ π.symm) '' E') := by
  rw [TauCeti.signInvariant_def] at h ⊢
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  have h1 : MvPolynomial.eval (x₁ ∘ π.symm) f =
      MvPolynomial.eval x₁ (MvPolynomial.rename π.symm f) := by
    rw [MvPolynomial.eval_rename]
  have h2 : MvPolynomial.eval (x₂ ∘ π.symm) f =
      MvPolynomial.eval x₂ (MvPolynomial.rename π.symm f) := by
    rw [MvPolynomial.eval_rename]
  rw [h1, h2]
  exact h x₁ hx₁ x₂ hx₂

/-- Every `IsCADForOrdering` has finitely many cells. -/
theorem IsCADForOrdering.finite {π : Equiv.Perm (Fin n)} {𝒞 : Set (Set (Fin n → ℝ))}
    (h𝒞 : IsCADForOrdering π 𝒞) : 𝒞.Finite :=
  (TauCeti.IsCAD.finite h𝒞).of_finite_image (image_comp_perm_injective π).injOn

/-- Every `IsCADForOrdering` has the same cardinality as its coordinate-reindexed
`TauCeti.IsCAD`. -/
theorem IsCADForOrdering.ncard_reindexed {π : Equiv.Perm (Fin n)} {𝒞 : Set (Set (Fin n → ℝ))} :
    ((fun E ↦ (fun x : Fin n → ℝ ↦ x ∘ π) '' E) '' 𝒞).ncard = 𝒞.ncard :=
  Set.ncard_image_of_injective 𝒞 (image_comp_perm_injective π)

end OrderedCAD

/-! ### Projection Chains and Complexity-Motivated Objectives -/

section ProjectionChains

/-- A CAD projection chain of `n` levels over `R`: `S i` is the polynomial set `S_{i + 1}` in
`i + 1` variables whose distinguished top variable is coordinate `0` (`main.tex:58, 160`). -/
abbrev ProjChain (n : ℕ) (R : Type*) [CommSemiring R] :=
  (i : Fin n) → Finset (MvPolynomial (Fin (i.val + 1)) R)

/-- One step of Collins projection eliminating variable `0` (`TauCeti.Finset.collinsProjection`). -/
noncomputable def collinsStep {n : ℕ} {R : Type*} [CommRing R]
    (F : Finset (MvPolynomial (Fin (n + 1)) R)) : Finset (MvPolynomial (Fin n) R) := by
  classical
  exact (F.image (MvPolynomial.finSuccEquiv R n)).collinsProjection

/-- Membership characterization for `collinsStep`. -/
theorem collinsStep_eq {n : ℕ} {R : Type*} [CommRing R]
    [DecidableEq (Polynomial (MvPolynomial (Fin n) R))]
    (F : Finset (MvPolynomial (Fin (n + 1)) R)) :
    collinsStep F = (F.image (MvPolynomial.finSuccEquiv R n)).collinsProjection := by
  classical
  unfold collinsStep
  congr 1
  ext p
  simp

/-- Recursive levels of the Collins projection chain: `collinsLevel F k hk` is the polynomial set
in `k + 1` variables obtained by projecting `F` down `n - 1 - k` times. -/
noncomputable def collinsLevel {R : Type*} [CommRing R] :
    {n : ℕ} → Finset (MvPolynomial (Fin n) R) → (k : ℕ) → k < n →
      Finset (MvPolynomial (Fin (k + 1)) R)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, F, k, hk =>
    if h : k = n then
      h ▸ F
    else
      collinsLevel (collinsStep F) k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) h)

@[simp]
theorem collinsLevel_top {n : ℕ} {R : Type*} [CommRing R]
    (F : Finset (MvPolynomial (Fin (n + 1)) R)) :
    collinsLevel F n (Nat.lt_succ_self n) = F := by
  simp [collinsLevel]

/-- For `k < n`, `collinsLevel` descends to `collinsStep F`. -/
theorem collinsLevel_castSucc {n : ℕ} {R : Type*} [CommRing R]
    (F : Finset (MvPolynomial (Fin (n + 1)) R)) (i : Fin n) :
    collinsLevel F i.val (Nat.lt_succ_of_lt i.isLt) =
      collinsLevel (collinsStep F) i.val i.isLt := by
  have hne : i.val ≠ n := Nat.ne_of_lt i.isLt
  simp [collinsLevel, hne]

/-- The Collins projection chain associated with a polynomial set `F` under variable ordering `π`
(`x_{π 0} ≻ ⋯ ≻ x_{π (n - 1)}`). -/
noncomputable def collinsProjChain {n : ℕ} {R : Type*} [CommRing R]
    (F : Finset (MvPolynomial (Fin n) R)) (π : Equiv.Perm (Fin n)) : ProjChain n R := by
  classical
  exact fun i ↦ collinsLevel (F.image (MvPolynomial.rename π.symm)) i.val i.isLt

/-- Evaluation formula for `collinsProjChain` at level `i`. -/
theorem collinsProjChain_apply {n : ℕ} {R : Type*} [CommRing R]
    [DecidableEq (MvPolynomial (Fin n) R)]
    (F : Finset (MvPolynomial (Fin n) R)) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    collinsProjChain F π i = collinsLevel (F.image (MvPolynomial.rename π.symm)) i.val i.isLt := by
  classical
  unfold collinsProjChain
  congr 1
  ext p
  simp

/-- A real projection chain `S : ProjChain n ℝ` is *delineable* if for every transition from level
`k` to `k + 1`, sign-invariance of `S k` on a preconnected cell `C ⊆ ℝ ^ (k + 1)` guarantees a
`TauCeti.Delineation` of the lifted polynomials `(S (k + 1)).image (finSuccEquiv ℝ (k + 1))`
over `C`. -/
def IsDelineableChain {n : ℕ} (S : ProjChain n ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < n) (C : Set (Fin (k + 1) → ℝ)),
    IsPreconnected C →
    (∀ q ∈ S ⟨k, Nat.lt_of_succ_lt hk⟩, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x q) C) →
    let _ := Classical.decEq (Polynomial (MvPolynomial (Fin (k + 1)) ℝ))
    Nonempty (TauCeti.Delineation
      (fun (p : (S ⟨k + 1, hk⟩).image (MvPolynomial.finSuccEquiv ℝ (k + 1))) (x : C) ↦
        p.1.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.1)))

/-- Characterization of `IsDelineableChain`. -/
theorem isDelineableChain_iff {n : ℕ} (S : ProjChain n ℝ) :
    IsDelineableChain S ↔
      ∀ (k : ℕ) (hk : k + 1 < n) (C : Set (Fin (k + 1) → ℝ)),
        IsPreconnected C →
        (∀ q ∈ S ⟨k, Nat.lt_of_succ_lt hk⟩,
          TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x q) C) →
        let _ := Classical.decEq (Polynomial (MvPolynomial (Fin (k + 1)) ℝ))
        Nonempty (TauCeti.Delineation
          (fun (p : (S ⟨k + 1, hk⟩).image (MvPolynomial.finSuccEquiv ℝ (k + 1))) (x : C) ↦
            p.1.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.1))) := by
  rfl

/-- Sum of total degrees across an entire projection chain (`subsec:sotd`, `main.tex:126`). -/
def sotdChain {n : ℕ} {R : Type*} [CommSemiring R] (S : ProjChain n R) : ℕ :=
  ∑ i : Fin n, sotdSet (S i)

/-- The complexity-analysis upper bound on the maximum number of cells in a final CAD
`∏_{i=1}^n (2 D_{x_i}(S_i) + 1)` (Eq. 2, `eq:maxcellsinfinalCAD`, `main.tex:165-167`). -/
noncomputable def maxCellsBound {n : ℕ} {R : Type*} [CommSemiring R] (S : ProjChain n R) : ℕ :=
  ∏ i : Fin n, (2 * degreeSum 0 (S i) + 1)

/-- The dominant term `∏_{i=1}^n D_{x_i}(S_i)` of Eq. 2, called the multiplication of degree sum
(`mods`) (Eq. 3, `eq:mods`, `main.tex:172-175`). -/
noncomputable def modsScore {n : ℕ} {R : Type*} [CommSemiring R] (S : ProjChain n R) : ℕ :=
  ∏ i : Fin n, degreeSum 0 (S i)

/-- The expected-number-of-cells objective `∏_{i=1}^n (2 log_b(D_{x_i}(S_i) + 1) + 1)` in base
`b` (`logmods`, Eq. 4, `eq:logmods`, `main.tex:202-205`). -/
noncomputable def logmodsScoreBase (b : ℝ) {n : ℕ} {R : Type*} [CommSemiring R]
    (S : ProjChain n R) : ℝ :=
  ∏ i : Fin n, (2 * Real.logb b ((degreeSum 0 (S i) : ℝ) + 1) + 1)

/-- The natural-logarithm `logmods` objective `∏_{i=1}^n (2 log(D_{x_i}(S_i) + 1) + 1)`
(Eq. 4, `eq:logmods`, `main.tex:202-205`). -/
noncomputable def logmodsScore {n : ℕ} {R : Type*} [CommSemiring R]
    (S : ProjChain n R) : ℝ :=
  ∏ i : Fin n, (2 * Real.log ((degreeSum 0 (S i) : ℝ) + 1) + 1)

/-- Pure degree-vector form of the cell upper bound Eq. 2: `∏ i, (2 * d i + 1)`. -/
def maxCellsBoundOfDeg {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, (2 * d i + 1)

/-- Product formula for `maxCellsBoundOfDeg`. -/
theorem maxCellsBoundOfDeg_eq_prod {n : ℕ} (d : Fin n → ℕ) :
    maxCellsBoundOfDeg d = ∏ i : Fin n, (2 * d i + 1) := by
  rfl

/-- Pure degree-vector form of the dominant term Eq. 3: `∏ i, d i`. -/
def modsOfDeg {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, d i

/-- Product formula for `modsOfDeg`. -/
theorem modsOfDeg_eq_prod {n : ℕ} (d : Fin n → ℕ) :
    modsOfDeg d = ∏ i : Fin n, d i := by
  rfl

/-- Pure degree-vector form of `logmods` in base `b`: `∏ i, (2 * log_b(d i + 1) + 1)`. -/
noncomputable def logmodsBaseOfDeg (b : ℝ) {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, (2 * Real.logb b ((d i : ℝ) + 1) + 1)

/-- Product formula for `logmodsBaseOfDeg`. -/
theorem logmodsBaseOfDeg_eq_prod (b : ℝ) {n : ℕ} (d : Fin n → ℕ) :
    logmodsBaseOfDeg b d = ∏ i : Fin n, (2 * Real.logb b ((d i : ℝ) + 1) + 1) := by
  rfl

/-- Pure degree-vector form of natural-log `logmods`: `∏ i, (2 * log(d i + 1) + 1)`. -/
noncomputable def logmodsOfDeg {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, (2 * Real.log ((d i : ℝ) + 1) + 1)

/-- Product formula for `logmodsOfDeg`. -/
theorem logmodsOfDeg_eq_prod {n : ℕ} (d : Fin n → ℕ) :
    logmodsOfDeg d = ∏ i : Fin n, (2 * Real.log ((d i : ℝ) + 1) + 1) := by
  rfl

/-- Unshifted base-`b` log product `∏ i, (2 * log_b(d i) + 1)` (used to verify the numerical
discrepancy in `main.tex:207`). -/
noncomputable def logmodsUnshiftedBaseOfDeg (b : ℝ) {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, (2 * Real.logb b (d i : ℝ) + 1)

/-- Product formula for `logmodsUnshiftedBaseOfDeg`. -/
theorem logmodsUnshiftedBaseOfDeg_eq_prod (b : ℝ) {n : ℕ} (d : Fin n → ℕ) :
    logmodsUnshiftedBaseOfDeg b d = ∏ i : Fin n, (2 * Real.logb b (d i : ℝ) + 1) := by
  rfl

@[simp]
theorem maxCellsBound_zero {R : Type*} [CommSemiring R] (S : ProjChain 0 R) :
    maxCellsBound S = 1 := by
  simp [maxCellsBound]

@[simp]
theorem modsScore_zero {R : Type*} [CommSemiring R] (S : ProjChain 0 R) :
    modsScore S = 1 := by
  simp [modsScore]

@[simp]
theorem logmodsScore_zero {R : Type*} [CommSemiring R] (S : ProjChain 0 R) :
    logmodsScore S = 1 := by
  simp [logmodsScore]

@[simp]
theorem logmodsScoreBase_zero (b : ℝ) {R : Type*} [CommSemiring R] (S : ProjChain 0 R) :
    logmodsScoreBase b S = 1 := by
  simp [logmodsScoreBase]

/-- `maxCellsBound` is always positive (at least `1`). -/
theorem maxCellsBound_pos {n : ℕ} {R : Type*} [CommSemiring R] (S : ProjChain n R) :
    0 < maxCellsBound S :=
  Finset.prod_pos fun _ _ ↦ Nat.succ_pos _

/-- `maxCellsBound` agrees with `maxCellsBoundOfDeg` evaluated at the chain's degree sums. -/
theorem maxCellsBound_eq_ofDeg {n : ℕ} {R : Type*} [CommSemiring R] (S : ProjChain n R) :
    maxCellsBound S = maxCellsBoundOfDeg (fun i ↦ degreeSum 0 (S i)) := by
  rfl

/-- `modsScore` agrees with `modsOfDeg` evaluated at the chain's degree sums. -/
theorem modsScore_eq_ofDeg {n : ℕ} {R : Type*} [CommSemiring R] (S : ProjChain n R) :
    modsScore S = modsOfDeg (fun i ↦ degreeSum 0 (S i)) := by
  rfl

/-- `logmodsScore` agrees with `logmodsOfDeg` evaluated at the chain's degree sums. -/
theorem logmodsScore_eq_ofDeg {n : ℕ} {R : Type*} [CommSemiring R] (S : ProjChain n R) :
    logmodsScore S = logmodsOfDeg (fun i ↦ degreeSum 0 (S i)) := by
  rfl

/-- `logmodsScoreBase` agrees with `logmodsBaseOfDeg` evaluated at the chain's degree sums. -/
theorem logmodsScoreBase_eq_ofDeg (b : ℝ) {n : ℕ} {R : Type*} [CommSemiring R]
    (S : ProjChain n R) :
    logmodsScoreBase b S = logmodsBaseOfDeg b (fun i ↦ degreeSum 0 (S i)) := by
  rfl

/-- Factoring out the top level of `maxCellsBound` on a projection chain of `n + 1` levels. -/
theorem maxCellsBound_succ {n : ℕ} {R : Type*} [CommSemiring R] (S : ProjChain (n + 1) R) :
    maxCellsBound S =
      maxCellsBound (fun i : Fin n ↦ S i.castSucc) *
        (2 * degreeSum 0 (S (Fin.last n)) + 1) := by
  unfold maxCellsBound
  exact Fin.prod_univ_castSucc (fun i : Fin (n + 1) ↦ 2 * degreeSum 0 (S i) + 1)

/-- Monotonicity of `maxCellsBoundOfDeg` in the degree vector. -/
@[gcongr]
theorem maxCellsBoundOfDeg_mono {n : ℕ} {d₁ d₂ : Fin n → ℕ} (h : ∀ i, d₁ i ≤ d₂ i) :
    maxCellsBoundOfDeg d₁ ≤ maxCellsBoundOfDeg d₂ :=
  Finset.prod_le_prod fun i _ ↦ by
    have hi := h i
    omega

/-- Monotonicity of `modsOfDeg` in the degree vector. -/
@[gcongr]
theorem modsOfDeg_mono {n : ℕ} {d₁ d₂ : Fin n → ℕ} (h : ∀ i, d₁ i ≤ d₂ i) :
    modsOfDeg d₁ ≤ modsOfDeg d₂ :=
  Finset.prod_le_prod fun i _ ↦ h i

end ProjectionChains

/-! ### Evaluation Metrics (`subsec:metrics`, `main.tex:249-280`) -/

section Metrics

/-- Unshifted relative excess time `(h - o) / o` (`main.tex:252-255`). -/
noncomputable def rawMarkup (heuristicTime optimalTime : ℝ) : ℝ :=
  (heuristicTime - optimalTime) / optimalTime

/-- Ratio formula for `rawMarkup`. -/
theorem rawMarkup_eq_div (h o : ℝ) : rawMarkup h o = (h - o) / o := by
  rfl

/-- The **Markup** evaluation metric proposed in `main.tex:259-262`:
`((h + 1) - (o + 1)) / (o + 1)`. -/
noncomputable def markup (heuristicTime optimalTime : ℝ) : ℝ :=
  ((heuristicTime + 1) - (optimalTime + 1)) / (optimalTime + 1)

/-- Timeout penalty convention (`main.tex:276-280`): a completed run retains its recorded time,
while a timeout (`none`) under time limit `limit` is penalized as `2 * limit`. -/
def timeoutPenalizedTime (limit : ℝ) : Option ℝ → ℝ
  | some t => t
  | none => 2 * limit

@[simp]
theorem timeoutPenalizedTime_some (limit t : ℝ) :
    timeoutPenalizedTime limit (some t) = t := by
  rfl

@[simp]
theorem timeoutPenalizedTime_none (limit : ℝ) :
    timeoutPenalizedTime limit none = 2 * limit := by
  rfl

/-- Algebraic simplification of `markup` to `(h - o) / (o + 1)`. -/
theorem markup_eq_sub_div (h o : ℝ) : markup h o = (h - o) / (o + 1) := by
  unfold markup
  ring

@[simp]
theorem markup_self (t : ℝ) : markup t t = 0 := by
  rw [markup_eq_sub_div, sub_self, zero_div]

/-- `markup` is nonnegative whenever `0 ≤ o` and `o ≤ h`. -/
theorem markup_nonneg {h o : ℝ} (ho : 0 ≤ o) (hle : o ≤ h) : 0 ≤ markup h o := by
  rw [markup_eq_sub_div]
  exact div_nonneg (sub_nonneg.mpr hle) (by positivity)

end Metrics

end Papers.arxiv_2206_13480
