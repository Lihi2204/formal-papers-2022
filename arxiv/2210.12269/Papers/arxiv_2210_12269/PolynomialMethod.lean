module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Variations
   on the Missionaries and Cannibals Problem", arXiv:2210.12269,
   https://arxiv.org/abs/2210.12269. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12269.Defs
public import Papers.arxiv_2210_12269.DigraphAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The Polynomial Method for General River-Crossing Puzzles

Formalization of the Laurent-polynomial method for general `k`-species river-crossing puzzles
from Spahn and Zeilberger (`arXiv:2210.12269`), including the exact correspondence between
Laurent-polynomial coefficients and walk counts in the state digraph, the shortest-path and
unsolvability criteria, the specialization to the generalized Missionaries and Cannibals digraph,
and full verification of the worked `(3, 3, 2, 0)` and `(4, 4, 2, 0)` examples (including the
correction of the coefficient `1619` vs. `619` of `x₁³ x₂²` in `g₆`).

## Main declarations

- `Papers.arxiv_2210_12269.LaurentPoly`: canonical Laurent polynomial ring
  `AddMonoidAlgebra ℕ (Fin k → ℤ)`.
- `Papers.arxiv_2210_12269.RiverState`, `riverDigraph`: general `k`-species river-crossing
  digraph.
- `Papers.arxiv_2210_12269.crossingPoly`, `invCrossingPoly`, `cleanupOp`, `polyF`, `polyG`:
  crossing polynomials, linear clean-up operator `T`, and iterated polynomial sequences `f_i, g_i`.
- `Papers.arxiv_2210_12269.polyF_coeff_eq_card_walks`, `polyG_coeff_eq_card_walks`,
  `polyG_const_eq_walkCount`, `polyG_min_pos_iff`, `polyG_unsolvable_of_zero_le_states`:
  main correspondence and termination theorems for the polynomial method.
- `Papers.arxiv_2210_12269.mcPolyF`, `mcPolyG`, `mcPolyG_const_eq_mcWalkCount`: specialization
  to the generalized Missionaries and Cannibals digraph.
- `Papers.arxiv_2210_12269.classic3320_g6_const`, `classic3320_g6_coeff_3_2`,
  `classic3320_g6_coeff_3_2_ne_619`, `classic3320_poly_key_coeffs`: worked `(3, 3, 2, 0)`
  polynomial computations and erratum verification.
- `Papers.arxiv_2210_12269.mc4420_polyG_const_zero`, `mc4420_not_solvable_via_poly`:
  unsolvability of `(4, 4, 2, 0)` via the polynomial method.
-/

public section

namespace Papers.arxiv_2210_12269

open Digraph TauCeti

/-! ### Canonical Laurent Polynomials and General `k`-Species River-Crossing Digraph -/

/-- Canonical ring of Laurent polynomials in `k` indeterminates with natural-number coefficients. -/
abbrev LaurentPoly (k : ℕ) : Type := AddMonoidAlgebra ℕ (Fin k → ℤ)

/-- State space for a `k`-species river-crossing puzzle with species totals `A : Fin k → ℕ`:
the vector of counts at the starting bank together with the boat-location flag. -/
abbrev RiverState {k : ℕ} (A : Fin k → ℕ) : Type :=
  (∀ i : Fin k, Fin (A i + 1)) × Bool

/-- View a bounded bank vector `a : ∀ i, Fin (A i + 1)` as a `ℕ`-valued vector `Fin k → ℕ`. -/
def riverVec {k : ℕ} {A : Fin k → ℕ} (a : ∀ i : Fin k, Fin (A i + 1)) : Fin k → ℕ :=
  fun i ↦ (a i).val

@[simp]
lemma riverVec_apply {k : ℕ} {A : Fin k → ℕ} (a : ∀ i : Fin k, Fin (A i + 1)) (i : Fin k) :
    riverVec a i = (a i).val := by rfl

/-- Embed a `ℕ`-valued exponent vector `Fin k → ℕ` into `Fin k → ℤ`. -/
def natToIntVec {k : ℕ} (a : Fin k → ℕ) : Fin k → ℤ :=
  fun i ↦ (a i : ℤ)

@[simp]
lemma natToIntVec_apply {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    natToIntVec a i = (a i : ℤ) := by rfl

lemma natToIntVec_injective {k : ℕ} : Function.Injective (@natToIntVec k) :=
  fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i)

/-- Initial state `(A, true)` with all individuals and the boat on the starting bank. -/
def riverStart {k : ℕ} (A : Fin k → ℕ) : RiverState A :=
  (fun i ↦ ⟨A i, Nat.lt_succ_self (A i)⟩, true)

/-- Target state `(0, false)` with all individuals and the boat on the opposite bank. -/
def riverGoal {k : ℕ} (A : Fin k → ℕ) : RiverState A :=
  (fun i ↦ ⟨0, Nat.zero_lt_succ (A i)⟩, false)

@[simp]
lemma riverVec_riverStart {k : ℕ} (A : Fin k → ℕ) : riverVec (riverStart A).1 = A := by rfl

@[simp]
lemma riverVec_riverGoal {k : ℕ} (A : Fin k → ℕ) : riverVec (riverGoal A).1 = 0 := by rfl

@[simp]
lemma riverStart_snd {k : ℕ} (A : Fin k → ℕ) : (riverStart A).2 = true := by rfl

@[simp]
lemma riverGoal_snd {k : ℕ} (A : Fin k → ℕ) : (riverGoal A).2 = false := by rfl

/-- Canonical directed graph for a `k`-species river-crossing puzzle with totals `A`,
bank legality predicate `C`, and legal boat loads `boats`. -/
def riverDigraph {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) : Digraph (RiverState A) where
  Adj u v :=
    C (riverVec u.1) ∧ C (riverVec v.1) ∧
    ∃ b ∈ boats,
      (u.2 = true ∧ v.2 = false ∧ ∀ i, (v.1 i).val + b i = (u.1 i).val) ∨
      (u.2 = false ∧ v.2 = true ∧ ∀ i, (u.1 i).val + b i = (v.1 i).val)

lemma riverDigraph_adj_iff {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) (u v : RiverState A) :
    (riverDigraph A C boats).Adj u v ↔
      C (riverVec u.1) ∧ C (riverVec v.1) ∧
      ∃ b ∈ boats,
        (u.2 = true ∧ v.2 = false ∧ ∀ i, (v.1 i).val + b i = (u.1 i).val) ∨
        (u.2 = false ∧ v.2 = true ∧ ∀ i, (u.1 i).val + b i = (v.1 i).val) :=
  Iff.rfl

/-- Crossing polynomial `P(x₁, ..., xₖ) = ∑ b ∈ boats, x^b`. -/
noncomputable def crossingPoly {k : ℕ} (boats : Finset (Fin k → ℕ)) : LaurentPoly k :=
  ∑ b ∈ boats, AddMonoidAlgebra.single (natToIntVec b) (1 : ℕ)

lemma crossingPoly_def {k : ℕ} (boats : Finset (Fin k → ℕ)) :
    crossingPoly boats = ∑ b ∈ boats, AddMonoidAlgebra.single (natToIntVec b) (1 : ℕ) := by rfl

/-- Inverse crossing polynomial `P(x₁⁻¹, ..., xₖ⁻¹) = ∑ b ∈ boats, x^{-b}`. -/
noncomputable def invCrossingPoly {k : ℕ} (boats : Finset (Fin k → ℕ)) : LaurentPoly k :=
  ∑ b ∈ boats, AddMonoidAlgebra.single (-natToIntVec b) (1 : ℕ)

lemma invCrossingPoly_def {k : ℕ} (boats : Finset (Fin k → ℕ)) :
    invCrossingPoly boats = ∑ b ∈ boats, AddMonoidAlgebra.single (-natToIntVec b) (1 : ℕ) := by
  rfl

/-- Legal exponent predicate: every coordinate is nonnegative, bounded by `A i`, and the
resulting bank vector satisfies `C`. -/
def isLegalExponent {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (x : Fin k → ℤ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ i, (x i).toNat ≤ A i) ∧ C (fun i ↦ (x i).toNat)

lemma isLegalExponent_def {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (x : Fin k → ℤ) :
    isLegalExponent A C x ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, (x i).toNat ≤ A i) ∧ C (fun i ↦ (x i).toNat) :=
  Iff.rfl

/-- Linear clean-up operator `T` preserving monomials whose exponent vector is legal and
zeroing all other monomials. -/
noncomputable def cleanupOp {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop) :
    LaurentPoly k →ₗ[ℕ] LaurentPoly k := by
  classical
  exact
    { toFun := fun p ↦ AddMonoidAlgebra.ofCoeff (Finsupp.filter (isLegalExponent A C) p.coeff)
      map_add' := fun f g ↦ by
        rw [← AddMonoidAlgebra.coeff_inj]
        ext x
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.filter_apply, Finsupp.add_apply]
        split_ifs <;> rfl
      map_smul' := fun r f ↦ by
        rw [← AddMonoidAlgebra.coeff_inj]
        ext x
        simp only [AddMonoidAlgebra.coeff_smul, Finsupp.filter_apply, Finsupp.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

@[simp]
theorem cleanupOp_coeff {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (p : LaurentPoly k) (x : Fin k → ℤ) :
    (cleanupOp A C p).coeff x = by
      classical
      exact if isLegalExponent A C x then p.coeff x else 0 := by
  classical
  change (AddMonoidAlgebra.ofCoeff (Finsupp.filter (isLegalExponent A C) p.coeff)).coeff x = _
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]

theorem cleanupOp_single {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (x : Fin k → ℤ) (c : ℕ) :
    cleanupOp A C (AddMonoidAlgebra.single x c) = by
      classical
      exact if isLegalExponent A C x then AddMonoidAlgebra.single x c else 0 := by
  classical
  rw [← AddMonoidAlgebra.coeff_inj]
  ext y
  rw [cleanupOp_coeff]
  by_cases hx : isLegalExponent A C x <;> by_cases hy : isLegalExponent A C y
  · simp [hx, hy]
  · simp only [hx, hy, ↓reduceIte, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hxy
    · subst hxy; exact absurd hx hy
    · rfl
  · simp only [hx, hy, ↓reduceIte, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hxy
    · subst hxy; exact absurd hy hx
    · rfl
  · simp [hx, hy]

/-- Polynomial sequence `f_i(x₁, ..., xₖ)` representing states with the boat at the starting
bank after `2i` crossings. -/
noncomputable def polyF {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) : ℕ → LaurentPoly k
  | 0 => AddMonoidAlgebra.single (natToIntVec A) (1 : ℕ)
  | i + 1 =>
      cleanupOp A C (crossingPoly boats *
        cleanupOp A C (invCrossingPoly boats * polyF A C boats i))

/-- Polynomial sequence `g_i(x₁, ..., xₖ)` representing states with the boat at the opposite
bank after `2i - 1` crossings (with `g_0 = 0`). -/
noncomputable def polyG {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) : ℕ → LaurentPoly k
  | 0 => 0
  | i + 1 => cleanupOp A C (invCrossingPoly boats * polyF A C boats i)

@[simp]
lemma polyF_zero {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) :
    polyF A C boats 0 = AddMonoidAlgebra.single (natToIntVec A) (1 : ℕ) := by rfl

@[simp]
lemma polyG_zero {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) :
    polyG A C boats 0 = 0 := by rfl

lemma polyG_succ {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) (i : ℕ) :
    polyG A C boats (i + 1) =
      cleanupOp A C (invCrossingPoly boats * polyF A C boats i) := by rfl

lemma polyF_succ {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) (i : ℕ) :
    polyF A C boats (i + 1) =
      cleanupOp A C (crossingPoly boats * polyG A C boats (i + 1)) := by rfl

/-! ### Coefficient Formulas and Walk-Counting Correspondence -/

private lemma single_one_mul_coeff {k : ℕ} (e : Fin k → ℤ) (q : LaurentPoly k)
    (g : Fin k → ℤ) :
    (AddMonoidAlgebra.single e (1 : ℕ) * q).coeff g = q.coeff (g - e) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp only [one_mul]
  rw [Finsupp.sum]
  have hsum :
      ∑ a₂ ∈ q.coeff.support, (if e + a₂ = g then q.coeff a₂ else 0) =
        ∑ a₂ ∈ q.coeff.support, (if a₂ = g - e then q.coeff a₂ else 0) := by
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    have hiff : e + a₂ = g ↔ a₂ = g - e :=
      ⟨fun h ↦ by rw [← h, add_sub_cancel_left], fun h ↦ by rw [h, add_sub_cancel]⟩
    simp [hiff]
  rw [hsum, Finset.sum_ite_eq']
  by_cases hm : g - e ∈ q.coeff.support
  · simp [hm]
  · simp [hm, Finsupp.notMem_support_iff.mp hm]

private lemma sum_single_mul_coeff {k : ℕ} (boats : Finset (Fin k → ℕ))
    (φ : (Fin k → ℕ) → (Fin k → ℤ)) (q : LaurentPoly k) (g : Fin k → ℤ) :
    ((∑ b ∈ boats, AddMonoidAlgebra.single (φ b) (1 : ℕ)) * q).coeff g =
      ∑ b ∈ boats, q.coeff (g - φ b) := by
  classical
  induction boats using Finset.induction with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finset.sum_insert hb, single_one_mul_coeff, ih]

private lemma crossingPoly_mul_coeff {k : ℕ} (boats : Finset (Fin k → ℕ))
    (q : LaurentPoly k) (g : Fin k → ℤ) :
    (crossingPoly boats * q).coeff g = ∑ b ∈ boats, q.coeff (g - natToIntVec b) := by
  rw [crossingPoly_def]
  exact sum_single_mul_coeff boats natToIntVec q g

private lemma invCrossingPoly_mul_coeff {k : ℕ} (boats : Finset (Fin k → ℕ))
    (q : LaurentPoly k) (g : Fin k → ℤ) :
    (invCrossingPoly boats * q).coeff g = ∑ b ∈ boats, q.coeff (g + natToIntVec b) := by
  rw [invCrossingPoly_def]
  simpa [sub_neg_eq_add] using sum_single_mul_coeff boats (fun b ↦ -natToIntVec b) q g

private lemma polyF_coeff_eq_zero_of_not_legal {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) (hCA : C A) (i : ℕ) {x : Fin k → ℤ}
    (hx : ¬ isLegalExponent A C x) :
    (polyF A C boats i).coeff x = 0 := by
  classical
  cases i with
  | zero =>
    simp only [polyF_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with heq
    · exfalso; apply hx; subst heq
      exact ⟨fun j ↦ Int.natCast_nonneg (A j), fun j ↦ by simp, by simpa [natToIntVec] using hCA⟩
    · rfl
  | succ i =>
    rw [polyF_succ, cleanupOp_coeff]; simp [hx]

private lemma polyG_coeff_eq_zero_of_not_legal {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) (i : ℕ) {x : Fin k → ℤ}
    (hx : ¬ isLegalExponent A C x) :
    (polyG A C boats i).coeff x = 0 := by
  classical
  cases i with
  | zero => simp
  | succ i =>
    rw [polyG_succ, cleanupOp_coeff]; simp [hx]

private lemma riverWalk_boat_parity {k : ℕ} {A : Fin k → ℕ} {C : (Fin k → ℕ) → Prop}
    {boats : Finset (Fin k → ℕ)} {u v : RiverState A}
    (p : ArrowWalk (riverDigraph A C boats).AdjHom u v) :
    v.2 = (if p.length % 2 = 0 then u.2 else !u.2) := by
  induction p with
  | nil => simp
  | @cons t x q e ih =>
    have hflip : x.2 = !t.2 := by
      rcases e.down.2.2 with ⟨_, _, ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩⟩ <;> simp [h1, h2]
    have hlen : ArrowWalk.length (ArrowWalk.cons q e) = ArrowWalk.length q + 1 := rfl
    change x.2 = if ArrowWalk.length (ArrowWalk.cons q e) % 2 = 0 then u.2 else !u.2
    rw [hlen, hflip, ih]
    by_cases hpar : ArrowWalk.length q % 2 = 0
    · have hpar' : (ArrowWalk.length q + 1) % 2 ≠ 0 := by omega
      simp [hpar, hpar']
    · have hpar' : (ArrowWalk.length q + 1) % 2 = 0 := by omega
      simp [hpar, hpar']

private lemma isLegalExponent_natToIntVec_iff {k : ℕ} (A : Fin k → ℕ)
    (C : (Fin k → ℕ) → Prop) (a : ∀ i : Fin k, Fin (A i + 1)) :
    isLegalExponent A C (natToIntVec (riverVec a)) ↔ C (riverVec a) := by
  rw [isLegalExponent_def]
  have hfn : (fun i ↦ (natToIntVec (riverVec a) i).toNat) = riverVec a :=
    funext fun i ↦ Int.toNat_natCast (a i).val
  rw [hfn]
  exact ⟨fun ⟨_, _, hC⟩ ↦ hC, fun hC ↦
    ⟨fun i ↦ Int.natCast_nonneg _, fun i ↦ by
      simp only [natToIntVec_apply, riverVec_apply, Int.toNat_natCast]
      exact Nat.lt_succ_iff.mp (a i).isLt, hC⟩⟩

private lemma sum_eq_unique_term {α : Type*} [DecidableEq α] (s : Finset α) (a₀ : α)
    (P : α → Prop) [DecidablePred P] (v : α → ℕ) (huniq : ∀ a ∈ s, P a → a = a₀) :
    ∑ a ∈ s, (if P a then v a else 0) = if a₀ ∈ s ∧ P a₀ then v a₀ else 0 := by
  trans ∑ a ∈ s, if a = a₀ then (if P a₀ then v a₀ else 0) else 0
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    by_cases heq : a = a₀
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      split_ifs with hP
      · exact absurd (huniq a ha hP) heq
      · rfl
  · rw [Finset.sum_ite_eq']
    split_ifs <;> tauto

private lemma forward_step_sum {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) [DecidableRel (riverDigraph A C boats).Adj]
    (f : LaurentPoly k) (cnt : (∀ j : Fin k, Fin (A j + 1)) → ℕ)
    (hsupp : ∀ x, ¬ isLegalExponent A C x → f.coeff x = 0)
    (hcnt : ∀ u, f.coeff (natToIntVec (riverVec u)) = cnt u)
    (a : ∀ j : Fin k, Fin (A j + 1)) (ha : C (riverVec a)) :
    ∑ b ∈ boats, f.coeff (natToIntVec (riverVec a) + natToIntVec b) =
      ∑ u : ∀ j : Fin k, Fin (A j + 1),
        if (riverDigraph A C boats).Adj (u, true) (a, false) then cnt u else 0 := by
  classical
  have hlhs :
      ∑ b ∈ boats, f.coeff (natToIntVec (riverVec a) + natToIntVec b) =
        ∑ b ∈ boats, ∑ u : ∀ j : Fin k, Fin (A j + 1),
          if C (riverVec u) ∧ ∀ j, (a j).val + b j = (u j).val then cnt u else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hle : ∀ j, (a j).val + b j ≤ A j
    · let u₀ : ∀ j : Fin k, Fin (A j + 1) := fun j ↦ ⟨(a j).val + b j, Nat.lt_succ_of_le (hle j)⟩
      have hvec : natToIntVec (riverVec a) + natToIntVec b = natToIntVec (riverVec u₀) :=
        funext fun j ↦ by simp [u₀, natToIntVec, riverVec]
      have hsum := sum_eq_unique_term (Finset.univ : Finset (∀ j : Fin k, Fin (A j + 1))) u₀
        (fun u ↦ C (riverVec u) ∧ ∀ j, (a j).val + b j = (u j).val) cnt
        (fun u _ h ↦ funext fun j ↦ Fin.ext (h.2 j).symm)
      rw [hsum, hvec]
      have hcond : (u₀ ∈ Finset.univ ∧ C (riverVec u₀) ∧ ∀ j, (a j).val + b j = (u₀ j).val) ↔
          C (riverVec u₀) := by simp [u₀]
      simp only [hcond]
      split_ifs with hu₀
      · exact hcnt u₀
      · exact hsupp _ ((isLegalExponent_natToIntVec_iff A C u₀).not.mpr hu₀)
    · rw [Finset.sum_eq_zero fun u _ ↦ by
        split_ifs with h
        · exfalso; exact hle fun j ↦ by rw [h.2 j]; exact Nat.lt_succ_iff.mp (u j).isLt
        · rfl]
      refine hsupp _ fun ⟨_, hbound, _⟩ ↦ hle fun j ↦ ?_
      have hj := hbound j
      have htonat : ((natToIntVec (riverVec a) + natToIntVec b) j).toNat = (a j).val + b j := by
        have hcast : ((a j).val + b j : ℤ) = (natToIntVec (riverVec a) + natToIntVec b) j := by
          simp [natToIntVec, riverVec]
        rw [← hcast]; exact Int.toNat_natCast _
      rwa [htonat] at hj
  have hrhs :
      ∑ u : ∀ j : Fin k, Fin (A j + 1),
        (if (riverDigraph A C boats).Adj (u, true) (a, false) then cnt u else 0) =
        ∑ u : ∀ j : Fin k, Fin (A j + 1), ∑ b ∈ boats,
          if C (riverVec u) ∧ ∀ j, (a j).val + b j = (u j).val then cnt u else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    let b₀ : Fin k → ℕ := fun j ↦ (u j).val - (a j).val
    have hsum := sum_eq_unique_term boats b₀
      (fun b ↦ C (riverVec u) ∧ ∀ j, (a j).val + b j = (u j).val) (fun _ ↦ cnt u)
      (fun b _ h ↦ funext fun j ↦ by have := h.2 j; dsimp only [b₀]; omega)
    rw [hsum]
    have hadj : (riverDigraph A C boats).Adj (u, true) (a, false) ↔
        b₀ ∈ boats ∧ C (riverVec u) ∧ ∀ j, (a j).val + b₀ j = (u j).val := by
      rw [riverDigraph_adj_iff]
      constructor
      · rintro ⟨hu, _, b, hb, ⟨_, _, hadd⟩ | ⟨h1, _, _⟩⟩
        · have hbe : b = b₀ := funext fun j ↦ by
            have := hadd j; dsimp only [b₀] at this ⊢; omega
          subst hbe; exact ⟨hb, hu, hadd⟩
        · simp at h1
      · rintro ⟨hb₀, hu, hadd⟩; exact ⟨hu, ha, b₀, hb₀, Or.inl ⟨rfl, rfl, hadd⟩⟩
    simp [hadj]
  rw [hlhs, hrhs, Finset.sum_comm]

private lemma backward_step_sum {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) [DecidableRel (riverDigraph A C boats).Adj]
    (g : LaurentPoly k) (cnt : (∀ j : Fin k, Fin (A j + 1)) → ℕ)
    (hsupp : ∀ x, ¬ isLegalExponent A C x → g.coeff x = 0)
    (hcnt : ∀ u, g.coeff (natToIntVec (riverVec u)) = cnt u)
    (a : ∀ j : Fin k, Fin (A j + 1)) (ha : C (riverVec a)) :
    ∑ b ∈ boats, g.coeff (natToIntVec (riverVec a) - natToIntVec b) =
      ∑ u : ∀ j : Fin k, Fin (A j + 1),
        if (riverDigraph A C boats).Adj (u, false) (a, true) then cnt u else 0 := by
  classical
  have hlhs :
      ∑ b ∈ boats, g.coeff (natToIntVec (riverVec a) - natToIntVec b) =
        ∑ b ∈ boats, ∑ u : ∀ j : Fin k, Fin (A j + 1),
          if C (riverVec u) ∧ ∀ j, (u j).val + b j = (a j).val then cnt u else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hle : ∀ j, b j ≤ (a j).val
    · let u₀ : ∀ j : Fin k, Fin (A j + 1) := fun j ↦
        ⟨(a j).val - b j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a j).isLt⟩
      have hvec : natToIntVec (riverVec a) - natToIntVec b = natToIntVec (riverVec u₀) :=
        funext fun j ↦ by
          have := hle j; simp only [Pi.sub_apply, natToIntVec_apply, riverVec_apply, u₀]; omega
      have hsum := sum_eq_unique_term (Finset.univ : Finset (∀ j : Fin k, Fin (A j + 1))) u₀
        (fun u ↦ C (riverVec u) ∧ ∀ j, (u j).val + b j = (a j).val) cnt
        (fun u _ h ↦ funext fun j ↦ Fin.ext (by have := h.2 j; dsimp only [u₀]; omega))
      rw [hsum, hvec]
      have hcond : (u₀ ∈ Finset.univ ∧ C (riverVec u₀) ∧ ∀ j, (u₀ j).val + b j = (a j).val) ↔
          C (riverVec u₀) := by
        constructor
        · exact fun h ↦ h.2.1
        · intro hu₀
          exact ⟨Finset.mem_univ _, hu₀, fun j ↦ by have := hle j; dsimp only [u₀]; omega⟩
      simp only [hcond]
      split_ifs with hu₀
      · exact hcnt u₀
      · exact hsupp _ ((isLegalExponent_natToIntVec_iff A C u₀).not.mpr hu₀)
    · rw [Finset.sum_eq_zero fun u _ ↦ by
        split_ifs with h
        · exfalso; exact hle fun j ↦ by have := h.2 j; omega
        · rfl]
      refine hsupp _ fun ⟨hnonneg, _, _⟩ ↦ hle fun j ↦ ?_
      have hj := hnonneg j
      simp only [Pi.sub_apply, natToIntVec_apply, riverVec_apply] at hj
      omega
  have hrhs :
      ∑ u : ∀ j : Fin k, Fin (A j + 1),
        (if (riverDigraph A C boats).Adj (u, false) (a, true) then cnt u else 0) =
        ∑ u : ∀ j : Fin k, Fin (A j + 1), ∑ b ∈ boats,
          if C (riverVec u) ∧ ∀ j, (u j).val + b j = (a j).val then cnt u else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    let b₀ : Fin k → ℕ := fun j ↦ (a j).val - (u j).val
    have hsum := sum_eq_unique_term boats b₀
      (fun b ↦ C (riverVec u) ∧ ∀ j, (u j).val + b j = (a j).val) (fun _ ↦ cnt u)
      (fun b _ h ↦ funext fun j ↦ by have := h.2 j; dsimp only [b₀]; omega)
    rw [hsum]
    have hadj : (riverDigraph A C boats).Adj (u, false) (a, true) ↔
        b₀ ∈ boats ∧ C (riverVec u) ∧ ∀ j, (u j).val + b₀ j = (a j).val := by
      rw [riverDigraph_adj_iff]
      constructor
      · rintro ⟨hu, _, b, hb, ⟨h1, _, _⟩ | ⟨_, _, hadd⟩⟩
        · simp at h1
        · have hbe : b = b₀ := funext fun j ↦ by
            have := hadd j; dsimp only [b₀] at this ⊢; omega
          subst hbe; exact ⟨hb, hu, hadd⟩
      · rintro ⟨hb₀, hu, hadd⟩; exact ⟨hu, ha, b₀, hb₀, Or.inr ⟨rfl, rfl, hadd⟩⟩
    simp [hadj]
  rw [hlhs, hrhs, Finset.sum_comm]

private lemma polyF_and_polyG_coeff_eq_card_walks {k : ℕ} (A : Fin k → ℕ)
    (C : (Fin k → ℕ) → Prop) (boats : Finset (Fin k → ℕ)) (hCA : C A) (i : ℕ) :
    (∀ a : ∀ j : Fin k, Fin (A j + 1),
      (polyF A C boats i).coeff (natToIntVec (riverVec a)) =
        ((riverDigraph A C boats).finsetWalkLength (2 * i) (riverStart A) (a, true)).card) ∧
    (∀ a : ∀ j : Fin k, Fin (A j + 1),
      (polyG A C boats (i + 1)).coeff (natToIntVec (riverVec a)) =
        ((riverDigraph A C boats).finsetWalkLength
          (2 * i + 1) (riverStart A) (a, false)).card) := by
  classical
  have hstepG : ∀ (n : ℕ),
      (∀ u, (polyF A C boats n).coeff (natToIntVec (riverVec u)) =
        ((riverDigraph A C boats).finsetWalkLength (2 * n) (riverStart A) (u, true)).card) →
      ∀ a : ∀ j : Fin k, Fin (A j + 1),
        (polyG A C boats (n + 1)).coeff (natToIntVec (riverVec a)) =
          ((riverDigraph A C boats).finsetWalkLength
            (2 * n + 1) (riverStart A) (a, false)).card := by
    intro n hfn a
    rw [polyG_succ, cleanupOp_coeff, invCrossingPoly_mul_coeff,
      isLegalExponent_natToIntVec_iff, Digraph.card_finsetWalkLength_succ]
    by_cases ha : C (riverVec a)
    · simp only [ha, ↓reduceIte]
      rw [forward_step_sum A C boats (polyF A C boats n)
        (fun u ↦
          ((riverDigraph A C boats).finsetWalkLength (2 * n) (riverStart A) (u, true)).card)
        (fun x hx ↦ polyF_coeff_eq_zero_of_not_legal A C boats hCA n hx) hfn a ha,
        Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hfalse : ¬ (riverDigraph A C boats).Adj (u, false) (a, false) := by
        rintro ⟨_, _, _, _, ⟨h1, _, _⟩ | ⟨_, h2, _⟩⟩
        · simp at h1
        · simp at h2
      simp [hfalse]
    · simp only [ha, ↓reduceIte]
      exact (Finset.sum_eq_zero fun u _ ↦ by
        split_ifs with hadj
        · exact absurd hadj.2.1 ha
        · rfl).symm
  induction i with
  | zero =>
    have hf0 : ∀ a : ∀ j : Fin k, Fin (A j + 1),
        (polyF A C boats 0).coeff (natToIntVec (riverVec a)) =
          ((riverDigraph A C boats).finsetWalkLength 0 (riverStart A) (a, true)).card := by
      intro a
      simp only [polyF_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases ha : (a, true) = riverStart A
      · have ha' : a = (riverStart A).1 := congrArg Prod.fst ha
        have hvec : natToIntVec A = natToIntVec (riverVec a) := by
          rw [ha', riverVec_riverStart]
        rw [ha, Digraph.card_finsetWalkLength_zero_self]; simp [hvec]
      · have hvec : natToIntVec A ≠ natToIntVec (riverVec a) := fun heq ↦ ha (by
          have hv : A = riverVec a := natToIntVec_injective heq
          exact Prod.ext (funext fun j ↦ Fin.ext (congrFun hv j).symm) rfl)
        rw [Digraph.card_finsetWalkLength_zero_of_ne (riverDigraph A C boats) (Ne.symm ha)]
        simp [hvec]
    exact ⟨hf0, hstepG 0 hf0⟩
  | succ i ih =>
    have hfsucc : ∀ a : ∀ j : Fin k, Fin (A j + 1),
        (polyF A C boats (i + 1)).coeff (natToIntVec (riverVec a)) =
          ((riverDigraph A C boats).finsetWalkLength
            (2 * (i + 1)) (riverStart A) (a, true)).card := by
      intro a
      rw [polyF_succ, cleanupOp_coeff, crossingPoly_mul_coeff, isLegalExponent_natToIntVec_iff,
        show 2 * (i + 1) = (2 * i + 1) + 1 by omega, Digraph.card_finsetWalkLength_succ]
      by_cases ha : C (riverVec a)
      · simp only [ha, ↓reduceIte]
        rw [backward_step_sum A C boats (polyG A C boats (i + 1))
          (fun u ↦ ((riverDigraph A C boats).finsetWalkLength
            (2 * i + 1) (riverStart A) (u, false)).card)
          (fun x hx ↦ polyG_coeff_eq_zero_of_not_legal A C boats (i + 1) hx) ih.2 a ha,
          Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have htrue : ¬ (riverDigraph A C boats).Adj (u, true) (a, true) := by
          rintro ⟨_, _, _, _, ⟨_, h2, _⟩ | ⟨h1, _, _⟩⟩
          · simp at h2
          · simp at h1
        simp [htrue]
      · simp only [ha, ↓reduceIte]
        exact (Finset.sum_eq_zero fun u _ ↦ by
          split_ifs with hadj
          · exact absurd hadj.2.1 ha
          · rfl).symm
    exact ⟨hfsucc, hstepG (i + 1) hfsucc⟩

/-- The coefficient of `x^a` in `polyF A C boats i` equals the number of legal walks of length
`2 * i` from `(A, true)` to `(a, true)`. -/
theorem polyF_coeff_eq_card_walks {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) (hCA : C A) (i : ℕ) (a : ∀ j : Fin k, Fin (A j + 1)) :
    (polyF A C boats i).coeff (natToIntVec (riverVec a)) =
      ((riverDigraph A C boats).finsetWalkLength (2 * i) (riverStart A) (a, true)).card :=
  (polyF_and_polyG_coeff_eq_card_walks A C boats hCA i).1 a

/-- The coefficient of `x^a` in `polyG A C boats (i + 1)` equals the number of legal walks of
length `2 * i + 1` from `(A, true)` to `(a, false)`. -/
theorem polyG_coeff_eq_card_walks {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) (hCA : C A) (i : ℕ) (a : ∀ j : Fin k, Fin (A j + 1)) :
    (polyG A C boats (i + 1)).coeff (natToIntVec (riverVec a)) =
      ((riverDigraph A C boats).finsetWalkLength (2 * i + 1) (riverStart A) (a, false)).card :=
  (polyF_and_polyG_coeff_eq_card_walks A C boats hCA i).2 a

/-- For every `i ≥ 1`, the constant term of `polyG A C boats i` equals the number of legal
walks of length `2 * i - 1` from `(A, true)` to `(0, false)`. -/
theorem polyG_const_eq_walkCount {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) (hCA : C A) (i : ℕ) (hi : 1 ≤ i) :
    (polyG A C boats i).coeff 0 =
      ((riverDigraph A C boats).finsetWalkLength (2 * i - 1)
        (riverStart A) (riverGoal A)).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hzero : (0 : Fin k → ℤ) = natToIntVec (riverVec (riverGoal A).1) := funext fun _ ↦ rfl
  rw [hzero, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  exact polyG_coeff_eq_card_walks A C boats hCA m (riverGoal A).1

/-- Every walk from `riverStart A` to `riverGoal A` has odd length. -/
theorem odd_length_of_riverWalk_start_goal {k : ℕ} {A : Fin k → ℕ} {C : (Fin k → ℕ) → Prop}
    {boats : Finset (Fin k → ℕ)}
    (p : ArrowWalk (riverDigraph A C boats).AdjHom (riverStart A) (riverGoal A)) :
    p.length % 2 = 1 := by
  have hpar := riverWalk_boat_parity p
  simp only [riverStart_snd, riverGoal_snd, Bool.not_true] at hpar
  by_contra hne
  have hev : p.length % 2 = 0 := by omega
  simp [hev] at hpar

/-- Shortest-path criterion for the polynomial method: `i ≥ 1` is the smallest index with
nonzero constant term in `polyG A C boats i` iff the shortest-path distance from `(A, true)`
to `(0, false)` is `2 * i - 1`, in which case the number of shortest paths is
`(polyG A C boats i).coeff 0`. -/
theorem polyG_min_pos_iff {k : ℕ} (A : Fin k → ℕ) (C : (Fin k → ℕ) → Prop)
    (boats : Finset (Fin k → ℕ)) (hCA : C A) (i : ℕ) (hi : 1 ≤ i) :
    (riverDigraph A C boats).edist (riverStart A) (riverGoal A) = ((2 * i - 1 : ℕ) : ℕ∞) ↔
      0 < (polyG A C boats i).coeff 0 ∧
        ∀ j, 1 ≤ j → j < i → (polyG A C boats j).coeff 0 = 0 := by
  classical
  rw [edist_eq_coe_iff_adjMatrix_pow]
  have hcard : ∀ n : ℕ,
      ((riverDigraph A C boats).adjMatrix ℕ ^ n) (riverStart A) (riverGoal A) =
        ((riverDigraph A C boats).finsetWalkLength n (riverStart A) (riverGoal A)).card :=
    fun n ↦ by
      simpa using Digraph.adjMatrix_pow_apply_eq_card_finsetWalkLength
        (riverDigraph A C boats) ℕ n (riverStart A) (riverGoal A)
  rw [hcard (2 * i - 1), ← polyG_const_eq_walkCount A C boats hCA i hi]
  constructor
  · rintro ⟨hpos, hzero⟩
    refine ⟨hpos, fun j hj hlt ↦ ?_⟩
    rw [polyG_const_eq_walkCount A C boats hCA j hj, ← hcard (2 * j - 1)]
    exact hzero (2 * j - 1) (by omega)
  · rintro ⟨hpos, hzero⟩
    refine ⟨hpos, fun m hm ↦ ?_⟩
    by_cases hev : m % 2 = 0
    · rw [hcard m, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hlen : p.length = m := (Digraph.mem_finsetWalkLength_iff).mp hp
      have hodd := odd_length_of_riverWalk_start_goal p
      omega
    · let j := (m + 1) / 2
      have hj1 : 1 ≤ j := by omega
      rw [hcard m, show m = 2 * j - 1 by omega, ← polyG_const_eq_walkCount A C boats hCA j hj1]
      exact hzero j hj1 (by omega)

private lemma mem_vertices_legal_of_riverWalk_pos {k : ℕ} {A : Fin k → ℕ}
    {C : (Fin k → ℕ) → Prop} {boats : Finset (Fin k → ℕ)} {u v : RiverState A}
    (p : ArrowWalk (riverDigraph A C boats).AdjHom u v) (hp : 0 < p.length) :
    ∀ w ∈ p.vertices, C (riverVec w.1) := by
  induction p with
  | nil => simp at hp
  | @cons t x q e ih =>
    intro w hw
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hw
    rcases hw with hwq | rfl
    · cases q with
      | nil =>
        simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hwq
        subst hwq; exact e.down.1
      | cons _ _ => exact ih (Nat.succ_pos _) w hwq
    · exact e.down.2.1

/-- Unsolvability criterion for the polynomial method: if `T` is the number of legal bank states
and `(polyG A C boats i).coeff 0 = 0` for all `1 ≤ i ≤ T`, then `(0, false)` is unreachable from
`(A, true)`. -/
theorem polyG_unsolvable_of_zero_le_states {k : ℕ} (A : Fin k → ℕ)
    (C : (Fin k → ℕ) → Prop) [DecidablePred C] (boats : Finset (Fin k → ℕ)) (hCA : C A)
    (hzero : ∀ i, 1 ≤ i →
      i ≤ (Finset.univ.filter (fun a : ∀ j : Fin k, Fin (A j + 1) ↦ C (riverVec a))).card →
      (polyG A C boats i).coeff 0 = 0) :
    (riverDigraph A C boats).edist (riverStart A) (riverGoal A) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨p, hp⟩ := Digraph.exists_arrowWalk_length_eq_edist_of_ne_top hne
  have hpath : p.IsPath := isPath_of_length_eq_edist hp
  have hodd : p.length % 2 = 1 := odd_length_of_riverWalk_start_goal p
  have hpos : 0 < p.length := by omega
  let S : Finset (∀ j : Fin k, Fin (A j + 1)) := Finset.univ.filter fun a ↦ C (riverVec a)
  let legalStates : Finset (RiverState A) := S ×ˢ (Finset.univ : Finset Bool)
  have hsub : p.vertices.toFinset ⊆ legalStates := fun w hw ↦ by
    have hleg := mem_vertices_legal_of_riverWalk_pos p hpos w (List.mem_toFinset.mp hw)
    simp [legalStates, S, hleg]
  have hvlen : p.vertices.length = p.length + 1 := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      ArrowWalk.length_arrows]
  have hcard_le : p.length + 1 ≤ 2 * S.card := by
    have h1 := (List.toFinset_card_of_nodup ((ArrowWalk.isPath_def p).mp hpath)).symm
    have h2 : p.vertices.toFinset.card ≤ legalStates.card := Finset.card_le_card hsub
    have h3 : legalStates.card = S.card * 2 := by simp [legalStates]
    omega
  let i := (p.length + 1) / 2
  have hi1 : 1 ≤ i := by omega
  have hiS : i ≤ (Finset.univ.filter
      (fun a : ∀ j : Fin k, Fin (A j + 1) ↦ C (riverVec a))).card := by
    change i ≤ S.card; omega
  have h0 : (polyG A C boats i).coeff 0 = 0 := hzero i hi1 hiS
  rw [polyG_const_eq_walkCount A C boats hCA i hi1, show 2 * i - 1 = p.length by omega,
    Finset.card_eq_zero] at h0
  have hmem : p ∈ (riverDigraph A C boats).finsetWalkLength p.length (riverStart A) (riverGoal A) :=
    (Digraph.mem_finsetWalkLength_iff).mpr rfl
  rw [h0] at hmem
  exact Finset.notMem_empty p hmem

/-- Corollary matching the paper's `i ≤ T + 1` stopping bound. -/
theorem polyG_unsolvable_of_zero_le_states_succ {k : ℕ} (A : Fin k → ℕ)
    (C : (Fin k → ℕ) → Prop) [DecidablePred C] (boats : Finset (Fin k → ℕ)) (hCA : C A)
    (hzero : ∀ i, 1 ≤ i →
      i ≤ (Finset.univ.filter (fun a : ∀ j : Fin k, Fin (A j + 1) ↦ C (riverVec a))).card + 1 →
      (polyG A C boats i).coeff 0 = 0) :
    (riverDigraph A C boats).edist (riverStart A) (riverGoal A) = ⊤ :=
  polyG_unsolvable_of_zero_le_states A C boats hCA
    (fun i hi1 hiS ↦ hzero i hi1 (Nat.le_succ_of_le hiS))

/-! ### Specialization to Generalized Missionaries and Cannibals -/

/-- Two-species bank legality predicate for `mcDigraph M C B d`. -/
def mcBankPred (M C d : ℕ) (v : Fin 2 → ℕ) : Prop :=
  isLegalBank M C d (v 0) (v 1)

instance instDecidablePredMcBankPred (M C d : ℕ) : DecidablePred (mcBankPred M C d) :=
  fun v ↦ inferInstanceAs (Decidable (isLegalBank M C d (v 0) (v 1)))

/-- Finite set of legal two-species boat loads for capacity `B` and safety margin `d`. -/
def mcBoats (B d : ℕ) : Finset (Fin 2 → ℕ) :=
  ((Finset.univ : Finset (Fin (B + 1) × Fin (B + 1))).filter
    (fun p ↦ isLegalBoat B d p.1.val p.2.val)).image (fun p ↦ ![p.1.val, p.2.val])

/-- Polynomial sequence `f_i` for the `(M, C, B, d)` Missionaries and Cannibals puzzle. -/
noncomputable def mcPolyF (M C B d : ℕ) : ℕ → LaurentPoly 2 :=
  polyF ![M, C] (mcBankPred M C d) (mcBoats B d)

/-- Polynomial sequence `g_i` for the `(M, C, B, d)` Missionaries and Cannibals puzzle. -/
noncomputable def mcPolyG (M C B d : ℕ) : ℕ → LaurentPoly 2 :=
  polyG ![M, C] (mcBankPred M C d) (mcBoats B d)

/-- Coordinate equivalence between `MCState M C` and `RiverState ![M, C]`. -/
def mcRiverEquiv (M C : ℕ) : MCState M C ≃ RiverState ![M, C] where
  toFun s := (fun i ↦ match i with | ⟨0, _⟩ => s.1 | ⟨1, _⟩ => s.2.1, s.2.2)
  invFun s := (s.1 0, s.1 1, s.2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl

private lemma mem_mcBoats_iff (B d : ℕ) (b : Fin 2 → ℕ) :
    b ∈ mcBoats B d ↔ isLegalBoat B d (b 0) (b 1) := by
  simp only [mcBoats, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨e₁, _⟩, ⟨e₂, _⟩⟩, hboat, rfl⟩; simpa using hboat
  · intro hboat
    have he1 : b 0 < B + 1 := by have := hboat.2.1; omega
    have he2 : b 1 < B + 1 := by have := hboat.2.1; omega
    refine ⟨(⟨b 0, he1⟩, ⟨b 1, he2⟩), hboat, funext fun i ↦ by fin_cases i <;> rfl⟩

/-- Graph isomorphism between `mcDigraph M C B d` and the 2-species `riverDigraph`. -/
def mcRiverIso (M C B d : ℕ) :
    (mcDigraph M C B d).Iso (riverDigraph ![M, C] (mcBankPred M C d) (mcBoats B d)) where
  toEquiv := mcRiverEquiv M C
  map_rel_iff' := by
    intro u v
    rw [mcDigraph_adj_iff_exists_boat, riverDigraph_adj_iff]
    have hu : mcBankPred M C d (riverVec (mcRiverEquiv M C u).1) ↔ isLegalState M C d u := Iff.rfl
    have hv : mcBankPred M C d (riverVec (mcRiverEquiv M C v).1) ↔ isLegalState M C d v := Iff.rfl
    rw [hu, hv]
    constructor
    · rintro ⟨hlu, hlv, b, hb, hdir⟩
      rw [mem_mcBoats_iff] at hb
      refine ⟨hlu, hlv, b 0, b 1, hb, ?_⟩
      rcases hdir with ⟨h1, h2, hadd⟩ | ⟨h1, h2, hadd⟩
      · exact Or.inl ⟨h1, h2, hadd 0, hadd 1⟩
      · exact Or.inr ⟨h1, h2, hadd 0, hadd 1⟩
    · rintro ⟨hlu, hlv, e₁, e₂, hboat, hdir⟩
      refine ⟨hlu, hlv, ![e₁, e₂], (mem_mcBoats_iff B d ![e₁, e₂]).mpr (by simpa using hboat), ?_⟩
      rcases hdir with ⟨h1, h2, hm, hc⟩ | ⟨h1, h2, hm, hc⟩
      · refine Or.inl ⟨h1, h2, fun i ↦ ?_⟩
        fin_cases i
        · exact hm
        · exact hc
      · refine Or.inr ⟨h1, h2, fun i ↦ ?_⟩
        fin_cases i
        · exact hm
        · exact hc

private lemma mcRiverIso_mcStart (M C B d : ℕ) :
    mcRiverIso M C B d (mcStart M C) = riverStart ![M, C] :=
  Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl

private lemma mcRiverIso_mcGoal (M C B d : ℕ) :
    mcRiverIso M C B d (mcGoal M C) = riverGoal ![M, C] :=
  Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl

private lemma mcBankPred_init (M C d : ℕ) (hinit : 0 < M → 0 < C → C + d ≤ M) :
    mcBankPred M C d ![M, C] :=
  isLegalState_mcStart M C d hinit

/-- Coefficient of `x₁^m x₂^c` in `mcPolyF M C B d i` equals
`mcWalkDP M C B d (2 * i) (m, c, true)`. -/
theorem mcPolyF_coeff_eq_mcWalkDP (M C B d : ℕ) (hinit : 0 < M → 0 < C → C + d ≤ M)
    (i : ℕ) (m : Fin (M + 1)) (c : Fin (C + 1)) :
    (mcPolyF M C B d i).coeff ![(m.val : ℤ), (c.val : ℤ)] =
      mcWalkDP M C B d (2 * i) (m, c, true) := by
  let a : ∀ j : Fin 2, Fin ((![M, C] : Fin 2 → ℕ) j + 1) := (mcRiverEquiv M C (m, c, true)).1
  have hvec : ![(m.val : ℤ), (c.val : ℤ)] = natToIntVec (riverVec a) :=
    funext fun j ↦ by fin_cases j <;> rfl
  rw [hvec, mcPolyF, polyF_coeff_eq_card_walks ![M, C] (mcBankPred M C d) (mcBoats B d)
    (mcBankPred_init M C d hinit) i a]
  have hst : riverStart ![M, C] = mcRiverIso M C B d (mcStart M C) :=
    (mcRiverIso_mcStart M C B d).symm
  have hend : (a, true) = mcRiverIso M C B d (m, c, true) := rfl
  rw [hst, hend, Digraph.Iso.card_finsetWalkLength_eq, mcWalkDP_eq_card_finsetWalkLength]

/-- Coefficient of `x₁^m x₂^c` in `mcPolyG M C B d (i + 1)` equals
`mcWalkDP M C B d (2 * i + 1) (m, c, false)`. -/
theorem mcPolyG_coeff_eq_mcWalkDP (M C B d : ℕ) (hinit : 0 < M → 0 < C → C + d ≤ M)
    (i : ℕ) (m : Fin (M + 1)) (c : Fin (C + 1)) :
    (mcPolyG M C B d (i + 1)).coeff ![(m.val : ℤ), (c.val : ℤ)] =
      mcWalkDP M C B d (2 * i + 1) (m, c, false) := by
  let a : ∀ j : Fin 2, Fin ((![M, C] : Fin 2 → ℕ) j + 1) := (mcRiverEquiv M C (m, c, false)).1
  have hvec : ![(m.val : ℤ), (c.val : ℤ)] = natToIntVec (riverVec a) :=
    funext fun j ↦ by fin_cases j <;> rfl
  rw [hvec, mcPolyG, polyG_coeff_eq_card_walks ![M, C] (mcBankPred M C d) (mcBoats B d)
    (mcBankPred_init M C d hinit) i a]
  have hst : riverStart ![M, C] = mcRiverIso M C B d (mcStart M C) :=
    (mcRiverIso_mcStart M C B d).symm
  have hend : (a, false) = mcRiverIso M C B d (m, c, false) := rfl
  rw [hst, hend, Digraph.Iso.card_finsetWalkLength_eq, mcWalkDP_eq_card_finsetWalkLength]

/-- For `i ≥ 1`, the constant term of `mcPolyG M C B d i` equals
`mcWalkCount M C B d (2 * i - 1)`. -/
theorem mcPolyG_const_eq_mcWalkCount (M C B d : ℕ) (hinit : 0 < M → 0 < C → C + d ≤ M)
    (i : ℕ) (hi : 1 ≤ i) :
    (mcPolyG M C B d i).coeff 0 = mcWalkCount M C B d (2 * i - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hzero : (0 : Fin 2 → ℤ) = ![((0 : Fin (M + 1)).val : ℤ), ((0 : Fin (C + 1)).val : ℤ)] :=
    funext fun j ↦ by fin_cases j <;> rfl
  have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hzero, hsub, mcPolyG_coeff_eq_mcWalkDP M C B d hinit m 0 0, mcWalkCount_eq_mcWalkDP]
  rfl

private lemma mcPolyF_coeff_eq_mcTabGet (M C B d : ℕ) (hinit : 0 < M → 0 < C → C + d ≤ M)
    (i m c : ℕ) (hm : m < M + 1) (hc : c < C + 1) :
    (mcPolyF M C B d i).coeff ![(m : ℤ), (c : ℤ)] =
      mcTabGet (mcTab M C B d (2 * i)) m c := by
  have h1 := mcPolyF_coeff_eq_mcWalkDP M C B d hinit i ⟨m, hm⟩ ⟨c, hc⟩
  have h2 := mcTabGet_mcTab_eq_mcWalkDP M C B d (2 * i) ⟨m, hm⟩ ⟨c, hc⟩
  have hev : decide ((2 * i) % 2 = 0) = true := by simp [show (2 * i) % 2 = 0 by omega]
  rw [hev] at h2
  exact h1.trans h2.symm

private lemma mcPolyG_coeff_eq_mcTabGet (M C B d : ℕ) (hinit : 0 < M → 0 < C → C + d ≤ M)
    (i m c : ℕ) (hm : m < M + 1) (hc : c < C + 1) :
    (mcPolyG M C B d (i + 1)).coeff ![(m : ℤ), (c : ℤ)] =
      mcTabGet (mcTab M C B d (2 * i + 1)) m c := by
  have h1 := mcPolyG_coeff_eq_mcWalkDP M C B d hinit i ⟨m, hm⟩ ⟨c, hc⟩
  have h2 := mcTabGet_mcTab_eq_mcWalkDP M C B d (2 * i + 1) ⟨m, hm⟩ ⟨c, hc⟩
  have hodd : decide ((2 * i + 1) % 2 = 0) = false := by simp
  rw [hodd] at h2
  exact h1.trans h2.symm

/-! ### Worked Examples: `(3, 3, 2, 0)` (with `g₆` Erratum) and `(4, 4, 2, 0)` -/

/-- For `(3, 3, 2, 0)`, the constant term of `g_i` is `0` for `1 ≤ i ≤ 5`. -/
theorem classic3320_g_const_lt_six :
    ∀ i, 1 ≤ i → i ≤ 5 → (mcPolyG 3 3 2 0 i).coeff 0 = 0 := by
  intro i hi1 hi5
  refine (mcPolyG_const_eq_mcWalkCount 3 3 2 0 (by omega) i hi1).trans ?_
  rw [mcWalkCount_eq_mcTabGet_of_odd 3 3 2 0 (2 * i - 1) (by omega)]
  have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

/-- For `(3, 3, 2, 0)`, the constant term of `g₆` is `4`. -/
theorem classic3320_g6_const : (mcPolyG 3 3 2 0 6).coeff 0 = 4 := by
  refine (mcPolyG_const_eq_mcWalkCount 3 3 2 0 (by omega) 6 (by decide)).trans ?_
  rw [mcWalkCount_eq_mcTabGet_of_odd 3 3 2 0 11 (by decide)]
  decide

/-- Erratum correction: in `(3, 3, 2, 0)`, the coefficient of `x₁³ x₂²` in `g₆` is `1619`
(correcting the typo `619` in the printed display of `g₆`). -/
theorem classic3320_g6_coeff_3_2 : (mcPolyG 3 3 2 0 6).coeff ![3, 2] = 1619 :=
  (mcPolyG_coeff_eq_mcTabGet 3 3 2 0 (by omega) 5 3 2 (by decide) (by decide)).trans (by decide)

/-- Strict refutation of the printed coefficient `619` for `x₁³ x₂²` in `g₆` for `(3, 3, 2, 0)`. -/
theorem classic3320_g6_coeff_3_2_ne_619 : (mcPolyG 3 3 2 0 6).coeff ![3, 2] ≠ 619 := by
  rw [classic3320_g6_coeff_3_2]; decide

/-- Displayed monomial table for `g₁, f₁, ..., f₅, g₆` in the worked `(3, 3, 2, 0)` example,
with tuples `(isG, i, m, c, coeff)` (using the corrected coefficient `1619` for `x₁³ x₂²` in `g₆`).
-/
@[expose] def classic3320PolyTable : List (Bool × ℕ × ℕ × ℕ × ℕ) :=
  [(true, 1, 3, 2, 1), (true, 1, 3, 1, 1), (true, 1, 2, 2, 1),
   (false, 1, 3, 3, 3), (false, 1, 3, 2, 2),
   (true, 2, 3, 2, 3), (true, 2, 3, 1, 5), (true, 2, 2, 2, 5), (true, 2, 3, 0, 2),
   (false, 2, 3, 3, 13), (false, 2, 3, 2, 12), (false, 2, 3, 1, 2),
   (true, 3, 3, 2, 13), (true, 3, 3, 1, 25), (true, 3, 2, 2, 25), (true, 3, 3, 0, 14),
   (true, 3, 1, 1, 2),
   (false, 3, 3, 3, 63), (false, 3, 3, 2, 64), (false, 3, 3, 1, 16), (false, 3, 2, 2, 2),
   (true, 4, 3, 2, 63), (true, 4, 3, 1, 127), (true, 4, 2, 2, 127), (true, 4, 3, 0, 80),
   (true, 4, 1, 1, 18), (true, 4, 0, 2, 2),
   (false, 4, 3, 3, 317), (false, 4, 3, 2, 334), (false, 4, 3, 1, 98), (false, 4, 2, 2, 20),
   (false, 4, 0, 3, 2),
   (true, 5, 3, 2, 317), (true, 5, 3, 1, 651), (true, 5, 2, 2, 651), (true, 5, 3, 0, 432),
   (true, 5, 1, 1, 118), (true, 5, 0, 2, 22), (true, 5, 0, 1, 2),
   (false, 5, 3, 3, 1619), (false, 5, 3, 2, 1734), (false, 5, 3, 1, 550),
   (false, 5, 2, 2, 140), (false, 5, 0, 3, 24), (false, 5, 1, 1, 2), (false, 5, 0, 2, 2),
   (true, 6, 3, 2, 1619), (true, 6, 3, 1, 3353), (true, 6, 2, 2, 3353), (true, 6, 3, 0, 2284),
   (true, 6, 1, 1, 690), (true, 6, 0, 2, 164), (true, 6, 0, 1, 28), (true, 6, 0, 0, 4)]

private lemma classic3320PolyTable_check :
    classic3320PolyTable.all (fun t ↦
      t.2.2.1 < 4 && t.2.2.2.1 < 4 && (if t.1 then 1 ≤ t.2.1 else true) &&
      (mcTabGet (mcTab 3 3 2 0 (if t.1 then 2 * t.2.1 - 1 else 2 * t.2.1))
        t.2.2.1 t.2.2.2.1 == t.2.2.2.2)) = true := by
  decide

/-- Verification of every displayed monomial coefficient of `g₁, f₁, g₂, f₂, g₃, f₃, g₄, f₄,
g₅, f₅, g₆` in the worked `(3, 3, 2, 0)` calculation. -/
theorem classic3320_poly_key_coeffs :
    ∀ t ∈ classic3320PolyTable,
      (if t.1 then (mcPolyG 3 3 2 0 t.2.1).coeff ![(t.2.2.1 : ℤ), (t.2.2.2.1 : ℤ)]
       else (mcPolyF 3 3 2 0 t.2.1).coeff ![(t.2.2.1 : ℤ), (t.2.2.2.1 : ℤ)]) = t.2.2.2.2 := by
  rintro ⟨isG, i, m, c, val⟩ ht
  have hall := List.all_eq_true.mp classic3320PolyTable_check (isG, i, m, c, val) ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  rcases hall with ⟨⟨⟨hm, hc⟩, hi⟩, hval⟩
  cases isG
  · simp only [Bool.false_eq_true, ↓reduceIte] at hval ⊢
    exact (mcPolyF_coeff_eq_mcTabGet 3 3 2 0 (by omega) i m c hm hc).trans hval
  · simp only [↓reduceIte, decide_eq_true_eq] at hi hval ⊢
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hsub] at hval
    exact (mcPolyG_coeff_eq_mcTabGet 3 3 2 0 (by omega) j m c hm hc).trans hval

private lemma mc4420_tab_const_zero_le_27 :
    (List.range 14).all (fun k ↦ mcTabGet (mcTab 4 4 2 0 (2 * k + 1)) 0 0 == 0) = true := by
  decide

/-- For `(4, 4, 2, 0)`, the constant term of `g_i` vanishes for all `1 ≤ i ≤ 14`. -/
theorem mc4420_polyG_const_zero :
    ∀ i, 1 ≤ i → i ≤ 14 → (mcPolyG 4 4 2 0 i).coeff 0 = 0 := by
  intro i hi1 hi14
  refine (mcPolyG_const_eq_mcWalkCount 4 4 2 0 (by omega) i hi1).trans ?_
  rw [mcWalkCount_eq_mcTabGet_of_odd 4 4 2 0 (2 * i - 1) (by omega)]
  have hall := List.all_eq_true.mp mc4420_tab_const_zero_le_27 (i - 1)
    (List.mem_range.mpr (by omega))
  rw [← show 2 * (i - 1) + 1 = 2 * i - 1 by omega]
  exact beq_iff_eq.mp hall

/-- Second proof via the polynomial method that `(4, 4, 2, 0)` has no solutions:
all `14` constant terms `g₁(0), ..., g₁₄(0)` vanish while there are only `13` legal bank
states. -/
theorem mc4420_not_solvable_via_poly : ¬ mcSolvable 4 4 2 0 := by
  have hcard :
      (Finset.univ.filter
        (fun a : ∀ j : Fin 2, Fin ((![4, 4] : Fin 2 → ℕ) j + 1) ↦
          mcBankPred 4 4 0 (riverVec a))).card = 13 := by
    let e : (Fin 5 × Fin 5) ≃ (∀ j : Fin 2, Fin ((![4, 4] : Fin 2 → ℕ) j + 1)) :=
      { toFun := fun p j ↦ match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
        invFun := fun a ↦ (a 0, a 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun a ↦ funext fun j ↦ by fin_cases j <;> rfl }
    have hbij :
        (Finset.univ.filter
          (fun a : ∀ j : Fin 2, Fin ((![4, 4] : Fin 2 → ℕ) j + 1) ↦
            mcBankPred 4 4 0 (riverVec a))).card =
        (Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ isLegalBank 4 4 0 p.1.val p.2.val)).card := by
      symm
      refine Finset.card_bij (fun p _ ↦ e p)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun a ha ↦ ⟨e.symm a, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha,
          e.apply_symm_apply a⟩)
    rw [hbij]
    exact mc4420_legalBank_card
  have hed : (riverDigraph ![4, 4] (mcBankPred 4 4 0) (mcBoats 2 0)).edist
      (riverStart ![4, 4]) (riverGoal ![4, 4]) = ⊤ := by
    apply polyG_unsolvable_of_zero_le_states_succ ![4, 4] (mcBankPred 4 4 0) (mcBoats 2 0)
      (mcBankPred_init 4 4 0 (by omega))
    intro i hi1 hi
    rw [hcard] at hi
    exact mc4420_polyG_const_zero i hi1 hi
  rw [mcSolvable_def, mcMinLength_def, not_not]
  have hiso := Digraph.Iso.edist_eq (mcRiverIso 4 4 2 0) (mcStart 4 4) (mcGoal 4 4)
  change (riverDigraph ![4, 4] (mcBankPred 4 4 0) (mcBoats 2 0)).edist
      (mcRiverIso 4 4 2 0 (mcStart 4 4)) (mcRiverIso 4 4 2 0 (mcGoal 4 4)) = _ at hiso
  rw [mcRiverIso_mcStart, mcRiverIso_mcGoal, hed] at hiso
  exact hiso.symm

end Papers.arxiv_2210_12269
