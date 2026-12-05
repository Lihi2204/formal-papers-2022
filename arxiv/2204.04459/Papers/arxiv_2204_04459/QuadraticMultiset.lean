module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Yiasemides, "The Variance of the
   Sum of Two Squares over Intervals in $\mathbb{F}_q [T]$: I", arXiv:2204.04459 (v1),
   https://arxiv.org/abs/2204.04459. Original paper copyright (c) 2022 Michael Yiasemides,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Group.AddChar
public import Papers.arxiv_2204_04459.HankelPartitions

/-!
# Quadratic Value Multisets of Hankel Matrices over Finite Fields (Section 3.3)

Formalization under standard Lean axioms of Section 3.3 of Yiasemides (`arXiv:2204.04459v1`),
covering Minkowski multiset sumsets, the standard finite-field multisets `F_q`, `T_q`, `Z_q(k)`,
`S_q(λ)`, the matrix quadratic value multisets `MS(M)`, `MS_ℳ(M)`, `MS₁(M)`, and Lemmas 2–4
(with the required odd-characteristic hypothesis `ringChar F ≠ 2` for Lemmas 3 and 4, plus a
`ZMod 2` counterexample):

* `Papers.arxiv_2204_04459.minkowskiSum`, `Papers.arxiv_2204_04459.iterMinkowskiSum`,
  `Papers.arxiv_2204_04459.listMinkowskiSum`.
* `Papers.arxiv_2204_04459.fieldUnivMultiset`, `Papers.arxiv_2204_04459.fieldProdMultiset`,
  `Papers.arxiv_2204_04459.fieldZeroMultiset`, `Papers.arxiv_2204_04459.fieldSqMultiset`.
* `Papers.arxiv_2204_04459.quadMultiset`, `Papers.arxiv_2204_04459.monicQuadMultiset`,
  `Papers.arxiv_2204_04459.unitLeadQuadMultiset`,
  `Papers.arxiv_2204_04459.unitLeadQuadMultiset_eq_sum_monicQuadMultiset`.
* Lemma 2: `Papers.arxiv_2204_04459.quadMultiset_hankelRed`,
  `Papers.arxiv_2204_04459.monicQuadMultiset_hankelRed`,
  `Papers.arxiv_2204_04459.unitLeadQuadMultiset_hankelRed`,
  `Papers.arxiv_2204_04459.hankel_multisets_eq_hankelRed`.
* Lemma 3: `Papers.arxiv_2204_04459.IsLowerSkewTriangularHankel.quadMultiset_eq`,
  `Papers.arxiv_2204_04459.IsLowerSkewTriangularHankel.monicQuadMultiset_eq`,
  `Papers.arxiv_2204_04459.lowerSkewTriangularHankel_multisets`,
  `Papers.arxiv_2204_04459.quadMultiset_counterexample_char_two`.
* Lemma 4: `Papers.arxiv_2204_04459.HasHankelPartition.monicQuadMultiset_eq`,
  `Papers.arxiv_2204_04459.hankel_monicQuadMultiset_eq`.

## Source correspondence

* `Sums_of_Squares_p1_v1.tex`:
  * Section 3.3, lines 781–839 (`Definition 1`): `minkowskiSum`, `fieldUnivMultiset`,
    `fieldProdMultiset`, `fieldZeroMultiset`, `fieldSqMultiset`, `quadMultiset`,
    `monicQuadMultiset`, `unitLeadQuadMultiset`, `unitLeadQuadMultiset_eq_sum_monicQuadMultiset`.
  * Section 3.3, Lemma 2, lines 843–927 (`\label{lemma, multiset H equals multiset reduced H}`):
    `quadMultiset_hankelRed`, `monicQuadMultiset_hankelRed`, `unitLeadQuadMultiset_hankelRed`,
    `hankel_multisets_eq_hankelRed`.
  * Section 3.3, Lemma 3, lines 935–1038
    (`\label{lemma, multiset of nonstrict lower skew triang matr}`):
    `IsLowerSkewTriangularHankel.quadMultiset_eq`,
    `IsLowerSkewTriangularHankel.monicQuadMultiset_eq`, `lowerSkewTriangularHankel_multisets`,
    `quadMultiset_counterexample_char_two`.
  * Section 3.3, Lemma 4, lines 1050–1105 (`\label{lemma, multisets of Hankel matrices}`):
    `HasHankelPartition.monicQuadMultiset_eq`, `hankel_monicQuadMultiset_eq`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2204_04459

/-! ### 1. Minkowski multiset sumsets and additive-character multiplicativity -/


section MinkowskiSum

/-- The Minkowski sumset `A ⊞ B := [a + b : a ∈ A, b ∈ B]` of two multisets. -/
def minkowskiSum {α : Type*} [Add α] (A B : Multiset α) : Multiset α :=
  (A ×ˢ B).map fun p ↦ p.1 + p.2

/-- Definitional unfolding of `minkowskiSum`. -/
theorem minkowskiSum_def {α : Type*} [Add α] (A B : Multiset α) :
    minkowskiSum A B = (A ×ˢ B).map fun p ↦ p.1 + p.2 := rfl

@[simp] theorem zero_minkowskiSum {α : Type*} [Add α] (B : Multiset α) :
    minkowskiSum (0 : Multiset α) B = 0 := by simp [minkowskiSum]

@[simp] theorem minkowskiSum_zero {α : Type*} [Add α] (A : Multiset α) :
    minkowskiSum A 0 = 0 := by simp [minkowskiSum]

theorem cons_minkowskiSum {α : Type*} [Add α] (a : α) (A B : Multiset α) :
    minkowskiSum (a ::ₘ A) B = B.map (a + ·) + minkowskiSum A B := by
  simp [minkowskiSum, Multiset.cons_product, Multiset.map_add, Multiset.map_map]

theorem singleton_minkowskiSum {α : Type*} [Add α] (a : α) (B : Multiset α) :
    minkowskiSum ({a} : Multiset α) B = B.map (a + ·) := by
  rw [← Multiset.cons_zero, cons_minkowskiSum, zero_minkowskiSum, add_zero]

theorem minkowskiSum_singleton {α : Type*} [Add α] (A : Multiset α) (b : α) :
    minkowskiSum A {b} = A.map (· + b) := by
  simp [minkowskiSum, ← Multiset.cons_zero, Multiset.product_cons, Multiset.map_map]

@[simp, grind =] theorem card_minkowskiSum {α : Type*} [Add α] (A B : Multiset α) :
    (minkowskiSum A B).card = A.card * B.card := by simp [minkowskiSum]

/-- `{0}` is a left identity for `minkowskiSum`. -/
@[simp, grind =] theorem zero_minkowskiSum_singleton_zero {α : Type*} [AddZeroClass α]
    (A : Multiset α) : minkowskiSum ({0} : Multiset α) A = A := by simp [singleton_minkowskiSum]

/-- `{0}` is a right identity for `minkowskiSum`. -/
@[simp, grind =] theorem minkowskiSum_singleton_zero {α : Type*} [AddZeroClass α]
    (A : Multiset α) : minkowskiSum A {0} = A := by simp [minkowskiSum_singleton]

/-- Commutativity of `minkowskiSum` over an additive commutative magma. -/
theorem minkowskiSum_comm {α : Type*} [AddCommMagma α] (A B : Multiset α) :
    minkowskiSum A B = minkowskiSum B A := by
  rw [minkowskiSum_def, minkowskiSum_def, ← Multiset.map_swap_product A B, Multiset.map_map]
  congr 1; ext ⟨a, b⟩; exact add_comm a b

/-- Associativity of `minkowskiSum` over an additive semigroup. -/
theorem minkowskiSum_assoc {α : Type*} [AddSemigroup α] (A B C : Multiset α) :
    minkowskiSum (minkowskiSum A B) C = minkowskiSum A (minkowskiSum B C) := by
  simp [minkowskiSum, SProd.sprod, Multiset.product, Multiset.bind_assoc, Multiset.map_bind,
    Multiset.bind_map, Multiset.map_map, add_assoc]

/-- Convolution formula for multiplicities in a Minkowski multiset sum over a finite additive
abelian group. -/
@[simp] theorem count_minkowskiSum {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    (A B : Multiset α) (c : α) :
    (minkowskiSum A B).count c = ∑ x : α, A.count x * B.count (c - x) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [cons_minkowskiSum, Multiset.count_add, ih]
    have hmap : (B.map (a + ·)).count c = B.count (c - a) := by
      conv_lhs => rw [show c = a + (c - a) from (add_sub_cancel a c).symm]
      exact Multiset.count_map_eq_count' (a + ·) B (add_right_injective a) (c - a)
    have hsplit : ∀ x : α, (a ::ₘ A).count x * B.count (c - x) =
        (if x = a then B.count (c - a) else 0) + A.count x * B.count (c - x) := fun x ↦ by
      rw [Multiset.count_cons]; split_ifs with hxa <;> [subst hxa; skip] <;> ring
    rw [hmap]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Iterated `k`-fold Minkowski multiset sumset `k ⊡ A` (`0 ⊡ A = {0}`). -/
def iterMinkowskiSum {α : Type*} [AddZeroClass α] : ℕ → Multiset α → Multiset α
  | 0, _ => {0}
  | k + 1, A => minkowskiSum A (iterMinkowskiSum k A)

@[simp, grind =] theorem iterMinkowskiSum_zero {α : Type*} [AddZeroClass α] (A : Multiset α) :
    iterMinkowskiSum 0 A = {0} := rfl

@[simp, grind =] theorem iterMinkowskiSum_succ {α : Type*} [AddZeroClass α] (k : ℕ)
    (A : Multiset α) : iterMinkowskiSum (k + 1) A = minkowskiSum A (iterMinkowskiSum k A) := rfl

@[simp, grind =] theorem card_iterMinkowskiSum {α : Type*} [AddZeroClass α] (k : ℕ)
    (A : Multiset α) : (iterMinkowskiSum k A).card = A.card ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterMinkowskiSum_succ, card_minkowskiSum, ih, pow_succ']

/-- Addition law `(k₁ + k₂) ⊡ A = (k₁ ⊡ A) ⊞ (k₂ ⊡ A)` for iterated Minkowski sumsets. -/
theorem iterMinkowskiSum_add {α : Type*} [AddMonoid α] (k₁ k₂ : ℕ) (A : Multiset α) :
    iterMinkowskiSum (k₁ + k₂) A =
      minkowskiSum (iterMinkowskiSum k₁ A) (iterMinkowskiSum k₂ A) := by
  induction k₁ with
  | zero => simp
  | succ k₁ ih =>
    rw [Nat.succ_add, iterMinkowskiSum_succ, iterMinkowskiSum_succ, ih, minkowskiSum_assoc]

/-- Minkowski sumset of a list of multisets `L₁ ⊞ ⋯ ⊞ L_s` (`[] ↦ {0}`). -/
def listMinkowskiSum {α : Type*} [AddZeroClass α] (L : List (Multiset α)) : Multiset α :=
  L.foldr minkowskiSum {0}

@[simp, grind =] theorem listMinkowskiSum_nil {α : Type*} [AddZeroClass α] :
    listMinkowskiSum ([] : List (Multiset α)) = {0} := rfl

@[simp, grind =] theorem listMinkowskiSum_cons {α : Type*} [AddZeroClass α] (A : Multiset α)
    (L : List (Multiset α)) :
    listMinkowskiSum (A :: L) = minkowskiSum A (listMinkowskiSum L) := rfl

theorem listMinkowskiSum_append {α : Type*} [AddMonoid α] (L₁ L₂ : List (Multiset α)) :
    listMinkowskiSum (L₁ ++ L₂) =
      minkowskiSum (listMinkowskiSum L₁) (listMinkowskiSum L₂) := by
  induction L₁ with
  | nil => simp
  | cons A L₁ ih =>
    rw [List.cons_append, listMinkowskiSum_cons, listMinkowskiSum_cons, ih, minkowskiSum_assoc]

/-- An additive character converts a Minkowski multiset sum into a product of character sums. -/
@[simp] theorem sum_map_minkowskiSum_addChar {α R' : Type*} [AddMonoid α] [CommSemiring R']
    (ψ : AddChar α R') (A B : Multiset α) :
    ((minkowskiSum A B).map ψ).sum = (A.map ψ).sum * (B.map ψ).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [cons_minkowskiSum, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons,
      Multiset.sum_cons, add_mul, Multiset.map_map]
    congr 1
    rw [show (ψ ∘ fun b ↦ a + b) = fun b ↦ ψ a * ψ b from funext (ψ.map_add_eq_mul a),
      Multiset.sum_map_mul_left]

/-- An additive character sends a `k`-fold iterated Minkowski sumset to the `k`-th power of the
character sum. -/
@[simp] theorem sum_map_iterMinkowskiSum_addChar {α R' : Type*} [AddMonoid α] [CommSemiring R']
    (ψ : AddChar α R') (k : ℕ) (A : Multiset α) :
    ((iterMinkowskiSum k A).map ψ).sum = (A.map ψ).sum ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterMinkowskiSum_succ, sum_map_minkowskiSum_addChar, ih, pow_succ']

@[simp] theorem sum_map_listMinkowskiSum_addChar {α R' : Type*} [AddMonoid α] [CommSemiring R']
    (ψ : AddChar α R') (L : List (Multiset α)) :
    ((listMinkowskiSum L).map ψ).sum = (L.map fun A ↦ (A.map ψ).sum).prod := by
  induction L with
  | nil => simp
  | cons A L ih => simp [ih]

end MinkowskiSum


/-! ### 2. Standard finite-field multisets and character evaluations -/


section FiniteFieldMultisets

private theorem univ_val_map_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → γ) :
    (Finset.univ : Finset β).val.map g = (Finset.univ : Finset α).val.map (fun a ↦ g (e a)) := by
  have hu : (Finset.univ : Finset β) = (Finset.univ : Finset α).map e.toEmbedding := by ext; simp
  rw [hu, Finset.map_val, Multiset.map_map]; rfl

private theorem map_product_map {α β γ δ : Type*} (s : Multiset α) (t : Multiset β)
    (f : α → γ) (g : β → δ) : (s.map f) ×ˢ (t.map g) = (s ×ˢ t).map fun p ↦ (f p.1, g p.2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_product, ih, Multiset.map_map]

/-- The universe multiset `F_q := [a : a ∈ F]` containing each element of `F` with multiplicity
`1`. -/
def fieldUnivMultiset (F : Type*) [Fintype F] : Multiset F := (Finset.univ : Finset F).val
theorem fieldUnivMultiset_def (F : Type*) [Fintype F] :
    fieldUnivMultiset F = (Finset.univ : Finset F).val := rfl
@[simp, grind =] theorem card_fieldUnivMultiset (F : Type*) [Fintype F] :
    (fieldUnivMultiset F).card = Fintype.card F := Finset.card_univ
@[simp, grind =] theorem count_fieldUnivMultiset (F : Type*) [Fintype F] [DecidableEq F] (a : F) :
    (fieldUnivMultiset F).count a = 1 := Multiset.count_univ a

/-- The multiplication-table multiset `T_q := [u * v : u, v ∈ F]`. -/
def fieldProdMultiset (F : Type*) [Mul F] [Fintype F] : Multiset F :=
  ((Finset.univ ×ˢ Finset.univ : Finset (F × F)).val).map fun p ↦ p.1 * p.2
theorem fieldProdMultiset_def (F : Type*) [Mul F] [Fintype F] : fieldProdMultiset F =
    ((Finset.univ ×ˢ Finset.univ : Finset (F × F)).val).map fun p ↦ p.1 * p.2 := rfl
theorem fieldProdMultiset_eq_univ_map (F : Type*) [Mul F] [Fintype F] :
    fieldProdMultiset F = (Finset.univ : Finset (F × F)).val.map fun p ↦ p.1 * p.2 := by
  rw [fieldProdMultiset_def, Finset.univ_product_univ]
@[simp, grind =] theorem card_fieldProdMultiset (F : Type*) [Mul F] [Fintype F] :
    (fieldProdMultiset F).card = Fintype.card F * Fintype.card F := by simp [fieldProdMultiset]

/-- Over a finite field `F` of order `q`, `0` appears in `fieldProdMultiset F` with multiplicity
`2 * q - 1`. -/
@[simp] theorem count_fieldProdMultiset_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (fieldProdMultiset F).count 0 = 2 * Fintype.card F - 1 := by
  rw [fieldProdMultiset_eq_univ_map, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
  let A : Finset (F × F) := ({0} : Finset F) ×ˢ Finset.univ
  let B : Finset (F × F) := Finset.univ ×ˢ ({0} : Finset F)
  have hunion : (Finset.univ.filter fun p : F × F ↦ (0 : F) = p.1 * p.2) = A ∪ B := by
    ext ⟨u, v⟩; simp [A, B, eq_comm (a := (0 : F)), mul_eq_zero]
  have hinter : A ∩ B = {(0, 0)} := by ext ⟨u, v⟩; simp [A, B, eq_comm]
  have hie := Finset.card_union_add_card_inter A B
  rw [hinter, Finset.card_singleton] at hie
  have hAB : A.card = Fintype.card F ∧ B.card = Fintype.card F := ⟨by simp [A], by simp [B]⟩
  rw [hAB.1, hAB.2] at hie; rw [hunion]; omega

/-- Over a finite field `F` of order `q`, every nonzero `a ∈ Fˣ` appears in `fieldProdMultiset F`
with multiplicity `q - 1`. -/
theorem count_fieldProdMultiset_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) : (fieldProdMultiset F).count a = Fintype.card F - 1 := by
  rw [fieldProdMultiset_eq_univ_map, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
  let S := Finset.univ.filter fun p : F × F ↦ a = p.1 * p.2
  change S.card = Fintype.card F - 1
  let e : Fˣ ≃ {p : F × F // p ∈ S} :=
    { toFun := fun u ↦ ⟨((u : F), (u⁻¹ : F) * a), by simp [S]⟩
      invFun := fun p ↦ Units.mk0 p.1.1 fun h0 ↦
        ha (by simpa [h0] using (Finset.mem_filter.mp p.2).2)
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun p ↦ by
        have hp : a = p.1.1 * p.1.2 := (Finset.mem_filter.mp p.2).2
        have h1 : p.1.1 ≠ 0 := fun h0 ↦ ha (by simpa [h0] using hp)
        ext; · rfl
        · dsimp; rw [hp, inv_mul_cancel_left₀ h1] }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_units]

/-- The `k`-fold zero multiset `Z_q(k) := [0, …, 0]` (`k` copies of `0`). -/
def fieldZeroMultiset (F : Type*) [Zero F] (k : ℕ) : Multiset F := Multiset.replicate k 0
theorem fieldZeroMultiset_def (F : Type*) [Zero F] (k : ℕ) :
    fieldZeroMultiset F k = Multiset.replicate k 0 := rfl
@[simp, grind =] theorem card_fieldZeroMultiset (F : Type*) [Zero F] (k : ℕ) :
    (fieldZeroMultiset F k).card = k := Multiset.card_replicate k 0
theorem count_fieldZeroMultiset (F : Type*) [Zero F] [DecidableEq F] (k : ℕ) (a : F) :
    (fieldZeroMultiset F k).count a = if a = 0 then k else 0 := by
  rw [fieldZeroMultiset_def, Multiset.count_replicate]; by_cases ha : a = 0 <;> simp [ha, eq_comm]
@[simp] theorem fieldZeroMultiset_one (F : Type*) [Zero F] : fieldZeroMultiset F 1 = {0} :=
  Multiset.replicate_one 0
@[simp] theorem sum_map_fieldZeroMultiset_addChar {F R' : Type*} [AddMonoid F] [CommSemiring R']
    (ψ : AddChar F R') (k : ℕ) : ((fieldZeroMultiset F k).map ψ).sum = k := by
  simp [fieldZeroMultiset]

/-- The scaled squares multiset `S_q(c) := [c * a ^ 2 : a ∈ F]`. -/
def fieldSqMultiset (F : Type*) [Semiring F] [Fintype F] (c : F) : Multiset F :=
  (Finset.univ : Finset F).val.map fun a ↦ c * a ^ 2
theorem fieldSqMultiset_def (F : Type*) [Semiring F] [Fintype F] (c : F) :
    fieldSqMultiset F c = (Finset.univ : Finset F).val.map fun a ↦ c * a ^ 2 := rfl
@[simp, grind =] theorem card_fieldSqMultiset (F : Type*) [Semiring F] [Fintype F] (c : F) :
    (fieldSqMultiset F c).card = Fintype.card F := by simp [fieldSqMultiset]

/-- Over a finite field of odd characteristic (`ringChar F ≠ 2`), for every `μ ≠ 0`,
`S_q(μ) ⊞ S_q(-μ) = T_q`. -/
theorem fieldSqMultiset_minkowskiSum_neg {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {μ : F} (hμ : μ ≠ 0) :
    minkowskiSum (fieldSqMultiset F μ) (fieldSqMultiset F (-μ)) = fieldProdMultiset F := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  let e : F × F ≃ F × F :=
    { toFun := fun p ↦ (p.1 - p.2, μ * (p.1 + p.2))
      invFun := fun q ↦ ((2 : F)⁻¹ * (q.1 + μ⁻¹ * q.2), (2 : F)⁻¹ * (μ⁻¹ * q.2 - q.1))
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> dsimp <;> field_simp <;> ring
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> dsimp <;> field_simp <;> ring }
  rw [fieldSqMultiset_def, fieldSqMultiset_def, minkowskiSum_def,
    map_product_map, ← Finset.product_val, Finset.univ_product_univ, Multiset.map_map,
    fieldProdMultiset_eq_univ_map]
  conv_rhs => rw [univ_val_map_equiv e]
  congr 1; ext ⟨x, y⟩; dsimp [e]; ring

/-- Orthogonality of a nontrivial additive character on `fieldUnivMultiset F`:
`∑ b ∈ F_q, ψ(b) = 0`. -/
@[simp] theorem sum_map_fieldUnivMultiset_addChar {F R' : Type*} [AddGroup F] [Fintype F]
    [CommSemiring R'] [IsDomain R'] {ψ : AddChar F R'} (hψ : ψ ≠ 1) :
    ((fieldUnivMultiset F).map ψ).sum = 0 := by
  classical
  change ∑ a : F, ψ a = 0
  have hψ0 : ψ ≠ 0 := by rwa [← AddChar.one_eq_zero]
  rw [AddChar.sum_eq_ite, ite_eq_right hψ0]

/-- Evaluation of a nontrivial additive character on `fieldProdMultiset F` over a finite field:
`∑ b ∈ T_q, ψ(b) = q`. -/
@[simp] theorem sum_map_fieldProdMultiset_addChar {F R' : Type*} [Field F] [Fintype F]
    [CommSemiring R'] [IsDomain R'] {ψ : AddChar F R'} (hψ : ψ ≠ 1) :
    ((fieldProdMultiset F).map ψ).sum = Fintype.card F := by
  classical
  rw [fieldProdMultiset_eq_univ_map, Multiset.map_map]
  change ∑ p : F × F, ψ (p.1 * p.2) = Fintype.card F
  rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have h0 : ∑ v : F, ψ ((0 : F) * v) = Fintype.card F := by simp
  have hne : ∑ u ∈ Finset.univ.erase (0 : F), ∑ v : F, ψ (u * v) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      have hshift : ψ.mulShift u ≠ 0 := by
        rw [← AddChar.one_eq_zero]
        exact mt (ψ.mulShift_unit_eq_one_iff (IsUnit.mk0 u (Finset.mem_erase.mp hu).1)).mp hψ
      change ∑ v : F, (ψ.mulShift u) v = 0
      rw [AddChar.sum_eq_ite, ite_eq_right hshift]
  rw [h0, hne, add_zero]

end FiniteFieldMultisets

/-! ### 3. Matrix quadratic value multisets, congruence invariance, and block sumsets -/

section QuadMultisetDefs

/-- Full quadratic value multiset `MS(M) := [vᵀ M v : v ∈ R^n]` of a square matrix `M`. -/
def quadMultiset {R : Type*} [Semiring R] [Fintype R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Multiset R :=
  (Finset.univ : Finset (Fin n → R)).val.map fun v ↦ v ⬝ᵥ (M *ᵥ v)

theorem quadMultiset_def {R : Type*} [Semiring R] [Fintype R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    quadMultiset M = (Finset.univ : Finset (Fin n → R)).val.map fun v ↦ v ⬝ᵥ (M *ᵥ v) := rfl

@[simp, grind =] theorem card_quadMultiset {R : Type*} [Semiring R] [Fintype R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (quadMultiset M).card = Fintype.card R ^ n := by
  simp [quadMultiset]

@[simp] theorem quadMultiset_fin_zero {R : Type*} [Semiring R] [Fintype R]
    (M : Matrix (Fin 0) (Fin 0) R) : quadMultiset M = {0} := by simp [quadMultiset]

private theorem quadMultiset_leadingPrincipalSubmatrix_of_eq_zero {R : Type*} [Semiring R]
    [Fintype R]
    {n r : ℕ} (hr : r ≤ n) (hr0 : r = 0) (M : Matrix (Fin n) (Fin n) R) :
    quadMultiset (M.leadingPrincipalSubmatrix hr) = {0} := by
  subst hr0; exact quadMultiset_fin_zero _

/-- Monic quadratic value multiset `MS_ℳ(M) := [vᵀ M v : v ∈ R^(n-1) × {1}]` (empty when
`n = 0`). -/
def monicQuadMultiset {R : Type*} [Semiring R] [Fintype R] :
    ∀ {n : ℕ}, Matrix (Fin n) (Fin n) R → Multiset R
  | 0, _ => 0
  | m + 1, M =>
    (Finset.univ : Finset (Fin m → R)).val.map fun u ↦ Fin.snoc u 1 ⬝ᵥ (M *ᵥ Fin.snoc u 1)

@[simp] theorem monicQuadMultiset_fin_zero {R : Type*} [Semiring R] [Fintype R]
    (M : Matrix (Fin 0) (Fin 0) R) : monicQuadMultiset M = 0 := rfl

theorem monicQuadMultiset_succ_def {R : Type*} [Semiring R] [Fintype R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    monicQuadMultiset M =
      (Finset.univ : Finset (Fin m → R)).val.map fun u ↦ Fin.snoc u 1 ⬝ᵥ (M *ᵥ Fin.snoc u 1) :=
  rfl

@[simp] theorem card_monicQuadMultiset_succ {R : Type*} [Semiring R] [Fintype R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (monicQuadMultiset M).card = Fintype.card R ^ m := by simp [monicQuadMultiset_succ_def]

theorem card_monicQuadMultiset_of_pos {R : Type*} [Semiring R] [Fintype R] {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) R) : (monicQuadMultiset M).card = Fintype.card R ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); simp

/-- Canonical equivalence between `Fin m → R` and monic vectors
`{v : Fin (m + 1) → R // v (Fin.last m) = 1}` via `u ↦ Fin.snoc u 1`. -/
def monicSnocEquiv {R : Type*} [One R] (m : ℕ) :
    (Fin m → R) ≃ {v : Fin (m + 1) → R // v (Fin.last m) = 1} where
  toFun u := ⟨Fin.snoc u 1, by simp⟩
  invFun v := Fin.init v.1
  left_inv u := by simp
  right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by dsimp; rw [← hv, Fin.snoc_init_self])

/-- Identification of `monicQuadMultiset M` on `(m + 1) × (m + 1)` matrices with filtering
`Fin (m + 1) → R` by `v (Fin.last m) = 1`. -/
theorem monicQuadMultiset_eq_map_filter {R : Type*} [Semiring R] [Fintype R] [DecidableEq R]
    {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    monicQuadMultiset M =
      ((Finset.univ.filter fun v : Fin (m + 1) → R ↦ v (Fin.last m) = 1).val).map
        fun v ↦ v ⬝ᵥ (M *ᵥ v) := by
  let S := Finset.univ.filter fun v : Fin (m + 1) → R ↦ v (Fin.last m) = 1
  let emb : (Fin m → R) ↪ Fin (m + 1) → R :=
    ⟨fun u ↦ Fin.snoc u 1, fun u₁ u₂ h ↦ by have := congrArg Fin.init h; simpa using this⟩
  have hS : S = Finset.univ.map emb := by
    ext v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hv ↦ ⟨Fin.init v, by have h := Fin.snoc_init_self v; rwa [hv] at h⟩,
      by rintro ⟨u, rfl⟩; exact Fin.snoc_last (α := fun _ ↦ R) 1 u⟩
  change _ = S.val.map _; rw [hS, Finset.map_val, Multiset.map_map]; rfl

/-- Unit-leading-coordinate quadratic value multiset
`MS₁(M) := [vᵀ M v : v ∈ R^n, vecLastNonzero v = 1]`. -/
noncomputable def unitLeadQuadMultiset {R : Type*} [Semiring R] [Fintype R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Multiset R :=
  let _ := Classical.decEq R
  ((Finset.univ.filter fun v : Fin n → R ↦ vecLastNonzero v = 1).val).map
    fun v ↦ v ⬝ᵥ (M *ᵥ v)

theorem unitLeadQuadMultiset_def {R : Type*} [Semiring R] [Fintype R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    unitLeadQuadMultiset M =
      let _ := Classical.decEq R
      ((Finset.univ.filter fun v : Fin n → R ↦ vecLastNonzero v = 1).val).map
        fun v ↦ v ⬝ᵥ (M *ᵥ v) := rfl

private theorem dotProduct_mulVec_padZero {R : Type*} [Semiring R] {n r : ℕ} (hr : r ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (w : Fin r → R) :
    let v : Fin n → R := fun i ↦ if hi : i.1 < r then w ⟨i.1, hi⟩ else 0
    v ⬝ᵥ (M *ᵥ v) = w ⬝ᵥ (M.leadingPrincipalSubmatrix hr *ᵥ w) := by
  intro v
  have hsub : ∀ {f : Fin n → R}, (∀ i : Fin n, ¬ i.1 < r → f i = 0) →
      ∑ i : Fin n, f i = ∑ i : Fin r, f (Fin.castLE hr i) := fun {f} hf ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr))),
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)]
    exact fun i _ hi ↦ hf i fun hlt ↦
      hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
  simp only [dotProduct, Matrix.mulVec]
  rw [hsub fun i hi ↦ by simp [v, hi]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show v (Fin.castLE hr i) = w i by simp [v, i.2]]
  congr 1; rw [hsub fun j hj ↦ by simp [v, hj]]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [v, j.2, Matrix.leadingPrincipalSubmatrix_apply]

/-- Decomposition `MS₁(M) = ⊎_{k : Fin n} MS_ℳ(M[k + 1; k + 1])` over any nontrivial finite
semiring. -/
theorem unitLeadQuadMultiset_eq_sum_monicQuadMultiset {R : Type*} [Semiring R] [Fintype R]
    [Nontrivial R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    unitLeadQuadMultiset M =
      ∑ k : Fin n, monicQuadMultiset (M.leadingPrincipalSubmatrix (Nat.succ_le_of_lt k.2)) := by
  classical
  let S : Fin n → Finset (Fin n → R) := fun k ↦
    Finset.univ.filter fun v ↦ v k = 1 ∧ ∀ i : Fin n, k < i → v i = 0
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) S := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro v hv₁ hv₂
    have h₁ := (Finset.mem_filter.mp hv₁).2; have h₂ := (Finset.mem_filter.mp hv₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact one_ne_zero (h₂.1.symm.trans (h₁.2 k₂ hlt))
    · exact one_ne_zero (h₁.1.symm.trans (h₂.2 k₁ hgt))
  have hunion : (Finset.univ.filter fun v : Fin n → R ↦ vecLastNonzero v = 1) =
      Finset.univ.disjiUnion S hdisj := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_disjiUnion, S]
    refine ⟨fun hv1 ↦ ?_, fun ⟨k, hk1, hk_van⟩ ↦ ?_⟩
    · obtain ⟨k, _, hk_van, hlast⟩ := exists_last_nonzero_index (v := v) fun h0 ↦
        one_ne_zero (hv1.symm.trans (vecLastNonzero_eq_zero_of_eq_zero h0))
      exact ⟨k, ⟨hlast.symm.trans hv1, hk_van⟩⟩
    · rw [vecLastNonzero_eq_of_lt_eq_zero (hk1 ▸ one_ne_zero) hk_van, hk1]
  have hpiece : ∀ k : Fin n, (S k).val.map (fun v ↦ v ⬝ᵥ (M *ᵥ v)) =
      monicQuadMultiset (M.leadingPrincipalSubmatrix (Nat.succ_le_of_lt k.2)) := fun k ↦ by
    let padFn (u : Fin k.1 → R) (i : Fin n) : R :=
      if hi : i.1 < k.1 + 1 then Fin.snoc (α := fun _ ↦ R) u 1 ⟨i.1, hi⟩ else 0
    have hpad_inj : Function.Injective padFn := fun u₁ u₂ h ↦ by
      ext j; have hj := congrFun h ⟨j.1, by omega⟩
      simp only [padFn, show j.1 < k.1 + 1 by omega, ↓reduceDIte] at hj
      exact (Fin.snoc_castSucc (α := fun _ ↦ R) 1 u₁ j).symm.trans
        (hj.trans (Fin.snoc_castSucc (α := fun _ ↦ R) 1 u₂ j))
    let pad : (Fin k.1 → R) ↪ Fin n → R := ⟨padFn, hpad_inj⟩
    have hSk : S k = Finset.univ.map pad := by
      ext v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun ⟨hvk, hvan⟩ ↦ ⟨fun j ↦ v ⟨j.1, by omega⟩, ?_⟩, fun ⟨u, hvu⟩ ↦ ?_⟩
      · ext i; change padFn _ i = v i; dsimp only [padFn]
        by_cases hi : i.1 < k.1 + 1
        · rw [dite_eq_left hi]
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
          · rw [show (⟨i.1, hi⟩ : Fin (k.1 + 1)) = Fin.last k.1 from Fin.ext heq, Fin.snoc_last,
              Fin.ext heq, hvk]
          · rw [show (⟨i.1, hi⟩ : Fin (k.1 + 1)) = (⟨i.1, hlt⟩ : Fin k.1).castSucc from rfl,
              Fin.snoc_castSucc]
        · rw [dite_eq_right hi]; exact (hvan i (Fin.lt_def.mpr (by omega))).symm
      · subst hvu
        refine ⟨?_, fun i hi ↦ dite_eq_right (by have : k.1 < i.1 := hi; omega)⟩
        change padFn u k = 1; dsimp only [padFn]
        rw [dite_eq_left (Nat.lt_succ_self k.1)]; exact Fin.snoc_last (α := fun _ ↦ R) 1 u
    rw [hSk, Finset.map_val, Multiset.map_map, monicQuadMultiset_succ_def]
    congr 1; ext u; exact dotProduct_mulVec_padZero (Nat.succ_le_of_lt k.2) M (Fin.snoc u 1)
  change ((Finset.univ.filter fun v : Fin n → R ↦ vecLastNonzero v = 1).val).map _ = _
  rw [hunion, Finset.disjiUnion_val, Multiset.map_bind]
  change ((Finset.univ : Finset (Fin n)).val.map fun k ↦
    (S k).val.map fun v ↦ v ⬝ᵥ (M *ᵥ v)).sum = _
  simp_rw [hpiece]; rfl

private theorem dotProduct_congr_mul_mul_transpose {R : Type*} [CommSemiring R] {n : ℕ}
    (L M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    v ⬝ᵥ ((L * M * Lᵀ) *ᵥ v) = (Lᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Lᵀ *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Lower-unitriangular congruence invariance of `quadMultiset`. -/
theorem quadMultiset_mul_mul_transpose {R : Type*} [CommRing R] [Fintype R]
    {n : ℕ} {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular)
    (M : Matrix (Fin n) (Fin n) R) : quadMultiset (L * M * Lᵀ) = quadMultiset M := by
  rw [quadMultiset_def, quadMultiset_def,
    univ_val_map_equiv (transposeMulVecEquiv hL).toEquiv (fun w ↦ w ⬝ᵥ (M *ᵥ w))]
  congr 1; ext v; dsimp; rw [transposeMulVecEquiv_apply hL, dotProduct_congr_mul_mul_transpose]

/-- Lower-unitriangular congruence invariance of `monicQuadMultiset`. -/
theorem monicQuadMultiset_mul_mul_transpose {R : Type*} [CommRing R]
    [Fintype R] {n : ℕ} {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular)
    (M : Matrix (Fin n) (Fin n) R) : monicQuadMultiset (L * M * Lᵀ) = monicQuadMultiset M := by
  cases n with
  | zero => rfl
  | succ m =>
    let e : (Fin m → R) ≃ (Fin m → R) :=
      (monicSnocEquiv m).trans ((monicVecEquiv hL).trans (monicSnocEquiv m).symm)
    rw [monicQuadMultiset_succ_def, monicQuadMultiset_succ_def,
      univ_val_map_equiv e (fun u ↦ Fin.snoc u 1 ⬝ᵥ (M *ᵥ Fin.snoc u 1))]
    congr 1; ext u
    have hsnoc : Fin.snoc (α := fun _ ↦ R) (e u) 1 = Lᵀ *ᵥ Fin.snoc u 1 :=
      (congrArg Subtype.val ((monicSnocEquiv m).right_inv
        (monicVecEquiv hL (monicSnocEquiv m u)))).trans
        (transposeMulVecEquiv_apply hL (Fin.snoc u 1))
    rw [hsnoc, dotProduct_congr_mul_mul_transpose]

/-- Lower-unitriangular congruence invariance of `unitLeadQuadMultiset`. -/
theorem unitLeadQuadMultiset_mul_mul_transpose {R : Type*} [CommRing R]
    [Fintype R] {n : ℕ} {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsUpperUnitriangular)
    (M : Matrix (Fin n) (Fin n) R) :
    unitLeadQuadMultiset (L * M * Lᵀ) = unitLeadQuadMultiset M := by
  classical
  let S := Finset.univ.filter fun v : Fin n → R ↦ vecLastNonzero v = 1
  change S.val.map (fun v ↦ v ⬝ᵥ ((L * M * Lᵀ) *ᵥ v)) = S.val.map (fun v ↦ v ⬝ᵥ (M *ᵥ v))
  let emb : (Fin n → R) ↪ (Fin n → R) := (transposeMulVecEquiv hL).toEquiv.toEmbedding
  have hS : S = S.map emb := by
    ext w
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
      Equiv.toEmbedding_apply]
    refine ⟨fun hw ↦ ⟨(transposeMulVecEquiv hL).symm w, ?_,
        (transposeMulVecEquiv hL).apply_symm_apply w⟩, ?_⟩
    · have h1 := vecLastNonzero_transpose_mulVec hL ((transposeMulVecEquiv hL).symm w)
      rw [← transposeMulVecEquiv_apply hL, (transposeMulVecEquiv hL).apply_symm_apply] at h1
      exact h1.symm.trans hw
    · rintro ⟨v, hv, rfl⟩
      change vecLastNonzero (transposeMulVecEquiv hL v) = 1
      rw [transposeMulVecEquiv_apply hL, vecLastNonzero_transpose_mulVec hL, hv]
  conv_rhs => rw [hS, Finset.map_val, Multiset.map_map]
  congr 1; ext v; dsimp [emb]
  rw [transposeMulVecEquiv_apply hL, dotProduct_congr_mul_mul_transpose]

/-- `hankelRed` preserves `quadMultiset` for every square matrix over a finite field. -/
@[simp] theorem quadMultiset_hankelRed {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) F) : quadMultiset (hankelRed H) = quadMultiset H :=
  quadMultiset_mul_mul_transpose (isUpperUnitriangular_transpose_hankelElim H) H

/-- `hankelRed` preserves `monicQuadMultiset` for every square matrix over a finite field. -/
@[simp] theorem monicQuadMultiset_hankelRed {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) F) : monicQuadMultiset (hankelRed H) = monicQuadMultiset H :=
  monicQuadMultiset_mul_mul_transpose (isUpperUnitriangular_transpose_hankelElim H) H

/-- `hankelRed` preserves `unitLeadQuadMultiset` for every square matrix over a finite field. -/
@[simp] theorem unitLeadQuadMultiset_hankelRed {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) F) :
    unitLeadQuadMultiset (hankelRed H) = unitLeadQuadMultiset H :=
  unitLeadQuadMultiset_mul_mul_transpose (isUpperUnitriangular_transpose_hankelElim H) H

/-- **Section 3.3, Lemma 2**: for any square matrix `H` over a finite field `F`, `H` and its
reduced form `hankelRed H` have identical full, monic, and unit-leading quadratic value
multisets. -/
theorem hankel_multisets_eq_hankelRed {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) F) :
    quadMultiset H = quadMultiset (hankelRed H) ∧
      monicQuadMultiset H = monicQuadMultiset (hankelRed H) ∧
      unitLeadQuadMultiset H = unitLeadQuadMultiset (hankelRed H) :=
  ⟨(quadMultiset_hankelRed H).symm,
    (monicQuadMultiset_hankelRed H).symm,
    (unitLeadQuadMultiset_hankelRed H).symm⟩

private def splitVecEquiv {R : Type*} {m r n : ℕ} (hmr : m + r = n) :
    ((Fin m → R) × (Fin r → R)) ≃ (Fin n → R) where
  toFun p i := if hi : i.1 < m then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - m, by omega⟩
  invFun v := (fun i ↦ v ⟨i.1, by omega⟩, fun j ↦ v ⟨m + j.1, by omega⟩)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext i; · simp [i.2]
    · simp only [show ¬ m + i.1 < m by omega, ↓reduceDIte]; congr 1; ext; simp
  right_inv v := by ext i; dsimp; split_ifs with hi <;> [rfl; (congr 1; ext; simp; omega)]

private theorem dotProduct_finBlockDiag2_splitVec {R : Type*} [Semiring R] {m r n : ℕ}
    (hmr : m + r = n) (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R)
    (x : Fin m → R) (y : Fin r → R) :
    let v := splitVecEquiv hmr (x, y)
    v ⬝ᵥ (finBlockDiag2 hmr A D *ᵥ v) = x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (D *ᵥ y) := by
  subst hmr; intro v; simp only [dotProduct, Matrix.mulVec]; rw [Fin.sum_univ_add]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show v (Fin.castAdd r i) = x i by simp [v, splitVecEquiv, i.2], Fin.sum_univ_add]
    have hright : ∑ j : Fin r,
        finBlockDiag2 rfl A D (Fin.castAdd r i) (Fin.natAdd m j) * v (Fin.natAdd m j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [finBlockDiag2_apply, i.2]
    rw [hright, add_zero]; congr 1
    exact Finset.sum_congr rfl fun i' _ ↦ by simp [finBlockDiag2_apply, i.2, i'.2, v, splitVecEquiv]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show v (Fin.natAdd m j) = y j by simp [v, splitVecEquiv], Fin.sum_univ_add]
    have hleft : ∑ i : Fin m,
        finBlockDiag2 rfl A D (Fin.natAdd m j) (Fin.castAdd r i) * v (Fin.castAdd r i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [finBlockDiag2_apply, i.2]
    rw [hleft, zero_add]; congr 1
    exact Finset.sum_congr rfl fun j' _ ↦ by simp [finBlockDiag2_apply, v, splitVecEquiv]

/-- Block-diagonal Minkowski sumset decomposition `MS(diag(A, D)) = MS(A) ⊞ MS(D)`. -/
theorem quadMultiset_finBlockDiag2 {R : Type*} [Semiring R] [Fintype R] {m r n : ℕ}
    (hmr : m + r = n) (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin r) (Fin r) R) :
    quadMultiset (finBlockDiag2 hmr A D) = minkowskiSum (quadMultiset A) (quadMultiset D) := by
  rw [quadMultiset_def, quadMultiset_def, quadMultiset_def, minkowskiSum_def,
    map_product_map, ← Finset.product_val, Finset.univ_product_univ, Multiset.map_map,
    univ_val_map_equiv (splitVecEquiv hmr)]
  congr 1; ext ⟨x, y⟩; exact dotProduct_finBlockDiag2_splitVec hmr A D x y

/-- Block-diagonal Minkowski sumset decomposition `MS_ℳ(diag(A, D)) = MS(A) ⊞ MS_ℳ(D)` when
`1 ≤ k`. -/
theorem monicQuadMultiset_finBlockDiag2 {R : Type*} [Semiring R] [Fintype R] {m k n : ℕ}
    (hmk : m + k = n) (hk : 1 ≤ k) (A : Matrix (Fin m) (Fin m) R)
    (D : Matrix (Fin k) (Fin k) R) :
    monicQuadMultiset (finBlockDiag2 hmk A D) =
      minkowskiSum (quadMultiset A) (monicQuadMultiset D) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hn : n = (m + k') + 1 := by omega
  subst hn
  rw [monicQuadMultiset_succ_def, quadMultiset_def, monicQuadMultiset_succ_def,
    minkowskiSum_def, map_product_map, ← Finset.product_val, Finset.univ_product_univ,
    Multiset.map_map, univ_val_map_equiv (splitVecEquiv (rfl : m + k' = m + k'))]
  congr 1; ext ⟨x, y'⟩
  have hsnoc : Fin.snoc (splitVecEquiv (rfl : m + k' = m + k') (x, y')) (1 : R) =
      splitVecEquiv hmk (x, Fin.snoc y' 1) := by
    ext i; rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hlt
    · simp only [Fin.snoc_last, splitVecEquiv, Equiv.coe_fn_mk, Fin.val_last,
        show ¬ m + k' < m by omega, ↓reduceDIte]
      rw [show (⟨m + k' - m, by omega⟩ : Fin (k' + 1)) = Fin.last k' by ext; simp, Fin.snoc_last]
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hlt.ne
      rw [Fin.snoc_castSucc]; dsimp [splitVecEquiv]; split_ifs with hj
      · rfl
      · rw [show (⟨j.1 - m, by omega⟩ : Fin (k' + 1)) =
            (⟨j.1 - m, by omega⟩ : Fin k').castSucc from rfl, Fin.snoc_castSucc]
  dsimp; rw [hsnoc]; exact dotProduct_finBlockDiag2_splitVec hmk A D x (Fin.snoc y' 1)

/-- `quadMultiset` of the `m × m` zero matrix equals `Z_q(q ^ m)`. -/
@[simp] theorem quadMultiset_zero {R : Type*} [Semiring R] [Fintype R] (m : ℕ) :
    quadMultiset (0 : Matrix (Fin m) (Fin m) R) = fieldZeroMultiset R (Fintype.card R ^ m) := by
  simp [quadMultiset, fieldZeroMultiset]

/-- `monicQuadMultiset` of the `k × k` zero matrix (`1 ≤ k`) equals `Z_q(q ^ (k - 1))`. -/
@[simp] theorem monicQuadMultiset_zero {R : Type*} [Semiring R] [Fintype R] {k : ℕ} (hk : 1 ≤ k) :
    monicQuadMultiset (0 : Matrix (Fin k) (Fin k) R) =
      fieldZeroMultiset R (Fintype.card R ^ (k - 1)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [monicQuadMultiset_succ_def, fieldZeroMultiset]

end QuadMultisetDefs

/-! ### 4. Lower skew-triangular and general Hankel quadratic multisets in odd characteristic -/

section OddCharHankelMultisets

/-- Step-`2` bilinear peeling identity for a non-strict lower skew-triangular Hankel matrix of
order `m + 2` (`m ≥ 0`), isolating `v₀` and `v_{m+1}` around the central `m × m` submatrix. -/
private theorem IsLowerSkewTriangularHankel.dotProduct_cons_snoc {R : Type*} [CommRing R]
    {m : ℕ} {M : Matrix (Fin (m + 2)) (Fin (m + 2)) R} (hM : IsLowerSkewTriangularHankel M)
    (v₀ : R) (w : Fin m → R) (v_last : R) :
    let N := M.submatrix (fun i : Fin m ↦ (⟨i.1 + 1, by omega⟩ : Fin (m + 2)))
      (fun j : Fin m ↦ (⟨j.1 + 1, by omega⟩ : Fin (m + 2)))
    let v := Fin.cons v₀ (Fin.snoc w v_last)
    v ⬝ᵥ (M *ᵥ v) =
      w ⬝ᵥ (N *ᵥ w) +
        v_last * ((2 * mainSkewDiagEntry M) * v₀ +
          (2 * ∑ j : Fin m, M ⟨j.1 + 1, by omega⟩ (Fin.last (m + 1)) * w j +
            M (Fin.last (m + 1)) (Fin.last (m + 1)) * v_last)) := by
  intro N v
  have hsymm : ∀ a b : Fin (m + 2), M b a = M a b := fun a b ↦
    congrFun (congrFun hM.isHankel.isSymm.eq a) b
  have hM00 : M 0 0 = 0 := hM.eq_zero_of_lt (by simp)
  have hM0_mid : ∀ j : Fin m, M 0 j.castSucc.succ = 0 := fun j ↦
    hM.eq_zero_of_lt (by simp [Fin.val_castSucc])
  have hM_mid0 : ∀ i : Fin m, M i.castSucc.succ 0 = 0 := fun i ↦ (hsymm _ _).trans (hM0_mid i)
  have hM0_last : M 0 (Fin.last (m + 1)) = mainSkewDiagEntry M :=
    isHankelMatrix_apply_eq_mainSkewDiagEntry hM.isHankel (by simp)
  have hM_last0 : M (Fin.last (m + 1)) 0 = mainSkewDiagEntry M := (hsymm _ _).trans hM0_last
  have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := rfl
  have hcast_idx : ∀ j : Fin m, j.castSucc.succ = (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) :=
    fun j ↦ by ext; simp [Fin.val_castSucc]
  have hv0 : v 0 = v₀ := rfl
  have hvmid : ∀ j : Fin m, v j.castSucc.succ = w j := fun j ↦
    Fin.snoc_castSucc (α := fun _ ↦ R) v_last w j
  have hvlast : v (Fin.last (m + 1)) = v_last := Fin.snoc_last (α := fun _ ↦ R) v_last w
  have hmul_zero : (M *ᵥ v) 0 = mainSkewDiagEntry M * v_last := by
    change ∑ b : Fin (m + 2), M 0 b * v b = _
    rw [Fin.sum_univ_succ, hM00, zero_mul, zero_add, Fin.sum_univ_castSucc, hlast_succ,
      hM0_last, hvlast]
    have hmid : ∑ j : Fin m, M 0 j.castSucc.succ * v j.castSucc.succ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hM0_mid j, zero_mul]
    rw [hmid, zero_add]
  have hmul_mid : ∀ i : Fin m, (M *ᵥ v) i.castSucc.succ =
      (N *ᵥ w) i + M ⟨i.1 + 1, by omega⟩ (Fin.last (m + 1)) * v_last := fun i ↦ by
    change ∑ b : Fin (m + 2), M i.castSucc.succ b * v b = _
    rw [Fin.sum_univ_succ, hM_mid0 i, zero_mul, zero_add, Fin.sum_univ_castSucc, hlast_succ,
      hvlast, hcast_idx i]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hvmid j, hcast_idx j]; rfl
  have hmul_last : (M *ᵥ v) (Fin.last (m + 1)) =
      mainSkewDiagEntry M * v₀ +
        (∑ j : Fin m, M ⟨j.1 + 1, by omega⟩ (Fin.last (m + 1)) * w j) +
        M (Fin.last (m + 1)) (Fin.last (m + 1)) * v_last := by
    change ∑ b : Fin (m + 2), M (Fin.last (m + 1)) b * v b = _
    rw [Fin.sum_univ_succ, hM_last0, hv0, Fin.sum_univ_castSucc, hlast_succ, hvlast, add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsymm j.castSucc.succ _, hvmid j, hcast_idx j]
  change ∑ a : Fin (m + 2), v a * (M *ᵥ v) a = _
  rw [Fin.sum_univ_succ, hv0, hmul_zero, Fin.sum_univ_castSucc, hlast_succ, hvlast, hmul_last]
  have hmid_sum : ∑ i : Fin m, v i.castSucc.succ * (M *ᵥ v) i.castSucc.succ =
      w ⬝ᵥ (N *ᵥ w) +
        v_last * ∑ j : Fin m, M ⟨j.1 + 1, by omega⟩ (Fin.last (m + 1)) * w j := by
    have h1 : ∀ i : Fin m, v i.castSucc.succ * (M *ᵥ v) i.castSucc.succ =
        w i * (N *ᵥ w) i + v_last * (M ⟨i.1 + 1, by omega⟩ (Fin.last (m + 1)) * w i) :=
      fun i ↦ by rw [hvmid i, hmul_mid i]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  rw [hmid_sum]; ring

/-- Step-`2` peeling of `quadMultiset M` and `monicQuadMultiset M` onto the central `m × m`
submatrix (`m ≥ 0`) when `ringChar F ≠ 2`. -/
private theorem IsLowerSkewTriangularHankel.peel_step_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {m : ℕ} {M : Matrix (Fin (m + 2)) (Fin (m + 2)) F}
    (hM : IsLowerSkewTriangularHankel M) :
    let N := M.submatrix (fun i : Fin m ↦ (⟨i.1 + 1, by omega⟩ : Fin (m + 2)))
      (fun j : Fin m ↦ (⟨j.1 + 1, by omega⟩ : Fin (m + 2)))
    quadMultiset M = minkowskiSum (quadMultiset N) (fieldProdMultiset F) ∧
      monicQuadMultiset M = minkowskiSum (fieldUnivMultiset F) (quadMultiset N) := by
  intro N
  have hc : 2 * mainSkewDiagEntry M ≠ 0 :=
    mul_ne_zero (Ring.two_ne_zero hchar) hM.mainSkewDiagEntry_ne_zero
  let c := 2 * mainSkewDiagEntry M
  let shift : (Fin m → F) → F → F := fun w v_last ↦
    2 * ∑ j : Fin m, M ⟨j.1 + 1, by omega⟩ (Fin.last (m + 1)) * w j +
      M (Fin.last (m + 1)) (Fin.last (m + 1)) * v_last
  let e_quad : ((Fin m → F) × (F × F)) ≃ (Fin (m + 2) → F) :=
    { toFun := fun ⟨w, v_last, z⟩ ↦ Fin.cons (c⁻¹ * (z - shift w v_last)) (Fin.snoc w v_last)
      invFun := fun v ↦
        (Fin.init (Fin.tail v), v (Fin.last (m + 1)),
          c * v 0 + shift (Fin.init (Fin.tail v)) (v (Fin.last (m + 1))))
      left_inv := fun ⟨w, v_last, z⟩ ↦ by
        have htail : Fin.tail (α := fun _ ↦ F)
            (Fin.cons (c⁻¹ * (z - shift w v_last)) (Fin.snoc w v_last)) =
            Fin.snoc (α := fun _ ↦ F) w v_last := Fin.tail_cons _ _
        have hw : Fin.init (Fin.snoc (α := fun _ ↦ F) w v_last) = w :=
          Fin.init_snoc (α := fun _ ↦ F) v_last w
        have hvl : Fin.cons (α := fun _ ↦ F) (c⁻¹ * (z - shift w v_last))
            (Fin.snoc (α := fun _ ↦ F) w v_last) (Fin.last (m + 1)) = v_last :=
          Fin.snoc_last (α := fun _ ↦ F) v_last w
        ext i; · simp [htail, hw]
        · exact hvl
        · simp only [htail, hw, hvl, Fin.cons_zero]
          rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_add_cancel]
      right_inv := fun v ↦ by
        have hsnoc : Fin.snoc (Fin.init (Fin.tail v)) (v (Fin.last (m + 1))) = Fin.tail v :=
          Fin.snoc_init_self (Fin.tail v)
        have hv0 : c⁻¹ * (c * v 0 + shift (Fin.init (Fin.tail v)) (v (Fin.last (m + 1))) -
            shift (Fin.init (Fin.tail v)) (v (Fin.last (m + 1)))) = v 0 := by
          rw [add_sub_cancel_right, inv_mul_cancel_left₀ hc]
        dsimp only; rw [hv0, hsnoc, Fin.cons_self_tail] }
  let e_monic : (F × (Fin m → F)) ≃ (Fin (m + 1) → F) :=
    { toFun := fun ⟨z, w⟩ ↦ Fin.cons (c⁻¹ * (z - shift w 1)) w
      invFun := fun u ↦ (c * u 0 + shift (Fin.tail u) 1, Fin.tail u)
      left_inv := fun ⟨z, w⟩ ↦ by
        ext; · simp only [Fin.cons_zero, Fin.tail_cons]
               rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_add_cancel]
        · simp
      right_inv := fun u ↦ by
        have hu0 : c⁻¹ * (c * u 0 + shift (Fin.tail u) 1 - shift (Fin.tail u) 1) = u 0 := by
          rw [add_sub_cancel_right, inv_mul_cancel_left₀ hc]
        dsimp only; rw [hu0, Fin.cons_self_tail] }
  refine ⟨?_, ?_⟩
  · rw [quadMultiset_def, quadMultiset_def, fieldProdMultiset_eq_univ_map,
      minkowskiSum_def, map_product_map, ← Finset.product_val, Finset.univ_product_univ,
      Multiset.map_map, univ_val_map_equiv e_quad]
    congr 1; ext ⟨w, v_last, z⟩; dsimp [e_quad]; rw [hM.dotProduct_cons_snoc]
    change w ⬝ᵥ (N *ᵥ w) + v_last * (c * (c⁻¹ * (z - shift w v_last)) + shift w v_last) =
      w ⬝ᵥ (N *ᵥ w) + v_last * z
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_add_cancel]
  · rw [monicQuadMultiset_succ_def, fieldUnivMultiset_def,
      ← Multiset.map_id' (Finset.univ : Finset F).val, quadMultiset_def,
      minkowskiSum_def, map_product_map, ← Finset.product_val, Finset.univ_product_univ,
      Multiset.map_map, univ_val_map_equiv e_monic]
    congr 1; ext ⟨z, w⟩
    have hsnoc_cons : Fin.snoc (α := fun _ ↦ F) (Fin.cons (c⁻¹ * (z - shift w 1)) w) 1 =
        Fin.cons (c⁻¹ * (z - shift w 1)) (Fin.snoc (α := fun _ ↦ F) w 1) := by
      ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i
      rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt
      · change Fin.snoc (α := fun _ ↦ F) _ 1 (Fin.last (m + 1)) =
          Fin.snoc (α := fun _ ↦ F) w 1 (Fin.last m); rw [Fin.snoc_last, Fin.snoc_last]
      · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hlt.ne
        change Fin.snoc (α := fun _ ↦ F) _ 1 k.succ.castSucc =
          Fin.snoc (α := fun _ ↦ F) w 1 k.castSucc
        rw [Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
    dsimp [e_monic]; rw [hsnoc_cons, hM.dotProduct_cons_snoc]
    change w ⬝ᵥ (N *ᵥ w) + 1 * (c * (c⁻¹ * (z - shift w 1)) + shift w 1) = z + w ⬝ᵥ (N *ᵥ w)
    rw [one_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_add_cancel, add_comm]

private theorem quadMultiset_lowerSkew_one {F : Type*} [Field F] [Fintype F]
    {M : Matrix (Fin 1) (Fin 1) F} (hM : IsLowerSkewTriangularHankel M) :
    quadMultiset M = fieldSqMultiset F (mainSkewDiagEntry M) ∧
      monicQuadMultiset M = {mainSkewDiagEntry M} := by
  have _ := hM.pos
  have hM00 : M 0 0 = mainSkewDiagEntry M := (mainSkewDiagEntry_of_pos Nat.one_pos M).symm
  let e : F ≃ (Fin 1 → F) :=
    { toFun := fun a _ ↦ a, invFun := fun v ↦ v 0, left_inv := fun _ ↦ rfl,
      right_inv := fun v ↦ by ext i; rw [Subsingleton.elim i 0] }
  refine ⟨?_, ?_⟩
  · rw [quadMultiset_def, fieldSqMultiset_def, univ_val_map_equiv e]; congr 1; ext a
    simp only [e, Equiv.coe_fn_mk, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue]
    rw [hM00]; ring
  · rw [monicQuadMultiset_succ_def, Finset.univ_unique, Finset.singleton_val,
      Multiset.map_singleton]
    congr 1; simp only [dotProduct, Matrix.mulVec]; rw [Fin.sum_univ_one]
    have hs : Fin.snoc (α := fun _ ↦ F) default 1 0 = 1 :=
      Fin.snoc_last (α := fun _ ↦ F) 1 default
    rw [hs, Fin.sum_univ_one, hs, mul_one, one_mul, hM00]

/-- **Quadratic value multiset of a lower skew-triangular Hankel matrix** in odd characteristic:
`MS(M) = (l / 2) ⊡ T_q` when `l` is even, and `((l - 1) / 2) ⊡ T_q ⊞ S_q(λ)` when `l` is odd. -/
theorem IsLowerSkewTriangularHankel.quadMultiset_eq {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    ∀ {l : ℕ} {M : Matrix (Fin l) (Fin l) F}, IsLowerSkewTriangularHankel M →
      quadMultiset M =
        if Even l then iterMinkowskiSum (l / 2) (fieldProdMultiset F)
        else minkowskiSum (iterMinkowskiSum ((l - 1) / 2) (fieldProdMultiset F))
          (fieldSqMultiset F (mainSkewDiagEntry M))
  | 0, _, hM => absurd hM.pos (lt_irrefl 0)
  | 1, M, hM => by rw [ite_eq_right (by decide : ¬ Even 1), (quadMultiset_lowerSkew_one hM).1]; simp
  | 2, M, hM => by rw [ite_eq_left (by decide : Even 2), (hM.peel_step_two hchar).1]; simp
  | m + 3, M, hM => by
    let N := M.submatrix (fun i : Fin (m + 1) ↦ (⟨i.1 + 1, by omega⟩ : Fin (m + 3)))
      (fun j : Fin (m + 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin (m + 3)))
    have hcent : IsLowerSkewTriangularHankel N ∧ mainSkewDiagEntry N = mainSkewDiagEntry M :=
      hM.centralSubmatrix (by omega : 3 ≤ m + 3)
    have hpeel : quadMultiset M = minkowskiSum (quadMultiset N) (fieldProdMultiset F) :=
      (hM.peel_step_two hchar).1
    have ih := IsLowerSkewTriangularHankel.quadMultiset_eq hchar hcent.1
    rw [hcent.2] at ih; rw [hpeel, ih, minkowskiSum_comm _ (fieldProdMultiset F)]
    by_cases hm : Even (m + 1)
    · have hm3 : Even (m + 3) := by obtain ⟨k, hk⟩ := hm; exact ⟨k + 1, by omega⟩
      rw [ite_eq_left hm, ite_eq_left hm3, ← iterMinkowskiSum_succ]; congr 1; omega
    · have hm3 : ¬ Even (m + 3) := fun h ↦ hm (by obtain ⟨k, hk⟩ := h; exact ⟨k - 1, by omega⟩)
      rw [ite_eq_right hm, ite_eq_right hm3, ← minkowskiSum_assoc,
        ← iterMinkowskiSum_succ]; congr 2; omega
termination_by l _ _ => l

/-- **Monic quadratic value multiset of a lower skew-triangular Hankel matrix** in odd
characteristic: `{λ}` if `l = 1`, `F_q ⊞ ((l - 2) / 2) ⊡ T_q` if `l` is even, and
`(F_q ⊞ ((l - 3) / 2) ⊡ T_q) ⊞ S_q(λ)` if `3 ≤ l` is odd. -/
theorem IsLowerSkewTriangularHankel.monicQuadMultiset_eq {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {l : ℕ} {M : Matrix (Fin l) (Fin l) F}
    (hM : IsLowerSkewTriangularHankel M) :
    monicQuadMultiset M =
      if l = 1 then {mainSkewDiagEntry M}
      else if Even l then
        minkowskiSum (fieldUnivMultiset F)
          (iterMinkowskiSum ((l - 2) / 2) (fieldProdMultiset F))
      else
        minkowskiSum (minkowskiSum (fieldUnivMultiset F)
          (iterMinkowskiSum ((l - 3) / 2) (fieldProdMultiset F)))
          (fieldSqMultiset F (mainSkewDiagEntry M)) := by
  match l with
  | 0 => exact absurd hM.pos (lt_irrefl 0)
  | 1 => simp [(quadMultiset_lowerSkew_one hM).2]
  | 2 => simp [show Even 2 by decide, (hM.peel_step_two hchar).2]
  | m + 3 =>
    rw [ite_eq_right (by omega : m + 3 ≠ 1)]
    let N := M.submatrix (fun i : Fin (m + 1) ↦ (⟨i.1 + 1, by omega⟩ : Fin (m + 3)))
      (fun j : Fin (m + 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin (m + 3)))
    have hcent : IsLowerSkewTriangularHankel N ∧ mainSkewDiagEntry N = mainSkewDiagEntry M :=
      hM.centralSubmatrix (by omega : 3 ≤ m + 3)
    have hpeel : monicQuadMultiset M = minkowskiSum (fieldUnivMultiset F) (quadMultiset N) :=
      (hM.peel_step_two hchar).2
    have hquad := hcent.1.quadMultiset_eq hchar
    rw [hcent.2] at hquad; rw [hpeel, hquad]
    by_cases hm : Even (m + 1)
    · have hm3 : Even (m + 3) := by obtain ⟨k, hk⟩ := hm; exact ⟨k + 1, by omega⟩
      rw [ite_eq_left hm, ite_eq_left hm3]; rfl
    · have hm3 : ¬ Even (m + 3) := fun h ↦ hm (by obtain ⟨k, hk⟩ := h; exact ⟨k - 1, by omega⟩)
      rw [ite_eq_right hm, ite_eq_right hm3, minkowskiSum_assoc]; rfl

/-- **Section 3.3, Lemma 3**: full and monic quadratic value multisets of an `l × l` non-strict
lower
skew-triangular Hankel matrix over a finite field `F` of odd characteristic (`ringChar F ≠ 2`). -/
theorem lowerSkewTriangularHankel_multisets {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {l : ℕ} {M : Matrix (Fin l) (Fin l) F}
    (hM : IsLowerSkewTriangularHankel M) :
    quadMultiset M =
        (if Even l then iterMinkowskiSum (l / 2) (fieldProdMultiset F)
        else minkowskiSum (iterMinkowskiSum ((l - 1) / 2) (fieldProdMultiset F))
          (fieldSqMultiset F (mainSkewDiagEntry M))) ∧
      monicQuadMultiset M =
        (if l = 1 then {mainSkewDiagEntry M}
        else if Even l then
          minkowskiSum (fieldUnivMultiset F)
            (iterMinkowskiSum ((l - 2) / 2) (fieldProdMultiset F))
        else
          minkowskiSum (minkowskiSum (fieldUnivMultiset F)
            (iterMinkowskiSum ((l - 3) / 2) (fieldProdMultiset F)))
            (fieldSqMultiset F (mainSkewDiagEntry M))) :=
  ⟨hM.quadMultiset_eq hchar, hM.monicQuadMultiset_eq hchar⟩

namespace HankelPartition

/-- Number `s` of odd integers among `P.tailBlocks = [p_t, …, p_2]`. -/
def oddTailCount {n : ℕ} (P : HankelPartition n) : ℕ :=
  (P.tailBlocks.filter (fun p ↦ decide (Odd p))).length

theorem oddTailCount_def {n : ℕ} (P : HankelPartition n) :
    P.oddTailCount = (P.tailBlocks.filter (fun p ↦ decide (Odd p))).length := rfl

@[simp] theorem oddTailCount_of_tailBlocks_nil {n : ℕ} {P : HankelPartition n}
    (hnil : P.tailBlocks = []) : P.oddTailCount = 0 := by simp [oddTailCount, hnil]

theorem oddTailCount_peelTail {n : ℕ} (P : HankelPartition n) (hne : P.tailBlocks ≠ []) :
    P.oddTailCount =
      (P.peelTail hne).oddTailCount + if Odd (P.peelTail hne).piParam then 1 else 0 := by
  rw [oddTailCount_def, oddTailCount_def, peelTail_tailBlocks, peelTail_piParam]
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [List.filter_append, List.length_append]
  by_cases ho : Odd (P.tailBlocks.getLast hne) <;> simp [ho]

theorem oddTailCount_le_rhoParam {n : ℕ} (P : HankelPartition n) :
    P.oddTailCount ≤ P.rhoParam :=
  (List.length_filter_le _ _).trans P.tailBlocks_length_le_rhoParam

end HankelPartition

/-- Main skew-diagonal entry `λ₁` of the trailing `P.piParam × P.piParam` block of `M`. -/
def trailingSkewEntry {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (P : HankelPartition n) : R :=
  mainSkewDiagEntry (bottomRightSubmatrix P.piParam (by have := P.sum_eq; omega) M)

theorem trailingSkewEntry_def {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (P : HankelPartition n) : trailingSkewEntry M P =
      mainSkewDiagEntry (bottomRightSubmatrix P.piParam (by have := P.sum_eq; omega) M) := rfl

@[simp] theorem trailingSkewEntry_neg {R : Type*} [NegZeroClass R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (P : HankelPartition n) :
    trailingSkewEntry (-M) P = -trailingSkewEntry M P :=
  mainSkewDiagEntry_neg (bottomRightSubmatrix P.piParam (by have := P.sum_eq; omega) M)

/-- Main skew-diagonal entries `[λ_{i_1}, …, λ_{i_s}]` of the odd-sized upper blocks in `M`
along a `(ρ, π)`-partition `P`. -/
def oddTailSkewEntries {R : Type*} [Zero R] :
    ∀ {n : ℕ}, Matrix (Fin n) (Fin n) R → HankelPartition n → List R
  | _, M, P =>
    if hne : P.tailBlocks = [] then []
    else
      let Mtop := M.leadingPrincipalSubmatrix P.rhoParam_lt.le
      let Ptop := P.peelTail hne
      let rest := oddTailSkewEntries Mtop Ptop
      if Odd Ptop.piParam then rest ++ [trailingSkewEntry Mtop Ptop] else rest
termination_by n _ _ => n
decreasing_by exact P.rhoParam_lt

@[simp] theorem oddTailSkewEntries_of_tailBlocks_nil {R : Type*} [Zero R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) {P : HankelPartition n} (hnil : P.tailBlocks = []) :
    oddTailSkewEntries M P = [] := by rw [oddTailSkewEntries, dite_eq_left hnil]

theorem length_oddTailSkewEntries {R : Type*} [Zero R] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (P : HankelPartition n),
      (oddTailSkewEntries M P).length = P.oddTailCount
  | _, M, P => by
    by_cases hnil : P.tailBlocks = []
    · simp [hnil]
    · rw [oddTailSkewEntries, dite_eq_right hnil, P.oddTailCount_peelTail hnil]
      have ih := length_oddTailSkewEntries
        (M.leadingPrincipalSubmatrix P.rhoParam_lt.le) (P.peelTail hnil)
      dsimp only; split_ifs <;> simp [ih]
termination_by n _ _ => n
decreasing_by exact P.rhoParam_lt

private theorem bottomRightSubmatrix_finBlockDiag2_nested {R : Type*} [Zero R]
    {a b c n : ℕ} (habc : a + (b + c) = n) (A : Matrix (Fin a) (Fin a) R)
    (B : Matrix (Fin b) (Fin b) R) (C : Matrix (Fin c) (Fin c) R) (hcn : c ≤ n) :
    bottomRightSubmatrix c hcn (finBlockDiag2 habc A (finBlockDiag2 rfl B C)) = C := by
  ext u v
  simp only [bottomRightSubmatrix_apply, finBlockDiag2_apply, show ¬ n - c + u.1 < a by omega,
    show ¬ n - c + v.1 < a by omega, show ¬ (n - c + u.1 - a) < b by omega,
    show ¬ (n - c + v.1 - a) < b by omega, ↓reduceDIte]
  congr 1 <;> apply Fin.ext <;> simp <;> omega

theorem HasHankelPartition.trailingSkewEntry_ne_zero {F : Type*} [Field F] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} {P : HankelPartition n}
    (hM : HasHankelPartition M P) (hpi : 1 ≤ P.piParam) : trailingSkewEntry M P ≠ 0 := by
  have hpi_ne : P.piParam ≠ 0 := by omega
  by_cases hnil : P.tailBlocks = []
  · obtain ⟨H1', hH1', rfl⟩ := (hasHankelPartition_nil_iff hnil).mp hM
    rw [trailingSkewEntry_def, bottomRightSubmatrix_finBlockDiag2]
    exact (hH1'.resolve_left hpi_ne).mainSkewDiagEntry_ne_zero
  · obtain ⟨_, H1', _, hH1', rfl⟩ := (hasHankelPartition_cons_iff hnil).mp hM
    rw [trailingSkewEntry_def, bottomRightSubmatrix_finBlockDiag2_nested]
    exact (hH1'.resolve_left hpi_ne).mainSkewDiagEntry_ne_zero

theorem HasHankelPartition.ne_zero_of_mem_oddTailSkewEntries {F : Type*} [Field F] :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {P : HankelPartition n},
      HasHankelPartition M P → ∀ {c : F}, c ∈ oddTailSkewEntries M P → c ≠ 0
  | _, M, P, hM, _, hc => by
    by_cases hnil : P.tailBlocks = []
    · simp [hnil] at hc
    · rw [oddTailSkewEntries, dite_eq_right hnil] at hc
      obtain ⟨Mtop, H1', htop, _, hM_eq⟩ := (hasHankelPartition_cons_iff hnil).mp hM
      have hlead : M.leadingPrincipalSubmatrix P.rhoParam_lt.le = Mtop := by
        rw [hM_eq]; exact leadingPrincipalSubmatrix_finBlockDiag2_of_le _ le_rfl _ _
      dsimp only at hc; rw [hlead] at hc; split_ifs at hc with ho
      · rcases List.mem_append.mp hc with hc' | hc'
        · exact HasHankelPartition.ne_zero_of_mem_oddTailSkewEntries htop hc'
        · rw [List.mem_singleton.mp hc']
          exact htop.trailingSkewEntry_ne_zero (P.peelTail_piParam_pos hnil)
      · exact HasHankelPartition.ne_zero_of_mem_oddTailSkewEntries htop hc
termination_by n _ _ _ _ _ => n
decreasing_by all_goals exact P.rhoParam_lt

/-- Trailing block contribution `G` in the `(ρ, π)`-partition decomposition of
`monicQuadMultiset M`. -/
def hankelTrailingQuadMultiset {F : Type*} [Semiring F] [Fintype F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (P : HankelPartition n) : Multiset F :=
  let q := Fintype.card F
  let c₁ := trailingSkewEntry M P
  if P.piParam = 0 then fieldZeroMultiset F (q ^ (P.zeroPad - 1))
  else if P.piParam = 1 then minkowskiSum (fieldZeroMultiset F (q ^ P.zeroPad)) {c₁}
  else if Even P.piParam then
    minkowskiSum (fieldZeroMultiset F (q ^ P.zeroPad))
      (minkowskiSum (fieldUnivMultiset F)
        (iterMinkowskiSum ((P.piParam - 2) / 2) (fieldProdMultiset F)))
  else
    minkowskiSum (fieldZeroMultiset F (q ^ P.zeroPad))
      (minkowskiSum (minkowskiSum (fieldUnivMultiset F)
        (iterMinkowskiSum ((P.piParam - 3) / 2) (fieldProdMultiset F)))
        (fieldSqMultiset F c₁))

theorem hankelTrailingQuadMultiset_of_piParam_eq_zero {F : Type*} [Semiring F] [Fintype F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) {P : HankelPartition n} (h0 : P.piParam = 0) :
    hankelTrailingQuadMultiset M P =
      fieldZeroMultiset F (Fintype.card F ^ (P.zeroPad - 1)) := by
  simp [hankelTrailingQuadMultiset, h0]

theorem hankelTrailingQuadMultiset_of_piParam_eq_one {F : Type*} [Semiring F] [Fintype F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) {P : HankelPartition n} (h1 : P.piParam = 1) :
    hankelTrailingQuadMultiset M P =
      minkowskiSum (fieldZeroMultiset F (Fintype.card F ^ P.zeroPad))
        {trailingSkewEntry M P} := by simp [hankelTrailingQuadMultiset, h1]

theorem hankelTrailingQuadMultiset_of_two_le_even {F : Type*} [Semiring F] [Fintype F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) {P : HankelPartition n} (h2 : 2 ≤ P.piParam)
    (hev : Even P.piParam) :
    hankelTrailingQuadMultiset M P =
      minkowskiSum (fieldZeroMultiset F (Fintype.card F ^ P.zeroPad))
        (minkowskiSum (fieldUnivMultiset F)
          (iterMinkowskiSum ((P.piParam - 2) / 2) (fieldProdMultiset F))) := by
  simp [hankelTrailingQuadMultiset, show P.piParam ≠ 0 by omega, show P.piParam ≠ 1 by omega, hev]

theorem hankelTrailingQuadMultiset_of_three_le_odd {F : Type*} [Semiring F] [Fintype F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) {P : HankelPartition n} (h3 : 3 ≤ P.piParam)
    (hod : Odd P.piParam) :
    hankelTrailingQuadMultiset M P =
      minkowskiSum (fieldZeroMultiset F (Fintype.card F ^ P.zeroPad))
        (minkowskiSum (minkowskiSum (fieldUnivMultiset F)
          (iterMinkowskiSum ((P.piParam - 3) / 2) (fieldProdMultiset F)))
          (fieldSqMultiset F (trailingSkewEntry M P))) := by
  simp [hankelTrailingQuadMultiset, show P.piParam ≠ 0 by omega, show P.piParam ≠ 1 by omega,
    Nat.not_even_iff_odd.mpr hod]

private theorem monicQuadMultiset_zero_pad_block {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {z p m : ℕ} (hzm : z + p = m) (hm : 1 ≤ m)
    {H1' : Matrix (Fin p) (Fin p) F} (hH1' : p = 0 ∨ IsLowerSkewTriangularHankel H1') :
    monicQuadMultiset (finBlockDiag2 hzm (0 : Matrix (Fin z) (Fin z) F) H1') =
      if p = 0 then fieldZeroMultiset F (Fintype.card F ^ (z - 1))
      else if p = 1 then
        minkowskiSum (fieldZeroMultiset F (Fintype.card F ^ z)) {mainSkewDiagEntry H1'}
      else if Even p then
        minkowskiSum (fieldZeroMultiset F (Fintype.card F ^ z))
          (minkowskiSum (fieldUnivMultiset F)
            (iterMinkowskiSum ((p - 2) / 2) (fieldProdMultiset F)))
      else
        minkowskiSum (fieldZeroMultiset F (Fintype.card F ^ z))
          (minkowskiSum (minkowskiSum (fieldUnivMultiset F)
            (iterMinkowskiSum ((p - 3) / 2) (fieldProdMultiset F)))
            (fieldSqMultiset F (mainSkewDiagEntry H1'))) := by
  rcases eq_or_ne p 0 with hp0 | hp_ne
  · rw [ite_eq_left hp0, finBlockDiag2_zero_piZero hzm hp0 H1', monicQuadMultiset_zero hm,
      show m = z by omega]
  · rw [ite_eq_right hp_ne, monicQuadMultiset_finBlockDiag2 hzm (by omega), quadMultiset_zero,
      (hH1'.resolve_left hp_ne).monicQuadMultiset_eq hchar]
    split_ifs <;> rfl

private theorem rhoParam_eq_zero_of_tailBlocks_nil {n : ℕ} {P : HankelPartition n}
    (hnil : P.tailBlocks = []) : P.rhoParam = 0 := by
  rw [HankelPartition.rhoParam_def, hnil, List.sum_nil]

private theorem rhoParam_peelTail {n : ℕ} (P : HankelPartition n) (hne : P.tailBlocks ≠ []) :
    P.rhoParam = (P.peelTail hne).rhoParam + (P.peelTail hne).piParam := by
  conv_lhs => rw [HankelPartition.rhoParam_def, ← List.dropLast_append_getLast hne,
    List.sum_append, List.sum_singleton]
  conv_rhs => rw [HankelPartition.rhoParam_def, HankelPartition.peelTail_tailBlocks,
    HankelPartition.peelTail_piParam]

private theorem even_rhoParam_sub_oddTailCount :
    ∀ {n : ℕ} (P : HankelPartition n), Even (P.rhoParam - P.oddTailCount)
  | _, P => by
    by_cases hnil : P.tailBlocks = []
    · simp [rhoParam_eq_zero_of_tailBlocks_nil hnil, hnil]
    · obtain ⟨k, hk⟩ := even_rhoParam_sub_oddTailCount (P.peelTail hnil)
      have hp_pos : 1 ≤ (P.peelTail hnil).piParam := P.peelTail_piParam_pos hnil
      have hle := (P.peelTail hnil).oddTailCount_le_rhoParam
      rw [rhoParam_peelTail P hnil, P.oddTailCount_peelTail hnil]
      by_cases ho : Odd (P.peelTail hnil).piParam
      · rw [ite_eq_left ho]; obtain ⟨m, hm⟩ := ho; exact ⟨k + m, by omega⟩
      · rw [ite_eq_right ho]; obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho; exact ⟨k + m, by omega⟩
termination_by n _ => n
decreasing_by exact P.rhoParam_lt

/-- Evaluation of `quadMultiset` on the leading `P.rhoParam × P.rhoParam` invertible block of a
reduced matrix `M` satisfying `HasHankelPartition M P`. -/
theorem HasHankelPartition.quadMultiset_leadingPrincipalSubmatrix_rhoParam {F : Type*} [Field F]
    [Fintype F] (hchar : ringChar F ≠ 2) :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {P : HankelPartition n}, HasHankelPartition M P →
      quadMultiset (M.leadingPrincipalSubmatrix P.rhoParam_lt.le) =
        minkowskiSum (iterMinkowskiSum ((P.rhoParam - P.oddTailCount) / 2)
          (fieldProdMultiset F))
          (listMinkowskiSum ((oddTailSkewEntries M P).map (fieldSqMultiset F)))
  | _, M, P, hM => by
    by_cases hnil : P.tailBlocks = []
    · have hr0 := rhoParam_eq_zero_of_tailBlocks_nil hnil
      rw [quadMultiset_leadingPrincipalSubmatrix_of_eq_zero P.rhoParam_lt.le hr0 M]
      simp [hr0, hnil]
    · obtain ⟨Mtop, H1', htop, _, hM_eq⟩ := (hasHankelPartition_cons_iff hnil).mp hM
      have hlead : M.leadingPrincipalSubmatrix P.rhoParam_lt.le = Mtop := by
        rw [hM_eq]; exact leadingPrincipalSubmatrix_finBlockDiag2_of_le _ le_rfl _ _
      have hodd_unfold : oddTailSkewEntries M P =
          if Odd (P.peelTail hnil).piParam then
            oddTailSkewEntries Mtop (P.peelTail hnil) ++ [trailingSkewEntry Mtop (P.peelTail hnil)]
          else oddTailSkewEntries Mtop (P.peelTail hnil) := by
        conv_lhs => rw [oddTailSkewEntries, dite_eq_right hnil]; dsimp only; rw [hlead]
      rw [hlead, hodd_unfold]
      have hrho_rel := rhoParam_peelTail P hnil
      have hodd_rel := P.oddTailCount_peelTail hnil
      obtain ⟨k₁, hk₁⟩ := even_rhoParam_sub_oddTailCount (P.peelTail hnil)
      have hle_top := (P.peelTail hnil).oddTailCount_le_rhoParam
      have hp_pos : 1 ≤ (P.peelTail hnil).piParam := P.peelTail_piParam_pos hnil
      have hsplit_top : ∃ B : Matrix (Fin (P.peelTail hnil).piParam)
          (Fin (P.peelTail hnil).piParam) F, IsLowerSkewTriangularHankel B ∧
          trailingSkewEntry Mtop (P.peelTail hnil) = mainSkewDiagEntry B ∧
          quadMultiset Mtop =
            minkowskiSum (quadMultiset
              (Mtop.leadingPrincipalSubmatrix (P.peelTail hnil).rhoParam_lt.le))
              (quadMultiset B) := by
        by_cases htop_nil : (P.peelTail hnil).tailBlocks = []
        · obtain ⟨B, hB_or, hMtop_eq⟩ := (hasHankelPartition_nil_iff htop_nil).mp htop
          have hr0 := rhoParam_eq_zero_of_tailBlocks_nil htop_nil
          refine ⟨B, hB_or.resolve_left (by omega), ?_, ?_⟩
          · rw [hMtop_eq, trailingSkewEntry_def, bottomRightSubmatrix_finBlockDiag2]
          · rw [quadMultiset_leadingPrincipalSubmatrix_of_eq_zero _ hr0 Mtop, hMtop_eq,
              quadMultiset_finBlockDiag2, quadMultiset_zero]; simp
        · obtain ⟨Mtop2, B, _, hB_or, rfl⟩ := (hasHankelPartition_cons_iff htop_nil).mp htop
          refine ⟨B, hB_or.resolve_left (by omega),
            by rw [trailingSkewEntry_def, bottomRightSubmatrix_finBlockDiag2_nested], ?_⟩
          rw [leadingPrincipalSubmatrix_finBlockDiag2_of_le _ le_rfl, quadMultiset_finBlockDiag2,
            quadMultiset_finBlockDiag2, quadMultiset_zero]; simp
      obtain ⟨B, hB, htr_eq, hMtop_quad⟩ := hsplit_top
      rw [hMtop_quad, HasHankelPartition.quadMultiset_leadingPrincipalSubmatrix_rhoParam hchar htop,
        htr_eq, hB.quadMultiset_eq hchar]
      set L := listMinkowskiSum
        ((oddTailSkewEntries Mtop (P.peelTail hnil)).map (fieldSqMultiset F))
      by_cases hev : Even (P.peelTail hnil).piParam
      · have hno : ¬ Odd (P.peelTail hnil).piParam := Nat.not_odd_iff_even.mpr hev
        rcases id hev with ⟨k₂, hk₂⟩
        rw [ite_eq_left hev, ite_eq_right hno]; rw [ite_eq_right hno] at hodd_rel
        have hexp : (P.rhoParam - P.oddTailCount) / 2 =
            ((P.peelTail hnil).rhoParam - (P.peelTail hnil).oddTailCount) / 2 +
              (P.peelTail hnil).piParam / 2 := by omega
        rw [hexp, iterMinkowskiSum_add, minkowskiSum_assoc,
          minkowskiSum_comm L _, ← minkowskiSum_assoc]
      · have hod : Odd (P.peelTail hnil).piParam := Nat.not_even_iff_odd.mp hev
        rcases id hod with ⟨k₂, hk₂⟩
        rw [ite_eq_right hev, ite_eq_left hod, List.map_append, List.map_singleton,
          listMinkowskiSum_append]
        simp only [listMinkowskiSum_cons, listMinkowskiSum_nil,
          minkowskiSum_singleton_zero]
        rw [ite_eq_left hod] at hodd_rel
        have hexp : (P.rhoParam - P.oddTailCount) / 2 =
            ((P.peelTail hnil).rhoParam - (P.peelTail hnil).oddTailCount) / 2 +
              ((P.peelTail hnil).piParam - 1) / 2 := by omega
        rw [hexp, iterMinkowskiSum_add, minkowskiSum_assoc,
          minkowskiSum_assoc, ← minkowskiSum_assoc L _ _,
          minkowskiSum_comm L _, minkowskiSum_assoc,
          ← minkowskiSum_assoc]
termination_by n _ _ _ => n
decreasing_by exact P.rhoParam_lt

/-- **Monic quadratic value multiset of a reduced matrix** `M` with `(ρ, π)`-partition `P` over a
finite field of odd characteristic (`ringChar F ≠ 2`). -/
theorem HasHankelPartition.monicQuadMultiset_eq {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {n : ℕ} {M : Matrix (Fin n) (Fin n) F} {P : HankelPartition n}
    (hM : HasHankelPartition M P) :
    monicQuadMultiset M =
      minkowskiSum (minkowskiSum (iterMinkowskiSum ((P.rhoParam - P.oddTailCount) / 2)
        (fieldProdMultiset F))
        (listMinkowskiSum
          ((oddTailSkewEntries M P).map (fieldSqMultiset F))))
        (hankelTrailingQuadMultiset M P) := by
  by_cases hnil : P.tailBlocks = []
  · have hr0 := rhoParam_eq_zero_of_tailBlocks_nil hnil
    obtain ⟨H1', hH1', rfl⟩ := (hasHankelPartition_nil_iff hnil).mp hM
    have hsum0 : P.zeroPad + P.piParam = n := by
      have := P.sum_eq; rw [hnil, List.sum_nil] at this; omega
    have hbr : trailingSkewEntry (finBlockDiag2 hsum0
        (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1') P = mainSkewDiagEntry H1' := by
      rw [trailingSkewEntry_def, bottomRightSubmatrix_finBlockDiag2]
    rw [monicQuadMultiset_zero_pad_block hchar hsum0 (by have := P.head_pos; omega) hH1']
    simp [hr0, hnil, hankelTrailingQuadMultiset, hbr]
  · have htop_quad := hM.quadMultiset_leadingPrincipalSubmatrix_rhoParam hchar
    obtain ⟨Mtop, H1', _, hH1', hM_eq⟩ := (hasHankelPartition_cons_iff hnil).mp hM
    have hlead : M.leadingPrincipalSubmatrix P.rhoParam_lt.le = Mtop := by
      rw [hM_eq]; exact leadingPrincipalSubmatrix_finBlockDiag2_of_le _ le_rfl _ _
    rw [hlead] at htop_quad
    have hbr : trailingSkewEntry M P = mainSkewDiagEntry H1' := by
      rw [hM_eq, trailingSkewEntry_def, bottomRightSubmatrix_finBlockDiag2_nested]
    have hm_pos : 1 ≤ P.zeroPad + P.piParam := by have := P.head_pos; omega
    conv_lhs => rw [hM_eq]
    rw [monicQuadMultiset_finBlockDiag2 _ hm_pos, htop_quad,
      monicQuadMultiset_zero_pad_block hchar rfl hm_pos hH1']
    congr 1; simp only [hankelTrailingQuadMultiset, hbr]

/-- **Monic quadratic value multiset of a square Hankel matrix** `H` (`1 ≤ n`) in odd
characteristic (`ringChar F ≠ 2`), expressed in terms of `hankelRed H` and
`P = hankelPartition hn H hH`. -/
theorem hankel_monicQuadMultiset_eq {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (hn : 1 ≤ n) {H : Matrix (Fin n) (Fin n) F}
    (hH : H.IsHankelMatrix) :
    let P := hankelPartition hn H hH
    monicQuadMultiset H =
      minkowskiSum (minkowskiSum (iterMinkowskiSum ((P.rhoParam - P.oddTailCount) / 2)
        (fieldProdMultiset F))
        (listMinkowskiSum
          ((oddTailSkewEntries (hankelRed H) P).map (fieldSqMultiset F))))
        (hankelTrailingQuadMultiset (hankelRed H) P) := by
  intro P; rw [← monicQuadMultiset_hankelRed H]
  exact (hasHankelPartition_hankelRed hn hH).monicQuadMultiset_eq hchar

/-- **Characteristic-`2` sharpness**: over `𝔽₂ = ZMod 2` (`ringChar (ZMod 2) = 2`), the `2 × 2`
non-strict lower skew-triangular Hankel matrix `M = [[0, 1], [1, 0]]` has `quadMultiset M ≠ T₂`
and `monicQuadMultiset M ≠ F₂`. -/
theorem quadMultiset_counterexample_char_two :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.hankelOfSeq 2 2 (fun k ↦ if k = 1 then 1 else 0)
    IsLowerSkewTriangularHankel M ∧
      quadMultiset M ≠ fieldProdMultiset (ZMod 2) ∧
      monicQuadMultiset M ≠ fieldUnivMultiset (ZMod 2) := by
  intro M
  have hskew : IsLowerSkewTriangularHankel M := by
    rw [isLowerSkewTriangularHankel_hankel_iff (by decide : 0 < 2)]
    refine ⟨fun k hk ↦ ?_, by decide⟩
    obtain rfl : k = 0 := by omega
    rfl
  have hval0 : ∀ v : Fin 2 → ZMod 2, v ⬝ᵥ (M *ᵥ v) = 0 := fun v ↦ by
    simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Fin.val_zero,
      Fin.val_one,
      Matrix.hankelOfSeq_apply]
    change v 0 * (0 * v 0 + 1 * v 1) + v 1 * (1 * v 0 + 0 * v 1) = 0
    rw [show v 0 * (0 * v 0 + 1 * v 1) + v 1 * (1 * v 0 + 0 * v 1) = (2 : ZMod 2) * (v 0 * v 1)
      by ring, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have hquad0 : quadMultiset M = fieldZeroMultiset (ZMod 2) 4 := by
    simp [quadMultiset_def, hval0, fieldZeroMultiset, ZMod.card]
  have hmonic0 : monicQuadMultiset M = fieldZeroMultiset (ZMod 2) 2 := by
    simp [monicQuadMultiset_succ_def, hval0, fieldZeroMultiset, ZMod.card]
  refine ⟨hskew, fun hq ↦ ?_, fun hm ↦ ?_⟩
  · have hc := congrArg (Multiset.count (1 : ZMod 2)) hq
    rw [hquad0, count_fieldZeroMultiset,
      count_fieldProdMultiset_of_ne_zero (by decide : (1 : ZMod 2) ≠ 0)] at hc
    simp [ZMod.card] at hc
  · have hc := congrArg (Multiset.count (1 : ZMod 2)) hm
    rw [hmonic0, count_fieldZeroMultiset, count_fieldUnivMultiset] at hc; simp at hc

end OddCharHankelMultisets


end Papers.arxiv_2204_04459
