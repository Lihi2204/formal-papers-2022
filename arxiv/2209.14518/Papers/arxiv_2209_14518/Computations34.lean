module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elhamdadi, Tushar Gona, Hitakshi
   Lahrani, "Topologies, Posets and Finite Quandles", arXiv:2209.14518,
   https://arxiv.org/abs/2209.14518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14518.Defs
public import Papers.arxiv_2209_14518.NonConnected

import Mathlib.Tactic.FinCases

/-!
# Finite Quandle and Continuous Poset Computations (Orders 3, 4, and 5)

Formalization of Section 5 (Tables 2, 3, and 4 Part I) of Elhamdadi, Gona, and Lahrani,
"Topologies, Posets and Finite Quandles" (`arXiv:2209.14518v1`), under standard Lean axioms:

1. **Finite quandle & poset engine (`Fin n`)**: `quandleOfTable`, `quandleOfMul`, `pairsRel`,
   `pairsPartialOrder`, `acyclic_of_reachCert`, `isRightContinuousPoset_of_reachCert`,
   `isLeftContinuousPoset_of_reachCert`, `certPoset`, `AllRightContinuous`, `AllLeftContinuous`,
   `not_isRightContinuousPoset_of_witness`, `not_isLeftContinuousPoset_of_witness`, and
   `no_nontrivial_isLeftContinuousPoset_of_leftMul_separating`.
2. **Order 3 (Table 2)**: `t2Row1`, full RC/LC classification, and refutation of line 567
   uniqueness (`((0, 2), (1, 2))` vs `((2, 0), (2, 1))`).
3. **Order 4 (Table 3, Rows 1–5)**: `t3Row1`–`t3Row5`, all valid RC/LC posets, Row 4 LC = `None`,
   and disproof of Row 1 RC #3 `((0, 1), (0, 3), (1, 2))`.
4. **Order 5, Part I (Table 4 Part I, Rows 1–7)**: `t4Part1Row1`–`t4Part1Row7`, all valid RC/LC
   posets, and disproof of all 6 invalid LC entries (Row 5 LC #1–#2 and Row 7 LC #1–#4).
-/

@[expose] public section

namespace Papers.arxiv_2209_14518

open scoped Quandles

/-! ### 1. Decidable Finite Quandle and Poset Engine -/

section FiniteEngine

/-- Boolean universal quantifier over `Fin n`. -/
def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ && allFin n fun i ↦ p i.castSucc

/-- Characterization of `allFin n p = true` as universal quantification over `Fin n`. -/
theorem allFin_eq_true_iff (n : ℕ) (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero => exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ rfl⟩
  | succ n ih => rw [allFin, Bool.and_eq_true, ih, Fin.forall_fin_succ']; exact and_comm

/-- Table lookup on `Fin 3`. -/
def f3 {α : Type*} (a₀ a₁ a₂ : α) : Fin 3 → α
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂

/-- Table lookup on `Fin 4`. -/
def f4 {α : Type*} (a₀ a₁ a₂ a₃ : α) : Fin 4 → α
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂ | ⟨3, _⟩ => a₃

/-- Table lookup on `Fin 5`. -/
def f5 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) : Fin 5 → α
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂ | ⟨3, _⟩ => a₃ | ⟨4, _⟩ => a₄

/-- Boolean check of idempotence, right-division invertibility, and right self-distributivity
for multiplication table `mul` and right-division table `invMul`. -/
def isQuandleTable {n : ℕ} (mul invMul : Fin n → Fin n → Fin n) : Bool :=
  (allFin n fun x ↦ mul x x == x) &&
  (allFin n fun y ↦ allFin n fun x ↦ invMul (mul x y) y == x) &&
  (allFin n fun y ↦ allFin n fun z ↦ mul (invMul z y) y == z) &&
  (allFin n fun x ↦ allFin n fun y ↦ allFin n fun z ↦
    mul (mul z y) x == mul (mul z x) (mul y x))

/-- Right-division table computed from multiplication table `mul` on `Fin n` by finite search. -/
def invMulOfMul {n : ℕ} (mul : Fin n → Fin n → Fin n) (z y : Fin n) : Fin n :=
  ((List.finRange n).find? fun x ↦ mul x y == z).getD z

/-- Constructs a right-distributive `Quandle (Fin n)` from multiplication and right-division
tables certified by `isQuandleTable`. -/
@[instance_reducible]
def quandleOfTable (n : ℕ) (mul invMul : Fin n → Fin n → Fin n)
    (h : isQuandleTable mul invMul = true) : Quandle (Fin n) where
  act y x := mul x y
  invAct y z := invMul z y
  left_inv y x := by
    simp only [isQuandleTable, Bool.and_eq_true, allFin_eq_true_iff, beq_iff_eq] at h
    exact h.1.1.2 y x
  right_inv y z := by
    simp only [isQuandleTable, Bool.and_eq_true, allFin_eq_true_iff, beq_iff_eq] at h
    exact h.1.2 y z
  self_distrib {x y z} := by
    simp only [isQuandleTable, Bool.and_eq_true, allFin_eq_true_iff, beq_iff_eq] at h
    exact h.2 x y z
  fix {x} := by
    simp only [isQuandleTable, Bool.and_eq_true, allFin_eq_true_iff, beq_iff_eq] at h
    exact h.1.1.1 x

/-- Constructs a right-distributive `Quandle (Fin n)` from multiplication table `mul` alone. -/
@[instance_reducible]
def quandleOfMul (n : ℕ) (mul : Fin n → Fin n → Fin n)
    (h : isQuandleTable mul (invMulOfMul mul) = true) : Quandle (Fin n) :=
  quandleOfTable n mul (invMulOfMul mul) h

/-- Generating relation on `Fin n` defined by membership in `pairs`. -/
def pairsRel {n : ℕ} (pairs : List (Fin n × Fin n)) (x y : Fin n) : Prop := (x, y) ∈ pairs

/-- Membership characterization of `pairsRel`. -/
@[simp] theorem pairsRel_iff {n : ℕ} (pairs : List (Fin n × Fin n)) (x y : Fin n) :
    pairsRel pairs x y ↔ (x, y) ∈ pairs := Iff.rfl

/-- Partial order on `Fin n` generated by an acyclic edge list `pairs`. -/
@[instance_reducible]
def pairsPartialOrder {n : ℕ} (pairs : List (Fin n × Fin n))
    (hacyc : ∀ x : Fin n, ¬ Relation.TransGen (pairsRel pairs) x x) : PartialOrder (Fin n) :=
  acyclic_reflTransGen_partialOrder (pairsRel pairs) hacyc

/-- Acyclicity of `pairsRel pairs` certified by a closed, irreflexive boolean matrix `reach`. -/
theorem acyclic_of_reachCert {n : ℕ} {pairs : List (Fin n × Fin n)}
    (reach : Fin n → Fin n → Bool)
    (hstep : ∀ x y : Fin n, pairsRel pairs x y → reach x y = true)
    (htrans : ∀ x y z : Fin n, reach x y = true → pairsRel pairs y z → reach x z = true)
    (hirr : ∀ x : Fin n, reach x x = false) :
    ∀ x : Fin n, ¬ Relation.TransGen (pairsRel pairs) x x := by
  have hreach : ∀ ⦃x y : Fin n⦄, Relation.TransGen (pairsRel pairs) x y → reach x y = true := by
    intro x y hxy; induction hxy with
    | single h => exact hstep _ _ h
    | tail _ hyz ih => exact htrans _ _ _ ih hyz
  exact fun x hxx ↦ Bool.false_ne_true ((hirr x).symm.trans (hreach hxx))

/-- Equivalence between `Relation.TransGen (pairsRel pairs)` and a certified boolean matrix
`reach`. -/
theorem transGen_iff_of_reachCert {n : ℕ} {pairs : List (Fin n × Fin n)}
    (reach : Fin n → Fin n → Bool)
    (hstep : ∀ x y : Fin n, pairsRel pairs x y → reach x y = true)
    (htrans : ∀ x y z : Fin n, reach x y = true → pairsRel pairs y z → reach x z = true)
    (hsound : ∀ x y : Fin n, reach x y = true → Relation.TransGen (pairsRel pairs) x y)
    (x y : Fin n) : Relation.TransGen (pairsRel pairs) x y ↔ reach x y = true := by
  refine ⟨fun h ↦ ?_, hsound x y⟩
  induction h with | single h1 => exact hstep _ _ h1 | tail _ hyz ih => exact htrans _ _ _ ih hyz

/-- Boolean check for right-continuity of `mul` with respect to strict order `reach`. -/
def checkRightCont {n : ℕ} (mul : Fin n → Fin n → Fin n) (reach : Fin n → Fin n → Bool) : Bool :=
  allFin n fun x ↦ allFin n fun y ↦ allFin n fun z ↦
    !reach x y || ((mul x z == mul y z) || reach (mul x z) (mul y z))

/-- Boolean check for left-continuity of `mul` with respect to strict order `reach`. -/
def checkLeftCont {n : ℕ} (mul : Fin n → Fin n → Fin n) (reach : Fin n → Fin n → Bool) : Bool :=
  allFin n fun x ↦ allFin n fun y ↦ allFin n fun z ↦
    !reach x y || ((mul z x == mul z y) || reach (mul z x) (mul z y))

private theorem checkOpCont_of_reachCert {n : ℕ} (op : Fin n → Fin n → Fin n)
    {pairs : List (Fin n × Fin n)} (reach : Fin n → Fin n → Bool)
    (hstep : ∀ x y : Fin n, pairsRel pairs x y → reach x y = true)
    (htrans : ∀ x y z : Fin n, reach x y = true → pairsRel pairs y z → reach x z = true)
    (hsound : ∀ x y : Fin n, reach x y = true → Relation.TransGen (pairsRel pairs) x y)
    (hirr : ∀ x : Fin n, reach x x = false) :
    (∀ z : Fin n, @Monotone (Fin n) (Fin n)
      (pairsPartialOrder pairs (acyclic_of_reachCert reach hstep htrans hirr)).toPreorder
      (pairsPartialOrder pairs (acyclic_of_reachCert reach hstep htrans hirr)).toPreorder
      (op z)) ↔ (allFin n fun x ↦ allFin n fun y ↦ allFin n fun z ↦
        !reach x y || ((op z x == op z y) || reach (op z x) (op z y))) = true := by
  let p := pairsPartialOrder pairs (acyclic_of_reachCert reach hstep htrans hirr)
  have htr := transGen_iff_of_reachCert reach hstep htrans hsound
  have hle : ∀ u v : Fin n, p.le u v ↔ u = v ∨ reach u v = true := fun u v ↦ by
    change Relation.ReflTransGen (pairsRel pairs) u v ↔ _
    rw [Relation.reflTransGen_iff_eq_or_transGen, eq_comm (a := v) (b := u), htr u v]
  simp only [allFin_eq_true_iff, Bool.or_eq_true, beq_iff_eq]
  refine ⟨fun h x y z ↦ ?_, fun h z x y hxy ↦ ?_⟩
  · by_cases hr : reach x y = true
    · exact Or.inr ((hle (op z x) (op z y)).mp (h z ((hle x y).mpr (Or.inr hr))))
    · exact Or.inl (by simp [Bool.eq_false_iff.mpr hr])
  · rcases (hle x y).mp hxy with rfl | hr
    · exact p.le_refl _
    · have hc := h x y z; simp only [hr, Bool.not_true, Bool.false_eq_true, false_or] at hc
      exact (hle (op z x) (op z y)).mpr hc

/-- Equivalence between `IsRightContinuousPoset` on `pairsPartialOrder` and `checkRightCont`. -/
theorem isRightContinuousPoset_of_reachCert {n : ℕ} [s : Shelf (Fin n)]
    {pairs : List (Fin n × Fin n)} (reach : Fin n → Fin n → Bool)
    (hstep : ∀ x y : Fin n, pairsRel pairs x y → reach x y = true)
    (htrans : ∀ x y z : Fin n, reach x y = true → pairsRel pairs y z → reach x z = true)
    (hsound : ∀ x y : Fin n, reach x y = true → Relation.TransGen (pairsRel pairs) x y)
    (hirr : ∀ x : Fin n, reach x x = false) :
    @IsRightContinuousPoset (Fin n) s
      (pairsPartialOrder pairs (acyclic_of_reachCert reach hstep htrans hirr)) ↔
      checkRightCont qMul reach = true := by
  rw [isRightContinuousPoset_iff]
  exact checkOpCont_of_reachCert (fun z x ↦ qMul x z) reach hstep htrans hsound hirr

/-- Equivalence between `IsLeftContinuousPoset` on `pairsPartialOrder` and `checkLeftCont`. -/
theorem isLeftContinuousPoset_of_reachCert {n : ℕ} [s : Shelf (Fin n)]
    {pairs : List (Fin n × Fin n)} (reach : Fin n → Fin n → Bool)
    (hstep : ∀ x y : Fin n, pairsRel pairs x y → reach x y = true)
    (htrans : ∀ x y z : Fin n, reach x y = true → pairsRel pairs y z → reach x z = true)
    (hsound : ∀ x y : Fin n, reach x y = true → Relation.TransGen (pairsRel pairs) x y)
    (hirr : ∀ x : Fin n, reach x x = false) :
    @IsLeftContinuousPoset (Fin n) s
      (pairsPartialOrder pairs (acyclic_of_reachCert reach hstep htrans hirr)) ↔
      checkLeftCont qMul reach = true := by
  rw [isLeftContinuousPoset_iff]
  exact checkOpCont_of_reachCert (fun z x ↦ qMul z x) reach hstep htrans hsound hirr

/-- Inserts `x` at the head of `l` only if `x` is not already present. -/
def consNew {α : Type*} [BEq α] (x : α) (l : List α) : List α :=
  if l.contains x then l else x :: l

/-- Extends an edge list `acc` by composing with single edges from `pairs` without duplicates. -/
def stepReachPairs {n : ℕ} (pairs acc : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  acc.foldl (fun l xy ↦
    pairs.foldl (fun l' yz ↦
      if xy.2 == yz.1 then consNew (xy.1, yz.2) l' else l') l) acc

/-- Computes the `k`-step deduplicated transitive closure edge list of `pairs`. -/
def reachPairs {n : ℕ} (pairs : List (Fin n × Fin n)) : ℕ → List (Fin n × Fin n)
  | 0 => pairs
  | k + 1 => stepReachPairs pairs (reachPairs pairs k)

private theorem mem_consNew_self_or {α : Type*} [BEq α] [LawfulBEq α] {x p : α} {l : List α} :
    p ∈ consNew x l ↔ p = x ∨ p ∈ l := by
  by_cases h : l.contains x = true
  · simp only [consNew, h, ↓reduceIte]
    exact ⟨Or.inr, fun hp ↦ hp.elim (fun e ↦ e ▸ List.contains_iff_mem.mp h) id⟩
  · simp only [consNew, h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]

private theorem mem_foldl_of_mem {α β : Type*} (x : α) (f : List α → β → List α)
    (hf : ∀ l b, x ∈ l → x ∈ f l b) (l : List α) (hl : x ∈ l) (bs : List β) :
    x ∈ bs.foldl f l := by
  induction bs generalizing l with | nil => exact hl | cons b _ ih => exact ih _ (hf l b hl)

private theorem foldl_inv_mem {α β : Type*} (P : α → Prop) (f : List α → β → List α)
    (l : List α) (hl : ∀ x ∈ l, P x) (bs : List β)
    (hf : ∀ l b, b ∈ bs → (∀ x ∈ l, P x) → ∀ x ∈ f l b, P x) :
    ∀ x ∈ bs.foldl f l, P x := by
  induction bs generalizing l with
  | nil => exact hl
  | cons b _ ih =>
    exact ih _ (hf l b List.mem_cons_self hl)
      fun l' b' hb' ↦ hf l' b' (List.mem_cons_of_mem _ hb')

private theorem mem_reachPairs_of_rel {n : ℕ} {pairs : List (Fin n × Fin n)} {k : ℕ}
    {x y : Fin n} (h : pairsRel pairs x y) : (x, y) ∈ reachPairs pairs k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    refine mem_foldl_of_mem (x, y) _ (fun l xy hl ↦ mem_foldl_of_mem (x, y) _ ?_ l hl pairs)
      _ ih _
    intro l' yz hl'
    by_cases hc : (xy.2 == yz.1) = true
    · simp only [hc, ↓reduceIte]; exact mem_consNew_self_or.mpr (Or.inr hl')
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hl'

private theorem transGen_of_mem_reachPairs_aux {n : ℕ} (pairs : List (Fin n × Fin n)) (k : ℕ) :
    ∀ p ∈ reachPairs pairs k, Relation.TransGen (pairsRel pairs) p.1 p.2 := by
  induction k with
  | zero => exact fun _ hp ↦ Relation.TransGen.single hp
  | succ k ih =>
    refine foldl_inv_mem (fun p ↦ Relation.TransGen (pairsRel pairs) p.1 p.2) _
      (reachPairs pairs k) ih (reachPairs pairs k) fun l xy hxy hl ↦ ?_
    refine foldl_inv_mem _ _ l hl pairs fun l' yz hyz hl' q hq ↦ ?_
    by_cases hc : (xy.2 == yz.1) = true
    · simp only [hc, ↓reduceIte] at hq
      rcases mem_consNew_self_or.mp hq with rfl | hrl
      · exact (ih xy hxy).tail (by rw [pairsRel_iff, beq_iff_eq.mp hc]; exact hyz)
      · exact hl' q hrl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hq; exact hl' q hq

/-- Boolean certificate verifying that `reachPairs pairs n` is closed under appending edges of
`pairs` and has no diagonal elements. -/
def isReachCertBool {n : ℕ} (pairs : List (Fin n × Fin n)) : Bool :=
  let r := reachPairs pairs n
  (r.all fun xy ↦ pairs.all fun yz ↦ !(xy.2 == yz.1) || r.contains (xy.1, yz.2)) &&
  (r.all fun xy ↦ !(xy.1 == xy.2))

/-- Extracts reachability certificate properties from `isReachCertBool pairs = true`. -/
theorem isReachCertBool_spec {n : ℕ} {pairs : List (Fin n × Fin n)}
    (h : isReachCertBool pairs = true) :
    (∀ x y : Fin n, pairsRel pairs x y → (reachPairs pairs n).contains (x, y) = true) ∧
    (∀ x y z : Fin n, (reachPairs pairs n).contains (x, y) = true → pairsRel pairs y z →
      (reachPairs pairs n).contains (x, z) = true) ∧
    (∀ x y : Fin n, (reachPairs pairs n).contains (x, y) = true →
      Relation.TransGen (pairsRel pairs) x y) ∧
    (∀ x : Fin n, (reachPairs pairs n).contains (x, x) = false) := by
  simp only [isReachCertBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  refine ⟨fun _ _ hxy ↦ List.contains_iff_mem.mpr (mem_reachPairs_of_rel hxy),
    fun x y z hxy hyz ↦ ?_,
    fun x y hxy ↦ transGen_of_mem_reachPairs_aux pairs n (x, y) (List.contains_iff_mem.mp hxy),
    fun x ↦ ?_⟩
  · rcases h.1 (x, y) (List.contains_iff_mem.mp hxy) (y, z) hyz with hne | hz
    · simp at hne
    · exact hz
  · by_contra ht
    have hdiag := h.2 (x, x) (List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false ht))
    simp at hdiag

/-- Acyclicity of `pairs` certified by `isReachCertBool pairs = true`. -/
theorem acyclic_of_isReachCertBool {n : ℕ} {pairs : List (Fin n × Fin n)}
    (h : isReachCertBool pairs = true) :
    ∀ x : Fin n, ¬ Relation.TransGen (pairsRel pairs) x x :=
  acyclic_of_reachCert (fun x y ↦ (reachPairs pairs n).contains (x, y))
    (isReachCertBool_spec h).1 (isReachCertBool_spec h).2.1 (isReachCertBool_spec h).2.2.2

/-- Certified `PartialOrder (Fin n)` built from edge list `pairs`. -/
@[instance_reducible]
def certPoset {n : ℕ} (pairs : List (Fin n × Fin n))
    (h : isReachCertBool pairs = true) : PartialOrder (Fin n) :=
  pairsPartialOrder pairs (acyclic_of_isReachCertBool h)

/-- Characterization of `certPoset` strict order via `reachPairs`. -/
theorem certPoset_lt_iff {n : ℕ} {pairs : List (Fin n × Fin n)}
    (h : isReachCertBool pairs = true) (x y : Fin n) :
    (certPoset pairs h).lt x y ↔ (x, y) ∈ reachPairs pairs n := by
  have hs := isReachCertBool_spec h
  change (acyclic_reflTransGen_partialOrder (pairsRel pairs)
    (acyclic_of_isReachCertBool h)).lt x y ↔ _
  rw [acyclic_reflTransGen_partialOrder_lt_iff_transGen (acyclic_of_isReachCertBool h),
    transGen_iff_of_reachCert (fun u v ↦ (reachPairs pairs n).contains (u, v))
      hs.1 hs.2.1 hs.2.2.1 x y, List.contains_iff_mem]

/-- Characterization of `certPoset` weak order via `reachPairs`. -/
theorem certPoset_le_iff {n : ℕ} {pairs : List (Fin n × Fin n)}
    (h : isReachCertBool pairs = true) (x y : Fin n) :
    (certPoset pairs h).le x y ↔ x = y ∨ (x, y) ∈ reachPairs pairs n := by
  have hs := isReachCertBool_spec h
  change Relation.ReflTransGen (pairsRel pairs) x y ↔ _
  rw [Relation.reflTransGen_iff_eq_or_transGen, eq_comm (a := y) (b := x),
    transGen_iff_of_reachCert (fun u v ↦ (reachPairs pairs n).contains (u, v))
      hs.1 hs.2.1 hs.2.2.1 x y, List.contains_iff_mem]

/-- Fast boolean monotonicity check for `op : Fin n → Fin n → Fin n` on edge list `r`. -/
def checkContList {n : ℕ} (op : Fin n → Fin n → Fin n) (r : List (Fin n × Fin n)) : Bool :=
  r.all fun xy ↦ allFin n fun z ↦ (op z xy.1 == op z xy.2) || r.contains (op z xy.1, op z xy.2)

private theorem monotone_of_checkContList {n : ℕ} (op : Fin n → Fin n → Fin n)
    {pairs : List (Fin n × Fin n)} {h : isReachCertBool pairs = true}
    (hc : checkContList op (reachPairs pairs n) = true) :
    ∀ z : Fin n, @Monotone (Fin n) (Fin n) (certPoset pairs h).toPreorder
      (certPoset pairs h).toPreorder (op z) := by
  let p := certPoset pairs h
  simp only [checkContList, List.all_eq_true, allFin_eq_true_iff, Bool.or_eq_true,
    beq_iff_eq, List.contains_iff_mem] at hc
  intro z x y hxy
  rcases (certPoset_le_iff h x y).mp hxy with rfl | hr
  · exact p.le_refl _
  · exact (certPoset_le_iff h (op z x) (op z y)).mpr (hc (x, y) hr z)

/-- Every edge list in `ps` generates a certified right-continuous poset on `s`. -/
def AllRightContinuous {n : ℕ} (s : Shelf (Fin n)) (ps : List (List (Fin n × Fin n))) : Prop :=
  ∀ pairs ∈ ps, ∃ h : isReachCertBool pairs = true,
    @IsRightContinuousPoset (Fin n) s (certPoset pairs h)

/-- Every edge list in `ps` generates a certified left-continuous poset on `s`. -/
def AllLeftContinuous {n : ℕ} (s : Shelf (Fin n)) (ps : List (List (Fin n × Fin n))) : Prop :=
  ∀ pairs ∈ ps, ∃ h : isReachCertBool pairs = true,
    @IsLeftContinuousPoset (Fin n) s (certPoset pairs h)

/-- Batch boolean certification of `AllRightContinuous`. -/
theorem allRightContinuous_of_bool {n : ℕ} (s : Shelf (Fin n)) {ps : List (List (Fin n × Fin n))}
    (hc : (ps.all fun pairs ↦
      isReachCertBool pairs &&
        checkContList (fun z x ↦ @qMul (Fin n) s x z) (reachPairs pairs n)) = true) :
    AllRightContinuous s ps := by
  simp only [List.all_eq_true, Bool.and_eq_true] at hc
  intro pairs hmem
  exact ⟨(hc pairs hmem).1,
    @IsRightContinuousPoset.mk (Fin n) s (certPoset pairs (hc pairs hmem).1)
      (monotone_of_checkContList (fun z x ↦ @qMul (Fin n) s x z) (hc pairs hmem).2)⟩

/-- Batch boolean certification of `AllLeftContinuous`. -/
theorem allLeftContinuous_of_bool {n : ℕ} (s : Shelf (Fin n)) {ps : List (List (Fin n × Fin n))}
    (hc : (ps.all fun pairs ↦
      isReachCertBool pairs &&
        checkContList (fun z x ↦ @qMul (Fin n) s z x) (reachPairs pairs n)) = true) :
    AllLeftContinuous s ps := by
  simp only [List.all_eq_true, Bool.and_eq_true] at hc
  intro pairs hmem
  exact ⟨(hc pairs hmem).1,
    @IsLeftContinuousPoset.mk (Fin n) s (certPoset pairs (hc pairs hmem).1)
      (monotone_of_checkContList (fun z x ↦ @qMul (Fin n) s z x) (hc pairs hmem).2)⟩

/-- Refutes `IsRightContinuousPoset Q` from `x ≤ y` and `z` failing `qMul x z ≤ qMul y z`. -/
theorem not_isRightContinuousPoset_of_witness {Q : Type*} [Shelf Q] [PartialOrder Q]
    {x y z : Q} (hxy : x ≤ y) (hnot : ¬ qMul x z ≤ qMul y z) : ¬ IsRightContinuousPoset Q :=
  fun h ↦ hnot (h.monotone_qRightMul z hxy)

/-- Refutes `IsLeftContinuousPoset Q` from `x ≤ y` and `z` failing `qMul z x ≤ qMul z y`. -/
theorem not_isLeftContinuousPoset_of_witness {Q : Type*} [Shelf Q] [PartialOrder Q]
    {x y z : Q} (hxy : x ≤ y) (hnot : ¬ qMul z x ≤ qMul z y) : ¬ IsLeftContinuousPoset Q :=
  fun h ↦ hnot (h.monotone_qLeftMul z hxy)

/-- Boolean check that left multiplications separate all points of `Fin n`. -/
def checkLeftMulSeparating {n : ℕ} (mul : Fin n → Fin n → Fin n) : Bool :=
  allFin n fun x ↦ allFin n fun y ↦ (x == y) || !(allFin n fun z ↦ mul z x == mul z y)

/-- Extracts left-multiplication separation from `checkLeftMulSeparating`. -/
theorem forall_eq_of_checkLeftMulSeparating {n : ℕ} [s : Shelf (Fin n)]
    (hc : @checkLeftMulSeparating n (@qMul (Fin n) s) = true) :
    ∀ x y : Fin n, (∀ z : Fin n, qLeftMul z x = qLeftMul z y) → x = y := by
  simp only [checkLeftMulSeparating, allFin_eq_true_iff, Bool.or_eq_true, beq_iff_eq] at hc
  intro x y hxy
  rcases hc x y with rfl | hne
  · rfl
  · have hall : (allFin n fun z ↦ qMul z x == qMul z y) = true :=
      (allFin_eq_true_iff n _).mpr fun z ↦ beq_iff_eq.mpr (hxy z)
    rw [hall] at hne; exact Bool.noConfusion hne

/-- If left multiplications separate points of a finite rack or quandle `Q`, then every
left-continuous partial order on `Q` has no strict comparabilities. -/
theorem no_nontrivial_isLeftContinuousPoset_of_leftMul_separating {Q : Type*} [Rack Q] [Finite Q]
    (hsep : ∀ x y : Q, (∀ z : Q, qLeftMul z x = qLeftMul z y) → x = y)
    (p : PartialOrder Q) (hp : @IsLeftContinuousPoset Q _ p) : ∀ x y : Q, ¬ p.lt x y := by
  let _ : PartialOrder Q := p
  intro x y hlt
  exact hlt.ne (hsep x y (eq_of_le_of_isLeftContinuousPoset hlt.le))

end FiniteEngine

/-! ### 2. Order 3 Quandle and Classification (Table 2, Line 567 Erratum) -/

section Order3

/-- Right-distributive order-three quandle with table `[[0, 0, 1], [1, 1, 0], [2, 2, 2]]`. -/
@[instance_reducible] def t2Row1 : Quandle (Fin 3) :=
  quandleOfMul 3 (f3 (f3 0 0 1) (f3 1 1 0) (f3 2 2 2)) rfl
/-- Right-continuous poset on `t2Row1` generated by `[(0, 2), (1, 2)]`. -/
@[instance_reducible] def t2Row1RCTop : PartialOrder (Fin 3) := certPoset [(0, 2), (1, 2)] rfl
/-- Dual right-continuous poset on `t2Row1` generated by `[(2, 0), (2, 1)]`. -/
@[instance_reducible] def t2Row1RCBot : PartialOrder (Fin 3) := certPoset [(2, 0), (2, 1)] rfl
/-- Left-continuous poset on `t2Row1` generated by `[(0, 1)]`. -/
@[instance_reducible] def t2Row1LC01 : PartialOrder (Fin 3) := certPoset [(0, 1)] rfl
/-- Dual left-continuous poset on `t2Row1` generated by `[(1, 0)]`. -/
@[instance_reducible] def t2Row1LC10 : PartialOrder (Fin 3) := certPoset [(1, 0)] rfl

/-- Identification of `t2Row1RCTop` with `topSingletonPoset 2`. -/
theorem t2Row1RCTop_eq_topSingletonPoset : t2Row1RCTop = topSingletonPoset (2 : Fin 3) := by
  refine @PartialOrder.ext_lt (Fin 3) t2Row1RCTop (topSingletonPoset 2) fun x y ↦ ?_
  change (certPoset [(0, 2), (1, 2)] rfl).lt x y ↔ _
  rw [certPoset_lt_iff rfl, topSingletonPoset_lt_iff]
  fin_cases x <;> fin_cases y <;> decide

/-- Identification of `t2Row1RCBot` with `botSingletonPoset 2`. -/
theorem t2Row1RCBot_eq_botSingletonPoset : t2Row1RCBot = botSingletonPoset (2 : Fin 3) := by
  refine @PartialOrder.ext_lt (Fin 3) t2Row1RCBot (botSingletonPoset 2) fun x y ↦ ?_
  change (certPoset [(2, 0), (2, 1)] rfl).lt x y ↔ _
  rw [certPoset_lt_iff rfl, botSingletonPoset_lt_iff]
  fin_cases x <;> fin_cases y <;> decide

/-- Verification of both right-continuous posets and both left-continuous posets on `t2Row1`. -/
theorem t2Row1_valid_posets :
    @IsRightContinuousPoset (Fin 3) t2Row1.toShelf t2Row1RCTop ∧
    @IsRightContinuousPoset (Fin 3) t2Row1.toShelf t2Row1RCBot ∧
    @IsLeftContinuousPoset (Fin 3) t2Row1.toShelf t2Row1LC01 ∧
    @IsLeftContinuousPoset (Fin 3) t2Row1.toShelf t2Row1LC10 :=
  ⟨@IsRightContinuousPoset.mk (Fin 3) t2Row1.toShelf t2Row1RCTop
      (monotone_of_checkContList (fun z x ↦ @qMul (Fin 3) t2Row1.toShelf x z) rfl),
   @IsRightContinuousPoset.mk (Fin 3) t2Row1.toShelf t2Row1RCBot
      (monotone_of_checkContList (fun z x ↦ @qMul (Fin 3) t2Row1.toShelf x z) rfl),
   @IsLeftContinuousPoset.mk (Fin 3) t2Row1.toShelf t2Row1LC01
      (monotone_of_checkContList (fun z x ↦ @qMul (Fin 3) t2Row1.toShelf z x) rfl),
   @IsLeftContinuousPoset.mk (Fin 3) t2Row1.toShelf t2Row1LC10
      (monotone_of_checkContList (fun z x ↦ @qMul (Fin 3) t2Row1.toShelf z x) rfl)⟩

/-- Every inner automorphism of `t2Row1` fixes `2`. -/
theorem t2Row1_innerAut_fix_two :
    ∀ g : @Rack.innerAutSubgroup (Fin 3) t2Row1.toRack, g • (2 : Fin 3) = 2 := by
  let _ := t2Row1
  exact (forall_smul_eq_self_iff_forall_qMul_eq (2 : Fin 3)).mpr fun z ↦ by
    fin_cases z <;> rfl

/-- The inner automorphism group of `t2Row1` acts transitively on `{0, 1}`. -/
theorem t2Row1_innerAut_transitive_ne_two :
    ∀ ⦃x y : Fin 3⦄, x ≠ 2 → y ≠ 2 →
      ∃ g : @Rack.innerAutSubgroup (Fin 3) t2Row1.toRack, g • x = y := by
  let _ := t2Row1
  intro x y hx hy
  fin_cases x <;> fin_cases y <;>
    first
    | exact ⟨1, rfl⟩
    | exact ⟨⟨Rack.innerAut 2, Rack.innerAut_mem_innerAutSubgroup 2⟩, rfl⟩
    | exact False.elim (hx rfl)
    | exact False.elim (hy rfl)

/-- Complete classification of nontrivial right-continuous posets on `t2Row1`. -/
theorem t2Row1_rc_classification (p : PartialOrder (Fin 3)) :
    (@IsRightContinuousPoset (Fin 3) t2Row1.toShelf p ∧ ∃ x y : Fin 3, p.lt x y) ↔
      p = topSingletonPoset (2 : Fin 3) ∨ p = botSingletonPoset (2 : Fin 3) := by
  let _ := t2Row1
  refine ⟨fun ⟨hp, hnt⟩ ↦
    eq_top_or_bot_of_twoOrbit_singleton p hp t2Row1_innerAut_fix_two
      t2Row1_innerAut_transitive_ne_two hnt,
    fun h ↦ h.elim ?_ ?_⟩
  · rintro rfl
    exact ⟨isRightContinuousPoset_topSingletonPoset 2 t2Row1_innerAut_fix_two,
      0, 2, topSingletonPoset_lt_iff.mpr ⟨by decide, rfl⟩⟩
  · rintro rfl
    exact ⟨isRightContinuousPoset_botSingletonPoset 2 t2Row1_innerAut_fix_two,
      2, 0, botSingletonPoset_lt_iff.mpr ⟨rfl, by decide⟩⟩

/-- Refutation of uniqueness for right-continuous posets on `t2Row1`: `t2Row1RCTop` and
`t2Row1RCBot` are neither order-isomorphic nor homeomorphic in their upper-set topologies. -/
theorem t2Row1_rc_top_bot_refutes_uniqueness :
    (@IsRightContinuousPoset (Fin 3) t2Row1.toShelf t2Row1RCTop ∧
      @IsRightContinuousPoset (Fin 3) t2Row1.toShelf t2Row1RCBot) ∧
    IsEmpty (@OrderIso (Fin 3) (Fin 3) t2Row1RCTop.toLE t2Row1RCBot.toLE) ∧
    IsEmpty (@Homeomorph (Fin 3) (Fin 3)
      (@Topology.upperSet (Fin 3) t2Row1RCTop.toPreorder)
      (@Topology.upperSet (Fin 3) t2Row1RCBot.toPreorder)) := by
  have _ : Nontrivial {x : Fin 3 // x ≠ (2 : Fin 3)} :=
    ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩
  refine ⟨⟨t2Row1_valid_posets.1, t2Row1_valid_posets.2.1⟩, ?_, ?_⟩
  · rw [t2Row1RCTop_eq_topSingletonPoset, t2Row1RCBot_eq_botSingletonPoset]
    exact isEmpty_orderIso_top_bot_singletonPoset (2 : Fin 3)
  · rw [t2Row1RCTop_eq_topSingletonPoset, t2Row1RCBot_eq_botSingletonPoset]
    exact isEmpty_homeomorph_upperSet_top_bot_singleton (2 : Fin 3)

/-- Complete classification of nontrivial left-continuous posets on `t2Row1`. -/
theorem t2Row1_lc_classification (p : PartialOrder (Fin 3)) :
    (@IsLeftContinuousPoset (Fin 3) t2Row1.toShelf p ∧ ∃ x y : Fin 3, p.lt x y) ↔
      p = t2Row1LC01 ∨ p = t2Row1LC10 := by
  let _ := t2Row1; let _ : PartialOrder (Fin 3) := p
  refine ⟨fun ⟨hp, a, b, hab⟩ ↦ ?_, fun h ↦ h.elim ?_ ?_⟩
  · have hno2 : ∀ u v : Fin 3, p.lt u v → (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
      intro u v huv
      have h0 : qLeftMul (0 : Fin 3) u = qLeftMul (0 : Fin 3) v :=
        eq_of_le_of_isLeftContinuousPoset huv.le 0
      fin_cases u <;> fin_cases v <;>
        first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr ⟨rfl, rfl⟩
        | exact False.elim (lt_irrefl _ huv)
        | exact False.elim (by cases h0)
    have hsingle : ∀ (a₀ b₀ : Fin 3) (ps : List (Fin 3 × Fin 3))
        (hc : isReachCertBool ps = true),
        p.lt a₀ b₀ → reachPairs ps 3 = [(a₀, b₀)] → p = certPoset ps hc := by
      intro a₀ b₀ ps hc hlt hrp
      refine @PartialOrder.ext_lt (Fin 3) p (certPoset ps hc) fun u v ↦ ?_
      rw [certPoset_lt_iff hc, hrp, List.mem_singleton]
      refine ⟨fun huv ↦ ?_, fun heq ↦ by cases heq; exact hlt⟩
      rcases hno2 u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hno2 a₀ b₀ hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (lt_asymm hlt huv)
      · exact False.elim (lt_asymm hlt huv)
      · rfl
    rcases hno2 a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (hsingle 0 1 [(0, 1)] rfl hab rfl)
    · exact Or.inr (hsingle 1 0 [(1, 0)] rfl hab rfl)
  · rintro rfl
    exact ⟨t2Row1_valid_posets.2.2.1, 0, 1, (certPoset_lt_iff rfl 0 1).mpr (by decide)⟩
  · rintro rfl
    exact ⟨t2Row1_valid_posets.2.2.2, 1, 0, (certPoset_lt_iff rfl 1 0).mpr (by decide)⟩

/-- Explicit order isomorphism between `t2Row1LC01` and `t2Row1LC10` via swapping `0` and `1`. -/
def t2Row1LC01OrderIso : @OrderIso (Fin 3) (Fin 3) t2Row1LC01.toLE t2Row1LC10.toLE where
  toFun := f3 1 0 2
  invFun := f3 1 0 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {x y} := by
    change (certPoset [(1, 0)] rfl).le (f3 1 0 2 x) (f3 1 0 2 y) ↔
      (certPoset [(0, 1)] rfl).le x y
    rw [certPoset_le_iff rfl, certPoset_le_iff rfl]
    fin_cases x <;> fin_cases y <;> decide

end Order3

/-! ### 3. Order 4 Quandles and Posets (Table 3, Rows 1–5) -/

section Order4

/-- Order-four quandle `t3Row1`. -/
@[instance_reducible] def t3Row1 : Quandle (Fin 4) :=
  quandleOfMul 4 (f4 (f4 0 0 0 0) (f4 1 1 1 2) (f4 2 2 2 1) (f4 3 3 3 3)) rfl
/-- Order-four quandle `t3Row2`. -/
@[instance_reducible] def t3Row2 : Quandle (Fin 4) :=
  quandleOfMul 4 (f4 (f4 0 0 0 1) (f4 1 1 1 2) (f4 2 2 2 0) (f4 3 3 3 3)) rfl
/-- Order-four quandle `t3Row3`. -/
@[instance_reducible] def t3Row3 : Quandle (Fin 4) :=
  quandleOfMul 4 (f4 (f4 0 0 1 1) (f4 1 1 0 0) (f4 2 2 2 2) (f4 3 3 3 3)) rfl
/-- Order-four quandle `t3Row4`. -/
@[instance_reducible] def t3Row4 : Quandle (Fin 4) :=
  quandleOfMul 4 (f4 (f4 0 0 0 0) (f4 1 1 3 2) (f4 2 3 2 1) (f4 3 2 1 3)) rfl
/-- Order-four quandle `t3Row5`. -/
@[instance_reducible] def t3Row5 : Quandle (Fin 4) :=
  quandleOfMul 4 (f4 (f4 0 0 1 1) (f4 1 1 0 0) (f4 3 3 2 2) (f4 2 2 3 3)) rfl

/-- Valid right-continuous and left-continuous posets for `t3Row1`. -/
theorem t3Row1_valid_posets :
    AllRightContinuous t3Row1.toShelf
      [[(0, 3)], [(0, 1), (0, 2), (0, 3)], [(0, 1), (0, 2), (1, 3), (2, 3)],
       [(2, 3), (1, 3)], [(2, 3), (1, 3), (0, 3)]] ∧
    AllLeftContinuous t3Row1.toShelf [[(0, 1), (1, 2)], [(1, 2)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Disproof of right-continuity for `((0, 1), (0, 3), (1, 2))` on `t3Row1` (`1 ≤ 2`, `z = 3`
gives `2 ≰ 1`). -/
theorem t3Row1_rc3_not_rightContinuous :
    ¬ @IsRightContinuousPoset (Fin 4) t3Row1.toShelf
      (certPoset [(0, 1), (0, 3), (1, 2)] rfl) := by
  let _ := t3Row1; let p : PartialOrder (Fin 4) := certPoset [(0, 1), (0, 3), (1, 2)] rfl
  let _ := p
  exact not_isRightContinuousPoset_of_witness (x := (1 : Fin 4)) (y := 2) (z := 3)
    ((certPoset_le_iff _ 1 2).mpr (Or.inr (by decide))) fun hle ↦
      absurd ((certPoset_le_iff _ 2 1).mp hle) (by decide)

/-- Valid right-continuous and left-continuous posets for `t3Row2`. -/
theorem t3Row2_valid_posets :
    AllRightContinuous t3Row2.toShelf [[(0, 3), (1, 3), (2, 3)]] ∧
    AllLeftContinuous t3Row2.toShelf [[(0, 1), (1, 2)], [(1, 2)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Valid right-continuous and left-continuous posets for `t3Row3`. -/
theorem t3Row3_valid_posets :
    AllRightContinuous t3Row3.toShelf
      [[(0, 2), (1, 2), (0, 3), (1, 3), (2, 3)], [(0, 2), (1, 2), (0, 3), (1, 3)],
       [(0, 2), (1, 2)], [(2, 3)]] ∧
    AllLeftContinuous t3Row3.toShelf [[(0, 1), (2, 3)], [(2, 3)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Valid right-continuous poset for `t3Row4`. -/
theorem t3Row4_rc_valid : AllRightContinuous t3Row4.toShelf [[(0, 1), (0, 2), (0, 3)]] :=
  allRightContinuous_of_bool _ rfl

/-- Non-existence of any nontrivial left-continuous poset on `t3Row4`. -/
theorem t3Row4_no_nontrivial_lc (p : PartialOrder (Fin 4))
    (hp : @IsLeftContinuousPoset (Fin 4) t3Row4.toShelf p) : ∀ x y : Fin 4, ¬ p.lt x y :=
  @no_nontrivial_isLeftContinuousPoset_of_leftMul_separating (Fin 4) t3Row4.toRack _
    (@forall_eq_of_checkLeftMulSeparating 4 t3Row4.toShelf rfl) p hp

/-- Valid right-continuous and left-continuous posets for `t3Row5`. -/
theorem t3Row5_valid_posets :
    AllRightContinuous t3Row5.toShelf [[(0, 2), (0, 3), (1, 2), (1, 3)]] ∧
    AllLeftContinuous t3Row5.toShelf [[(0, 1), (2, 3)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

end Order4

/-! ### 4. Order 5 Quandles and Posets, Part I (Table 4 Part I, Rows 1–7) -/

section Order5PartI

/-- Order-five quandle `t4Part1Row1`. -/
@[instance_reducible] def t4Part1Row1 : Quandle (Fin 5) :=
  quandleOfMul 5 (f5 (f5 0 0 0 0 0) (f5 1 1 1 1 1) (f5 2 2 2 2 3)
    (f5 3 3 3 3 2) (f5 4 4 4 4 4)) rfl
/-- Order-five quandle `t4Part1Row2`. -/
@[instance_reducible] def t4Part1Row2 : Quandle (Fin 5) :=
  quandleOfMul 5 (f5 (f5 0 0 0 0 0) (f5 1 1 1 1 2) (f5 2 2 2 2 3)
    (f5 3 3 3 3 1) (f5 4 4 4 4 4)) rfl
/-- Order-five quandle `t4Part1Row3`. -/
@[instance_reducible] def t4Part1Row3 : Quandle (Fin 5) :=
  quandleOfMul 5 (f5 (f5 0 0 0 0 1) (f5 1 1 1 1 0) (f5 2 2 2 2 3)
    (f5 3 3 3 3 2) (f5 4 4 4 4 4)) rfl
/-- Order-five quandle `t4Part1Row4`. -/
@[instance_reducible] def t4Part1Row4 : Quandle (Fin 5) :=
  quandleOfMul 5 (f5 (f5 0 0 0 0 1) (f5 1 1 1 1 2) (f5 2 2 2 2 3)
    (f5 3 3 3 3 0) (f5 4 4 4 4 4)) rfl
/-- Order-five quandle `t4Part1Row5`. -/
@[instance_reducible] def t4Part1Row5 : Quandle (Fin 5) :=
  quandleOfMul 5 (f5 (f5 0 0 0 0 0) (f5 1 1 1 1 1) (f5 2 2 2 4 3)
    (f5 3 3 4 3 2) (f5 4 4 3 2 4)) rfl
/-- Order-five quandle `t4Part1Row6`. -/
@[instance_reducible] def t4Part1Row6 : Quandle (Fin 5) :=
  quandleOfMul 5 (f5 (f5 0 0 0 0 0) (f5 1 1 1 2 2) (f5 2 2 2 1 1)
    (f5 3 3 3 3 3) (f5 4 4 4 4 4)) rfl
/-- Order-five quandle `t4Part1Row7`. -/
@[instance_reducible] def t4Part1Row7 : Quandle (Fin 5) :=
  quandleOfMul 5 (f5 (f5 0 0 0 0 0) (f5 1 1 1 2 2) (f5 2 2 2 1 1)
    (f5 3 4 4 3 3) (f5 4 3 3 4 4)) rfl

/-- Valid right-continuous and left-continuous posets for `t4Part1Row1`. -/
theorem t4Part1Row1_valid_posets :
    AllRightContinuous t4Part1Row1.toShelf
      [[(0, 1), (1, 2), (1, 3), (0, 4)], [(0, 2), (0, 3), (1, 2), (1, 3), (4, 2), (4, 3)],
       [(0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)], [(0, 1), (1, 4), (4, 2), (4, 3)]] ∧
    AllLeftContinuous t4Part1Row1.toShelf
      [[(0, 1), (1, 2), (2, 3)], [(0, 1), (1, 2)], [(1, 2)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Valid right-continuous and left-continuous posets for `t4Part1Row2`. -/
theorem t4Part1Row2_valid_posets :
    AllRightContinuous t4Part1Row2.toShelf
      [[(0, 1), (0, 2), (0, 3), (2, 4), (3, 4), (1, 4)], [(0, 4)],
       [(0, 1), (0, 2), (0, 3)], [(0, 4), (4, 1), (4, 2), (4, 3)]] ∧
    AllLeftContinuous t4Part1Row2.toShelf
      [[(0, 1), (1, 2), (2, 3)], [(0, 1), (1, 2)], [(2, 3)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Valid right-continuous and left-continuous posets for `t4Part1Row3`. -/
theorem t4Part1Row3_valid_posets :
    AllRightContinuous t4Part1Row3.toShelf
      [[(1, 2), (0, 3), (2, 4), (3, 4)], [(1, 2), (0, 2), (1, 3), (0, 3), (2, 4), (3, 4)],
       [(1, 4), (0, 4)], [(1, 2), (0, 2), (1, 3), (0, 3)]] ∧
    AllLeftContinuous t4Part1Row3.toShelf
      [[(1, 2), (0, 1), (2, 3)], [(0, 1), (0, 2)], [(0, 2), (1, 2)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Valid right-continuous and left-continuous posets for `t4Part1Row4`. -/
theorem t4Part1Row4_valid_posets :
    AllRightContinuous t4Part1Row4.toShelf [[(0, 4), (1, 4), (2, 4), (3, 4)]] ∧
    AllLeftContinuous t4Part1Row4.toShelf
      [[(1, 2), (0, 1), (2, 3)], [(0, 1), (0, 2)], [(0, 2), (1, 2)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Valid right-continuous posets and the single valid left-continuous poset `[(0, 1)]` for
`t4Part1Row5`. -/
theorem t4Part1Row5_valid_posets :
    AllRightContinuous t4Part1Row5.toShelf
      [[(0, 2), (0, 3), (0, 4)], [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],
       [(0, 1)], [(0, 2), (0, 3), (0, 4), (0, 1), (1, 2), (1, 3), (1, 4)]] ∧
    AllLeftContinuous t4Part1Row5.toShelf [[(0, 1)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- No left-continuous poset on `t4Part1Row5` can satisfy `0 ≤ 2`, since `z = 3` and `z = 4`
force `3 ≤ 4` and `4 ≤ 3`. -/
theorem t4Part1Row5_not_le_zero_two (p : PartialOrder (Fin 5))
    (hp : @IsLeftContinuousPoset (Fin 5) t4Part1Row5.toShelf p) : ¬ p.le 0 2 := fun hle ↦
  absurd (p.le_antisymm _ _ (hp.monotone_qLeftMul 3 hle) (hp.monotone_qLeftMul 4 hle)) (by decide)

/-- Disproof of left-continuity for `((0, 1), (0, 2), (0, 3))` on `t4Part1Row5` (`0 ≤ 2`, `z = 3`
gives `3 ≰ 4` and `z = 4` gives `4 ≰ 3`). -/
theorem t4Part1Row5_lc1_not_leftContinuous :
    ¬ @IsLeftContinuousPoset (Fin 5) t4Part1Row5.toShelf
      (certPoset [(0, 1), (0, 2), (0, 3)] rfl) := by
  let _ := t4Part1Row5; let p : PartialOrder (Fin 5) := certPoset [(0, 1), (0, 2), (0, 3)] rfl
  let _ := p
  exact not_isLeftContinuousPoset_of_witness (x := (0 : Fin 5)) (y := 2) (z := 3)
    ((certPoset_le_iff _ 0 2).mpr (Or.inr (by decide))) fun hle ↦
      absurd ((certPoset_le_iff _ 3 4).mp hle) (by decide)

/-- Disproof of left-continuity for `((0, 1), (0, 2))` on `t4Part1Row5` (`0 ≤ 2`, `z = 3` gives
`3 ≰ 4` and `z = 4` gives `4 ≰ 3`). -/
theorem t4Part1Row5_lc2_not_leftContinuous :
    ¬ @IsLeftContinuousPoset (Fin 5) t4Part1Row5.toShelf (certPoset [(0, 1), (0, 2)] rfl) := by
  let _ := t4Part1Row5; let p : PartialOrder (Fin 5) := certPoset [(0, 1), (0, 2)] rfl
  let _ := p
  exact not_isLeftContinuousPoset_of_witness (x := (0 : Fin 5)) (y := 2) (z := 3)
    ((certPoset_le_iff _ 0 2).mpr (Or.inr (by decide))) fun hle ↦
      absurd ((certPoset_le_iff _ 3 4).mp hle) (by decide)

/-- Valid right-continuous and left-continuous posets for `t4Part1Row6`. -/
theorem t4Part1Row6_valid_posets :
    AllRightContinuous t4Part1Row6.toShelf
      [[(1, 3), (2, 3)], [(1, 3), (2, 3), (1, 4), (2, 4)], [(0, 4)],
       [(3, 2), (3, 1)], [(1, 3), (2, 3), (4, 1), (4, 2)]] ∧
    AllLeftContinuous t4Part1Row6.toShelf
      [[(0, 1), (1, 2), (3, 4)], [(0, 1), (1, 2)], [(0, 1), (3, 4)], [(0, 1)]] :=
  ⟨allRightContinuous_of_bool _ rfl, allLeftContinuous_of_bool _ rfl⟩

/-- Valid right-continuous posets for `t4Part1Row7`. -/
theorem t4Part1Row7_rc_valid :
    AllRightContinuous t4Part1Row7.toShelf
      [[(0, 1), (0, 2), (0, 3), (0, 4)], [(0, 1), (0, 2)],
       [(0, 1), (0, 2), (2, 3), (2, 4), (1, 3), (1, 4)], [(1, 3), (1, 4), (2, 3), (2, 4)]] :=
  allRightContinuous_of_bool _ rfl

/-- No left-continuous poset on `t4Part1Row7` can satisfy `0 ≤ 1`, since `z = 3` and `z = 4`
force `3 ≤ 4` and `4 ≤ 3`. -/
theorem t4Part1Row7_not_le_zero_one (p : PartialOrder (Fin 5))
    (hp : @IsLeftContinuousPoset (Fin 5) t4Part1Row7.toShelf p) : ¬ p.le 0 1 := fun hle ↦
  absurd (p.le_antisymm _ _ (hp.monotone_qLeftMul 3 hle) (hp.monotone_qLeftMul 4 hle)) (by decide)

/-- Disproof of left-continuity for all four candidate left-continuous posets on `t4Part1Row7`,
each of which satisfies `0 ≤ 1`. -/
theorem t4Part1Row7_lc_invalid :
    ¬ @IsLeftContinuousPoset (Fin 5) t4Part1Row7.toShelf
        (certPoset [(0, 1), (1, 2), (3, 4)] rfl) ∧
    ¬ @IsLeftContinuousPoset (Fin 5) t4Part1Row7.toShelf
        (certPoset [(0, 1), (1, 2)] rfl) ∧
    ¬ @IsLeftContinuousPoset (Fin 5) t4Part1Row7.toShelf
        (certPoset [(0, 1), (3, 4)] rfl) ∧
    ¬ @IsLeftContinuousPoset (Fin 5) t4Part1Row7.toShelf
        (certPoset [(0, 1)] rfl) :=
  ⟨fun hp ↦ t4Part1Row7_not_le_zero_one _ hp ((certPoset_le_iff _ 0 1).mpr (Or.inr (by decide))),
   fun hp ↦ t4Part1Row7_not_le_zero_one _ hp ((certPoset_le_iff _ 0 1).mpr (Or.inr (by decide))),
   fun hp ↦ t4Part1Row7_not_le_zero_one _ hp ((certPoset_le_iff _ 0 1).mpr (Or.inr (by decide))),
   fun hp ↦ t4Part1Row7_not_le_zero_one _ hp ((certPoset_le_iff _ 0 1).mpr (Or.inr (by decide)))⟩

end Order5PartI

end Papers.arxiv_2209_14518
