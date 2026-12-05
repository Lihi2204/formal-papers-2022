module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander,
   "Formal differential variables and an abstract chain rule", arXiv:2211.04578,
   https://arxiv.org/abs/2211.04578, ACMS Conference Proceedings 2022.
   Original paper copyright (c) 2022 Samuel Allen Alexander, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated, repaired where necessary, and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2211_04578.TotalDiff

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Ring

/-!
# Finite Product Differential Rule and Recursive Partition Equivalence

This module proves the general product rule for total differentials of `Finset`-indexed products
and establishes the recursive bijection between `(Q : Finpartition univ_n) × Option Q.parts` and
`Finpartition univ_{n+1}` used in Section 3 of Samuel Allen Alexander, *Formal differential
variables and an abstract chain rule* (`arXiv:2211.04578`, `faa.tex:273-284`).

## Main declarations

- `Papers.arxiv_2211_04578.Term.eval_totalDiff_prodList_map`,
  `Papers.arxiv_2211_04578.Term.eval_totalDiff_prodList_finset`: total differential of a
  list or `Finset` product.
- `Papers.arxiv_2211_04578.Term.insertZeroSingleton`,
  `Papers.arxiv_2211_04578.Term.insertZeroInto`,
  `Papers.arxiv_2211_04578.Term.finpartitionSuccEquiv`: explicit bijection between
  `(Q : Finpartition (Finset.univ : Finset (Fin n))) × Option Q.parts` and
  `Finpartition (Finset.univ : Finset (Fin (n + 1)))` (adding `{0}` as a new block or inserting
  `0` into an existing block), together with part-cardinality product formulas.
-/

public section

namespace Papers.arxiv_2211_04578

namespace Term

section ProductRule

private def fin_erase_zero_equiv (m : ℕ) :
    Fin m ≃ ({j : Fin (m + 1) // j ∈ Finset.univ.erase (0 : Fin (m + 1))}) where
  toFun j := ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩⟩
  invFun j := j.1.pred (Finset.mem_erase.mp j.2).1
  left_inv j := Fin.pred_succ j
  right_inv j := Subtype.ext (Fin.succ_pred _ (Finset.mem_erase.mp j.2).1)

private lemma prod_fin_univ_erase_zero {m : ℕ} (h : Fin (m + 1) → ℝ) :
    (∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), h j) = ∏ j : Fin m, h j.succ := by
  rw [← Finset.prod_coe_sort (Finset.univ.erase (0 : Fin (m + 1)))]
  exact Fintype.prod_equiv (fin_erase_zero_equiv m).symm
    (fun j ↦ h j.1) (fun j ↦ h j.succ) fun j ↦ by
      simp [fin_erase_zero_equiv, Fin.succ_pred]

private def fin_erase_succ_equiv {m : ℕ} (i : Fin m) :
    Option ({j : Fin m // j ∈ Finset.univ.erase i}) ≃
      ({j : Fin (m + 1) // j ∈ Finset.univ.erase i.succ}) where
  toFun
  | none => ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩⟩
  | some j =>
    ⟨j.1.succ, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp j.2).1 (Fin.succ_inj.mp h), Finset.mem_univ _⟩⟩
  invFun j :=
    if hj0 : j.1 = 0 then none
    else some ⟨j.1.pred hj0, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp j.2).1
        (by have hs := congrArg Fin.succ h; rwa [Fin.succ_pred] at hs),
       Finset.mem_univ _⟩⟩
  left_inv x := by
    cases x with
    | none => simp
    | some j => simp [Fin.succ_ne_zero]
  right_inv j := by
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte]
      exact Subtype.ext hj0.symm
    · simp only [hj0, ↓reduceDIte]
      exact Subtype.ext (Fin.succ_pred _ hj0)

private lemma prod_fin_univ_erase_succ {m : ℕ} (i : Fin m) (h : Fin (m + 1) → ℝ) :
    (∏ j ∈ Finset.univ.erase i.succ, h j) =
      h 0 * ∏ j ∈ Finset.univ.erase i, h j.succ := by
  rw [← Finset.prod_coe_sort (Finset.univ.erase i.succ)]
  rw [Fintype.prod_equiv (fin_erase_succ_equiv i).symm
    (fun j ↦ h j.1)
    (fun o ↦ match o with | none => h 0 | some j => h j.1.succ)
    (fun ⟨x, hx⟩ ↦ by
      by_cases hx0 : x = 0 <;> simp [fin_erase_succ_equiv, hx0])]
  rw [Fintype.prod_option]
  congr 1
  exact Finset.prod_coe_sort (Finset.univ.erase i) (fun j ↦ h j.succ)

private lemma prod_fin_getElem {α : Type*} (L : List α) (g : α → ℝ) :
    (L.map g).prod = ∏ i : Fin L.length, g L[i] := by
  rw [← List.prod_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ by simp

/-- Evaluation of the total differential of a mapped list product `prodList (L.map g)`. -/
theorem eval_totalDiff_prodList_map {α : Type*} (L : List α) (g : α → Term)
    (hg : ∀ a ∈ L, (g a).EverywhereTotalDiff) (s : Assignment) :
    (prodList (L.map g)).totalDiff.eval s =
      ∑ i : Fin L.length,
        (g L[i]).totalDiff.eval s * ∏ j ∈ Finset.univ.erase i, (g L[j]).eval s := by
  induction L with
  | nil => simp [totalDiff_const]
  | cons a ts ih =>
    cases ts with
    | nil => simp
    | cons b bs =>
      have ha : (g a).EverywhereTotalDiff := hg a (by simp)
      have hbs : ∀ c ∈ b :: bs, (g c).EverywhereTotalDiff := fun c hc ↦ hg c (by simp [hc])
      have hts : (prodList (g b :: bs.map g)).EverywhereTotalDiff := by
        refine everywhereTotalDiff_prodList fun T hT ↦ ?_
        rw [show g b :: bs.map g = (b :: bs).map g from rfl] at hT
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hT
        exact hbs c hc
      have hmul := totalDiff_mul ha hts s
      have hlist : (a :: b :: bs).map g = g a :: g b :: bs.map g := rfl
      rw [hlist, prodList_cons_cons, hmul, eval_add, eval_mul, eval_mul,
        eval_prodList, show g b :: bs.map g = (b :: bs).map g from rfl, List.map_map]
      simp only [Function.comp_def]
      rw [ih hbs, prod_fin_getElem (b :: bs) (fun x ↦ (g x).eval s)]
      have hrhs :
          (∑ i : Fin (a :: b :: bs).length,
            (g (a :: b :: bs)[i]).totalDiff.eval s *
              ∏ j ∈ Finset.univ.erase i, (g (a :: b :: bs)[j]).eval s) =
          (g (a :: b :: bs)[(0 : Fin ((b :: bs).length + 1))]).totalDiff.eval s *
              ∏ j ∈ Finset.univ.erase (0 : Fin ((b :: bs).length + 1)),
                (g (a :: b :: bs)[j]).eval s +
            ∑ i : Fin (b :: bs).length,
              (g (a :: b :: bs)[i.succ]).totalDiff.eval s *
                ∏ j ∈ Finset.univ.erase i.succ, (g (a :: b :: bs)[j]).eval s :=
        Fin.sum_univ_succ _
      rw [hrhs]
      congr 1
      · simp [prod_fin_univ_erase_zero]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [prod_fin_univ_erase_succ i]
        simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ]
        ring

/-- Evaluation of the total differential of a `Finset`-indexed product
`prodList (S.toList.map g)`. -/
theorem eval_totalDiff_prodList_finset {α : Type*} [DecidableEq α] (S : Finset α) (g : α → Term)
    (hg : ∀ a ∈ S, (g a).EverywhereTotalDiff) (s : Assignment) :
    (prodList (S.toList.map g)).totalDiff.eval s =
      ∑ a ∈ S, (g a).totalDiff.eval s * ∏ b ∈ S.erase a, (g b).eval s := by
  have hL : ∀ a ∈ S.toList, (g a).EverywhereTotalDiff :=
    fun a ha ↦ hg a (Finset.mem_toList.mp ha)
  rw [eval_totalDiff_prodList_map S.toList g hL s]
  refine Finset.sum_bij (fun i _ ↦ S.toList[i])
    (fun i _ ↦ Finset.mem_toList.mp (List.getElem_mem i.isLt))
    (fun i₁ _ i₂ _ h ↦ Fin.ext ((S.nodup_toList.getElem_inj_iff).mp h))
    (fun a ha ↦ ?_)
    (fun i _ ↦ ?_)
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
    exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
  · congr 1
    refine Finset.prod_bij (fun j _ ↦ S.toList[j]) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      rw [Finset.mem_erase] at hj ⊢
      refine ⟨fun h ↦ hj.1 (Fin.ext ((S.nodup_toList.getElem_inj_iff).mp h)),
        Finset.mem_toList.mp (List.getElem_mem j.isLt)⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext ((S.nodup_toList.getElem_inj_iff).mp h)
    · intro b hb
      rw [Finset.mem_erase] at hb
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hb.2)
      refine ⟨⟨k, hk⟩, Finset.mem_erase.mpr ⟨fun h ↦ hb.1 (congrArg _ h), Finset.mem_univ _⟩, rfl⟩

end ProductRule

section PartitionEquiv

/-- Order-shifting embedding `Fin.succ : Fin n ↪ Fin (n + 1)`. -/
def succEmb (n : ℕ) : Fin n ↪ Fin (n + 1) :=
  ⟨Fin.succ, Fin.succ_injective n⟩

/-- Image of a block `B : Finset (Fin n)` under `Fin.succ` in `Fin (n + 1)`. -/
def liftBlock {n : ℕ} (B : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  B.map (succEmb n)

/-- Preimage of a block `A : Finset (Fin (n + 1))` under `Fin.succ` in `Fin n`. -/
noncomputable def dropZero {n : ℕ} (A : Finset (Fin (n + 1))) : Finset (Fin n) :=
  A.preimage Fin.succ (Fin.succ_injective n).injOn

@[simp]
private lemma mem_liftBlock {n : ℕ} {B : Finset (Fin n)} {x : Fin (n + 1)} :
    x ∈ liftBlock B ↔ ∃ y ∈ B, Fin.succ y = x := by
  simp [liftBlock, succEmb]

private lemma zero_notMem_liftBlock {n : ℕ} (B : Finset (Fin n)) :
    (0 : Fin (n + 1)) ∉ liftBlock B := by
  simp [liftBlock, succEmb, Fin.succ_ne_zero]

private lemma succ_mem_liftBlock {n : ℕ} (B : Finset (Fin n)) (y : Fin n) :
    Fin.succ y ∈ liftBlock B ↔ y ∈ B := by
  simp [liftBlock, succEmb]

@[simp]
private lemma card_liftBlock {n : ℕ} (B : Finset (Fin n)) : (liftBlock B).card = B.card := by
  simp [liftBlock]

private lemma liftBlock_injective {n : ℕ} : Function.Injective (@liftBlock n) :=
  Finset.map_injective (succEmb n)

@[simp]
private lemma mem_dropZero {n : ℕ} {A : Finset (Fin (n + 1))} {y : Fin n} :
    y ∈ dropZero A ↔ Fin.succ y ∈ A := by
  simp [dropZero]

@[simp]
private lemma dropZero_liftBlock {n : ℕ} (B : Finset (Fin n)) : dropZero (liftBlock B) = B := by
  ext y
  simp

@[simp]
private lemma dropZero_singleton_zero {n : ℕ} :
    dropZero ({0} : Finset (Fin (n + 1))) = ∅ := by
  ext y
  simp [Fin.succ_ne_zero]

@[simp]
private lemma dropZero_insert_zero_liftBlock {n : ℕ} (B : Finset (Fin n)) :
    dropZero (insert (0 : Fin (n + 1)) (liftBlock B)) = B := by
  ext y
  simp [Fin.succ_ne_zero]

private lemma liftBlock_dropZero {n : ℕ} (A : Finset (Fin (n + 1))) :
    liftBlock (dropZero A) = A.erase 0 := by
  ext x
  induction x using Fin.cases with
  | zero => simp
  | succ y => simp [Fin.succ_ne_zero]

/-- Extending a partition of `Fin n` by adding `{0}` as a new singleton block. -/
def insertZeroSingleton {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
  Finpartition.ofExistsUnique
    (insert ({0} : Finset (Fin (n + 1))) (Q.parts.image liftBlock))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ by
      induction a using Fin.cases with
      | zero =>
        refine ⟨{0}, ⟨Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩, ?_⟩
        rintro t ⟨ht, h0⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp ht'
          exact absurd h0 (zero_notMem_liftBlock B)
      | succ y =>
        refine ⟨liftBlock (Q.part y),
          ⟨Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Q.part_mem.mpr (Finset.mem_univ y))),
            (succ_mem_liftBlock _ _).mpr (Q.mem_part (Finset.mem_univ y))⟩, ?_⟩
        rintro t ⟨ht, hy⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact absurd (Finset.mem_singleton.mp hy) (Fin.succ_ne_zero y)
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ht'
          rw [Q.part_eq_of_mem hB ((succ_mem_liftBlock B y).mp hy)])
    (by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact Finset.singleton_ne_empty _ h.symm
      · obtain ⟨B, hB, hBemp⟩ := Finset.mem_image.mp h
        obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts hB
        have : Fin.succ y ∈ (∅ : Finset (Fin (n + 1))) := by
          rw [← hBemp]
          exact (succ_mem_liftBlock B y).mpr hy
        simp at this)

lemma parts_insertZeroSingleton {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    (insertZeroSingleton Q).parts =
      insert ({0} : Finset (Fin (n + 1))) (Q.parts.image liftBlock) := by
  simp [insertZeroSingleton]

@[simp]
lemma card_insertZeroSingleton {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    (insertZeroSingleton Q).parts.card = Q.parts.card + 1 := by
  have hnot : ({0} : Finset (Fin (n + 1))) ∉ Q.parts.image liftBlock := by
    intro h
    obtain ⟨B, _, hB⟩ := Finset.mem_image.mp h
    exact zero_notMem_liftBlock B (hB.symm ▸ Finset.mem_singleton_self 0)
  rw [parts_insertZeroSingleton, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ liftBlock_injective]

/-- Extending a partition of `Fin n` by inserting `0` into an existing block `B ∈ Q.parts`. -/
def insertZeroInto {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (B : Finset (Fin n)) (hB : B ∈ Q.parts) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
  Finpartition.ofExistsUnique
    (insert (insert (0 : Fin (n + 1)) (liftBlock B)) ((Q.parts.erase B).image liftBlock))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ by
      induction a using Fin.cases with
      | zero =>
        refine ⟨insert 0 (liftBlock B),
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩
        rintro t ⟨ht, h0⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rfl
        · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp ht'
          exact absurd h0 (zero_notMem_liftBlock C)
      | succ y =>
        by_cases hyB : y ∈ B
        · refine ⟨insert 0 (liftBlock B),
            ⟨Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem ((succ_mem_liftBlock B y).mpr hyB)⟩, ?_⟩
          rintro t ⟨ht, hy⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rfl
          · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ht'
            rw [Finset.mem_erase] at hC
            exact absurd (Q.eq_of_mem_parts hC.2 hB ((succ_mem_liftBlock C y).mp hy) hyB) hC.1
        · let C := Q.part y
          have hCy : C ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ y)
          have hyC : y ∈ C := Q.mem_part (Finset.mem_univ y)
          have hCB : C ≠ B := fun h ↦ hyB (h ▸ hyC)
          refine ⟨liftBlock C,
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hCB, hCy⟩)),
              (succ_mem_liftBlock C y).mpr hyC⟩, ?_⟩
          rintro t ⟨ht, hy⟩
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rcases Finset.mem_insert.mp hy with h0 | hyB'
            · exact absurd h0 (Fin.succ_ne_zero y)
            · exact absurd ((succ_mem_liftBlock B y).mp hyB') hyB
          · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp ht'
            have hDC : D = C :=
              (Q.part_eq_of_mem (Finset.mem_erase.mp hD).2 ((succ_mem_liftBlock D y).mp hy)).symm
            rw [hDC])
    (by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact Finset.insert_ne_empty _ _ h.symm
      · obtain ⟨C, hC, hCemp⟩ := Finset.mem_image.mp h
        obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts (Finset.mem_erase.mp hC).2
        have : Fin.succ y ∈ (∅ : Finset (Fin (n + 1))) := by
          rw [← hCemp]
          exact (succ_mem_liftBlock C y).mpr hy
        simp at this)

lemma parts_insertZeroInto {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (B : Finset (Fin n)) (hB : B ∈ Q.parts) :
    (insertZeroInto Q B hB).parts =
      insert (insert (0 : Fin (n + 1)) (liftBlock B)) ((Q.parts.erase B).image liftBlock) := by
  simp [insertZeroInto]

@[simp]
lemma card_insertZeroInto {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (B : Finset (Fin n)) (hB : B ∈ Q.parts) :
    (insertZeroInto Q B hB).parts.card = Q.parts.card := by
  have hnot : insert (0 : Fin (n + 1)) (liftBlock B) ∉ (Q.parts.erase B).image liftBlock := by
    intro h
    obtain ⟨C, _, hC⟩ := Finset.mem_image.mp h
    exact zero_notMem_liftBlock C (hC.symm ▸ Finset.mem_insert_self 0 _)
  rw [parts_insertZeroInto, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ liftBlock_injective, Finset.card_erase_of_mem hB]
  have hpos : 0 < Q.parts.card := Finset.card_pos.mpr ⟨B, hB⟩
  omega

/-- Product of `g C.card` over the blocks of `insertZeroSingleton Q`. -/
lemma prod_insertZeroSingleton {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (g : ℕ → ℝ) :
    (∏ C ∈ (insertZeroSingleton Q).parts, g C.card) = g 1 * ∏ B ∈ Q.parts, g B.card := by
  have hnot : ({0} : Finset (Fin (n + 1))) ∉ Q.parts.image liftBlock := by
    intro h
    obtain ⟨B, _, hB⟩ := Finset.mem_image.mp h
    exact zero_notMem_liftBlock B (hB.symm ▸ Finset.mem_singleton_self 0)
  rw [parts_insertZeroSingleton, Finset.prod_insert hnot, Finset.card_singleton,
    Finset.prod_image (fun B₁ _ B₂ _ h ↦ liftBlock_injective h)]
  congr 1
  refine Finset.prod_congr rfl fun B _ ↦ ?_
  rw [card_liftBlock]

/-- Product of `g C.card` over the blocks of `insertZeroInto Q B hB`. -/
lemma prod_insertZeroInto {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (B : Finset (Fin n)) (hB : B ∈ Q.parts) (g : ℕ → ℝ) :
    (∏ C ∈ (insertZeroInto Q B hB).parts, g C.card) =
      g (B.card + 1) * ∏ C ∈ Q.parts.erase B, g C.card := by
  have hnot : insert (0 : Fin (n + 1)) (liftBlock B) ∉ (Q.parts.erase B).image liftBlock := by
    intro h
    obtain ⟨C, _, hC⟩ := Finset.mem_image.mp h
    exact zero_notMem_liftBlock C (hC.symm ▸ Finset.mem_insert_self 0 _)
  rw [parts_insertZeroInto, Finset.prod_insert hnot,
    Finset.card_insert_of_notMem (zero_notMem_liftBlock B), card_liftBlock,
    Finset.prod_image (fun C₁ _ C₂ _ h ↦ liftBlock_injective h)]
  congr 1
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  rw [card_liftBlock]

/-- Restriction of a partition of `Fin (n + 1)` to `Fin n` by dropping `0` and deleting any
resulting empty block. -/
noncomputable def splitZeroPartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique
    ((P.parts.image dropZero).erase ∅)
    (fun _ _ ↦ Finset.subset_univ _)
    (fun y _ ↦ by
      let A := P.part (Fin.succ y)
      have hA : A ∈ P.parts := P.part_mem.mpr (Finset.mem_univ _)
      have hyA : y ∈ dropZero A := (mem_dropZero).mpr (P.mem_part (Finset.mem_univ _))
      have hne : dropZero A ≠ ∅ := Finset.Nonempty.ne_empty ⟨y, hyA⟩
      refine ⟨dropZero A, ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hA⟩, hyA⟩, ?_⟩
      rintro u ⟨hu, hyu⟩
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hu).2
      have hCA : C = A := (P.part_eq_of_mem hC (mem_dropZero.mp hyu)).symm
      rw [hCA])
    (Finset.notMem_erase _ _)

@[simp]
private lemma parts_splitZeroPartition {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    (splitZeroPartition P).parts = (P.parts.image dropZero).erase ∅ := by
  simp [splitZeroPartition, Finpartition.ofExistsUnique]

/-- Block of `splitZeroPartition P` from which `0` was removed, or `none` if `{0} ∈ P.parts`. -/
noncomputable def splitZeroOpt {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Option (splitZeroPartition P).parts :=
  if h : dropZero (P.part 0) = ∅ then none
  else some ⟨dropZero (P.part 0),
    Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem _ (P.part_mem.mpr (Finset.mem_univ 0))⟩⟩

private lemma sigma_option_parts_eq {n : ℕ}
    {Q₁ Q₂ : Finpartition (Finset.univ : Finset (Fin n))}
    {o₁ : Option Q₁.parts} {o₂ : Option Q₂.parts}
    (hQ : Q₁ = Q₂)
    (ho : o₁.map (fun x ↦ x.1) = o₂.map (fun x ↦ x.1)) :
    (⟨Q₁, o₁⟩ : (Q : Finpartition (Finset.univ : Finset (Fin n))) × Option Q.parts) =
      ⟨Q₂, o₂⟩ := by
  subst hQ
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some _ => simp at ho
  | some x =>
    cases o₂ with
    | none => simp at ho
    | some y =>
      simp only [Option.map_some, Option.some.injEq] at ho
      congr 1
      exact congrArg some (Subtype.ext ho)

private lemma dropZero_ne_empty_of_mem_erase {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin (n + 1)))} {C : Finset (Fin (n + 1))}
    (hC : C ∈ P.parts) (h0 : 0 ∉ C) : dropZero C ≠ ∅ := by
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
  induction x using Fin.cases with
  | zero => exact absurd hx h0
  | succ y => exact Finset.Nonempty.ne_empty ⟨y, mem_dropZero.mpr hx⟩

/-- Explicit bijection between `(Q : Finpartition univ_n) × Option Q.parts` and
`Finpartition univ_{n+1}`: either add `{0}` as a singleton block (`none`) or insert `0` into an
existing block (`some B`). -/
noncomputable def finpartitionSuccEquiv (n : ℕ) :
    ((Q : Finpartition (Finset.univ : Finset (Fin n))) × Option Q.parts) ≃
      Finpartition (Finset.univ : Finset (Fin (n + 1))) where
  toFun
  | ⟨Q, none⟩ => insertZeroSingleton Q
  | ⟨Q, some B⟩ => insertZeroInto Q B.1 B.2
  invFun P := ⟨splitZeroPartition P, splitZeroOpt P⟩
  left_inv x := by
    rcases x with ⟨Q, o⟩
    cases o with
    | none =>
      let P := insertZeroSingleton Q
      have hQ : splitZeroPartition P = Q := by
        ext B
        simp only [parts_splitZeroPartition, Finset.mem_erase, Finset.mem_image, P,
          parts_insertZeroSingleton, Finset.mem_insert]
        constructor
        · rintro ⟨hBne, A, (rfl | ⟨C, hC, rfl⟩), rfl⟩
          · simp at hBne
          · simpa using hC
        · intro hB
          exact ⟨Q.ne_empty hB, liftBlock B, Or.inr ⟨B, hB, rfl⟩, dropZero_liftBlock B⟩
      have hpart0 : P.part 0 = ({0} : Finset (Fin (n + 1))) :=
        P.part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_singleton_self 0)
      have ho : (splitZeroOpt P).map (fun x ↦ x.1) = none := by
        simp [splitZeroOpt, hpart0]
      exact sigma_option_parts_eq hQ ho
    | some B =>
      let P := insertZeroInto Q B.1 B.2
      have hQ : splitZeroPartition P = Q := by
        ext C
        simp only [parts_splitZeroPartition, Finset.mem_erase, Finset.mem_image, P,
          parts_insertZeroInto, Finset.mem_insert]
        constructor
        · rintro ⟨_, A, (rfl | ⟨D, hD, rfl⟩), rfl⟩
          · simp [B.2]
          · simpa using hD.2
        · intro hC
          by_cases hCB : C = B.1
          · rw [hCB]
            exact ⟨Q.ne_empty B.2, insert 0 (liftBlock B.1), Or.inl rfl,
              dropZero_insert_zero_liftBlock B.1⟩
          · exact ⟨Q.ne_empty hC, liftBlock C, Or.inr ⟨C, ⟨hCB, hC⟩, rfl⟩,
              dropZero_liftBlock C⟩
      have hpart0 : P.part 0 = insert 0 (liftBlock B.1) :=
        P.part_eq_of_mem (t := insert 0 (liftBlock B.1))
          (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
      have ho : (splitZeroOpt P).map (fun x ↦ x.1) = some B.1 := by
        simp [splitZeroOpt, hpart0, Q.ne_empty B.2]
      exact sigma_option_parts_eq hQ ho
  right_inv P := by
    let A := P.part 0
    have hA : A ∈ P.parts := P.part_mem.mpr (Finset.mem_univ 0)
    have h0A : (0 : Fin (n + 1)) ∈ A := P.mem_part (Finset.mem_univ 0)
    by_cases hdrop : dropZero A = ∅
    · have hA0 : A = ({0} : Finset (Fin (n + 1))) := by
        have h1 : A.erase 0 = ∅ := by
          rw [← liftBlock_dropZero, hdrop]
          rfl
        ext x
        induction x using Fin.cases with
        | zero => simp [h0A]
        | succ y =>
          have hy : Fin.succ y ∉ A := fun hmem ↦ by
            have hmem' : Fin.succ y ∈ A.erase 0 := Finset.mem_erase.mpr ⟨Fin.succ_ne_zero y, hmem⟩
            simp [h1] at hmem'
          simp [hy, Fin.succ_ne_zero]
      have ho : splitZeroOpt P = none := by
        simp [splitZeroOpt, A, hdrop]
      dsimp
      rw [ho]
      ext C
      simp only [parts_insertZeroSingleton, Finset.mem_insert, Finset.mem_image,
        parts_splitZeroPartition, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨B, ⟨hBne, D, hD, rfl⟩, rfl⟩)
        · exact hA0 ▸ hA
        · have hD0 : 0 ∉ D := fun h0D ↦ by
            have hDA : D = A := P.eq_of_mem_parts hD hA h0D h0A
            rw [hDA, hA0] at hBne
            simp at hBne
          rw [liftBlock_dropZero, Finset.erase_eq_of_notMem hD0]
          exact hD
      · intro hC
        by_cases hCA : C = {0}
        · exact Or.inl hCA
        · have h0C : 0 ∉ C := fun h0C ↦ hCA (hA0 ▸ P.eq_of_mem_parts hC hA h0C h0A)
          refine Or.inr ⟨dropZero C, ⟨dropZero_ne_empty_of_mem_erase hC h0C, C, hC, rfl⟩, ?_⟩
          rw [liftBlock_dropZero, Finset.erase_eq_of_notMem h0C]
    · let B : Finset (Fin n) := dropZero A
      have hB : B ∈ (splitZeroPartition P).parts := by
        simp only [parts_splitZeroPartition, Finset.mem_erase, Finset.mem_image]
        exact ⟨hdrop, A, hA, rfl⟩
      have ho : splitZeroOpt P = some ⟨B, hB⟩ := by
        simp [splitZeroOpt, A, B, hdrop]
      dsimp
      rw [ho]
      ext C
      simp only [parts_insertZeroInto, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        parts_splitZeroPartition]
      constructor
      · rintro (rfl | ⟨D, ⟨hDB, _, E, hE, rfl⟩, rfl⟩)
        · have heq : insert 0 (liftBlock B) = A := by
            dsimp only [B]
            rw [liftBlock_dropZero, Finset.insert_erase h0A]
          exact heq ▸ hA
        · have hEA : E ≠ A := fun h ↦ hDB (h ▸ rfl)
          have h0E : 0 ∉ E := fun h0E ↦ hEA (P.eq_of_mem_parts hE hA h0E h0A)
          rw [liftBlock_dropZero, Finset.erase_eq_of_notMem h0E]
          exact hE
      · intro hC
        by_cases hCA : C = A
        · left
          dsimp only [B]
          rw [hCA, liftBlock_dropZero, Finset.insert_erase h0A]
        · right
          have h0C : 0 ∉ C := fun h0C ↦ hCA (P.eq_of_mem_parts hC hA h0C h0A)
          have hCB : dropZero C ≠ B := by
            intro h
            have hsub : C ⊆ A := by
              intro x hx
              have hx1 : x ∈ liftBlock (dropZero C) := by
                rw [liftBlock_dropZero, Finset.erase_eq_of_notMem h0C]
                exact hx
              dsimp only [B] at h
              rw [h, liftBlock_dropZero] at hx1
              exact (Finset.erase_subset 0 A) hx1
            obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
            exact hCA (P.eq_of_mem_parts hC hA hx (hsub hx))
          refine ⟨dropZero C,
            ⟨hCB, dropZero_ne_empty_of_mem_erase hC h0C, C, hC, rfl⟩, ?_⟩
          rw [liftBlock_dropZero, Finset.erase_eq_of_notMem h0C]

@[simp]
lemma finpartitionSuccEquiv_none {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    finpartitionSuccEquiv n ⟨Q, none⟩ = insertZeroSingleton Q := by
  simp [finpartitionSuccEquiv]

@[simp]
lemma finpartitionSuccEquiv_some {n : ℕ} (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (B : Q.parts) :
    finpartitionSuccEquiv n ⟨Q, some B⟩ = insertZeroInto Q B.1 B.2 := by
  simp [finpartitionSuccEquiv]

end PartitionEquiv

end Term

end Papers.arxiv_2211_04578
