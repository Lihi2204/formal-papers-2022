module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicong Lin, Huan Xiong, Sherry H.F. Yan,
   "Combinatorics of integer partitions with prescribed perimeter", arXiv:2204.02879,
   https://arxiv.org/abs/2204.02879, DOI: https://doi.org/10.1016/j.jcta.2023.105747. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02879.Defs
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum

/-!
# Recurrence Proof of Equidistribution and Extraordinary Subsets

This module formalizes Section 2.1 (`main.tex:285-368`), Theorem `th:multi_even`
(`main.tex:181-186`), and Straub's Theorem `thm:stra` (`main.tex:158-161`) of `arXiv:2204.02879`.

## Formalization Notes

1. In the proof of Lemma `eq: B(n,k)` (`main.tex:333-345`), `eq: B'(n,k)` (`main.tex:335`) and
   `eq: B_1` (`main.tex:339`) fail at $(n, k) = (2, 1)$ (`B_2_1_eq`, `B'_2_1_ne`, `B_odd_1_0_ne`);
   both hold for $n \ge 3$, while `BInt_recurrence` holds for all $n \ge 2$.
2. Grimaldi's recurrence (`main.tex:354`) fails at $k = n \ge 2$ (`C_grimaldi_two_two_ne`:
   $C(2, 2) = 1 \ne 0 = C(1, 2) + C(0, 1) + C(0, 2)$); it holds for $1 \le k < n$, while
   `CInt_recurrence` holds for all $n \ge 2$.
-/

public section

open scoped Finset Polynomial

namespace Papers.arxiv_2204_02879

/-! ### Partition counts `A`, `B`, `B_odd`, `B_even` and base cases -/

/-- Number $A(n, k)$ of partitions $\lambda \in \mathcal{H}_n$ with $\mathrm{rep}(\lambda) = k$. -/
def A (n k : ℕ) : ℕ := #{lam ∈ H n | rep lam.2 = k}
theorem A_def (n k : ℕ) : A n k = #{lam ∈ H n | rep lam.2 = k} := by rfl

/-- Number $B(n, k)$ of partitions $\lambda \in \mathcal{H}_n$ with $\mathrm{even}(\lambda) = k$. -/
def B (n k : ℕ) : ℕ := #{lam ∈ H n | evenCount lam.2 = k}
theorem B_def (n k : ℕ) : B n k = #{lam ∈ H n | evenCount lam.2 = k} := by rfl

/-- Number $B_o(n, k)$ of partitions in $\mathcal{H}_n$ with odd largest part and `even = k`. -/
def B_odd (n k : ℕ) : ℕ := #{lam ∈ H n | Odd lam.2.largestPart ∧ evenCount lam.2 = k}
theorem B_odd_def (n k : ℕ) :
    B_odd n k = #{lam ∈ H n | Odd lam.2.largestPart ∧ evenCount lam.2 = k} := by rfl

/-- Number $B_e(n, k)$ of partitions in $\mathcal{H}_n$ with even largest part and `even = k`. -/
def B_even (n k : ℕ) : ℕ := #{lam ∈ H n | Even lam.2.largestPart ∧ evenCount lam.2 = k}
theorem B_even_def (n k : ℕ) :
    B_even n k = #{lam ∈ H n | Even lam.2.largestPart ∧ evenCount lam.2 = k} := by rfl

/-- Integer-indexed extension of `A` vanishing for `n ≤ 0` or `k < 0`. -/
def AInt (n k : ℤ) : ℤ := if n ≤ 0 ∨ k < 0 then 0 else (A n.toNat k.toNat : ℤ)
theorem AInt_def (n k : ℤ) :
    AInt n k = if n ≤ 0 ∨ k < 0 then 0 else (A n.toNat k.toNat : ℤ) := by rfl

/-- Integer-indexed extension of `B` vanishing for `n ≤ 0` or `k < 0`. -/
def BInt (n k : ℤ) : ℤ := if n ≤ 0 ∨ k < 0 then 0 else (B n.toNat k.toNat : ℤ)
theorem BInt_def (n k : ℤ) :
    BInt n k = if n ≤ 0 ∨ k < 0 then 0 else (B n.toNat k.toNat : ℤ) := by rfl

@[simp] theorem AInt_ofNat (n k : ℕ) (hn : 1 ≤ n) : AInt n k = (A n k : ℤ) := by
  rw [AInt_def]; split_ifs with h <;> [omega; simp]

@[simp] theorem BInt_ofNat (n k : ℕ) (hn : 1 ≤ n) : BInt n k = (B n k : ℤ) := by
  rw [BInt_def]; split_ifs with h <;> [omega; simp]

@[simp] theorem A_zero (k : ℕ) : A 0 k = 0 := by simp [A_def]
@[simp] theorem B_zero (k : ℕ) : B 0 k = 0 := by simp [B_def]
@[simp] theorem B_odd_zero (k : ℕ) : B_odd 0 k = 0 := by simp [B_odd_def]
@[simp] theorem B_even_zero (k : ℕ) : B_even 0 k = 0 := by simp [B_even_def]

private theorem rep_indiscrete_one : rep (Nat.Partition.indiscrete 1) = 0 := by
  rw [rep_def, partsList_def, Nat.Partition.indiscrete_parts Nat.one_ne_zero]; simp

private theorem evenCount_indiscrete_one : evenCount (Nat.Partition.indiscrete 1) = 0 := by
  rw [evenCount_def, Nat.Partition.indiscrete_parts Nat.one_ne_zero]; simp

@[simp] theorem A_one_zero : A 1 0 = 1 := by
  simp [A_def, H_one, Finset.filter_singleton, rep_indiscrete_one]
@[simp] theorem A_one_of_pos {k : ℕ} (hk : 1 ≤ k) : A 1 k = 0 := by
  simp [A_def, H_one, rep_indiscrete_one, show (0 : ℕ) ≠ k by omega]
@[simp] theorem B_one_zero : B 1 0 = 1 := by
  simp [B_def, H_one, Finset.filter_singleton, evenCount_indiscrete_one]
@[simp] theorem B_one_of_pos {k : ℕ} (hk : 1 ≤ k) : B 1 k = 0 := by
  simp [B_def, H_one, evenCount_indiscrete_one, show (0 : ℕ) ≠ k by omega]
@[simp] theorem B_odd_one_zero : B_odd 1 0 = 1 := by
  simp [B_odd_def, H_one, Finset.filter_singleton, evenCount_indiscrete_one]
@[simp] theorem B_odd_one_of_pos {k : ℕ} (hk : 1 ≤ k) : B_odd 1 k = 0 := by
  simp [B_odd_def, H_one, evenCount_indiscrete_one, show (0 : ℕ) ≠ k by omega]
@[simp] theorem B_even_one (k : ℕ) : B_even 1 k = 0 := by simp [B_even_def, H_one]

private theorem card_filter_split {α : Type*} (s : Finset α) (P R : α → Prop)
    [DecidablePred P] [DecidablePred R] :
    #{x ∈ s | P x} = #{x ∈ s | R x ∧ P x} + #{x ∈ s | ¬ R x ∧ P x} := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by by_cases hP : P x <;> by_cases hR : R x <;> simp [hP, hR]

private theorem card_filter_and3 {α : Type*} (s : Finset α) (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] :
    #{x ∈ s | P x ∧ Q x ∧ R x} = #{x ∈ s | Q x ∧ P x ∧ R x} := by
  congr 1; ext x; simp only [Finset.mem_filter]; tauto

theorem B_add_split (n k : ℕ) : B_odd n k + B_even n k = B n k := by
  have h := card_filter_split (H n) (evenCount ·.2 = k) (Odd ·.2.largestPart)
  simp only [Nat.not_odd_iff_even] at h; rw [B_odd_def, B_even_def, B_def, h]

/-! ### Private partition-list surgery helpers -/

private theorem partsList_nonempty_of_mem_H {n : ℕ} {lam : SizedPartition}
    (hlam : lam ∈ H n) : partsList lam.2 ≠ [] := fun h ↦ by
  have := (mem_H_iff_pos.mp hlam).1; have := sum_partsList lam.2
  rw [h, List.sum_nil] at this; omega

private theorem exists_cons_partsList {n : ℕ} {lam : SizedPartition} (h : lam ∈ H n) :
    ∃ a t, partsList lam.2 = a :: t :=
  List.exists_cons_of_ne_nil (partsList_nonempty_of_mem_H h)

private theorem largestPart_eq_head_of_cons {m : ℕ} {p : Nat.Partition m}
    {a : ℕ} {t : List ℕ} (hp : partsList p = a :: t) : p.largestPart = a := by
  rw [← getElem_zero_partsList p (by rw [hp]; simp)]; simp [hp]

private theorem perimeter_of_partsList_cons {m : ℕ} {p : Nat.Partition m}
    {a : ℕ} {t : List ℕ} (hp : partsList p = a :: t) : perimeter p = a + t.length := by
  rw [perimeter_def, largestPart_eq_head_of_cons hp, ← length_partsList p, hp, List.length_cons]
  omega

private theorem mem_H_of_partsList {n : ℕ} {lam : SizedPartition} {a : ℕ} {t : List ℕ}
    (hL : partsList lam.2 = a :: t) (hper : a + t.length = n) : lam ∈ H n := by
  refine mem_H_iff_pos.mpr ⟨?_, by rw [perimeter_of_partsList_cons hL, hper]⟩
  have ha : 0 < a := pos_of_mem_partsList (hL ▸ List.mem_cons_self)
  rw [← sum_partsList lam.2, hL, List.sum_cons]; omega

private theorem sortedGE_cons_iff {a : ℕ} {L : List ℕ} :
    (a :: L).SortedGE ↔ (∀ b ∈ L, b ≤ a) ∧ L.SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_cons, List.sortedGE_iff_pairwise]

private theorem sortedGE_cons_head_ge {a b : ℕ} {t : List ℕ}
    (h : (a :: b :: t).SortedGE) : b ≤ a := (sortedGE_cons_iff.mp h).1 b List.mem_cons_self

private theorem eq_of_partsList_eq {lam₁ lam₂ : SizedPartition}
    (h : partsList lam₁.2 = partsList lam₂.2) : lam₁ = lam₂ := by
  obtain ⟨hm, hq⟩ := partsList_eq_iff_eq.mp h; exact Sigma.ext hm hq

private theorem evenCount_cons_of_partsList {m₁ m₂ : ℕ} {p₁ : Nat.Partition m₁}
    {p₂ : Nat.Partition m₂} {a : ℕ} {t : List ℕ}
    (h1 : partsList p₁ = a :: t) (h2 : partsList p₂ = t) :
    evenCount p₁ = (if Even a then 1 else 0) + evenCount p₂ := by
  have hparts : p₁.parts = a ::ₘ p₂.parts := by
    rw [← coe_partsList p₁, ← coe_partsList p₂, h1, h2]; rfl
  rw [evenCount_def, evenCount_def, hparts, Multiset.filter_cons]; split_ifs <;> simp [add_comm]

private theorem evenCount_cons_add {m₁ m₂ : ℕ} {p₁ : Nat.Partition m₁}
    {p₂ : Nat.Partition m₂} {a d : ℕ} {t : List ℕ}
    (h1 : partsList p₁ = (a + d) :: t) (h2 : partsList p₂ = a :: t) :
    evenCount p₁ + (if Even a then 1 else 0) =
      (if Even (a + d) then 1 else 0) + evenCount p₂ := by
  have hcard {m : ℕ} (p : Nat.Partition m) (x : ℕ) (hp : partsList p = x :: t) :
      evenCount p = (if Even x then 1 else 0) + ((t : Multiset ℕ).filter Even).card := by
    rw [evenCount_def, ← coe_partsList p, hp,
      show ((x :: t : List ℕ) : Multiset ℕ) = x ::ₘ (t : Multiset ℕ) from rfl,
      Multiset.filter_cons]; split_ifs <;> simp; omega
  rw [hcard p₁ (a + d) h1, hcard p₂ a h2]; omega

private theorem even_le_evenCount_of_cons {m : ℕ} {p : Nat.Partition m} {a : ℕ} {t : List ℕ}
    (hp : partsList p = a :: t) : (if Even a then 1 else 0) ≤ evenCount p := by
  have ha : a ∈ p.parts := mem_partsList.mp (hp ▸ List.mem_cons_self)
  rw [evenCount_def]; split_ifs with h
  · exact Multiset.card_pos_iff_exists_mem.mpr ⟨a, Multiset.mem_filter.mpr ⟨ha, h⟩⟩
  · exact Nat.zero_le _

private theorem H_two_parts :
    H 2 = {ofPosSortedList [2] (by simp), ofPosSortedList [1, 1] (by simp)} := by
  ext lam; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · intro hlam; have hper : perimeter lam.2 = 2 := (mem_H_iff (by omega)).mp hlam
    obtain ⟨a, t, hL⟩ := exists_cons_partsList hlam
    have hper' := perimeter_of_partsList_cons hL; rw [hper] at hper'
    have hof : ∀ L hpos hso, partsList lam.2 = L → lam = ofPosSortedList L hpos := fun L hpos
      hso hE ↦ eq_of_partsList_eq (hE.trans (partsList_ofPosSortedList L hpos hso).symm)
    rcases t with _ | ⟨b, s⟩
    · obtain rfl : a = 2 := by simpa using hper'.symm
      exact Or.inl (hof [2] _ (by decide) hL)
    · have hapos := pos_of_mem_partsList (by rw [hL]; simp : a ∈ partsList lam.2)
      have hs : s = [] := List.length_eq_zero_iff.mp (by simp at hper'; omega)
      subst hs; obtain rfl : a = 1 := by simp at hper'; omega
      have := sortedGE_cons_head_ge (hL ▸ sortedGE_partsList lam.2)
      have := pos_of_mem_partsList (by rw [hL]; simp : b ∈ partsList lam.2)
      obtain rfl : b = 1 := by omega
      exact Or.inr (hof [1, 1] _ (by decide) hL)
  · rintro (rfl | rfl) <;> refine mem_H_of_partsList
      (partsList_ofPosSortedList _ (by simp) (by decide)) (by simp)

private theorem H_two_rep_and_even :
    A 2 0 = 1 ∧ A 2 1 = 1 ∧ (∀ k : ℕ, 2 ≤ k → A 2 k = 0) ∧
      B 2 0 = 1 ∧ B 2 1 = 1 ∧ (∀ k : ℕ, 2 ≤ k → B 2 k = 0) ∧
      B_odd 2 0 = 1 ∧ B_odd 2 1 = 0 ∧ B_even 2 0 = 0 ∧ B_even 2 1 = 1 := by
  have p2L := partsList_ofPosSortedList [2] (by simp) (by decide)
  have p11L := partsList_ofPosSortedList [1, 1] (by simp) (by decide)
  have hne : ofPosSortedList [2] (by simp) ≠ ofPosSortedList [1, 1] (by simp) :=
    fun h ↦ by simpa [p2L, p11L] using congrArg (fun x : SizedPartition ↦ partsList x.2) h
  have hcard (P : SizedPartition → Prop) [DecidablePred P] : #{lam ∈ H 2 | P lam} =
      (if P (ofPosSortedList [2] (by simp)) then 1 else 0) +
        (if P (ofPosSortedList [1, 1] (by simp)) then 1 else 0) := by
    rw [H_two_parts, Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [Finset.card_insert_of_notMem, hne]
  have hp2e : evenCount (ofPosSortedList [2] (by simp)).2 = 1 := by
    rw [evenCount_def, ofPosSortedList_parts]; decide
  have hp11e : evenCount (ofPosSortedList [1, 1] (by simp)).2 = 0 := by
    rw [evenCount_def, ofPosSortedList_parts]; decide
  simp only [A_def, B_def, B_odd_def, B_even_def, hcard, rep_def, p2L, p11L,
    listRep_singleton, listRep_cons_cons,
    largestPart_eq_head_of_cons p2L, largestPart_eq_head_of_cons p11L, hp2e, hp11e]
  refine ⟨by simp, by simp, fun k hk ↦ by simp only [add_zero, ite_true]; split_ifs <;> omega,
    by decide, by decide, fun k hk ↦ by split_ifs <;> omega,
    by decide, by decide, by decide, by decide⟩

/-- At $(n, k) = (2, 1)$, $B(2, 1) = 1$. -/
theorem B_2_1_eq : B 2 1 = 1 := H_two_rep_and_even.2.2.2.2.1

/-- Counterexample showing `eq: B'(n,k)` (`main.tex:335`) fails at $(n, k) = (2, 1)$ ($1 \ne 0$). -/
theorem B'_2_1_ne :
    B 2 1 ≠ B (2 - 2) 1 + B_odd (2 - 1) 1 + B_odd (2 - 2) (1 - 1) +
      B_even (2 - 1) (1 - 1) + B_even (2 - 2) 1 := by simp [B_2_1_eq]

/-- Counterexample showing `eq: B_1` (`main.tex:339`) fails at $(n, k) = (2, 1)$ ($1 \ne 0$). -/
theorem B_odd_1_0_ne :
    B_odd (2 - 1) (1 - 1) ≠ B_odd (2 - 2) (1 - 1) + B_even (2 - 2) 1 := by simp

private def headDiff? (lam : SizedPartition) : Option ℕ :=
  match partsList lam.2 with | a :: b :: _ => some (a - b) | _ => none

private def headDiffGe (d : ℕ) (lam : SizedPartition) : Bool :=
  match headDiff? lam with | some x => decide (d ≤ x) | none => true

private theorem headDiffGe_one_iff (lam : SizedPartition) :
    headDiffGe 1 lam = true ↔ headDiff? lam ≠ some 0 := by
  cases h : headDiff? lam <;> simp [headDiffGe, h]; omega

private theorem headDiffGe_two_iff (lam : SizedPartition) :
    headDiffGe 2 lam = true ↔ headDiff? lam ≠ some 0 ∧ headDiff? lam ≠ some 1 := by
  cases h : headDiff? lam <;> simp [headDiffGe, h]; omega

private theorem headDiff_eq_some_iff {lam : SizedPartition} {δ : ℕ} :
    headDiff? lam = some δ ↔ ∃ b s, partsList lam.2 = (b + δ) :: b :: s := by
  rcases hL : partsList lam.2 with _ | ⟨a, _ | ⟨b, s⟩⟩
  · simp [headDiff?, hL]
  · simp [headDiff?, hL]
  · simp only [headDiff?, hL, Option.some.injEq]
    have hba := sortedGE_cons_head_ge (hL ▸ sortedGE_partsList lam.2)
    refine ⟨fun h ↦ ⟨b, s, by congr 1; omega⟩, ?_⟩
    rintro ⟨b', s', he⟩; obtain ⟨ha, hb⟩ := List.cons.inj he
    obtain ⟨rfl, rfl⟩ := List.cons.inj hb; omega

private def dropHeadPart (lam : SizedPartition) : SizedPartition :=
  ofPosSortedList (partsList lam.2).tail (fun _ h ↦ pos_of_mem_partsList (List.mem_of_mem_tail h))

private def subHeadPart (d : ℕ) (lam : SizedPartition) : SizedPartition :=
  ofPosSortedList (max 1 ((partsList lam.2).headD 0 - d) :: (partsList lam.2).tail) (fun _ hx ↦ by
    rcases List.mem_cons.mp hx with rfl | ht
    exacts [by omega, pos_of_mem_partsList (List.mem_of_mem_tail ht)])

private theorem sortedGE_cons_add {a d : ℕ} {t : List ℕ} (h : (a :: t).SortedGE) :
    ((a + d) :: t).SortedGE :=
  sortedGE_cons_iff.mpr
    ⟨fun x hx ↦ ((sortedGE_cons_iff.mp h).1 x hx).trans (by omega), (sortedGE_cons_iff.mp h).2⟩

private theorem sortedGE_cons_of_ge {a c : ℕ} {t : List ℕ} (h : (a :: t).SortedGE)
    (hle : a ≤ c) : (c :: a :: t).SortedGE := sortedGE_cons_iff.mpr ⟨fun x hx ↦ by
  rcases List.mem_cons.mp hx with rfl | ht
  exacts [hle, ((sortedGE_cons_iff.mp h).1 x ht).trans hle], h⟩

private theorem partsList_dropHeadPart {lam : SizedPartition} {a b : ℕ} {s : List ℕ}
    (hL : partsList lam.2 = a :: b :: s) : partsList (dropHeadPart lam).2 = b :: s := by
  have hsort2 := (sortedGE_cons_iff.mp (hL ▸ sortedGE_partsList lam.2)).2
  rw [dropHeadPart, partsList_ofPosSortedList _ _ (by rw [hL]; exact hsort2), hL, List.tail_cons]

private theorem subHead_parts_spec {n d : ℕ} (hd : 1 + d ≤ n) {lam : SizedPartition}
    (hH : lam ∈ H n) (hge : headDiffGe d lam = true)
    {a : ℕ} {t : List ℕ} (hL : partsList lam.2 = a :: t) :
    d < a ∧ ((a - d) :: t).SortedGE ∧ (a - d) + t.length = n - d ∧
      partsList (subHeadPart d lam).2 = (a - d) :: t := by
  have hper := perimeter_of_partsList_cons hL ▸ (mem_H_iff_pos.mp hH).2
  have hsort : (a :: t).SortedGE := hL ▸ sortedGE_partsList lam.2
  have ⟨had, hsort'⟩ : d < a ∧ ((a - d) :: t).SortedGE := by
    rcases t with _ | ⟨b, s⟩
    · simp at hper; exact ⟨by omega, by simp [List.sortedGE_iff_pairwise]⟩
    · have := sortedGE_cons_head_ge hsort
      have := pos_of_mem_partsList (by rw [hL]; simp : b ∈ partsList lam.2)
      have hdx : d ≤ a - b := by simpa [headDiffGe, headDiff?, hL] using hge
      exact ⟨by omega, sortedGE_cons_of_ge (sortedGE_cons_iff.mp hsort).2 (by omega)⟩
  have hmax : max 1 ((partsList lam.2).headD 0 - d) :: (partsList lam.2).tail = (a - d) :: t := by
    rw [hL, List.headD_cons, List.tail_cons, show max 1 (a - d) = a - d by omega]
  exact ⟨had, hsort', by omega, by
    rw [subHeadPart, partsList_ofPosSortedList _ _ (by rw [hmax]; exact hsort'), hmax]⟩

private theorem dropHead_card_eq (n δ : ℕ) (P Q : SizedPartition → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ (lam lam' : SizedPartition) (b : ℕ) (s : List ℕ),
      partsList lam.2 = (b + δ) :: b :: s → partsList lam'.2 = b :: s → (P lam ↔ Q lam')) :
    #{lam ∈ H n | headDiff? lam = some δ ∧ P lam} = #{lam' ∈ H (n - 1 - δ) | Q lam'} := by
  refine Finset.card_bij (fun lam _ ↦ dropHeadPart lam) ?_ ?_ ?_
  · intro lam hlam; simp only [Finset.mem_filter] at hlam ⊢
    obtain ⟨b, s, hL⟩ := headDiff_eq_some_iff.mp hlam.2.1; have hp' := partsList_dropHeadPart hL
    have := perimeter_of_partsList_cons hL ▸ (mem_H_iff_pos.mp hlam.1).2
    exact ⟨mem_H_of_partsList hp' (by simp at this; omega), (hPQ _ _ b s hL hp').mp hlam.2.2⟩
  · intro lam₁ h1 lam₂ h2 heq; simp only [Finset.mem_filter] at h1 h2
    obtain ⟨b₁, s₁, hL1⟩ := headDiff_eq_some_iff.mp h1.2.1
    obtain ⟨b₂, s₂, hL2⟩ := headDiff_eq_some_iff.mp h2.2.1
    obtain ⟨rfl, rfl⟩ := List.cons.inj (by rw [← partsList_dropHeadPart hL1,
      ← partsList_dropHeadPart hL2, heq] : b₁ :: s₁ = b₂ :: s₂)
    exact eq_of_partsList_eq (by rw [hL1, hL2])
  · intro lam' hlam'; simp only [Finset.mem_filter] at hlam'
    obtain ⟨b, s, hL'⟩ := exists_cons_partsList hlam'.1
    have hb0 : 0 < b := pos_of_mem_partsList (hL' ▸ List.mem_cons_self)
    have hpos1 : ∀ x ∈ (b + δ) :: b :: s, 0 < x := fun _ hx ↦ (List.mem_cons.mp hx).elim
      (by rintro rfl; omega) (fun ht ↦ pos_of_mem_partsList (hL' ▸ ht))
    have hper' := perimeter_of_partsList_cons hL' ▸ (mem_H_iff_pos.mp hlam'.1).2
    let lam := ofPosSortedList ((b + δ) :: b :: s) hpos1
    have hL : partsList lam.2 = (b + δ) :: b :: s := partsList_ofPosSortedList _ hpos1
      (sortedGE_cons_of_ge (hL' ▸ sortedGE_partsList lam'.2) (by omega))
    exact ⟨lam, Finset.mem_filter.mpr ⟨mem_H_of_partsList hL (by simp; omega),
      headDiff_eq_some_iff.mpr ⟨b, s, hL⟩, (hPQ lam lam' b s hL hL').mpr hlam'.2⟩,
      eq_of_partsList_eq ((partsList_dropHeadPart hL).trans hL'.symm)⟩

private theorem subHead_card_eq (n d : ℕ) (hd : 1 + d ≤ n) (P Q : SizedPartition → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ (lam lam' : SizedPartition) (a' : ℕ) (t' : List ℕ),
      partsList lam.2 = (a' + d) :: t' → partsList lam'.2 = a' :: t' → (P lam ↔ Q lam')) :
    #{lam ∈ H n | headDiffGe d lam = true ∧ P lam} = #{lam' ∈ H (n - d) | Q lam'} := by
  refine Finset.card_bij (fun lam _ ↦ subHeadPart d lam) ?_ ?_ ?_
  · intro lam hlam; simp only [Finset.mem_filter] at hlam ⊢
    obtain ⟨a, t, hL⟩ := exists_cons_partsList hlam.1
    obtain ⟨_, _, hper', hp'⟩ := subHead_parts_spec hd hlam.1 hlam.2.1 hL
    exact ⟨mem_H_of_partsList hp' hper',
      (hPQ _ _ (a - d) t (by rw [hL, show a - d + d = a by omega]) hp').mp hlam.2.2⟩
  · intro lam₁ h1 lam₂ h2 heq; simp only [Finset.mem_filter] at h1 h2
    obtain ⟨a₁, t₁, hL1⟩ := exists_cons_partsList h1.1
    obtain ⟨a₂, t₂, hL2⟩ := exists_cons_partsList h2.1
    obtain ⟨_, _, _, hp1⟩ := subHead_parts_spec hd h1.1 h1.2.1 hL1
    obtain ⟨_, _, _, hp2⟩ := subHead_parts_spec hd h2.1 h2.2.1 hL2
    obtain ⟨ha12, ht12⟩ := List.cons.inj (by rw [← hp1, ← hp2, heq] :
      (a₁ - d) :: t₁ = (a₂ - d) :: t₂)
    exact eq_of_partsList_eq (by rw [hL1, hL2, show a₁ = a₂ by omega, ht12])
  · intro lam' hlam'; simp only [Finset.mem_filter] at hlam'
    obtain ⟨a', t', hL'⟩ := exists_cons_partsList hlam'.1
    have ha' : 0 < a' := pos_of_mem_partsList (hL' ▸ List.mem_cons_self)
    have hpos1 : ∀ x ∈ (a' + d) :: t', 0 < x := fun _ hx ↦ (List.mem_cons.mp hx).elim
      (by rintro rfl; omega) fun ht ↦ pos_of_mem_partsList (hL' ▸ List.mem_cons_of_mem _ ht)
    have hsort2 : (a' :: t').SortedGE := hL' ▸ sortedGE_partsList lam'.2
    have hper' := perimeter_of_partsList_cons hL' ▸ (mem_H_iff_pos.mp hlam'.1).2
    let lam := ofPosSortedList ((a' + d) :: t') hpos1
    have hL : partsList lam.2 = (a' + d) :: t' :=
      partsList_ofPosSortedList _ hpos1 (sortedGE_cons_add hsort2)
    have hHlam : lam ∈ H n := mem_H_of_partsList hL (by omega)
    have hge : headDiffGe d lam = true := by
      rcases t' with _ | ⟨b, s⟩ <;> simp [headDiffGe, headDiff?, hL]
      have := sortedGE_cons_head_ge hsort2; omega
    obtain ⟨_, _, _, hsub⟩ := subHead_parts_spec hd hHlam hge hL
    exact ⟨lam, Finset.mem_filter.mpr ⟨hHlam, hge, (hPQ lam lam' a' t' hL hL').mpr hlam'.2⟩,
      eq_of_partsList_eq ((Nat.add_sub_cancel a' d ▸ hsub).trans hL'.symm)⟩

private theorem card_filter_H_split_two (n : ℕ) (P : SizedPartition → Prop) [DecidablePred P] :
    #{lam ∈ H n | P lam} = #{lam ∈ H n | headDiff? lam = some 0 ∧ P lam} +
      #{lam ∈ H n | headDiffGe 1 lam = true ∧ P lam} := by
  rw [card_filter_split (H n) P (headDiff? · = some 0)]
  congr 2; ext lam; simp only [Finset.mem_filter, headDiffGe_one_iff]

private theorem card_filter_H_split_three (n : ℕ) (P : SizedPartition → Prop) [DecidablePred P] :
    #{lam ∈ H n | P lam} = #{lam ∈ H n | headDiff? lam = some 0 ∧ P lam} +
      #{lam ∈ H n | headDiff? lam = some 1 ∧ P lam} +
      #{lam ∈ H n | headDiffGe 2 lam = true ∧ P lam} := by
  rw [card_filter_H_split_two, card_filter_split (H n)
    (fun lam ↦ headDiffGe 1 lam = true ∧ P lam) (headDiff? · = some 1), add_assoc]
  congr 1; congr 1 <;> [congr 1; congr 1] <;> ext lam <;>
    simp only [Finset.mem_filter, headDiffGe_one_iff, headDiffGe_two_iff]
  · exact ⟨fun ⟨hH, h1, _, hP⟩ ↦ ⟨hH, h1, hP⟩, fun ⟨hH, h1, hP⟩ ↦ ⟨hH, h1, by simp [h1], hP⟩⟩
  · tauto

private theorem card_filter_H_split_parity (n : ℕ) (P : SizedPartition → Prop) [DecidablePred P] :
    #{lam ∈ H n | P lam} = #{lam ∈ H n | Odd lam.2.largestPart ∧ P lam} +
      #{lam ∈ H n | Even lam.2.largestPart ∧ P lam} := by
  rw [card_filter_split (H n) P (Odd ·.2.largestPart)]
  congr 2; ext lam; simp only [Finset.mem_filter, Nat.not_odd_iff_even]

private theorem filter_even_largest_zero (n : ℕ) (Q : SizedPartition → Prop) [DecidablePred Q] :
    #{lam ∈ H n | Q lam ∧ Even lam.2.largestPart ∧ evenCount lam.2 = 0} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro lam hlam h
  have hmem := Nat.Partition.largestPart_mem_parts (mem_H_iff_pos.mp hlam).1 lam.2
  have := Multiset.card_pos_iff_exists_mem.mpr ⟨_, Multiset.mem_filter.mpr ⟨hmem, h.2.1⟩⟩
  have hc := h.2.2; rw [evenCount_def] at hc; omega

private theorem rec4_int_of_nat (f : ℕ → ℕ → ℕ) (hf0 : ∀ k, f 0 k = 0)
    (h0 : ∀ {n}, 2 ≤ n → f n 0 = f (n - 1) 0 + f (n - 2) 0)
    (hk : ∀ {n k}, 2 ≤ n → 1 ≤ k →
      f n k + f (n - 2) (k - 1) = f (n - 1) k + f (n - 1) (k - 1) + f (n - 2) k)
    {n : ℤ} (hn : 2 ≤ n) (k : ℤ) :
    (if n ≤ 0 ∨ k < 0 then (0 : ℤ) else (f n.toNat k.toNat : ℤ)) =
      (if n - 1 ≤ 0 ∨ k < 0 then (0 : ℤ) else (f (n - 1).toNat k.toNat : ℤ)) +
      (if n - 1 ≤ 0 ∨ k - 1 < 0 then (0 : ℤ) else (f (n - 1).toNat (k - 1).toNat : ℤ)) +
      (if n - 2 ≤ 0 ∨ k < 0 then (0 : ℤ) else (f (n - 2).toNat k.toNat : ℤ)) -
      (if n - 2 ≤ 0 ∨ k - 1 < 0 then (0 : ℤ) else (f (n - 2).toNat (k - 1).toNat : ℤ)) := by
  have hc (m j : ℕ) : (if (m : ℤ) ≤ 0 ∨ (j : ℤ) < 0 then (0 : ℤ)
      else (f (m : ℤ).toNat (j : ℤ).toNat : ℤ)) = f m j := by
    rcases Nat.eq_zero_or_pos m with rfl | hm <;> simp [hf0]; omega
  lift n to ℕ using (by omega)
  rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega]
  rcases lt_trichotomy k 0 with hklt | rfl | hkpos
  · simp [hklt, show k - 1 < 0 by omega]
  · have h := h0 (by omega : 2 ≤ n); have := hc n 0; have := hc (n - 1) 0; have := hc (n - 2) 0
    simp_all; omega
  · lift k to ℕ using (by omega); have h := hk (by omega : 2 ≤ n) (by omega : 1 ≤ k)
    rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
      hc n k, hc (n - 1) k, hc (n - 1) (k - 1), hc (n - 2) k, hc (n - 2) (k - 1)]; omega

/-! ### Lemma 1: Recurrence for `A(n, k)` (`main.tex:289-311`) -/

private theorem A_headDiff_zero (n k : ℕ) :
    #{lam ∈ H n | headDiff? lam = some 0 ∧ rep lam.2 = k} =
      if 1 ≤ k then A (n - 1) (k - 1) else 0 := by
  split_ifs with hk
  · exact A_def (n - 1) (k - 1) ▸ dropHead_card_eq n 0 _ _ fun lam lam' b s h1 h2 ↦ by
      rw [rep_def, rep_def, h1, h2, Nat.add_zero, listRep_cons_cons]; simp; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro lam hlam h
    obtain ⟨b, s, hL⟩ := headDiff_eq_some_iff.mp h.1
    have : rep lam.2 = 1 + listRep (b :: s) := by
      rw [rep_def, hL, Nat.add_zero, listRep_cons_cons]; simp
    omega

private theorem A_headDiff_one (n k : ℕ) :
    #{lam ∈ H n | headDiff? lam = some 1 ∧ rep lam.2 = k} = A (n - 2) k :=
  A_def (n - 2) k ▸ dropHead_card_eq n 1 _ _ fun lam lam' b s h1 h2 ↦ by
    rw [rep_def, rep_def, h1, h2, listRep_cons_cons]; simp

private theorem A_headDiff_ge_two {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    #{lam ∈ H n | headDiffGe 2 lam = true ∧ rep lam.2 = k} =
      #{lam' ∈ H (n - 1) | headDiffGe 1 lam' = true ∧ rep lam'.2 = k} := by
  rw [show #{lam ∈ H n | headDiffGe 2 lam = true ∧ rep lam.2 = k} =
      #{lam ∈ H n | headDiffGe 1 lam = true ∧ (headDiff? lam ≠ some 1 ∧ rep lam.2 = k)} by
    congr 1; ext lam; simp only [Finset.mem_filter, headDiffGe_two_iff, headDiffGe_one_iff]; tauto]
  refine subHead_card_eq n 1 (by omega) _ _ fun lam lam' a' t' h1 h2 ↦ ?_
  rcases t' with _ | ⟨b, s⟩
  · simp [headDiffGe, headDiff?, rep_def, h1, h2]
  · have := sortedGE_cons_head_ge (h2 ▸ sortedGE_partsList lam'.2)
    have hge : headDiffGe 1 lam' = true ↔ a' ≠ b := by simp [headDiffGe, headDiff?, h2]; omega
    have hne1 : headDiff? lam ≠ some 1 ↔ a' ≠ b := by simp [headDiff?, h1]; omega
    have hrep : a' ≠ b → rep lam.2 = rep lam'.2 := fun hne ↦ by
      rw [rep_def, rep_def, h1, h2, listRep_cons_cons, listRep_cons_cons]
      simp [show a' + 1 ≠ b by omega, hne]
    exact ⟨fun ⟨h, r⟩ ↦ ⟨hge.mpr (hne1.mp h), (hrep (hne1.mp h)).symm.trans r⟩,
      fun ⟨h, r⟩ ↦ ⟨hne1.mpr (hge.mp h), (hrep (hge.mp h)).trans r⟩⟩

private theorem A_rec_zero {n : ℕ} (hn : 2 ≤ n) : A n 0 = A (n - 1) 0 + A (n - 2) 0 := by
  have h1 := card_filter_H_split_three n (rep ·.2 = 0)
  have h2 := card_filter_H_split_two (n - 1) (rep ·.2 = 0)
  rw [← A_def, A_headDiff_zero, A_headDiff_one, A_headDiff_ge_two hn] at h1
  rw [← A_def, A_headDiff_zero] at h2
  simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_add] at h1 h2; omega

private theorem A_rec_pos {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    A n k + A (n - 2) (k - 1) = A (n - 1) k + A (n - 1) (k - 1) + A (n - 2) k := by
  have h1 := card_filter_H_split_three n (rep ·.2 = k)
  have h2 := card_filter_H_split_two (n - 1) (rep ·.2 = k)
  rw [← A_def, A_headDiff_zero, A_headDiff_one, A_headDiff_ge_two hn] at h1
  rw [← A_def, A_headDiff_zero] at h2; simp only [hk, ↓reduceIte] at h1 h2
  rw [show n - 1 - 1 = n - 2 by omega] at h2; omega

/-- **Lemma `eq: A(n,k)`** (`main.tex:289-311`), uniform integer version for `n ≥ 2`, `k : ℤ`. -/
theorem AInt_recurrence {n : ℤ} (hn : 2 ≤ n) (k : ℤ) :
    AInt n k = AInt (n - 1) k + AInt (n - 1) (k - 1) + AInt (n - 2) k - AInt (n - 2) (k - 1) := by
  simpa only [AInt_def] using rec4_int_of_nat A A_zero A_rec_zero A_rec_pos hn k

/-- Natural-number version of Lemma `eq: A(n,k)` for `n ≥ 2` and `k ≥ 1`. -/
theorem A_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    A n k = A (n - 1) k + A (n - 1) (k - 1) + A (n - 2) k - A (n - 2) (k - 1) := by
  have := A_rec_pos hn hk; omega

/-! ### Lemma 2: Recurrences for `B`, `B_odd`, `B_even` (`main.tex:313-346`) -/

private theorem B_dropHead_card (n δ k k' : ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hstep : ∀ b c : ℕ, (P (b + δ) ∧ (if Even (b + δ) then 1 else 0) + c = k ↔ Q b ∧ c = k')) :
    #{lam ∈ H n | headDiff? lam = some δ ∧ P lam.2.largestPart ∧ evenCount lam.2 = k} =
      #{lam' ∈ H (n - 1 - δ) | Q lam'.2.largestPart ∧ evenCount lam'.2 = k'} :=
  dropHead_card_eq n δ _ _ fun lam lam' b s h1 h2 ↦ by
    rw [largestPart_eq_head_of_cons h1, largestPart_eq_head_of_cons h2,
      evenCount_cons_of_partsList h1 h2]; exact hstep b (evenCount lam'.2)

private theorem B_subOne_card {n : ℕ} (hn : 3 ≤ n) (k k' : ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hstep : ∀ a' c : ℕ, (P (a' + 1) ∧ (if Even (a' + 1) then 1 else 0) + c = k ↔
        Q a' ∧ (if Even a' then 1 else 0) + c = k')) :
    #{lam ∈ H (n - 1) | headDiffGe 1 lam = true ∧ P lam.2.largestPart ∧ evenCount lam.2 = k} =
      #{lam' ∈ H (n - 2) | Q lam'.2.largestPart ∧ evenCount lam'.2 = k'} := by
  rw [show n - 2 = n - 1 - 1 by omega]
  refine subHead_card_eq (n - 1) 1 (by omega) _ _ fun lam lam' a' t' h1 h2 ↦ ?_
  have hev := evenCount_cons_add h1 h2; have hle := even_le_evenCount_of_cons h2
  have hst := hstep a' (evenCount lam'.2 - (if Even a' then 1 else 0))
  rw [largestPart_eq_head_of_cons h1, largestPart_eq_head_of_cons h2]
  convert hst using 2 <;> omega

private theorem B_headDiff_zero_odd (n k : ℕ) :
    #{lam ∈ H n | headDiff? lam = some 0 ∧ Odd lam.2.largestPart ∧ evenCount lam.2 = k} =
      B_odd (n - 1) k :=
  B_odd_def (n - 1) k ▸ B_dropHead_card n 0 k k Odd Odd fun b c ↦ by
    by_cases ho : Odd b <;> [simp [ho, Nat.not_even_iff_odd.mpr ho]; simp [ho]]

private theorem B_headDiff_zero_even {n k : ℕ} (hk : 1 ≤ k) :
    #{lam ∈ H n | headDiff? lam = some 0 ∧ Even lam.2.largestPart ∧ evenCount lam.2 = k} =
      B_even (n - 1) (k - 1) :=
  B_even_def (n - 1) (k - 1) ▸ B_dropHead_card n 0 k (k - 1) Even Even fun b c ↦ by
    by_cases he : Even b <;> simp [he]; omega

private theorem B_headDiff_one_odd (n k : ℕ) :
    #{lam ∈ H n | headDiff? lam = some 1 ∧ Odd lam.2.largestPart ∧ evenCount lam.2 = k} =
      B_even (n - 2) k :=
  B_even_def (n - 2) k ▸ B_dropHead_card n 1 k k Odd Even fun b c ↦ by
    by_cases he : Even b <;> simp [Nat.odd_add_one, Nat.even_add_one, Nat.not_odd_iff_even, he]

private theorem B_headDiff_one_even {n k : ℕ} (hk : 1 ≤ k) :
    #{lam ∈ H n | headDiff? lam = some 1 ∧ Even lam.2.largestPart ∧ evenCount lam.2 = k} =
      B_odd (n - 2) (k - 1) :=
  B_odd_def (n - 2) (k - 1) ▸ B_dropHead_card n 1 k (k - 1) Even Odd fun b c ↦ by
    by_cases ho : Odd b <;> simp [Nat.even_add_one, Nat.not_even_iff_odd, ho]; omega

private theorem B_headDiff_ge_two {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    #{lam ∈ H n | headDiffGe 2 lam = true ∧ evenCount lam.2 = k} = B (n - 2) k :=
  B_def (n - 2) k ▸ subHead_card_eq n 2 (by omega) _ _ fun lam lam' a' t' h1 h2 ↦ by
    have hev := evenCount_cons_add h1 h2
    have hpar : Even (a' + 2) ↔ Even a' := by simp [Nat.even_add]
    by_cases ha' : Even a' <;> simp [ha', hpar] at hev ⊢ <;> omega

/-- Intermediate identity `eq: B'(n,k)` (`main.tex:335`), valid for all `n ≥ 3` and `k ≥ 1`. -/
theorem B_eq_B'_of_three_le {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    B n k = B (n - 2) k + B_odd (n - 1) k + B_odd (n - 2) (k - 1) +
      B_even (n - 1) (k - 1) + B_even (n - 2) k := by
  have hsplit := card_filter_H_split_three n (evenCount ·.2 = k)
  rw [← B_def, B_headDiff_ge_two hn] at hsplit
  have hp0 := card_filter_H_split_parity n (fun lam ↦ headDiff? lam = some 0 ∧ evenCount lam.2 = k)
  have hp1 := card_filter_H_split_parity n (fun lam ↦ headDiff? lam = some 1 ∧ evenCount lam.2 = k)
  simp only [card_filter_and3, B_headDiff_zero_odd, B_headDiff_zero_even hk,
    B_headDiff_one_odd, B_headDiff_one_even hk] at hp0 hp1; omega

/-- Intermediate identity `eq: B_1` (`main.tex:339`), valid for all `n ≥ 3` and `k ≥ 1`. -/
theorem B_odd_rec_of_three_le {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    B_odd (n - 1) (k - 1) = B_odd (n - 2) (k - 1) + B_even (n - 2) k := by
  have hsplit := card_filter_H_split_two (n - 1)
    (fun lam ↦ Odd lam.2.largestPart ∧ evenCount lam.2 = k - 1)
  have h0 := B_headDiff_zero_odd (n - 1) (k - 1); rw [show n - 1 - 1 = n - 2 by omega] at h0
  have h1 := B_even_def (n - 2) k ▸ B_subOne_card hn (k - 1) k Odd Even fun a' c ↦ by
    by_cases he : Even a' <;> simp [Nat.odd_add_one, Nat.even_add_one, Nat.not_odd_iff_even, he]
    omega
  rw [← B_odd_def, h0, h1] at hsplit; exact hsplit

/-- Intermediate identity `eq: B_2` (`main.tex:343`), valid for all `n ≥ 3` and `k ≥ 1`. -/
theorem B_even_rec_of_three_le {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    B_even (n - 1) k = B_even (n - 2) (k - 1) + B_odd (n - 2) (k - 1) ∧
      B_even (n - 1) k = B (n - 2) (k - 1) := by
  have hsplit := card_filter_H_split_two (n - 1)
    (fun lam ↦ Even lam.2.largestPart ∧ evenCount lam.2 = k)
  have h0 := B_headDiff_zero_even (n := n - 1) hk; rw [show n - 1 - 1 = n - 2 by omega] at h0
  have h1 := B_odd_def (n - 2) (k - 1) ▸ B_subOne_card hn k (k - 1) Even Odd fun a' c ↦ by
    by_cases ho : Odd a'
    · simp [ho, Nat.not_even_iff_odd.mpr ho]; omega
    · simp [Nat.even_add_one, ho, Nat.not_even_iff_odd]
  rw [← B_even_def, h0, h1] at hsplit; have := B_add_split (n - 2) (k - 1); exact ⟨hsplit, by omega⟩

private theorem B_rec_zero {n : ℕ} (hn : 2 ≤ n) : B n 0 = B (n - 1) 0 + B (n - 2) 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp [H_two_rep_and_even.2.2.2.1]
  · have hsplit := card_filter_H_split_three n (evenCount ·.2 = 0)
    rw [← B_def, B_headDiff_ge_two hn3] at hsplit
    have hp0 := card_filter_H_split_parity n (fun l ↦ headDiff? l = some 0 ∧ evenCount l.2 = 0)
    have hp1 := card_filter_H_split_parity n (fun l ↦ headDiff? l = some 1 ∧ evenCount l.2 = 0)
    have := filter_even_largest_zero n (headDiff? · = some 0)
    have := filter_even_largest_zero n (headDiff? · = some 1)
    have hBe (m : ℕ) : B_even m 0 = 0 := by
      simpa [B_even_def] using filter_even_largest_zero m fun _ ↦ True
    have := hBe (n - 2); have := hBe (n - 1); have := B_add_split (n - 1) 0
    simp only [card_filter_and3, B_headDiff_zero_odd, B_headDiff_one_odd] at hp0 hp1; omega

private theorem B_rec_pos {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    B n k + B (n - 2) (k - 1) = B (n - 1) k + B (n - 1) (k - 1) + B (n - 2) k := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [H_two_rep_and_even.2.2.2.2.1]
    · simp [H_two_rep_and_even.2.2.2.2.2.1 k hk2, B_one_of_pos hk,
        B_one_of_pos (show 1 ≤ k - 1 by omega)]
  · have := B_eq_B'_of_three_le hn3 hk; have := B_odd_rec_of_three_le hn3 hk
    have := (B_even_rec_of_three_le hn3 hk).2
    have := B_add_split (n - 1) k; have := B_add_split (n - 1) (k - 1); omega

/-- **Lemma `eq: B(n,k)`** (`main.tex:313-346`), uniform integer version for `n ≥ 2`, `k : ℤ`. -/
theorem BInt_recurrence {n : ℤ} (hn : 2 ≤ n) (k : ℤ) :
    BInt n k = BInt (n - 1) k + BInt (n - 1) (k - 1) + BInt (n - 2) k - BInt (n - 2) (k - 1) := by
  simpa only [BInt_def] using rec4_int_of_nat B B_zero B_rec_zero B_rec_pos hn k

/-- Natural-number version of Lemma `eq: B(n,k)` for `n ≥ 2` and `k ≥ 1`. -/
theorem B_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    B n k = B (n - 1) k + B (n - 1) (k - 1) + B (n - 2) k - B (n - 2) (k - 1) := by
  have := B_rec_pos hn hk; omega

/-! ### Extraordinary subsets and Grimaldi's recurrence (`main.tex:348-362`) -/

/-- A finite set `S` is `k`-extraordinary if `1 ≤ k`, `S.card ∈ S`, and `S.card` is the `k`-th
smallest element of `S`. -/
def IsExtraordinary (k : ℕ) (S : Finset ℕ) : Prop :=
  1 ≤ k ∧ S.card ∈ S ∧ (S.filter (· ≤ S.card)).card = k

theorem isExtraordinary_iff (k : ℕ) (S : Finset ℕ) :
    IsExtraordinary k S ↔ 1 ≤ k ∧ S.card ∈ S ∧ (S.filter (· ≤ S.card)).card = k := by rfl

instance instDecidableIsExtraordinary (k : ℕ) (S : Finset ℕ) : Decidable (IsExtraordinary k S) :=
  decidable_of_iff (1 ≤ k ∧ S.card ∈ S ∧ (S.filter (· ≤ S.card)).card = k)
    (isExtraordinary_iff k S).symm

/-- Equivalence between `IsExtraordinary k S` and the literal $k$-th smallest element condition
on the increasing sort `S.sort (· ≤ ·)`. -/
theorem isExtraordinary_iff_sort (k : ℕ) (S : Finset ℕ) :
    IsExtraordinary k S ↔
      ∃ h : 1 ≤ k ∧ k ≤ S.card,
        (S.sort (· ≤ ·))[k - 1]'(by rw [Finset.length_sort]; omega) = S.card := by
  let L := S.sort (· ≤ ·); have hlen : L.length = S.card := Finset.length_sort _
  have hnd : L.Nodup := S.sort_nodup (· ≤ ·); have hpw : L.Pairwise (· ≤ ·) := S.pairwise_sort _
  have hmono {i j : ℕ} (hi : i < L.length) (hj : j < L.length) : L[i] ≤ L[j] ↔ i ≤ j := by
    refine ⟨fun hle ↦ by_contra fun hji ↦ ?_, fun hij ↦ ?_⟩
    · have hle' := (List.pairwise_iff_getElem.mp hpw) j i hj hi (by omega)
      have := (List.Nodup.getElem_inj_iff hnd).mp (le_antisymm hle hle'); omega
    · rcases eq_or_lt_of_le hij with rfl | hlt
      exacts [le_rfl, (List.pairwise_iff_getElem.mp hpw) i j hi hj hlt]
  have hcard (m : ℕ) (hm : m < L.length) : (S.filter (· ≤ L[m])).card = m + 1 := by
    rw [← Finset.card_range (m + 1)]; symm
    refine Finset.card_bij (fun j hj ↦ L[j]'(by rw [Finset.mem_range] at hj; omega)) ?_
      (fun _ _ _ _ h ↦ (List.Nodup.getElem_inj_iff hnd).mp h) ?_
    · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_filter.mpr
        ⟨(S.mem_sort (· ≤ ·)).mp (List.getElem_mem _), (hmono (by omega) hm).mpr (by omega)⟩
    · intro x hx; rw [Finset.mem_filter] at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((S.mem_sort (· ≤ ·)).mpr hx.1)
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le ((hmono hj hm).mp hx.2)), rfl⟩
  rw [isExtraordinary_iff]; constructor
  · rintro ⟨hk1, hmem, hc⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ((S.mem_sort (· ≤ ·)).mpr hmem)
    have hci := hcard i hi; rw [heq, hc] at hci
    exact ⟨⟨hk1, hlen ▸ hci ▸ Nat.succ_le_of_lt hi⟩, by simpa [hci] using heq⟩
  · rintro ⟨⟨hk1, _⟩, hget⟩; have hm : k - 1 < L.length := by rw [hlen]; omega
    have hci := hcard (k - 1) hm; rw [hget, show k - 1 + 1 = k by omega] at hci
    exact ⟨hk1, (S.mem_sort (· ≤ ·)).mp (hget ▸ List.getElem_mem hm), hci⟩

/-- Number $C(n, k)$ of `k`-extraordinary subsets of `[n] = {1, ..., n}`. -/
def C (n k : ℕ) : ℕ := #{S ∈ (Finset.Icc 1 n).powerset | IsExtraordinary k S}
theorem C_def (n k : ℕ) : C n k = #{S ∈ (Finset.Icc 1 n).powerset | IsExtraordinary k S} := by rfl

/-- Integer-indexed extension of `C` vanishing for `n ≤ 0` or `k ≤ 0`. -/
def CInt (n k : ℤ) : ℤ := if n ≤ 0 ∨ k ≤ 0 then 0 else (C n.toNat k.toNat : ℤ)
theorem CInt_def (n k : ℤ) :
    CInt n k = if n ≤ 0 ∨ k ≤ 0 then 0 else (C n.toNat k.toNat : ℤ) := by rfl

@[simp] theorem CInt_ofNat (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : CInt n k = (C n k : ℤ) := by
  rw [CInt_def]; split_ifs with h <;> simp at *; omega

@[simp] theorem C_zero_left (k : ℕ) : C 0 k = 0 := by
  rw [C_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro S hS hEx
  obtain rfl : S = ∅ := Finset.subset_empty.mp ((Finset.mem_powerset.mp hS).trans (by simp))
  simp [isExtraordinary_iff] at hEx

@[simp] theorem C_zero_right (n : ℕ) : C n 0 = 0 := by
  rw [C_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ hEx; rw [isExtraordinary_iff] at hEx; omega

theorem C_of_lt {n k : ℕ} (hnk : n < k) : C n k = 0 := by
  rw [C_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro S hS hEx
  have := (Finset.card_le_card (Finset.mem_powerset.mp hS)).trans
    (by simp : (Finset.Icc 1 n).card ≤ n)
  have := Finset.card_filter_le S (· ≤ S.card); rw [isExtraordinary_iff] at hEx; omega

@[simp] theorem C_self {n : ℕ} (hn : 1 ≤ n) : C n n = 1 := by
  rw [C_def, Finset.card_eq_one]; refine ⟨Finset.Icc 1 n, ?_⟩; ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, isExtraordinary_iff]
  refine ⟨fun ⟨hsub, _, _, hc⟩ ↦
      Finset.eq_of_subset_of_card_le hsub (by simpa using hc ▸ Finset.card_filter_le _ _), ?_⟩
  rintro rfl; refine ⟨Finset.Subset.rfl, hn, by simp [hn], ?_⟩
  rw [Finset.filter_eq_self.mpr fun x hx ↦ by rw [Finset.mem_Icc] at hx; simp; omega]; simp

/-- Example (`main.tex:350`): the `2`-extraordinary subsets of `[5]` are
`{1, 2}`, `{1, 3, 4}`, `{1, 3, 5}`, `{2, 3, 4}`, `{2, 3, 5}`, so `C 5 2 = 5`. -/
theorem extraordinary_five_two :
    (Finset.Icc 1 5).powerset.filter (IsExtraordinary 2) =
      {{1, 2}, {1, 3, 4}, {1, 3, 5}, {2, 3, 4}, {2, 3, 5}} ∧ C 5 2 = 5 := by
  have hset : (Finset.Icc 1 5).powerset.filter (IsExtraordinary 2) =
      {{1, 2}, {1, 3, 4}, {1, 3, 5}, {2, 3, 4}, {2, 3, 5}} := by decide
  refine ⟨hset, ?_⟩
  rw [C_def, hset]
  decide

/-- Explicit binomial formula for `C(n, k)` (`1 ≤ k`, generalizing `k ≤ n`):
$C(n, k) = \sum_{s=k}^n \binom{s-1}{k-1} \binom{n-s}{s-k}$. -/
theorem C_eq_sum_choose {n k : ℕ} (hk : 1 ≤ k) :
    C n k = ∑ s ∈ Finset.Icc k n, (s - 1).choose (k - 1) * (n - s).choose (s - k) := by
  let T : Finset (Σ s : ℕ, Finset ℕ × Finset ℕ) := (Finset.Icc k n).sigma fun s ↦
    (Finset.Icc 1 (s - 1)).powersetCard (k - 1) ×ˢ (Finset.Icc (s + 1) n).powersetCard (s - k)
  have hT : T.card = ∑ s ∈ Finset.Icc k n, (s - 1).choose (k - 1) * (n - s).choose (s - k) := by
    rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Finset.card_product, show n + 1 - (s + 1) = n - s by omega]
  rw [← hT, C_def]
  refine Finset.card_bij
    (fun S _ ↦ ⟨S.card, (S.filter (· < S.card), S.filter (S.card < ·))⟩) ?_ ?_ ?_
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset, isExtraordinary_iff] at hS
    rcases hS with ⟨hsub, _, hmem, hc⟩
    have hf : S.card ∈ S.filter (· ≤ S.card) := Finset.mem_filter.mpr ⟨hmem, le_rfl⟩
    have hA : (S.filter (· < S.card)).card = k - 1 := by
      rw [show S.filter (· < S.card) = (S.filter (· ≤ S.card)).erase S.card by
          ext x; by_cases hx : x ∈ S <;> simp [hx]; omega, Finset.card_erase_of_mem hf, hc]
    have hB : (S.filter (S.card < ·)).card = S.card - k := by
      have h := S.card_filter_add_card_filter_not (· ≤ S.card)
      rw [hc, show S.filter (fun x ↦ ¬ x ≤ S.card) = S.filter (S.card < ·) by
        congr 1; ext x; simp] at h; omega
    simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_iff, Finset.mem_filter]
    exact ⟨⟨hc ▸ Finset.card_filter_le _ _, (Finset.card_le_card hsub).trans (by simp)⟩,
      ⟨fun x ⟨hx, _⟩ ↦ ⟨(Finset.mem_Icc.mp (hsub hx)).1, by omega⟩, hA⟩,
      ⟨fun x ⟨hx, _⟩ ↦ ⟨by omega, (Finset.mem_Icc.mp (hsub hx)).2⟩, hB⟩⟩
  · intro S₁ h₁ S₂ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_powerset, isExtraordinary_iff] at h₁ h₂
    have hs : S₁.card = S₂.card := congrArg Sigma.fst heq
    have hp := eq_of_heq (Sigma.ext_iff.mp heq).2
    ext x; rcases lt_trichotomy x S₁.card with hlt | rfl | hgt
    · simpa [hlt, hs ▸ hlt] using congrArg (fun p : Finset ℕ × Finset ℕ ↦ x ∈ p.1) hp
    · simp [h₁.2.2.1, show S₁.card ∈ S₂ from hs ▸ h₂.2.2.1]
    · simpa [hgt, hs ▸ hgt] using congrArg (fun p : Finset ℕ × Finset ℕ ↦ x ∈ p.2) hp
  · rintro ⟨s, A, B⟩ hmem; simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
      Finset.mem_powersetCard] at hmem
    rcases hmem with ⟨⟨hks, hsn⟩, ⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩⟩
    have hAlt : ∀ x ∈ A, x < s := fun x hx ↦ by have := (Finset.mem_Icc.mp (hAsub hx)).2; omega
    have hBgt : ∀ x ∈ B, s < x := fun x hx ↦ by have := (Finset.mem_Icc.mp (hBsub hx)).1; omega
    let S := insert s (A ∪ B); have hsA : s ∉ A := fun h ↦ by have := hAlt s h; omega
    have hsB : s ∉ B := fun h ↦ by have := hBgt s h; omega
    have hScard : S.card = s := by
      rw [Finset.card_insert_of_notMem (by simp [hsA, hsB]), Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun x hA hB ↦ by have := hAlt x hA; have := hBgt x hB; omega),
        hAcard, hBcard]; omega
    have hSsub : S ⊆ Finset.Icc 1 n := Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr
      ⟨by omega, hsn⟩, Finset.union_subset (hAsub.trans (Finset.Icc_subset_Icc le_rfl (by omega)))
      (hBsub.trans (Finset.Icc_subset_Icc (by omega) le_rfl))⟩
    have hflt : S.filter (· < s) = A := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      exact ⟨by rintro ⟨rfl | hA | hB, _⟩; exacts [by omega, hA, by have := hBgt x hB; omega],
        fun hA ↦ ⟨Or.inr (Or.inl hA), hAlt x hA⟩⟩
    have hfgt : S.filter (s < ·) = B := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      exact ⟨by rintro ⟨rfl | hA | hB, _⟩; exacts [by omega, by have := hAlt x hA; omega, hB],
        fun hB ↦ ⟨Or.inr (Or.inr hB), hBgt x hB⟩⟩
    have hfle : S.filter (· ≤ s) = insert s A := by
      rw [← hflt]; ext x; rcases eq_or_ne x s with rfl | hx <;>
        simp [S, Finset.mem_filter, Finset.mem_insert, Nat.lt_iff_le_and_ne, *]
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, by
      rw [isExtraordinary_iff, hScard, hfle, Finset.card_insert_of_notMem hsA, hAcard]
      exact ⟨hk, Finset.mem_insert_self s (A ∪ B), by omega⟩⟩, by simp only [hScard, hflt, hfgt]⟩

private theorem sum_Icc_eq_sum_range (a b : ℕ) (hab : a ≤ b + 1) (f : ℕ → ℕ) :
    ∑ s ∈ Finset.Icc a b, f s = ∑ r ∈ Finset.range (b + 1 - a), f (a + r) :=
  Finset.sum_bij (fun s _ ↦ s - a)
    (fun s hs ↦ by rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega)
    (fun s₁ h₁ s₂ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
    (fun r hr ↦ ⟨a + r, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩,
      by omega⟩) (fun s hs ↦ by rw [Finset.mem_Icc] at hs; rw [show a + (s - a) = s by omega])

private theorem sum_range_add_choose (M k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, (M + j).choose j = (M + k).choose (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih => cases k with
    | zero => simp
    | succ k => rw [Finset.sum_range_succ, ih (by omega), Nat.add_sub_cancel,
        show M + (k + 1 + 1) = M + (k + 1) + 1 by omega, Nat.add_sub_cancel,
        Nat.choose_succ_succ (M + (k + 1)) k]

/-- Grimaldi's recurrence (`main.tex:354`), valid for `1 ≤ k < n` (writing `n + i - (k + 2)` to
avoid `ℕ` subtraction underflow when `k = n - 1`). -/
theorem C_grimaldi_rec {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    C n k = C (n - 1) k + ∑ i ∈ Finset.Icc 1 k, C (n + i - (k + 2)) i := by
  rcases eq_or_lt_of_le (show k ≤ n - 1 by omega) with hkn1 | hkn2
  · obtain rfl : n = k + 1 := by omega
    rw [C_eq_sum_choose hk, sum_Icc_eq_sum_range k (k + 1) (by omega),
      show k + 1 + 1 - k = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ∑ i ∈ Finset.Icc 1 k, C (k + 1 + i - (k + 2)) i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ C_of_lt (by rw [Finset.mem_Icc] at hi; omega)
    rw [h0, show k + 1 - 1 = k by omega, C_self hk]; simp
  · rw [C_eq_sum_choose hk, C_eq_sum_choose hk,
      sum_Icc_eq_sum_range k n (by omega), sum_Icc_eq_sum_range k (n - 1) (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [show n + 1 - k = (n - k) + 1 by omega, Finset.sum_range_succ,
      show n - 1 + 1 - k = n - k by omega,
      show (n - (k + (n - k))).choose (n - k) = 0 from Nat.choose_eq_zero_iff.mpr (by omega),
      mul_zero, add_zero, show n - k = (n - 1 - k) + 1 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [add_zero, Nat.choose_zero_right, mul_one]
    have hinner : ∑ i ∈ Finset.Icc 1 k, C (n + i - (k + 2)) i =
        ∑ r ∈ Finset.range (n - 1 - k), (k + r).choose (k - 1) * (n - k - 2 - r).choose r := by
      rw [sum_Icc_eq_sum_range 1 k (by omega), show k + 1 - 1 = k by omega,
        Finset.sum_congr rfl fun j hj ↦ ?_, Finset.sum_comm]
      · exact Finset.sum_congr rfl fun r _ ↦ by
          rw [← Finset.sum_mul, sum_range_add_choose r k hk, add_comm r k]
      · have := Finset.mem_range.mp hj
        rw [C_eq_sum_choose (by omega),
          sum_Icc_eq_sum_range (1 + j) (n + (1 + j) - (k + 2)) (by omega),
          show n + (1 + j) - (k + 2) + 1 - (1 + j) = n - 1 - k by omega]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have := Finset.mem_range.mp hr; congr 2 <;> omega
    nth_rw 1 [Finset.sum_congr rfl fun r hr ↦ by
      have := Finset.mem_range.mp hr
      rw [show n - (k + (r + 1)) = (n - 1 - (k + (r + 1))) + 1 by omega, Nat.choose_succ_succ,
        mul_add, Nat.succ_eq_add_one,
        show (k + (r + 1) - 1).choose (k - 1) * (n - 1 - (k + (r + 1))).choose r =
          (k + r).choose (k - 1) * (n - k - 2 - r).choose r by congr 2; omega]]
    rw [Finset.sum_add_distrib, hinner]; ring

/-- Counterexample showing Grimaldi's recurrence (`main.tex:354`) fails on the boundary `k = n = 2`:
$C(2, 2) = 1 \ne 0$. -/
theorem C_grimaldi_two_two_ne :
    C 2 2 ≠ C (2 - 1) 2 + ∑ i ∈ Finset.Icc 1 2, C (2 + i - (2 + 2)) i := by
  have hsum : ∑ i ∈ Finset.Icc 1 2, C (2 + i - (2 + 2)) i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; rw [show 2 + i - (2 + 2) = 0 by omega, C_zero_left]
  rw [C_self (by omega), show 2 - 1 = 1 by rfl, C_of_lt (by omega), hsum]; decide

private theorem CInt_cast (m j : ℕ) : CInt m j = (C m j : ℤ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [CInt_def]
  rcases Nat.eq_zero_or_pos j with rfl | hj; · simp [CInt_def]
  exact CInt_ofNat m j hm hj

/-- 4-term recurrence for `CInt` (`main.tex:358-361`), valid for all `n ≥ 2` and `k : ℤ`. -/
theorem CInt_recurrence {n : ℤ} (hn : 2 ≤ n) (k : ℤ) :
    CInt n k = CInt (n - 1) k + CInt (n - 1) (k - 1) + CInt (n - 2) k - CInt (n - 2) (k - 1) := by
  lift n to ℕ using (by omega)
  rcases le_or_gt k 0 with hk0 | hkpos
  · simp [CInt_def, hk0, show k - 1 ≤ 0 by omega]
  · lift k to ℕ using (by omega); have hk1 : 1 ≤ k := by omega
    have hnat : C n k + C (n - 2) (k - 1) = C (n - 1) k + C (n - 1) (k - 1) + C (n - 2) k := by
      rcases lt_trichotomy k n with hlt | rfl | hgt
      · have hrec := C_grimaldi_rec hk1 hlt
        have hsplit : ∑ i ∈ Finset.Icc 1 k, C (n + i - (k + 2)) i =
            (∑ i ∈ Finset.Icc 1 (k - 1), C (n + i - (k + 2)) i) + C (n - 2) k := by
          nth_rw 1 [show k = (k - 1) + 1 by omega]; rw [Finset.sum_Icc_succ_top (by omega)]
          rw [show k - 1 + 1 = k by omega, show n + k - (k + 2) = n - 2 by omega]
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · simp at hrec ⊢; omega
        · have hrec2 := C_grimaldi_rec (n := n - 1) (k := k - 1) (by omega) (by omega)
          have hsum_eq := Finset.sum_congr (s₁ := Finset.Icc 1 (k - 1)) rfl fun i _ ↦
            congrArg (C · i) (show n + i - (k + 2) = n - 1 + i - (k - 1 + 2) by omega)
          rw [show n - 1 - 1 = n - 2 by omega] at hrec2; rw [hsum_eq] at hsplit; omega
      · rw [C_self hk1, C_of_lt (by omega : k - 1 < k), C_of_lt (by omega : k - 2 < k),
          C_self (by omega : 1 ≤ k - 1), C_of_lt (by omega : k - 2 < k - 1)]
      · rw [C_of_lt hgt, C_of_lt (by omega : n - 1 < k), C_of_lt (by omega : n - 2 < k),
          C_of_lt (by omega : n - 1 < k - 1), C_of_lt (by omega : n - 2 < k - 1)]
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ)
      by omega, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega]; simp only [CInt_cast]; omega

/-! ### Equidistribution `A = B = C`, Theorem `th:multi_even`, and Straub's Theorem -/

private theorem AInt_eq_BInt_eq_CInt (n : ℕ) :
    ∀ k : ℤ, AInt n k = BInt n k ∧ BInt n k = CInt n (k + 1) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    intro k; rcases lt_trichotomy n 1 with hn0 | rfl | hn2
    · obtain rfl : n = 0 := by omega
      simp [AInt_def, BInt_def, CInt_def]
    · rcases lt_trichotomy k 0 with hklt | rfl | hkpos
      · simp [AInt_def, BInt_def, CInt_def, hklt, show k + 1 ≤ 0 by omega]
      · simp [AInt_def, BInt_def, CInt_def]
      · lift k to ℕ using (by omega); have hk1 : 1 ≤ k := by omega
        rw [AInt_ofNat 1 k le_rfl, BInt_ofNat 1 k le_rfl,
          show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, CInt_ofNat 1 (k + 1) le_rfl (by omega),
          A_one_of_pos hk1, B_one_of_pos hk1, C_of_lt (by omega)]; exact ⟨rfl, rfl⟩
    · have hA := AInt_recurrence (n := (n : ℤ)) (by omega) k
      have hB := BInt_recurrence (n := (n : ℤ)) (by omega) k
      have hC := CInt_recurrence (n := (n : ℤ)) (by omega) (k + 1)
      have h1k := ih (n - 1) (by omega) k; have h1km := ih (n - 1) (by omega) (k - 1)
      have h2k := ih (n - 2) (by omega) k; have h2km := ih (n - 2) (by omega) (k - 1)
      rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
        show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega] at hA hB hC
      rw [show (k + 1) - 1 = k by ring] at hC; rw [show k - 1 + 1 = k by ring] at h1km h2km
      omega

/-- **Proposition** (`main.tex:363-368`): for `1 ≤ n` and `k : ℕ` (generalizing `0 ≤ k ≤ n - 1`),
$A(n, k) = B(n, k) = C(n, k + 1)$. -/
theorem prop_A_eq_B_eq_C {n k : ℕ} (hn : 1 ≤ n) :
    A n k = B n k ∧ B n k = C n (k + 1) := by
  have h := AInt_eq_BInt_eq_CInt n (k : ℤ)
  rw [AInt_ofNat n k hn, BInt_ofNat n k hn, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega,
    CInt_ofNat n (k + 1) hn (by omega)] at h; exact ⟨by omega, by omega⟩

/-- Equidistribution of `rep` and `evenCount` counts on $\mathcal{H}_n$: `A(n, k) = B(n, k)`. -/
theorem A_eq_B (n k : ℕ) : A n k = B n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := (AInt_eq_BInt_eq_CInt n (k : ℤ)).1
    rw [AInt_ofNat n k hn, BInt_ofNat n k hn] at h; omega

private theorem parts_card_le_perimeter {n : ℕ} {lam : SizedPartition} (hlam : lam ∈ H n) :
    lam.2.parts.card ≤ n := by
  have hper := perimeter_def lam.2 ▸ (mem_H_iff_pos.mp hlam).2
  have hlp := Nat.Partition.largestPart_pos (mem_H_iff_pos.mp hlam).1 lam.2; omega

private theorem sum_pow_eq_sum_card {R : Type*} [CommSemiring R] (n : ℕ)
    (f : SizedPartition → ℕ) (hf : ∀ lam ∈ H n, f lam ≤ n) (t : R) :
    ∑ lam ∈ H n, t ^ f lam =
      ∑ k ∈ Finset.range (n + 1), (#{lam ∈ H n | f lam = k} : R) * t ^ k := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun lam hlam ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hf lam hlam)))]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_congr rfl (fun lam hlam ↦ by rw [(Finset.mem_filter.mp hlam).2]),
      Finset.sum_const, nsmul_eq_mul]

private theorem sum_zero_pow_eq_card {n : ℕ} (f : SizedPartition → ℕ) (P : SizedPartition → Prop)
    [DecidablePred P] (hiff : ∀ lam, f lam = 0 ↔ P lam) :
    ∑ lam ∈ H n, (0 : ℕ) ^ f lam = #{lam ∈ H n | P lam} := by
  rw [Finset.card_filter]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rcases Nat.eq_zero_or_pos (f lam) with hz | hpos
  · simp [hz, (hiff lam).mp hz]
  · simp [Nat.zero_pow hpos, show ¬ P lam by rw [← hiff lam]; omega]

/-- **Theorem `th:multi_even`** (`main.tex:181-186`), recurrence-based proof over `CommSemiring`
(generalizing `1 ≤ n` to all `n : ℕ` since `H 0 = ∅`). -/
theorem th_multi_even_recurrence {R : Type*} [CommSemiring R] (n : ℕ) (t : R) :
    ∑ lam ∈ H n, t ^ rep lam.2 = ∑ lam ∈ H n, t ^ evenCount lam.2 := by
  rw [sum_pow_eq_sum_card n (rep ·.2) (fun lam h ↦ by
        have := rep_add_numDistinctParts lam.2; have := parts_card_le_perimeter h; omega) t,
    sum_pow_eq_sum_card n (evenCount ·.2) (fun lam h ↦ by
      rw [evenCount_def]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (parts_card_le_perimeter h)) t]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← A_def, ← B_def, A_eq_B n k]

/-- Polynomial version of Theorem `th:multi_even` (`main.tex:181-186`) in `R[X]`. -/
theorem th_multi_even_poly_recurrence {R : Type*} [CommSemiring R] (n : ℕ) :
    ∑ lam ∈ H n, (Polynomial.X : R[X]) ^ rep lam.2 =
      ∑ lam ∈ H n, (Polynomial.X : R[X]) ^ evenCount lam.2 :=
  th_multi_even_recurrence n Polynomial.X

/-- **Straub's Theorem `thm:stra`** (`main.tex:158-161`): there are as many partitions in
$\mathcal{H}_n$ with odd parts as with distinct parts, obtained by setting `t = 0` in
`th_multi_even_recurrence`. -/
theorem thm_straub (n : ℕ) :
    #{lam ∈ H n | lam.2 ∈ Nat.Partition.odds lam.1} =
      #{lam ∈ H n | lam.2 ∈ Nat.Partition.distincts lam.1} := by
  have h0 := th_multi_even_recurrence n (0 : ℕ)
  rw [sum_zero_pow_eq_card _ _ (fun _ ↦ rep_eq_zero_iff_mem_distincts),
    sum_zero_pow_eq_card _ _ (fun _ ↦ evenCount_eq_zero_iff_mem_odds)] at h0
  exact h0.symm

end Papers.arxiv_2204_02879
