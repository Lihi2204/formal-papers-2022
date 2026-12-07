module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenwei Huang, Yiao Ju, T. Karthick,
   "Coloring ($P_5$, kite)-free graphs", arXiv:2204.08631 (v1), https://arxiv.org/abs/2204.08631v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08631.OmegaPlusTwo
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Maximal $C_5$ Blowup Partition and Properties (1)–(15)

Maximal `C_5`-blowup `(A, B, D)` setup from Section 2.2 (Proof of Lemma 3) of
`arXiv:2204.08631v1`, properties `(1)`–`(15)`, the `D = ∅` `5`-coloring reduction, and the
`[B_i, B_{i+2}]` anticomplete `7`-coloring reduction.

## Main declarations

- `Papers.arxiv_2204_08631.C5Blowup`, `exists_maximal_c5Blowup_with_v`, `exists_maximal_c5Blowup`
- `Papers.arxiv_2204_08631.C5Blowup.part_mem` (`(1)`), properties `(2)`–`(15)`
- `Papers.arxiv_2204_08631.C5Blowup.colorable_seven_of_D_empty`,
  `Papers.arxiv_2204_08631.C5Blowup.colorable_seven_of_B_anticomplete`

## Source correspondence

- `main.tex`, Section 2.2 (pp. 7–8).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08631

open SimpleGraph

section C5BlowupPartition

variable {V : Type*}

/-- A maximal `C_5` blowup `A = ⋃ i, A i` in `G` with base witnesses `v i ∈ A i`, complete
adjacencies between consecutive parts `A i` and `A (i + 1)`, anticomplete non-adjacencies
between `A i` and `A (i + 2)`, and maximality of `⋃ i, A i` among all such `5`-tuples. -/
structure C5Blowup (G : SimpleGraph V) where
  /-- The five independent blowup parts `A_0, ..., A_4`. -/
  A : Fin 5 → Set V
  /-- Base witness vertex `v_i ∈ A_i` for each `i : Fin 5`. -/
  v : Fin 5 → V
  v_mem : ∀ i : Fin 5, v i ∈ A i
  disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j)
  complete_adj : ∀ i : Fin 5, ∀ a ∈ A i, ∀ b ∈ A (i + 1), G.Adj a b
  anticomplete_nonadj : ∀ i : Fin 5, ∀ a ∈ A i, ∀ b ∈ A (i + 2), ¬ G.Adj a b
  max_blowup : ∀ i : Fin 5, ∀ x : V, x ∉ (⋃ j, A j) →
    ¬ ((∀ a ∈ A (i - 1), G.Adj x a) ∧ (∀ a ∈ A (i + 1), G.Adj x a) ∧
       (∀ a ∈ A i, ¬ G.Adj x a) ∧ (∀ a ∈ A (i + 2), ¬ G.Adj x a) ∧
       (∀ a ∈ A (i - 2), ¬ G.Adj x a))

namespace C5Blowup

variable {G : SimpleGraph V}

/-- `A i` is complete to `A (i - 1)`. -/
theorem complete_sub {P : C5Blowup G} (i : Fin 5) {a b : V}
    (ha : a ∈ P.A i) (hb : b ∈ P.A (i - 1)) : G.Adj a b :=
  (P.complete_adj (i - 1) b hb a (by rw [sub_add_cancel]; exact ha)).symm

/-- `A i` is anticomplete to `A (i - 2)`. -/
theorem anticomplete_sub2 {P : C5Blowup G} (i : Fin 5) {a b : V}
    (ha : a ∈ P.A i) (hb : b ∈ P.A (i - 2)) : ¬ G.Adj a b := fun h ↦
  P.anticomplete_nonadj (i - 2) b hb a (by rw [sub_add_cancel]; exact ha) h.symm

/-- Total union `A = ⋃ i, P.A i`. -/
@[expose] def ASet (P : C5Blowup G) : Set V := ⋃ i : Fin 5, P.A i

/-- `B_i`: vertices outside `A` adjacent to some vertex in each of `A_i, A_{i-2}, A_{i+2}` and
anticomplete to `A_{i-1} ∪ A_{i+1}`. -/
@[expose] def B (P : C5Blowup G) (i : Fin 5) : Set V :=
  {u : V | u ∉ P.ASet ∧ (∃ a ∈ P.A i, G.Adj u a) ∧ (∃ a ∈ P.A (i - 2), G.Adj u a) ∧
    (∃ a ∈ P.A (i + 2), G.Adj u a) ∧
    (∀ a ∈ P.A (i - 1), ¬ G.Adj u a) ∧ (∀ a ∈ P.A (i + 1), ¬ G.Adj u a)}

/-- Total union `B = ⋃ i, P.B i`. -/
@[expose] def BSet (P : C5Blowup G) : Set V := ⋃ i : Fin 5, P.B i

/-- `D`: vertices outside `A` adjacent to at least one vertex in `A_i` for every `i : Fin 5`. -/
@[expose] def D (P : C5Blowup G) : Set V :=
  {u : V | u ∉ P.ASet ∧ ∀ i : Fin 5, ∃ a ∈ P.A i, G.Adj u a}

/-- Every `P.B i` is disjoint from `P.ASet` and from `P.D`. -/
theorem B_disj_A (P : C5Blowup G) (i : Fin 5) : Disjoint (P.B i) P.ASet :=
  Set.disjoint_left.mpr fun _ hu ↦ hu.1

theorem B_disj_D (P : C5Blowup G) (i : Fin 5) : Disjoint (P.B i) P.D :=
  Set.disjoint_left.mpr fun _ huB huD ↦ let ⟨a, ha, hadj⟩ := huD.2 (i + 1); huB.2.2.2.2.2 a ha hadj

theorem B_disj_B (P : C5Blowup G) {i j : Fin 5} (hij : i ≠ j) : Disjoint (P.B i) (P.B j) := by
  refine Set.disjoint_left.mpr fun u hi hj ↦ ?_
  have h1 : j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases h1 with rfl | rfl | rfl | rfl | rfl
  · exact hij rfl
  · obtain ⟨a, ha, hadj⟩ := hj.2.1; exact hi.2.2.2.2.2 a ha hadj
  · obtain ⟨a, ha, hadj⟩ := hj.2.1; exact hi.2.2.2.2.1 a ha hadj
  · obtain ⟨a, ha, hadj⟩ := hi.2.2.1
    exact hj.2.2.2.2.2 a (by rwa [show (i + 2) + 1 = i - 2 by fin_cases i <;> decide]) hadj
  · obtain ⟨a, ha, hadj⟩ := hi.2.2.2.1
    exact hj.2.2.2.2.1 a (by rwa [show (i - 2) - 1 = i + 2 by fin_cases i <;> decide]) hadj

theorem D_disj_A (P : C5Blowup G) : Disjoint P.D P.ASet :=
  Set.disjoint_left.mpr fun _ hu ↦ hu.1

/-- Base witness `P.v i` lies in `P.A i` and forms an induced `C_5` on `Fin 5`. -/
@[expose] def baseC5 (P : C5Blowup G) : cycleGraph 5 ↪g G :=
  cycleGraphFiveEmbedding
    (P.complete_adj 0 _ (P.v_mem 0) _ (P.v_mem 1)) (P.complete_adj 1 _ (P.v_mem 1) _ (P.v_mem 2))
    (P.complete_adj 2 _ (P.v_mem 2) _ (P.v_mem 3)) (P.complete_adj 3 _ (P.v_mem 3) _ (P.v_mem 4))
    (P.complete_adj 4 _ (P.v_mem 4) _ (P.v_mem 0))
    (P.anticomplete_nonadj 0 _ (P.v_mem 0) _ (P.v_mem 2))
    (P.anticomplete_sub2 0 (P.v_mem 0) (P.v_mem 3))
    (P.anticomplete_nonadj 1 _ (P.v_mem 1) _ (P.v_mem 3))
    (P.anticomplete_sub2 1 (P.v_mem 1) (P.v_mem 4))
    (P.anticomplete_nonadj 2 _ (P.v_mem 2) _ (P.v_mem 4))

@[simp]
theorem baseC5_apply (P : C5Blowup G) (i : Fin 5) : P.baseC5 i = P.v i := by
  fin_cases i <;> rfl

/-- Any finite graph containing an induced `C_5` admits a maximal `C_5` blowup `C5Blowup G`
with `P.v = f`. -/
theorem exists_maximal_c5Blowup_with_v [Finite V] {G : SimpleGraph V}
    (f : cycleGraph 5 ↪g G) : ∃ P : C5Blowup G, P.v = f := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let Valid : (Fin 5 → Finset V) → Prop := fun S ↦
    (∀ i, f i ∈ S i) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (∀ i, ∀ a ∈ S i, ∀ b ∈ S (i + 1), G.Adj a b) ∧
    (∀ i, ∀ a ∈ S i, ∀ b ∈ S (i + 2), ¬ G.Adj a b)
  let T : Finset (Fin 5 → Finset V) := Finset.univ.filter Valid
  have hTne : T.Nonempty := by
    refine ⟨fun i ↦ {f i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i ↦ Finset.mem_singleton_self _, fun i j hij ↦ ?_,
      fun i a ha b hb ↦ ?_, fun i a ha b hb ↦ ?_⟩⟩
    · simp only [Finset.disjoint_singleton]; exact f.injective.ne hij
    · rw [Finset.mem_singleton] at ha hb; subst ha hb
      exact f.map_adj_iff.mpr (by fin_cases i <;> decide)
    · rw [Finset.mem_singleton] at ha hb; subst ha hb
      exact fun hadj ↦ absurd (f.map_adj_iff.mp hadj) (by fin_cases i <;> decide)
  obtain ⟨S, hST, hSmax⟩ := Finset.exists_max_image T (fun S ↦ ∑ i : Fin 5, (S i).card) hTne
  have hSv : Valid S := (Finset.mem_filter.mp hST).2
  refine ⟨{
    A := fun i ↦ (S i : Set V), v := f, v_mem := fun i ↦ hSv.1 i
    disj := fun i j hij ↦ Finset.disjoint_coe.mpr (hSv.2.1 i j hij)
    complete_adj := fun i a ha b hb ↦ hSv.2.2.1 i a ha b hb
    anticomplete_nonadj := fun i a ha b hb ↦ hSv.2.2.2 i a ha b hb
    max_blowup := fun i x hx ⟨hadjm, hadjp, _, hna2, hnam2⟩ ↦ ?_ }, rfl⟩
  let S' : Fin 5 → Finset V := fun j ↦ if j = i then insert x (S i) else S j
  have hxS : ∀ j : Fin 5, x ∉ S j := fun j hj ↦ hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have S'_eq : ∀ j, (S' j = insert x (S i) ∧ j = i) ∨ (S' j = S j ∧ j ≠ i) := fun j ↦ by
    dsimp only [S']; by_cases h : j = i
    · left; exact ⟨by simp [h], h⟩
    · right; exact ⟨by simp [h], h⟩
  have mem_S' : ∀ {k u}, u ∈ S' k → (k = i ∧ u = x) ∨ u ∈ S k := fun {k u} hu ↦ by
    rcases S'_eq k with ⟨hk, hki⟩ | ⟨hk, _⟩
    · rw [hk] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact .inl ⟨hki, rfl⟩
      · exact .inr (hki ▸ hu)
    · rw [hk] at hu; exact .inr hu
  have hS'v : Valid S' := by
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_, fun j a ha b hb ↦ ?_, fun j a ha b hb ↦ ?_⟩
    · rcases S'_eq j with ⟨hj, hji⟩ | ⟨hj, _⟩
      · rw [hj, hji]; exact Finset.mem_insert_of_mem (hSv.1 i)
      · rw [hj]; exact hSv.1 j
    · rcases S'_eq j with ⟨hj, hji⟩ | ⟨hj, _⟩ <;> rcases S'_eq k with ⟨hk, hki⟩ | ⟨hk, _⟩
      · exact absurd (hji.trans hki.symm) hjk
      · rw [hj, hk]; exact Finset.disjoint_insert_left.mpr ⟨hxS k, hSv.2.1 i k (hji ▸ hjk)⟩
      · rw [hj, hk]; exact Finset.disjoint_insert_right.mpr ⟨hxS j, hSv.2.1 j i (hki ▸ hjk)⟩
      · rw [hj, hk]; exact hSv.2.1 j k hjk
    · rcases mem_S' ha with ⟨hja, rfl⟩ | ha <;> rcases mem_S' hb with ⟨hjb, rfl⟩ | hb
      · rw [hja] at hjb; exact absurd hjb (by fin_cases i <;> decide)
      · exact hadjp b (by rwa [← hja])
      · exact (hadjm a (by rwa [← eq_sub_of_add_eq hjb])).symm
      · exact hSv.2.2.1 j a ha b hb
    · rcases mem_S' ha with ⟨hja, rfl⟩ | ha <;> rcases mem_S' hb with ⟨hjb, rfl⟩ | hb
      · rw [hja] at hjb; exact absurd hjb (by fin_cases i <;> decide)
      · exact hna2 b (by rwa [← hja])
      · exact fun h ↦ hnam2 a (by rwa [← eq_sub_of_add_eq hjb]) h.symm
      · exact hSv.2.2.2 j a ha b hb
  have hle := hSmax S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'v⟩)
  have hcard : ∑ j : Fin 5, (S j).card < ∑ j : Fin 5, (S' j).card := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · dsimp only [S']; split_ifs with hj
      · subst hj; exact Finset.card_le_card (Finset.subset_insert _ _)
      · exact le_rfl
    · dsimp only [S']; simp only [↓reduceIte]; rw [Finset.card_insert_of_notMem (hxS i)]; omega
  omega

/-- Any finite graph containing an induced `C_5` admits a maximal `C_5` blowup `C5Blowup G`. -/
theorem exists_maximal_c5Blowup [Finite V] {G : SimpleGraph V}
    (f : cycleGraph 5 ↪g G) : Nonempty (C5Blowup G) :=
  let ⟨P, _⟩ := exists_maximal_c5Blowup_with_v f; ⟨P⟩

private lemma fin5_Y_dichotomy_bool :
    ∀ b0 b1 b2 b3 b4 : Bool,
      let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
      (f 0 || f 1 || f 2 || f 3 || f 4) = true →
      (!f 0 || !f 1 || !f 2 || !f 3 || !f 4) = true →
      (∀ i : Fin 5, !(f i && !f (i + 2) && !f (i - 2)) = true) →
      (∀ i : Fin 5, !(f (i - 1) && f (i + 1) && !f i && !f (i + 2) && !f (i - 2)) = true) →
      (∀ i : Fin 5, !(f (i - 1) && f i && f (i + 1) && f (i + 2) && !f (i - 2)) = true) →
      (∃ i : Fin 5, (f i && f (i - 2) && f (i + 2) && !f (i - 1) && !f (i + 1)) = true) := by
  decide

private lemma fin5_Y_dichotomy (f : Fin 5 → Bool)
    (h1 : ∃ i, f i = true) (h2 : ∃ i, f i = false)
    (h3 : ∀ i, f i = true → f (i + 2) = false → f (i - 2) = false → False)
    (h4 : ∀ i, f (i - 1) = true → f (i + 1) = true → f i = false →
      f (i + 2) = false → f (i - 2) = false → False)
    (h5 : ∀ i, f (i - 1) = true → f i = true → f (i + 1) = true → f (i + 2) = true →
      f (i - 2) = false → False) :
    ∃ i, f i = true ∧ f (i - 2) = true ∧ f (i + 2) = true ∧
      f (i - 1) = false ∧ f (i + 1) = false := by
  have hfg : ![f 0, f 1, f 2, f 3, f 4] = f := by ext i; fin_cases i <;> rfl
  have hb1 : (f 0 || f 1 || f 2 || f 3 || f 4) = true := by
    obtain ⟨i, hi⟩ := h1; fin_cases i <;> simp at hi ⊢ <;> simp [hi]
  have hb2 : (!f 0 || !f 1 || !f 2 || !f 3 || !f 4) = true := by
    obtain ⟨i, hi⟩ := h2; fin_cases i <;> simp at hi ⊢ <;> simp [hi]
  have hb3 : ∀ i : Fin 5, !(f i && !f (i + 2) && !f (i - 2)) = true := fun i ↦ by
    by_contra h
    have hf : f i = true ∧ f (i + 2) = false ∧ f (i - 2) = false := by
      revert h; cases f i <;> cases f (i + 2) <;> cases f (i - 2) <;> decide
    exact h3 i hf.1 hf.2.1 hf.2.2
  have hb4 : ∀ i : Fin 5, !(f (i - 1) && f (i + 1) && !f i && !f (i + 2) && !f (i - 2)) = true :=
    fun i ↦ by
      by_contra h
      have hf : f (i - 1) = true ∧ f (i + 1) = true ∧ f i = false ∧
          f (i + 2) = false ∧ f (i - 2) = false := by
        revert h; cases f (i - 1) <;> cases f (i + 1) <;> cases f i <;>
          cases f (i + 2) <;> cases f (i - 2) <;> decide
      exact h4 i hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  have hb5 : ∀ i : Fin 5, !(f (i - 1) && f i && f (i + 1) && f (i + 2) && !f (i - 2)) = true :=
    fun i ↦ by
      by_contra h
      have hf : f (i - 1) = true ∧ f i = true ∧ f (i + 1) = true ∧
          f (i + 2) = true ∧ f (i - 2) = false := by
        revert h; cases f (i - 1) <;> cases f i <;> cases f (i + 1) <;>
          cases f (i + 2) <;> cases f (i - 2) <;> decide
      exact h5 i hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  obtain ⟨i, hi⟩ := fin5_Y_dichotomy_bool (f 0) (f 1) (f 2) (f 3) (f 4)
    hb1 hb2 (by simpa [hfg] using hb3) (by simpa [hfg] using hb4) (by simpa [hfg] using hb5)
  rw [hfg] at hi; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
  exact ⟨i, hi.1.1.1.1, hi.1.1.1.2, hi.1.1.2, hi.1.2, hi.2⟩

/-- Property `(1)`: `V = A ∪ B ∪ D`. -/
theorem part_mem {P : C5Blowup G} (hG : IsReducedP5KiteFree G) (x : V) :
    x ∈ P.ASet ∨ x ∈ P.BSet ∨ x ∈ P.D := by
  classical
  by_cases hxA : x ∈ P.ASet
  · exact .inl hxA
  · by_cases hxD : x ∈ P.D
    · exact .inr (.inr hxD)
    · right; left
      let Y : Fin 5 → Bool := fun i ↦ decide (∃ a ∈ P.A i, G.Adj x a)
      have hY_ne : ∃ i : Fin 5, Y i = true := by
        obtain ⟨i, hi⟩ := c5_dominating hG.c5PlusK1 P.baseC5 x
        exact ⟨i, decide_eq_true ⟨P.v i, P.v_mem i, by rwa [baseC5_apply] at hi⟩⟩
      have hY_na : ∃ i : Fin 5, Y i = false := by
        by_contra! h
        apply hxD
        refine ⟨hxA, fun i ↦ of_decide_eq_true ?_⟩
        exact Bool.eq_true_of_not_eq_false (h i)
      have h_non : ∀ i : Fin 5, Y i = false → ∀ a ∈ P.A i, ¬ G.Adj x a := fun i hi a ha hadj ↦
        absurd hi (by simp [Y, show ∃ a ∈ P.A i, G.Adj x a from ⟨a, ha, hadj⟩])
      have h_no2k2 : ∀ i : Fin 5, Y i = true → Y (i + 2) = false → Y (i - 2) = false → False := by
        intro i hi h2 hm2
        obtain ⟨ai, hai, hadji⟩ := of_decide_eq_true hi
        have hb1 := P.v_mem (i + 2); have hb2 := P.v_mem (i - 2)
        have h23 : G.Adj (P.v (i + 2)) (P.v (i - 2)) := by
          have h := P.complete_adj (i + 2) (P.v (i + 2)) hb1 (P.v ((i + 2) + 1)) (P.v_mem _)
          rwa [show (i + 2) + 1 = i - 2 by fin_cases i <;> decide] at h
        exact hG.not_twoK2 hadji h23 (h_non _ h2 _ hb1) (h_non _ hm2 _ hb2)
          (P.anticomplete_nonadj i ai hai _ hb1) (P.anticomplete_sub2 i hai hb2)
      have h_nomax : ∀ i : Fin 5,
          Y (i - 1) = true → Y (i + 1) = true → Y i = false →
          Y (i + 2) = false → Y (i - 2) = false → False := by
        intro i _ hp1 hi h2 hm2
        have hcm1 : ∀ a ∈ P.A (i - 1), G.Adj x a := by
          intro a ha; by_contra hna
          obtain ⟨a', ha', hadj'⟩ := of_decide_eq_true hp1
          have hadj_a_m2 : G.Adj a (P.v (i - 2)) := by
            have h := P.complete_sub (i - 1) ha (P.v_mem ((i - 1) - 1))
            rwa [show (i - 1) - 1 = i - 2 by fin_cases i <;> decide] at h
          have hna_aa' : ¬ G.Adj a a' := P.anticomplete_nonadj (i - 1) a ha a'
            (by simpa [show (i - 1) + 2 = i + 1 by fin_cases i <;> decide] using ha')
          have hna_m2a' : ¬ G.Adj (P.v (i - 2)) a' := fun h ↦
            P.anticomplete_nonadj (i + 1) a' ha' (P.v (i - 2))
              (by simpa [show (i + 1) + 2 = i - 2 by fin_cases i <;> decide] using P.v_mem (i - 2))
              h.symm
          exact hG.not_twoK2 hadj_a_m2 hadj'
            (fun h ↦ hna h.symm) hna_aa' (fun h ↦ h_non _ hm2 _ (P.v_mem _) h.symm) hna_m2a'
        have hcp1 : ∀ a ∈ P.A (i + 1), G.Adj x a := by
          intro a ha; by_contra hna
          obtain ⟨a', ha', hadj'⟩ : ∃ b ∈ P.A (i - 1), G.Adj x b :=
            ⟨P.v (i - 1), P.v_mem _, hcm1 _ (P.v_mem _)⟩
          have hadj_a_2 : G.Adj a (P.v (i + 2)) := by
            have h := P.complete_adj (i + 1) a ha (P.v ((i + 1) + 1)) (P.v_mem _)
            rwa [show (i + 1) + 1 = i + 2 by fin_cases i <;> decide] at h
          have hna_aa' : ¬ G.Adj a a' := fun h ↦ P.anticomplete_nonadj (i - 1) a' ha' a
            (by simpa [show (i - 1) + 2 = i + 1 by fin_cases i <;> decide] using ha) h.symm
          have hna_2a' : ¬ G.Adj (P.v (i + 2)) a' := P.anticomplete_nonadj (i + 2) (P.v (i + 2))
            (P.v_mem _) a' (by simpa [show (i + 2) + 2 = i - 1 by fin_cases i <;> decide] using ha')
          exact hG.not_twoK2 hadj_a_2 hadj'
            (fun h ↦ hna h.symm) hna_aa' (fun h ↦ h_non _ h2 _ (P.v_mem _) h.symm) hna_2a'
        exact P.max_blowup i x hxA ⟨hcm1, hcp1, h_non _ hi, h_non _ h2, h_non _ hm2⟩
      have h_nok3 : ∀ i : Fin 5,
          Y (i - 1) = true → Y i = true → Y (i + 1) = true → Y (i + 2) = true →
          Y (i - 2) = false → False := by
        intro i _ hi hp1 _ hm2
        obtain ⟨ai, hai, hadji⟩ := of_decide_eq_true hi
        obtain ⟨ap1, hap1, hadjp1⟩ := of_decide_eq_true hp1
        exact hG.not_k3PlusP1 hadji hadjp1 (P.complete_adj i ai hai ap1 hap1)
          (h_non _ hm2 _ (P.v_mem _)) (fun h ↦ P.anticomplete_sub2 i hai (P.v_mem (i - 2)) h)
          (fun h ↦ P.anticomplete_nonadj (i + 1) ap1 hap1 (P.v (i - 2))
            (by rw [show (i + 1) + 2 = i - 2 by fin_cases i <;> decide]; exact P.v_mem _) h)
      obtain ⟨i, hi, hm2, h2, hm1, hp1⟩ :=
        fin5_Y_dichotomy Y hY_ne hY_na h_no2k2 h_nomax h_nok3
      exact Set.mem_iUnion.mpr ⟨i, hxA, of_decide_eq_true hi, of_decide_eq_true hm2,
        of_decide_eq_true h2, h_non _ hm1, h_non _ hp1⟩

/-- Property `(2)`: each `A_i` is an independent set. -/
theorem A_isIndepSet (P : C5Blowup G) (hG : IsReducedP5KiteFree G) (i : Fin 5) :
    G.IsIndepSet (P.A i) := by
  intro a ha a' ha' _ hadj
  have h23 : G.Adj (P.v (i + 2)) (P.v (i - 2)) := by
    have h := P.complete_adj (i + 2) (P.v (i + 2)) (P.v_mem _) (P.v ((i + 2) + 1)) (P.v_mem _)
    rwa [show (i + 2) + 1 = i - 2 by fin_cases i <;> decide] at h
  exact hG.not_twoK2 hadj h23
    (P.anticomplete_nonadj i a ha _ (P.v_mem _)) (P.anticomplete_sub2 i ha (P.v_mem _))
    (P.anticomplete_nonadj i a' ha' _ (P.v_mem _)) (P.anticomplete_sub2 i ha' (P.v_mem _))

private lemma opp_adj_contrad {P : C5Blowup G} (hG : IsReducedP5KiteFree G) {x a : V} {i : Fin 5}
    (hxa1 : ∃ a' ∈ P.A (i + 2), G.Adj x a') (hxa2 : ∃ a'' ∈ P.A (i - 2), G.Adj x a'')
    (ha : a ∈ P.A i) (hna : ¬ G.Adj x a) : False := by
  obtain ⟨a', ha', hxa'⟩ := hxa1; obtain ⟨a'', ha'', hxa''⟩ := hxa2
  have ha'a'' : G.Adj a' a'' := P.complete_adj (i + 2) a' ha' a''
    (by rw [show (i + 2) + 1 = i - 2 by fin_cases i <;> decide]; exact ha'')
  exact hG.not_k3PlusP1 hxa' hxa'' ha'a'' hna
    (fun h ↦ P.anticomplete_nonadj i a ha a' ha' h.symm)
    (fun h ↦ P.anticomplete_sub2 i ha ha'' h.symm)

/-- Property `(3)`: any vertex in `B_i ∪ D` is complete to `A_i`. -/
theorem B_complete_A_self (P : C5Blowup G) (hG : IsReducedP5KiteFree G) {i : Fin 5}
    {x : V} (hx : x ∈ P.B i) {a : V} (ha : a ∈ P.A i) : G.Adj x a := by
  by_contra hna
  exact opp_adj_contrad hG hx.2.2.2.1 hx.2.2.1 ha hna

theorem D_complete_A (P : C5Blowup G) (hG : IsReducedP5KiteFree G)
    {d : V} (hd : d ∈ P.D) {i : Fin 5} {a : V} (ha : a ∈ P.A i) : G.Adj d a := by
  by_contra hna
  exact opp_adj_contrad hG (hd.2 (i + 2)) (hd.2 (i - 2)) ha hna

/-- Property `(4)`: every `b ∈ B_i` is complete to `A_{i+2}` or
complete to `A_{i-2}`. -/
theorem B_complete_A_add_or_sub (P : C5Blowup G) (hG : IsReducedP5KiteFree G) {i : Fin 5}
    {b : V} (hb : b ∈ P.B i) :
    (∀ a ∈ P.A (i + 2), G.Adj b a) ∨ (∀ a ∈ P.A (i - 2), G.Adj b a) := by
  by_contra! h; obtain ⟨⟨a, ha, hnba⟩, ⟨a', ha', hnba'⟩⟩ := h
  have haa' : G.Adj a a' := P.complete_adj (i + 2) a ha a'
    (by rw [show (i + 2) + 1 = i - 2 by fin_cases i <;> decide]; exact ha')
  exact hG.not_twoK2 (P.B_complete_A_self hG hb (P.v_mem i)) haa' hnba hnba'
    (fun h' ↦ P.anticomplete_nonadj i (P.v i) (P.v_mem i) a ha h')
    (fun h' ↦ P.anticomplete_sub2 i (P.v_mem i) ha' h')

/-- Property `(5)`: `G[D]` is `K_4`-free (when `G` is `K_6`-free). -/
theorem D_cliqueFree_four (P : C5Blowup G) (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6) :
    (G.induce P.D).CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨t, hts, ht4⟩ := Finset.exists_subset_card_eq (by rw [hs.2] : 4 ≤ s.card)
  rcases Finset.card_eq_four.mp ht4 with ⟨d₀, d₁, d₂, d₃, h01, h02, h03, h12, h13, h23, ht_eq⟩
  have e : ∀ a b : ↑P.D, a ∈ t → b ∈ t → a ≠ b → G.Adj a.1 b.1 :=
    fun a b ha hb ↦ hs.1 (hts ha) (hts hb)
  have m0 : d₀ ∈ t := by simp [ht_eq]
  have m1 : d₁ ∈ t := by simp [ht_eq]
  have m2 : d₂ ∈ t := by simp [ht_eq]
  have m3 : d₃ ∈ t := by simp [ht_eq]
  exact CliqueFree.not_six hK6 (e _ _ m0 m1 h01) (e _ _ m0 m2 h02) (e _ _ m0 m3 h03)
    (P.D_complete_A hG d₀.2 (P.v_mem 0)) (P.D_complete_A hG d₀.2 (P.v_mem 1))
    (e _ _ m1 m2 h12) (e _ _ m1 m3 h13)
    (P.D_complete_A hG d₁.2 (P.v_mem 0)) (P.D_complete_A hG d₁.2 (P.v_mem 1))
    (e _ _ m2 m3 h23) (P.D_complete_A hG d₂.2 (P.v_mem 0)) (P.D_complete_A hG d₂.2 (P.v_mem 1))
    (P.D_complete_A hG d₃.2 (P.v_mem 0)) (P.D_complete_A hG d₃.2 (P.v_mem 1))
    (P.complete_adj 0 _ (P.v_mem 0) _ (P.v_mem 1))

/-- Property `(6)`: each `B_i` is a stable set. -/
theorem B_isIndepSet (P : C5Blowup G) (hG : IsReducedP5KiteFree G) (i : Fin 5) :
    G.IsIndepSet (P.B i) := by
  intro b hb b' hb' _ hbb'
  rcases P.B_complete_A_add_or_sub hG hb with hcomp | hcomp
  · obtain ⟨a, ha, hb'a⟩ := hb'.2.2.2.1
    have hstep : (i + 2) + 2 = i - 1 := by fin_cases i <;> decide
    exact hG.not_k3PlusP1 hbb' (hcomp a ha) hb'a
      (fun h ↦ hb.2.2.2.2.1 (P.v (i - 1)) (P.v_mem _) h)
      (fun h ↦ hb'.2.2.2.2.1 (P.v (i - 1)) (P.v_mem _) h)
      (P.anticomplete_nonadj (i + 2) a ha (P.v (i - 1)) (by rw [hstep]; exact P.v_mem _))
  · obtain ⟨a, ha, hb'a⟩ := hb'.2.2.1
    have hstep : (i + 1) + 2 = i - 2 := by fin_cases i <;> decide
    exact hG.not_k3PlusP1 hbb' (hcomp a ha) hb'a
      (fun h ↦ hb.2.2.2.2.2 (P.v (i + 1)) (P.v_mem _) h)
      (fun h ↦ hb'.2.2.2.2.2 (P.v (i + 1)) (P.v_mem _) h)
      (fun h ↦ P.anticomplete_nonadj (i + 1) (P.v (i + 1)) (P.v_mem _) a
        (by rw [hstep]; exact ha) h.symm)

/-- Property `(7)`: `A_{i-1} ∪ A_{i+1} ∪ B_i` is a stable set. -/
theorem A_union_B_isIndepSet (P : C5Blowup G) (hG : IsReducedP5KiteFree G) (i : Fin 5) :
    G.IsIndepSet (P.A (i - 1) ∪ P.A (i + 1) ∪ P.B i) := by
  intro x hx y hy hne hadj
  rcases hx with (hx1 | hx2) | hx3 <;> rcases hy with (hy1 | hy2) | hy3
  · exact P.A_isIndepSet hG (i - 1) hx1 hy1 hne hadj
  · exact P.anticomplete_nonadj (i - 1) x hx1 y (by
      rw [show (i - 1) + 2 = i + 1 by fin_cases i <;> decide]; exact hy2) hadj
  · exact hy3.2.2.2.2.1 x hx1 hadj.symm
  · exact P.anticomplete_nonadj (i - 1) y hy1 x (by
      rw [show (i - 1) + 2 = i + 1 by fin_cases i <;> decide]; exact hx2) hadj.symm
  · exact P.A_isIndepSet hG (i + 1) hx2 hy2 hne hadj
  · exact hy3.2.2.2.2.2 x hx2 hadj.symm
  · exact hx3.2.2.2.2.1 y hy1 hadj
  · exact hx3.2.2.2.2.2 y hy2 hadj
  · exact P.B_isIndepSet hG i hx3 hy3 hne hadj

/-- Property `(8)`: `B_i` is complete to `B_{i+1} ∪ B_{i-1}`. -/
theorem B_complete_B_succ (P : C5Blowup G) (hG : IsReducedP5KiteFree G) (i : Fin 5)
    {b b' : V} (hb : b ∈ P.B i) (hb' : b' ∈ P.B (i + 1)) : G.Adj b b' := by
  by_contra hna
  obtain ⟨a, ha, hba⟩ := hb.2.2.2.1
  obtain ⟨a', ha', hb'a'⟩ := hb'.2.2.1
  have ha'm : a' ∈ P.A (i - 1) := by
    rw [show i - 1 = (i + 1) - 2 by fin_cases i <;> decide]; exact ha'
  have hna_aa' : ¬ G.Adj a a' := P.anticomplete_nonadj (i + 2) a ha a'
    (by rw [show (i + 2) + 2 = i - 1 by fin_cases i <;> decide]; exact ha'm)
  have hnab'a : ¬ G.Adj b' a := hb'.2.2.2.2.2 a
    (by rw [show (i + 1) + 1 = i + 2 by fin_cases i <;> decide]; exact ha)
  exact hG.not_twoK2 hba hb'a' hna (hb.2.2.2.2.1 a' ha'm) (fun h ↦ hnab'a h.symm) hna_aa'

theorem B_complete_B_pred (P : C5Blowup G) (hG : IsReducedP5KiteFree G) (i : Fin 5)
    {b b' : V} (hb : b ∈ P.B i) (hb' : b' ∈ P.B (i - 1)) : G.Adj b b' :=
  (P.B_complete_B_succ hG (i - 1) hb' (by simpa using hb)).symm

/-- Property `(9)`: any vertex `b ∈ B_i` is complete to `D` or complete
to `A_{i+2} ∪ A_{i-2}`. -/
theorem B_complete_D_or_A_opp (P : C5Blowup G) (hG : IsReducedP5KiteFree G) {i : Fin 5}
    {b : V} (hb : b ∈ P.B i) :
    (∀ d ∈ P.D, G.Adj b d) ∨
    ((∀ a ∈ P.A (i + 2), G.Adj b a) ∧ (∀ a ∈ P.A (i - 2), G.Adj b a)) := by
  by_contra! h
  obtain ⟨⟨d, hd, hnbd⟩, hA⟩ := h
  have hmiss : ∃ (k : Fin 5) (a : V), (k = i + 2 ∨ k = i - 2) ∧ a ∈ P.A k ∧ ¬ G.Adj b a := by
    by_cases h1 : ∀ a ∈ P.A (i + 2), G.Adj b a
    · obtain ⟨a, ha, hna⟩ := hA h1; exact ⟨i - 2, a, .inr rfl, ha, hna⟩
    · push Not at h1; obtain ⟨a, ha, hna⟩ := h1; exact ⟨i + 2, a, .inl rfl, ha, hna⟩
  obtain ⟨k, a, hk, ha, hnba⟩ := hmiss
  rcases hk with rfl | rfl
  · have hav : G.Adj a (P.v (i + 1)) := (P.complete_adj (i + 1) _ (P.v_mem _) a
      (by rw [show (i + 1) + 1 = i + 2 by fin_cases i <;> decide]; exact ha)).symm
    exact hG.not_k3PlusP1 (P.D_complete_A hG hd ha) (P.D_complete_A hG hd (P.v_mem _)) hav
      (fun h ↦ hnbd h.symm) (fun h ↦ hnba h.symm)
      (fun h ↦ hb.2.2.2.2.2 (P.v (i + 1)) (P.v_mem _) h.symm)
  · have hav : G.Adj a (P.v (i - 1)) := by
      have h := P.complete_adj (i - 2) a ha (P.v ((i - 2) + 1)) (P.v_mem _)
      rwa [show (i - 2) + 1 = i - 1 by fin_cases i <;> decide] at h
    exact hG.not_k3PlusP1 (P.D_complete_A hG hd ha) (P.D_complete_A hG hd (P.v_mem _)) hav
      (fun h ↦ hnbd h.symm) (fun h ↦ hnba h.symm)
      (fun h ↦ hb.2.2.2.2.1 (P.v (i - 1)) (P.v_mem _) h.symm)

/-- Property `(10)`: for any `b ∈ B_i`, `D \ N(b)` is a stable set. -/
theorem D_sdiff_N_isIndepSet (P : C5Blowup G) (hG : IsReducedP5KiteFree G) {i : Fin 5}
    {b : V} (hb : b ∈ P.B i) :
    G.IsIndepSet (P.D \ G.neighborSet b) := by
  rintro d₁ ⟨hd₁, hnb₁⟩ d₂ ⟨hd₂, hnb₂⟩ _ hd₁₂
  exact hG.not_k3PlusP1 hd₁₂
    (P.D_complete_A hG hd₁ (P.v_mem (i + 1))) (P.D_complete_A hG hd₂ (P.v_mem (i + 1)))
    (fun h ↦ hnb₁ h.symm) (fun h ↦ hnb₂ h.symm)
    (fun h ↦ hb.2.2.2.2.2 (P.v (i + 1)) (P.v_mem _) h.symm)

/-- Property `(11)`: if `{d₀, d₁, d₂} ⊆ D` induces a triangle in `G[D]`,
then every `b ∈ B_i` is adjacent to exactly two of `d₀, d₁, d₂`, and `B_i` is complete to
`A_{i+2} ∪ A_{i-2}`. -/
theorem B_adj_two_of_triangle_in_D (P : C5Blowup G) (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) {d₀ d₁ d₂ : V}
    (hd₀ : d₀ ∈ P.D) (hd₁ : d₁ ∈ P.D) (hd₂ : d₂ ∈ P.D)
    (h01 : G.Adj d₀ d₁) (h02 : G.Adj d₀ d₂) (h12 : G.Adj d₁ d₂)
    {i : Fin 5} {b : V} (hb : b ∈ P.B i) :
    ((¬ G.Adj b d₀ ∧ G.Adj b d₁ ∧ G.Adj b d₂) ∨
     (G.Adj b d₀ ∧ ¬ G.Adj b d₁ ∧ G.Adj b d₂) ∨
     (G.Adj b d₀ ∧ G.Adj b d₁ ∧ ¬ G.Adj b d₂)) ∧
    ((∀ a ∈ P.A (i + 2), G.Adj b a) ∧ (∀ a ∈ P.A (i - 2), G.Adj b a)) := by
  have hind := P.D_sdiff_N_isIndepSet hG hb
  have hnot_all : ¬ (G.Adj b d₀ ∧ G.Adj b d₁ ∧ G.Adj b d₂) := by
    rintro ⟨hb0, hb1, hb2⟩
    obtain ⟨a, ha, hba⟩ := hb.2.2.2.1; obtain ⟨a', ha', hba'⟩ := hb.2.2.1
    have haa' : G.Adj a a' := P.complete_adj (i + 2) a ha a'
      (by rw [show (i + 2) + 1 = i - 2 by fin_cases i <;> decide]; exact ha')
    exact CliqueFree.not_six hK6 hb0 hb1 hb2 hba hba' h01 h02
      (P.D_complete_A hG hd₀ ha) (P.D_complete_A hG hd₀ ha') h12
      (P.D_complete_A hG hd₁ ha) (P.D_complete_A hG hd₁ ha')
      (P.D_complete_A hG hd₂ ha) (P.D_complete_A hG hd₂ ha') haa'
  have h_n01 : ¬ (¬ G.Adj b d₀ ∧ ¬ G.Adj b d₁) := fun ⟨h0, h1⟩ ↦
    hind ⟨hd₀, h0⟩ ⟨hd₁, h1⟩ h01.ne h01
  have h_n02 : ¬ (¬ G.Adj b d₀ ∧ ¬ G.Adj b d₂) := fun ⟨h0, h2⟩ ↦
    hind ⟨hd₀, h0⟩ ⟨hd₂, h2⟩ h02.ne h02
  have h_n12 : ¬ (¬ G.Adj b d₁ ∧ ¬ G.Adj b d₂) := fun ⟨h1, h2⟩ ↦
    hind ⟨hd₁, h1⟩ ⟨hd₂, h2⟩ h12.ne h12
  refine ⟨by tauto, ?_⟩
  rcases P.B_complete_D_or_A_opp hG hb with hD | hA
  · exact absurd ⟨hD d₀ hd₀, hD d₁ hd₁, hD d₂ hd₂⟩ hnot_all
  · exact hA

/-- Property `(12)`: for any `b ∈ B_i`, `G[N(b) ∩ D]` is `K_3`-free,
and `G[B_i ∪ D]` is `K_4`-free. -/
theorem D_N_b_cliqueFree_three (P : C5Blowup G) (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) {i : Fin 5} {b : V} (hb : b ∈ P.B i) :
    (G.induce (P.D ∩ G.neighborSet b)).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq (by rw [hs.2] : 3 ≤ s.card)
  rcases Finset.card_eq_three.mp ht3 with ⟨d₀, d₁, d₂, h01, h02, h12, ht_eq⟩
  have e : ∀ a b : ↑(P.D ∩ G.neighborSet b), a ∈ t → b ∈ t → a ≠ b → G.Adj a.1 b.1 :=
    fun a b ha hb ↦ hs.1 (hts ha) (hts hb)
  have m0 : d₀ ∈ t := by simp [ht_eq]
  have m1 : d₁ ∈ t := by simp [ht_eq]
  have m2 : d₂ ∈ t := by simp [ht_eq]
  obtain ⟨htwo, _⟩ := P.B_adj_two_of_triangle_in_D hG hK6 d₀.2.1 d₁.2.1 d₂.2.1
    (e _ _ m0 m1 h01) (e _ _ m0 m2 h02) (e _ _ m1 m2 h12) hb
  rcases htwo with ⟨hn, _, _⟩ | ⟨_, hn, _⟩ | ⟨_, _, hn⟩
  · exact hn d₀.2.2
  · exact hn d₁.2.2
  · exact hn d₂.2.2

theorem D_B_union_cliqueFree_four (P : C5Blowup G) (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (i : Fin 5) :
    (G.induce (P.B i ∪ P.D)).CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨t, hts, ht4⟩ := Finset.exists_subset_card_eq (by rw [hs.2] : 4 ≤ s.card)
  rcases Finset.card_eq_four.mp ht4 with ⟨x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, ht_eq⟩
  have e : ∀ a b : ↑(P.B i ∪ P.D), a ∈ t → b ∈ t → a ≠ b → G.Adj a.1 b.1 :=
    fun a b ha hb ↦ hs.1 (hts ha) (hts hb)
  have ht_sub : ∀ u ∈ ({x₀, x₁, x₂, x₃} : Finset _), u ∈ t := fun _ hu ↦ ht_eq ▸ hu
  have m0 := ht_sub x₀ (by simp); have m1 := ht_sub x₁ (by simp)
  have m2 := ht_sub x₂ (by simp); have m3 := ht_sub x₃ (by simp)
  have not_two_B : ∀ u v : ↑(P.B i ∪ P.D), u ∈ t → v ∈ t → u ≠ v →
      u.1 ∈ P.B i → v.1 ∈ P.B i → False := fun u v hu hv huv huB hvB ↦
    P.B_isIndepSet hG i huB hvB (Subtype.coe_ne_coe.mpr huv) (e u v hu hv huv)
  have tri_contrad : ∀ (b d₁ d₂ d₃ : ↑(P.B i ∪ P.D)),
      b ∈ t → d₁ ∈ t → d₂ ∈ t → d₃ ∈ t →
      b ≠ d₁ → b ≠ d₂ → b ≠ d₃ → d₁ ≠ d₂ → d₁ ≠ d₃ → d₂ ≠ d₃ →
      b.1 ∈ P.B i → d₁.1 ∈ P.D → d₂.1 ∈ P.D → d₃.1 ∈ P.D → False := by
    intro b d₁ d₂ d₃ hb h1 h2 h3 hb1 hb2 hb3 h12' h13' h23' hbB hd1 hd2 hd3
    obtain ⟨htwo, _⟩ := P.B_adj_two_of_triangle_in_D hG hK6 hd1 hd2 hd3
      (e d₁ d₂ h1 h2 h12') (e d₁ d₃ h1 h3 h13') (e d₂ d₃ h2 h3 h23') hbB
    rcases htwo with ⟨hn, _, _⟩ | ⟨_, hn, _⟩ | ⟨_, _, hn⟩
    · exact hn (e b d₁ hb h1 hb1)
    · exact hn (e b d₂ hb h2 hb2)
    · exact hn (e b d₃ hb h3 hb3)
  rcases x₀.2 with hx0B | hx0D
  · exact tri_contrad x₀ x₁ x₂ x₃ m0 m1 m2 m3 h01 h02 h03 h12 h13 h23 hx0B
      (x₁.2.resolve_left fun h ↦ not_two_B x₀ x₁ m0 m1 h01 hx0B h)
      (x₂.2.resolve_left fun h ↦ not_two_B x₀ x₂ m0 m2 h02 hx0B h)
      (x₃.2.resolve_left fun h ↦ not_two_B x₀ x₃ m0 m3 h03 hx0B h)
  · rcases x₁.2 with hx1B | hx1D
    · exact tri_contrad x₁ x₀ x₂ x₃ m1 m0 m2 m3 h01.symm h12 h13 h02 h03 h23 hx1B hx0D
        (x₂.2.resolve_left fun h ↦ not_two_B x₁ x₂ m1 m2 h12 hx1B h)
        (x₃.2.resolve_left fun h ↦ not_two_B x₁ x₃ m1 m3 h13 hx1B h)
    · rcases x₂.2 with hx2B | hx2D
      · exact tri_contrad x₂ x₀ x₁ x₃ m2 m0 m1 m3 h02.symm h12.symm h23 h01 h03 h13 hx2B
          hx0D hx1D (x₃.2.resolve_left fun h ↦ not_two_B x₂ x₃ m2 m3 h23 hx2B h)
      · rcases x₃.2 with hx3B | hx3D
        · exact tri_contrad x₃ x₀ x₁ x₂ m3 m0 m1 m2 h03.symm h13.symm h23.symm h01 h02 h12
            hx3B hx0D hx1D hx2D
        · exact CliqueFree.not_four (P.D_cliqueFree_four hG hK6)
            (show (G.induce P.D).Adj ⟨_, hx0D⟩ ⟨_, hx1D⟩ from e x₀ x₁ m0 m1 h01)
            (show (G.induce P.D).Adj ⟨_, hx0D⟩ ⟨_, hx2D⟩ from e x₀ x₂ m0 m2 h02)
            (show (G.induce P.D).Adj ⟨_, hx0D⟩ ⟨_, hx3D⟩ from e x₀ x₃ m0 m3 h03)
            (show (G.induce P.D).Adj ⟨_, hx1D⟩ ⟨_, hx2D⟩ from e x₁ x₂ m1 m2 h12)
            (show (G.induce P.D).Adj ⟨_, hx1D⟩ ⟨_, hx3D⟩ from e x₁ x₃ m1 m3 h13)
            (show (G.induce P.D).Adj ⟨_, hx2D⟩ ⟨_, hx3D⟩ from e x₂ x₃ m2 m3 h23)

private lemma fin_pair_nonconsec {n : ℕ} (hn : 7 ≤ n) {a b : Fin n}
    (hab1 : a.val + 1 < b.val) (habn : b.val + 1 < a.val + n) :
    have : NeZero n := ⟨by omega⟩
    a ≠ b ∧ b ≠ a + 1 ∧ a ≠ b + 1 := by
  have : NeZero n := ⟨by omega⟩
  have hv1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  refine ⟨fun h ↦ by omega, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg Fin.val h
    rw [Fin.val_add, hv1, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hv := congrArg Fin.val h; rw [Fin.val_add, hv1] at hv
    by_cases hlt : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hb_lt := b.isLt; have ha_lt := a.isLt
      rw [show b.val + 1 = n by omega, Nat.mod_self] at hv; omega

/-- Property `(13)`: if `B ≠ ∅`, then `G[D]` contains no antihole
`(cycleGraph n)ᶜ` with `n ≥ 7`. -/
theorem D_no_complCycle_ge_seven (P : C5Blowup G) (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (hbne : P.BSet.Nonempty) {n : ℕ} (hn : 7 ≤ n) :
    IsEmpty ((cycleGraph n)ᶜ ↪g G.induce P.D) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨b, hbB⟩ := hbne; obtain ⟨i, hb⟩ := Set.mem_iUnion.mp hbB
  have hind := P.D_sdiff_N_isIndepSet hG hb; have hcl_3 := P.D_N_b_cliqueFree_three hG hK6 hb
  have : NeZero n := ⟨by omega⟩
  let s : ℕ → Fin n := fun k ↦ ⟨k % n, Nat.mod_lt _ (by omega)⟩
  have hs_val : ∀ k < n, (s k).val = k := fun _ hk ↦ Nat.mod_eq_of_lt hk
  have hadj_sym : ∀ {a c : ℕ}, a < n → c < n →
      (a + 1 < c ∧ c + 1 < a + n) ∨ (c + 1 < a ∧ a + 1 < c + n) →
      G.Adj (f (s a)).1 (f (s c)).1 := by
    have hadj_tri : ∀ a c : Fin n, a.val + 1 < c.val → c.val + 1 < a.val + n →
        G.Adj (f a).1 (f c).1 := fun a c h1 h2 ↦ by
      have p := fin_pair_nonconsec hn h1 h2
      refine f.map_adj_iff.mpr ⟨p.1, fun h ↦ ?_⟩
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h' | h'
      · exact p.2.1 h'
      · exact p.2.2 h'
    rintro a c ha hc (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hadj_tri (s a) (s c) (by simpa [hs_val a ha, hs_val c hc] using h1)
        (by simpa [hs_val a ha, hs_val c hc] using h2)
    · exact (hadj_tri (s c) (s a) (by simpa [hs_val a ha, hs_val c hc] using h1)
        (by simpa [hs_val a ha, hs_val c hc] using h2)).symm
  have miss_adj : ∀ {a c : ℕ}, a < n → c < n →
      (a + 1 < c ∧ c + 1 < a + n) ∨ (c + 1 < a ∧ a + 1 < c + n) →
      ¬ G.Adj b (f (s a)).1 → G.Adj b (f (s c)).1 := by
    intro a c ha hc h hna; by_contra hnc
    have hne : s a ≠ s c := fun heq ↦ by
      have hv := congrArg Fin.val heq; rw [hs_val a ha, hs_val c hc] at hv; omega
    exact hind ⟨(f (s a)).2, hna⟩ ⟨(f (s c)).2, hnc⟩
      (Subtype.coe_ne_coe.mpr (f.injective.ne hne)) (hadj_sym ha hc h)
  have chk : ∀ a c e : ℕ, a < 7 → c < 7 → e < 7 → a + 1 < c → c + 1 < e → e + 1 < a + 7 →
      G.Adj b (f (s a)).1 → G.Adj b (f (s c)).1 → G.Adj b (f (s e)).1 → False :=
    fun a c e _ _ _ hac hce _ ba bc be ↦ CliqueFree.not_three hcl_3
      (show (G.induce (P.D ∩ G.neighborSet b)).Adj ⟨_, ⟨(f (s a)).2, ba⟩⟩ ⟨_, ⟨(f (s c)).2, bc⟩⟩
        from hadj_sym (by omega) (by omega) (.inl ⟨hac, by omega⟩))
      (show (G.induce (P.D ∩ G.neighborSet b)).Adj ⟨_, ⟨(f (s a)).2, ba⟩⟩ ⟨_, ⟨(f (s e)).2, be⟩⟩
        from hadj_sym (by omega) (by omega) (.inl ⟨by omega, by omega⟩))
      (show (G.induce (P.D ∩ G.neighborSet b)).Adj ⟨_, ⟨(f (s c)).2, bc⟩⟩ ⟨_, ⟨(f (s e)).2, be⟩⟩
        from hadj_sym (by omega) (by omega) (.inl ⟨hce, by omega⟩))
  have m : ∀ a c : ℕ, a < 7 → c < 7 →
      (a + 1 < c ∧ c + 1 < a + 7) ∨ (c + 1 < a ∧ a + 1 < c + 7) →
      ¬ G.Adj b (f (s a)).1 → G.Adj b (f (s c)).1 := fun a c _ _ h ↦
    miss_adj (by omega) (by omega) (h.imp (fun p ↦ ⟨p.1, by omega⟩) (fun p ↦ ⟨p.1, by omega⟩))
  by_cases h0 : G.Adj b (f (s 0)).1
  · by_cases h2 : G.Adj b (f (s 2)).1
    · by_cases h4 : G.Adj b (f (s 4)).1
      · exact chk 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h0 h2 h4
      · have h1 := m 4 1 (by decide) (by decide) (.inr ⟨by decide, by decide⟩) h4
        have h6 := m 4 6 (by decide) (by decide) (.inl ⟨by decide, by decide⟩) h4
        by_cases h3 : G.Adj b (f (s 3)).1
        · exact chk 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h1 h3 h6
        · exact chk 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h0 h2 (m 3 5 (by decide) (by decide) (.inl ⟨by decide, by decide⟩) h3)
    · by_cases h1 : G.Adj b (f (s 1)).1
      · exact chk 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1
          (m 2 4 (by decide) (by decide) (.inl ⟨by decide, by decide⟩) h2)
          (m 2 6 (by decide) (by decide) (.inl ⟨by decide, by decide⟩) h2)
      · exact chk 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0
          (m 1 3 (by decide) (by decide) (.inl ⟨by decide, by decide⟩) h1)
          (m 1 5 (by decide) (by decide) (.inl ⟨by decide, by decide⟩) h1)
  · by_cases h6 : G.Adj b (f (s 6)).1
    · exact chk 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (m 0 2 (by decide) (by decide) (.inl ⟨by decide, by decide⟩) h0)
        (m 0 4 (by decide) (by decide) (.inl ⟨by decide, by decide⟩) h0) h6
    · exact chk 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (m 6 1 (by decide) (by decide) (.inr ⟨by decide, by decide⟩) h6)
        (m 0 3 (by decide) (by decide) (.inl ⟨by decide, by decide⟩) h0)
        (m 0 5 (by decide) (by decide) (.inl ⟨by decide, by decide⟩) h0)

/-- Property `(14)`: if `b ∈ B_i` and `b' ∈ B_{i+2}` are adjacent,
then `{b, b'}` dominates `D`. -/
theorem B_adj_pair_dominates_D (P : C5Blowup G) (hG : IsReducedP5KiteFree G) {i : Fin 5}
    {b b' : V} (hb : b ∈ P.B i) (hb' : b' ∈ P.B (i + 2)) (hbb' : G.Adj b b')
    {d : V} (hd : d ∈ P.D) :
    G.Adj b d ∨ G.Adj b' d := by
  by_contra! hna
  have hnb'v : ¬ G.Adj b' (P.v (i + 1)) := hb'.2.2.2.2.1 _
    (by rw [show (i + 2) - 1 = i + 1 by fin_cases i <;> decide]; exact P.v_mem _)
  exact hG.not_twoK2 hbb' (P.D_complete_A hG hd (P.v_mem _)) hna.1
    (hb.2.2.2.2.2 _ (P.v_mem _)) hna.2 hnb'v

/-- Property `(15)`: if `X ⊆ A ∪ B` has `X ∩ B_i` anticomplete
to `X ∩ B_{i+2}` for some `i`, then `G[X]` is `4`-colorable; moreover if `X ∩ B_{i+1} = ∅`,
then `G[X]` is `3`-colorable. -/
theorem colorable_three_or_four_of_sub_AB (P : C5Blowup G) (hG : IsReducedP5KiteFree G)
    {X : Set V} (hX : X ⊆ P.ASet ∪ P.BSet) (i : Fin 5)
    (hanti : IsAntiCompleteBetween G (X ∩ P.B i) (X ∩ P.B (i + 2))) :
    (G.induce X).Colorable 4 ∧
      (Disjoint X (P.B (i + 1)) → (G.induce X).Colorable 3) := by
  let S0 : Set V := P.A (i + 1) ∪ (X ∩ (P.B i ∪ P.B (i + 2)))
  let S1 : Set V := P.A (i + 2) ∪ P.A (i - 1) ∪ P.B (i - 2)
  let S2 : Set V := P.A i ∪ P.A (i - 2) ∪ P.B (i - 1)
  let S3 : Set V := P.B (i + 1)
  have hS0 : G.IsIndepSet S0 := by
    rintro x (hxA | ⟨hxX, hxB⟩) y (hyA | ⟨hyX, hyB⟩) hne hadj
    · exact P.A_isIndepSet hG (i + 1) hxA hyA hne hadj
    · rcases hyB with hyBi | hyBp2
      · exact hyBi.2.2.2.2.2 x hxA hadj.symm
      · exact hyBp2.2.2.2.2.1 x
          (by rw [show (i + 2) - 1 = i + 1 by fin_cases i <;> decide]; exact hxA) hadj.symm
    · rcases hxB with hxBi | hxBp2
      · exact hxBi.2.2.2.2.2 y hyA hadj
      · exact hxBp2.2.2.2.2.1 y
          (by rw [show (i + 2) - 1 = i + 1 by fin_cases i <;> decide]; exact hyA) hadj
    · rcases hxB with hxBi | hxBp2 <;> rcases hyB with hyBi | hyBp2
      · exact P.B_isIndepSet hG i hxBi hyBi hne hadj
      · exact hanti ⟨hxX, hxBi⟩ ⟨hyX, hyBp2⟩ hadj
      · exact hanti ⟨hyX, hyBi⟩ ⟨hxX, hxBp2⟩ hadj.symm
      · exact P.B_isIndepSet hG (i + 2) hxBp2 hyBp2 hne hadj
  have hS1 : G.IsIndepSet S1 := by
    simpa [show (i - 2) - 1 = i + 2 by fin_cases i <;> decide,
      show (i - 2) + 1 = i - 1 by fin_cases i <;> decide] using P.A_union_B_isIndepSet hG (i - 2)
  have hS2 : G.IsIndepSet S2 := by
    simpa [show (i - 1) - 1 = i - 2 by fin_cases i <;> decide,
      show (i - 1) + 1 = i by fin_cases i <;> decide, Set.union_comm (P.A (i - 2)) (P.A i)] using
      P.A_union_B_isIndepSet hG (i - 1)
  have hS3 : G.IsIndepSet S3 := P.B_isIndepSet hG (i + 1)
  have hfin : ∀ a b : Fin 5, a = b ∨ a = b + 1 ∨ a = b + 2 ∨ a = b - 1 ∨ a = b - 2 := by decide
  have hcov_all : ∀ u ∈ X, u ∈ S0 ∨ u ∈ S1 ∨ u ∈ S2 ∨ u ∈ S3 := fun u huX ↦ by
    rcases hX huX with huA | huB
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huA
      rcases hfin j i with rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inl (.inl (.inl hj))))
      · exact .inl (.inl hj)
      · exact .inr (.inl (.inl (.inl hj)))
      · exact .inr (.inl (.inl (.inr hj)))
      · exact .inr (.inr (.inl (.inl (.inr hj))))
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huB
      rcases hfin j i with rfl | rfl | rfl | rfl | rfl
      · exact .inl (.inr ⟨huX, .inl hj⟩)
      · exact .inr (.inr (.inr hj))
      · exact .inl (.inr ⟨huX, .inr hj⟩)
      · exact .inr (.inr (.inl (.inr hj)))
      · exact .inr (.inl (.inr hj))
  refine ⟨colorable_induce_of_fin_partition ![S0, S1, S2, S3] (fun u hu ↦ ?_) (fun k ↦ ?_),
      fun hdisj ↦ colorable_induce_of_fin_partition ![S0, S1, S2] (fun u hu ↦ ?_) (fun k ↦ ?_)⟩
  · rcases hcov_all u hu with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · fin_cases k <;> assumption
  · rcases hcov_all u hu with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact absurd h (Set.disjoint_left.mp hdisj hu)
  · fin_cases k <;> assumption

/-- If `D = ∅`, then `G` is `5`-colorable (hence `7`-colorable). -/
theorem colorable_seven_of_D_empty (P : C5Blowup G) (hG : IsReducedP5KiteFree G)
    (hD : P.D = ∅) : G.Colorable 7 := by
  have h5 : G.Colorable 5 := by
    have hcov : ∀ u ∈ (Set.univ : Set V), ∃ i : Fin 5, u ∈ P.A (i + 1) ∪ P.B i := fun u _ ↦ by
      rcases P.part_mem hG u with huA | huB | huD
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huA; exact ⟨j - 1, .inl (by simpa using hj)⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huB; exact ⟨j, .inr hj⟩
      · rw [hD] at huD; exact huD.elim
    exact (colorable_induce_of_fin_partition (fun i ↦ P.A (i + 1) ∪ P.B i) hcov fun i ↦
      (P.A_union_B_isIndepSet hG i).mono (Set.union_subset (Set.subset_union_right.trans
        Set.subset_union_left) Set.subset_union_right)).of_hom G.induceUnivIso.symm.toHom
  exact h5.mono (by omega)

/-- If `[B_i, B_{i+2}]` is anticomplete for some `i`, then `G` is `7`-colorable. -/
theorem colorable_seven_of_B_anticomplete [Finite V] (P : C5Blowup G)
    (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    {i : Fin 5} (hanti : IsAntiCompleteBetween G (P.B i) (P.B (i + 2))) : G.Colorable 7 := by
  have hX_sub : P.ASet ∪ (P.BSet \ P.B (i + 1)) ⊆ P.ASet ∪ P.BSet :=
    Set.union_subset Set.subset_union_left (Set.sdiff_subset.trans Set.subset_union_right)
  have hdisj : Disjoint (P.ASet ∪ (P.BSet \ P.B (i + 1))) (P.B (i + 1)) :=
    Set.disjoint_union_left.mpr ⟨(P.B_disj_A (i + 1)).symm, Set.disjoint_left.mpr fun _ hx ↦ hx.2⟩
  have h3 := (P.colorable_three_or_four_of_sub_AB hG hX_sub i
    fun _ hx _ hy ↦ hanti hx.2 hy.2).2 hdisj
  have h4 : (G.induce (P.B (i + 1) ∪ P.D)).Colorable 4 :=
    colorable_four_of_twoK2Graph_free_of_cliqueFree_four
      (hG.twoK2.induce _) (P.D_B_union_cliqueFree_four hG hK6 (i + 1))
  refine colorable_of_union_induce (fun u ↦ ?_) h3 h4
  rcases P.part_mem hG u with huA | huB | huD
  · exact .inl (.inl huA)
  · by_cases hbi : u ∈ P.B (i + 1)
    · exact .inr (.inl hbi)
    · exact .inl (.inr ⟨huB, hbi⟩)
  · exact .inr (.inr huD)

end C5Blowup

end C5BlowupPartition

end Papers.arxiv_2204_08631


