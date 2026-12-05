module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akbar Ali, Abeer M. Albalahi, Abdulaziz M.
   Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza, "On the Maximum Sigma Index of k-Cyclic Graphs",
   arXiv:2207.04101, https://arxiv.org/abs/2207.04101. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04101.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# First Zagreb Index Upper Bound (Lemma 3 of arXiv:2207.04101)

Formalizes Lemma 3 of Ali, Albalahi, Alanazi, Bhatti, and Hamza,
*On the Maximum Sigma Index of $k$-Cyclic Graphs* (`arXiv:2207.04101`), citing Xu, Das, and
Balachandran (2014).

For every finite simple graph `G` of order `n` and size `m`, `G.firstZagrebIndex ≤ m * (m + 1)`
(in particular for `1 ≤ m ≤ n - 1`). The paper's stated equality characterization omits the
`m = 3` triangle case `K_3 ∪ (n - 3) K_1` (`trianglePlusIsolated n`); we provide an explicit
counterexample on `Fin 4` (and for all `n ≥ 4`), refute the literal equality equivalence, and
prove the sharp repaired characterization: equality holds if and only if either
`G ≃g starPlusIsolated n m` or `m = 3 ∧ G ≃g trianglePlusIsolated n`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2207_04101

open SimpleGraph Finset

section ZagrebUpperBound

variable {V : Type*} [Fintype V]

/-- For every edge `u ~ v` of a finite simple graph `G`, `d(u) + d(v) ≤ |E(G)| + 1`, with
equality if and only if every edge of `G` is incident to `u` or `v`. -/
private lemma degree_add_degree_le_and_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ #G.edgeFinset + 1 ∧
      (G.degree u + G.degree v = #G.edgeFinset + 1 ↔
        ∀ a b : V, G.Adj a b → a = u ∨ a = v ∨ b = u ∨ b = v) := by
  classical
  let Eu : Finset (Sym2 V) := (G.neighborFinset u).image (fun w => s(u, w))
  let Ev : Finset (Sym2 V) := (G.neighborFinset v).image (fun w => s(v, w))
  have hEu_card : #Eu = G.degree u := by
    rw [Finset.card_image_of_injective]
    · exact card_neighborFinset_eq_degree G u
    · intro w₁ w₂ h
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
  have hEv_card : #Ev = G.degree v := by
    rw [Finset.card_image_of_injective]
    · exact card_neighborFinset_eq_degree G v
    · intro w₁ w₂ h
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
  have hsub : Eu ∪ Ev ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with heu | hev
    · rcases Finset.mem_image.mp heu with ⟨w, hw, rfl⟩
      exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset u w).mp hw)
    · rcases Finset.mem_image.mp hev with ⟨w, hw, rfl⟩
      exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset v w).mp hw)
  have hinter : Eu ∩ Ev = {s(u, v)} := by
    ext e
    simp only [Finset.mem_inter, Eu, Ev, Finset.mem_image, mem_neighborFinset,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨w₁, _, rfl⟩, ⟨w₂, _, heq⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨hvu, _⟩ | ⟨hvw₁, _⟩
      · exact False.elim (huv.ne hvu.symm)
      · rw [← hvw₁]
    · rintro rfl
      exact ⟨⟨v, huv, rfl⟩, ⟨u, huv.symm, Sym2.eq_swap⟩⟩
  have hcard_union : #(Eu ∪ Ev) + 1 = G.degree u + G.degree v := by
    have h := Finset.card_union_add_card_inter Eu Ev
    rw [hEu_card, hEv_card, hinter, Finset.card_singleton] at h
    exact h
  have hle : #(Eu ∪ Ev) ≤ #G.edgeFinset := Finset.card_le_card hsub
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq a b hab
    have hEq : Eu ∪ Ev = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : s(a, b) ∈ Eu ∪ Ev := by
      rw [hEq]
      exact G.mem_edgeFinset.mpr hab
    rcases Finset.mem_union.mp hmem with heu | hev
    · rcases Finset.mem_image.mp heu with ⟨w, _, hw⟩
      rcases Sym2.eq_iff.mp hw with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inr (Or.inl h1.symm))
    · rcases Finset.mem_image.mp hev with ⟨w, _, hw⟩
      rcases Sym2.eq_iff.mp hw with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inl h1.symm)
      · exact Or.inr (Or.inr (Or.inr h1.symm))
  · intro hinc
    have hEq : Eu ∪ Ev = G.edgeFinset := by
      refine Finset.Subset.antisymm hsub fun e he => ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp he
        rcases hinc a b hab with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab, rfl⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab, rfl⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm, Sym2.eq_swap⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm, Sym2.eq_swap⟩)
    rw [← hEq]
    omega

/-- If every edge of `G` is incident to `c`, then `G.degree c = #G.edgeFinset`. -/
private lemma degree_eq_card_edgeFinset_of_all_incident (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : V} (hinc : ∀ a b : V, G.Adj a b → a = c ∨ b = c) :
    G.degree c = #G.edgeFinset := by
  classical
  let Ec : Finset (Sym2 V) := (G.neighborFinset c).image (fun w => s(c, w))
  have hEc_card : #Ec = G.degree c := by
    rw [Finset.card_image_of_injective]
    · exact card_neighborFinset_eq_degree G c
    · intro w₁ w₂ h
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
  have hEq : Ec = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Ec, Finset.mem_image, mem_neighborFinset, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨w, hw, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hw
        · exact hw.symm
      · intro hab
        rcases hinc a b hab with rfl | rfl
        · exact ⟨b, hab, rfl⟩
        · exact ⟨a, hab.symm, Sym2.eq_swap⟩
  rw [← hEc_card, hEq]

/-- **Lemma 3** (inequality part): every finite simple graph `G`
with `m` edges satisfies `M_1(G) ≤ m * (m + 1)` (in particular for `1 ≤ m ≤ n - 1`). -/
theorem lemma_firstZagrebIndex_upper_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.firstZagrebIndex ≤ (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) := by
  rw [SimpleGraph.firstZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
    SimpleGraph.edgeWeightSum_def]
  calc ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => (G.degree u : ℝ) + (G.degree v : ℝ), fun _ _ => add_comm _ _⟩ e
      ≤ ∑ _e ∈ G.edgeFinset, ((#G.edgeFinset : ℝ) + 1) := by
        refine Finset.sum_le_sum fun e he => ?_
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := G.mem_edgeFinset.mp he
          have hle : G.degree u + G.degree v ≤ #G.edgeFinset + 1 :=
            (degree_add_degree_le_and_eq_iff G huv).1
          simp only [Sym2.lift_mk]
          exact_mod_cast hle
    _ = (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Lemma 3** (sharp repaired equality characterization):
for a graph `G` of order `n` and size `m` with `1 ≤ m ≤ n - 1`, `M_1(G) = m * (m + 1)` if and
only if either `G ≃g starPlusIsolated n m` or `m = 3` and `G ≃g trianglePlusIsolated n`. -/
theorem lemma_firstZagrebIndex_upper_bound_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm1 : 1 ≤ #G.edgeFinset) (hm2 : #G.edgeFinset ≤ Fintype.card V - 1) :
    G.firstZagrebIndex = (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) ↔
      Nonempty (G ≃g starPlusIsolated (Fintype.card V) #G.edgeFinset) ∨
      (#G.edgeFinset = 3 ∧ Nonempty (G ≃g trianglePlusIsolated (Fintype.card V))) := by
  classical
  set m := #G.edgeFinset
  set n := Fintype.card V
  constructor
  · intro heq
    rw [SimpleGraph.firstZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
      SimpleGraph.edgeWeightSum_def] at heq
    have hsum_eq : ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => (G.degree u : ℝ) + (G.degree v : ℝ), fun _ _ => add_comm _ _⟩ e =
        ∑ _e ∈ G.edgeFinset, ((m : ℝ) + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact heq
    have hle_all : ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => (G.degree u : ℝ) + (G.degree v : ℝ), fun _ _ => add_comm _ _⟩ e ≤
          (m : ℝ) + 1 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk]
        exact_mod_cast (degree_add_degree_le_and_eq_iff G (G.mem_edgeFinset.mp he)).1
    have hpair_eq : ∀ u v : V, G.Adj u v → G.degree u + G.degree v = m + 1 := by
      intro u v huv
      have hterm := (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq s(u, v)
        (G.mem_edgeFinset.mpr huv)
      simp only [Sym2.lift_mk] at hterm
      exact_mod_cast hterm
    have hintersect : ∀ u v a b : V, G.Adj u v → G.Adj a b →
        a = u ∨ a = v ∨ b = u ∨ b = v := fun u v a b huv hab =>
      ((degree_add_degree_le_and_eq_iff G huv).2.mp (hpair_eq u v huv)) a b hab
    by_cases hstar : ∃ c : V, G.degree c = m
    · exact Or.inl ((iso_starPlusIsolated_iff G hm1 hm2 rfl).mpr hstar)
    · push Not at hstar
      have hnot_all : ∀ c : V, ∃ x y : V, G.Adj x y ∧ x ≠ c ∧ y ≠ c := by
        intro c
        by_contra hall
        push Not at hall
        have hinc : ∀ a b : V, G.Adj a b → a = c ∨ b = c := by
          intro a b hab
          by_cases ha : a = c
          · exact Or.inl ha
          · exact Or.inr (hall a b hab ha)
        exact hstar c (degree_eq_card_edgeFinset_of_all_incident G hinc)
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < #G.edgeFinset)
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp he₀
        obtain ⟨x₁, y₁, hx₁y₁, hx₁a, hy₁a⟩ := hnot_all a
        have hbc_exists : ∃ c : V, G.Adj b c ∧ c ≠ a := by
          rcases hintersect a b x₁ y₁ hab hx₁y₁ with rfl | rfl | rfl | rfl
          · exact False.elim (hx₁a rfl)
          · exact ⟨y₁, hx₁y₁, hy₁a⟩
          · exact False.elim (hy₁a rfl)
          · exact ⟨x₁, hx₁y₁.symm, hx₁a⟩
        obtain ⟨c, hbc, hca⟩ := hbc_exists
        obtain ⟨x₂, y₂, hx₂y₂, hx₂b, hy₂b⟩ := hnot_all b
        have hac : G.Adj a c := by
          have h1 := hintersect a b x₂ y₂ hab hx₂y₂
          have h2 := hintersect b c x₂ y₂ hbc hx₂y₂
          rcases h1 with rfl | rfl | rfl | rfl
          · rcases h2 with rfl | rfl | rfl | rfl
            · exact False.elim (hx₂b rfl)
            · exact False.elim (hca rfl)
            · exact False.elim (hy₂b rfl)
            · exact hx₂y₂
          · exact False.elim (hx₂b rfl)
          · rcases h2 with rfl | rfl | rfl | rfl
            · exact False.elim (hx₂b rfl)
            · exact hx₂y₂.symm
            · exact False.elim (hy₂b rfl)
            · exact False.elim (hca rfl)
          · exact False.elim (hy₂b rfl)
        let T : Finset (Sym2 V) := {s(a, b), s(b, c), s(a, c)}
        have hT_eq : G.edgeFinset = T := by
          ext e
          induction e using Sym2.ind with
          | _ p q =>
            simp only [T, Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_edgeFinset,
              SimpleGraph.mem_edgeSet]
            constructor
            · intro hpq
              have h1 := hintersect a b p q hab hpq
              have h2 := hintersect b c p q hbc hpq
              have h3 := hintersect a c p q hac hpq
              rcases h1 with rfl | rfl | rfl | rfl
              · rcases h2 with rfl | rfl | rfl | rfl
                · exact False.elim (hab.ne rfl)
                · exact False.elim (hca rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr rfl)
              · rcases h3 with rfl | rfl | rfl | rfl
                · exact False.elim (hab.ne.symm rfl)
                · exact False.elim (hbc.ne rfl)
                · exact Or.inl Sym2.eq_swap
                · exact Or.inr (Or.inl rfl)
              · rcases h2 with rfl | rfl | rfl | rfl
                · exact Or.inl Sym2.eq_swap
                · exact Or.inr (Or.inr Sym2.eq_swap)
                · exact False.elim (hab.ne rfl)
                · exact False.elim (hca rfl)
              · rcases h3 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl Sym2.eq_swap)
                · exact False.elim (hab.ne.symm rfl)
                · exact False.elim (hbc.ne rfl)
            · rintro (h | h | h)
              · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hab
                · exact hab.symm
              · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hbc
                · exact hbc.symm
              · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hac
                · exact hac.symm
        have hm3 : m = 3 := by
          have h1 : s(a, b) ≠ s(b, c) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
            · exact hab.ne h'
            · exact hca h'.symm
          have h2 : s(a, b) ≠ s(a, c) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
            · exact hbc.ne h'
            · exact hca h'.symm
          have h3 : s(b, c) ≠ s(a, c) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
            · exact hab.ne h'.symm
            · exact hbc.ne h'
          change #G.edgeFinset = 3
          rw [hT_eq, Finset.card_insert_of_notMem (by simp [h1, h2]),
            Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
        have hn3 : 3 ≤ n := by omega
        exact Or.inr ⟨hm3, (iso_trianglePlusIsolated_iff G hn3 hm3).mpr ⟨a, b, c, hab, hbc, hac⟩⟩
  · rintro (h | ⟨hm3, h⟩)
    · rcases h with ⟨e⟩
      rw [SimpleGraph.Iso.firstZagrebIndex_eq e, firstZagrebIndex_starPlusIsolated hm2]
    · rcases h with ⟨e⟩
      have hn3 : 3 ≤ n := by omega
      rw [SimpleGraph.Iso.firstZagrebIndex_eq e, firstZagrebIndex_trianglePlusIsolated hn3, hm3]
      norm_num

end ZagrebUpperBound

section ErratumCounterexample

/-- Explicit counterexample to the literal equality characterization of Lemma 3
(`\label{lem-2S-new-more-n}`, `28May22_SigmaIndex.tex:240-246`): for every `n ≥ 4`, the graph
`trianglePlusIsolated n` ($K_3 \cup (n - 3) K_1$) has `m = 3` edges (`1 ≤ m ≤ n - 1`),
achieves `M_1(G) = 12 = m * (m + 1)`, and is not isomorphic to `starPlusIsolated n 3`
($S_4 \cup (n - 4) K_1$). -/
theorem lemma_firstZagrebIndex_counterexample {n : ℕ} (hn : 4 ≤ n) :
    let G := trianglePlusIsolated n
    1 ≤ #G.edgeFinset ∧ #G.edgeFinset ≤ Fintype.card (Fin n) - 1 ∧
      G.firstZagrebIndex = (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) ∧
      ¬ Nonempty (G ≃g starPlusIsolated (Fintype.card (Fin n)) #G.edgeFinset) := by
  intro G
  have hcard : #G.edgeFinset = 3 := card_edgeFinset_trianglePlusIsolated (by omega)
  refine ⟨by omega, by rw [Fintype.card_fin]; omega, ?_, ?_⟩
  · rw [firstZagrebIndex_trianglePlusIsolated (by omega), hcard]
    norm_num
  · rintro ⟨e⟩
    rw [Fintype.card_fin, hcard] at e
    let v : Fin n := e.symm ⟨0, by omega⟩
    have hv_deg : (trianglePlusIsolated n).degree v = 3 := by
      rw [SimpleGraph.Iso.degree_eq e.symm ⟨0, by omega⟩,
        degree_starPlusIsolated_zero (by omega) (by omega)]
    by_cases hv : v.val < 3
    · have h2 := degree_trianglePlusIsolated_lt (by omega : 3 ≤ n) v hv
      omega
    · have h0 := degree_trianglePlusIsolated_ge v (by omega)
      omega

/-- Disproof of the literal universal equality characterization stated in Lemma 3
(`28May22_SigmaIndex.tex:240-246`). -/
theorem lemma_firstZagrebIndex_literal_eq_iff_false :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ #G.edgeFinset → #G.edgeFinset ≤ n - 1 →
        (G.firstZagrebIndex = (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) ↔
          Nonempty (G ≃g starPlusIsolated n #G.edgeFinset))) := by
  intro h
  obtain ⟨hm1, hm2, hM1, hnot⟩ := lemma_firstZagrebIndex_counterexample (n := 4) le_rfl
  rw [Fintype.card_fin] at hm2 hnot
  exact hnot ((h 4 (trianglePlusIsolated 4) hm1 hm2).mp hM1)

end ErratumCounterexample

end Papers.arxiv_2207_04101

end
