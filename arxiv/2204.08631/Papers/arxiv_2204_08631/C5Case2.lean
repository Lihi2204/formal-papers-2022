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

public import Papers.arxiv_2204_08631.C5Partition

import Papers.arxiv_2204_08631.C9BarFree
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Maximal $C_5$ Blowup Case 2: $G[D]$ is $C_5$-Free and Contains $\overline{C_6}$

Formalizes Case 2 of Lemma `\label{thm:ghasc5}` of `arXiv:2204.08631v1`
(*Coloring ($P_5$, kite)-free graphs*, Huang–Ju–Karthick): if `G` is `(2K_2, K_3 + K_1,
C_5 + K_1, K_6)`-free, `P : C5Blowup G` has `D ≠ ∅`, `[B_i, B_{i+2}]` is not anticomplete for
each `i`, `G[D]` is `C_5`-free, and `G[D]` contains an induced `\overline{C_6}`, then `G` is
`7`-colorable (using `PaperLib`'s Strong Perfect Graph Theorem `IsBerge.colorable_cliqueNum`
and `(15)` / `colorable_three_or_four_of_sub_AB`).

## Main declarations

- `Papers.arxiv_2204_08631.C5Blowup.colorable_seven_of_case2`

## Source correspondence

- `main.tex`, Section 2.2, Case 2 (`\label{C5-case2}`,
  ll. 732–802): sets `S_j`, `T_j`, `W_j`, properties `(i)`–`(viii)`, first branch (`B_i ⊆ W_j`),
  and contradiction ruling out `∀ i j, ¬ (B_i ⊆ W_j)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08631

namespace C5Blowup

open SimpleGraph

section Case2

variable {V : Type*} {G : SimpleGraph V}

private def fG {P : C5Blowup G} (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) :
    (cycleGraph 6)ᶜ ↪g G :=
  (Embedding.induce P.D).comp f

private lemma fG_mem {P : C5Blowup G} (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) :
    fG f j ∈ P.D :=
  (f j).2

private def maskS6 (k : Fin 6) : Bool := k == 0 || k == 1 || k == 2 || k == 3
private def maskT6 (k : Fin 6) : Bool := k == 5 || k == 0 || k == 1

private def S6 (P : C5Blowup G) (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) : Set V :=
  {u ∈ P.D \ Set.range (fG f) | ∀ k : Fin 6, G.Adj u (fG f (j + k)) ↔ maskS6 k = true}

private def T6 (P : C5Blowup G) (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) : Set V :=
  {u ∈ P.D \ Set.range (fG f) | ∀ k : Fin 6, G.Adj u (fG f (j + k)) ↔ maskT6 k = true}

private def W6 (P : C5Blowup G) (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) : Set V :=
  {b ∈ P.BSet | ∀ k : Fin 6, G.Adj b (fG f (j + k)) ↔ maskS6 k = true}

private lemma S6_adj_iff {P : C5Blowup G} {f : (cycleGraph 6)ᶜ ↪g G.induce P.D} {j : Fin 6}
    {u : V} (hu : u ∈ S6 P f j) (k : Fin 6) : G.Adj u (fG f k) ↔ maskS6 (k - j) = true := by
  have h := hu.2 (k - j); rwa [show j + (k - j) = k by abel] at h

private lemma T6_adj_iff {P : C5Blowup G} {f : (cycleGraph 6)ᶜ ↪g G.induce P.D} {j : Fin 6}
    {u : V} (hu : u ∈ T6 P f j) (k : Fin 6) : G.Adj u (fG f k) ↔ maskT6 (k - j) = true := by
  have h := hu.2 (k - j); rwa [show j + (k - j) = k by abel] at h

private lemma W6_adj_iff {P : C5Blowup G} {f : (cycleGraph 6)ᶜ ↪g G.induce P.D} {j : Fin 6}
    {b : V} (hb : b ∈ W6 P f j) (k : Fin 6) : G.Adj b (fG f k) ↔ maskS6 (k - j) = true := by
  have h := hb.2 (k - j); rwa [show j + (k - j) = k by abel] at h

private lemma S6_adj_shift {P : C5Blowup G} {f : (cycleGraph 6)ᶜ ↪g G.induce P.D} (j a c : Fin 6)
    {u : V} (hu : u ∈ S6 P f (j + a)) (hc : maskS6 (c - a) = true := by decide) :
    G.Adj u (fG f (j + c)) :=
  (S6_adj_iff hu (j + c)).mpr (by rw [show (j + c) - (j + a) = c - a by abel]; exact hc)

private lemma T6_adj_shift {P : C5Blowup G} {f : (cycleGraph 6)ᶜ ↪g G.induce P.D} (j a c : Fin 6)
    {u : V} (hu : u ∈ T6 P f (j + a)) (hc : maskT6 (c - a) = true := by decide) :
    G.Adj u (fG f (j + c)) :=
  (T6_adj_iff hu (j + c)).mpr (by rw [show (j + c) - (j + a) = c - a by abel]; exact hc)

private lemma W6_adj_shift {P : C5Blowup G} {f : (cycleGraph 6)ᶜ ↪g G.induce P.D} (j a c : Fin 6)
    {b : V} (hb : b ∈ W6 P f (j + a)) (hc : maskS6 (c - a) = true := by decide) :
    G.Adj b (fG f (j + c)) :=
  (W6_adj_iff hb (j + c)).mpr (by rw [show (j + c) - (j + a) = c - a by abel]; exact hc)

private lemma W6_nadj_shift {P : C5Blowup G} {f : (cycleGraph 6)ᶜ ↪g G.induce P.D} (j a c : Fin 6)
    {b : V} (hb : b ∈ W6 P f (j + a)) (hadj : G.Adj b (fG f (j + c)))
    (hc : maskS6 (c - a) = false := by decide) : False := by
  have h1 := (W6_adj_iff hb (j + c)).mp hadj
  rw [show (j + c) - (j + a) = c - a by abel, hc] at h1
  exact Bool.false_ne_true h1

private lemma tri_fst_n2 {A B C : Prop}
    (h : (¬ A ∧ B ∧ C) ∨ (A ∧ ¬ B ∧ C) ∨ (A ∧ B ∧ ¬ C)) (hn : ¬ B) : A := by tauto

private lemma tri_fst_n3 {A B C : Prop}
    (h : (¬ A ∧ B ∧ C) ∨ (A ∧ ¬ B ∧ C) ∨ (A ∧ B ∧ ¬ C)) (hn : ¬ C) : A := by tauto

private lemma tri_nfst_23 {A B C : Prop}
    (h : (¬ A ∧ B ∧ C) ∨ (A ∧ ¬ B ∧ C) ∨ (A ∧ B ∧ ¬ C)) (h2 : B) (h3 : C) : ¬ A := by tauto

private lemma fin6_cases_add (a c : Fin 6) :
    c = a ∨ c = a + 1 ∨ c = a + 2 ∨ c = a + 3 ∨ c = a + 4 ∨ c = a + 5 := by
  fin_cases a <;> fin_cases c <;> decide

private lemma fin5_ne_add_one (i : Fin 5) : i ≠ i + 1 := by fin_cases i <;> decide
private lemma fin5_add2_add2 (i : Fin 5) : (i + 2) + 2 = i + 4 := by fin_cases i <;> decide
private lemma fin5_add4_add1 (i : Fin 5) : (i + 4) + 1 = i := by fin_cases i <;> decide
private lemma fin6_ne_add_two (a : Fin 6) : a ≠ a + 2 := by fin_cases a <;> decide
private lemma fin6_ne_sub_two (a : Fin 6) : a ≠ a - 2 := by fin_cases a <;> decide

private lemma B_mem_W6 {P : C5Blowup G} (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) {b : V} (hbB : b ∈ P.BSet) :
    ∃ j : Fin 6, b ∈ W6 P f j := by
  obtain ⟨i, hb⟩ := Set.mem_iUnion.mp hbB
  have h024 := (P.B_adj_two_of_triangle_in_D hG hK6 (fG_mem f 0) (fG_mem f 2) (fG_mem f 4)
    (complCycle_adj_add (fG f) 0 2 (by decide) (by decide) (by decide))
    (complCycle_adj_add (fG f) 0 4 (by decide) (by decide) (by decide))
    (complCycle_adj_add_add (fG f) 0 2 4 (by decide) (by decide) (by decide)) hb).1
  have h135 := (P.B_adj_two_of_triangle_in_D hG hK6 (fG_mem f 1) (fG_mem f 3) (fG_mem f 5)
    (complCycle_adj_add_add (fG f) 0 1 3 (by decide) (by decide) (by decide))
    (complCycle_adj_add_add (fG f) 0 1 5 (by decide) (by decide) (by decide))
    (complCycle_adj_add_add (fG f) 0 3 5 (by decide) (by decide) (by decide)) hb).1
  have hind := P.D_sdiff_N_isIndepSet hG hb
  have contra_opp : ∀ a c : Fin 6, ¬ G.Adj b (fG f a) → ¬ G.Adj b (fG f c) →
      (cycleGraph 6)ᶜ.Adj a c → False := fun a c ha hc hac ↦
    hind ⟨fG_mem f a, ha⟩ ⟨fG_mem f c, hc⟩ ((fG f).injective.ne hac.ne)
      ((fG f).map_adj_iff.mpr hac)
  have mkW6 : ∀ j : Fin 6, G.Adj b (fG f (j + 0)) → G.Adj b (fG f (j + 1)) →
      G.Adj b (fG f (j + 2)) → G.Adj b (fG f (j + 3)) →
      ¬ G.Adj b (fG f (j + 4)) → ¬ G.Adj b (fG f (j + 5)) → b ∈ W6 P f j :=
    fun j a0 a1 a2 a3 n4 n5 ↦ ⟨hbB, fun k ↦ by
      fin_cases k <;> simp only [maskS6] <;> first
        | exact iff_of_true a0 (by decide) | exact iff_of_true a1 (by decide)
        | exact iff_of_true a2 (by decide) | exact iff_of_true a3 (by decide)
        | exact iff_of_false n4 (by decide) | exact iff_of_false n5 (by decide)⟩
  rcases h024 with ⟨n0, a2, a4⟩ | ⟨a0, n2, a4⟩ | ⟨a0, a2, n4⟩ <;>
    rcases h135 with ⟨n1, a3, a5⟩ | ⟨a1, n3, a5⟩ | ⟨a1, a3, n5⟩
  · exact ⟨2, mkW6 2 a2 a3 a4 a5 n0 n1⟩
  · exact absurd (contra_opp 0 3 n0 n3 (by decide)) False.elim
  · exact ⟨1, mkW6 1 a1 a2 a3 a4 n5 n0⟩
  · exact ⟨3, mkW6 3 a3 a4 a5 a0 n1 n2⟩
  · exact ⟨4, mkW6 4 a4 a5 a0 a1 n2 n3⟩
  · exact absurd (contra_opp 2 5 n2 n5 (by decide)) False.elim
  · exact absurd (contra_opp 4 1 n4 n1 (by decide)) False.elim
  · exact ⟨5, mkW6 5 a5 a0 a1 a2 n3 n4⟩
  · exact ⟨0, mkW6 0 a0 a1 a2 a3 n4 n5⟩

private lemma W6_disj {P : C5Blowup G} (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) {j j' : Fin 6}
    (hij : j ≠ j') : Disjoint (W6 P f j) (W6 P f j') := by
  refine Set.disjoint_left.mpr fun b hb hb' ↦ ?_
  have hmask : ∀ k : Fin 6, maskS6 (k - j) = maskS6 (k - j') := fun k ↦
    Bool.eq_iff_iff.mpr ((W6_adj_iff hb k).symm.trans (W6_adj_iff hb' k))
  revert hij hmask
  fin_cases j <;> fin_cases j' <;> decide

private def allBits6 : ℕ → (ℕ → Bool) → ℕ → Bool
  | 0, g, acc => g acc
  | d + 1, g, acc => allBits6 d g (2 * acc) && allBits6 d g (2 * acc + 1)

private lemma allBits6_true : ∀ d g acc, allBits6 d g acc = true →
    ∀ k, acc * 2 ^ d ≤ k → k < (acc + 1) * 2 ^ d → g k = true
  | 0, _, acc, h, k, hk1, hk2 => by obtain rfl : k = acc := (by simp at hk1 hk2; omega); exact h
  | d + 1, g, acc, h, k, hk1, hk2 => by
    simp only [allBits6, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k ((2 * acc + 1) * 2 ^ d) with hlt | hge
    · exact allBits6_true d g (2 * acc) h.1 k (by ring_nf at hk1 ⊢; omega) hlt
    · exact allBits6_true d g (2 * acc + 1) h.2 k hge (by ring_nf at hk2 ⊢; omega)

private def encode6 (b : Fin 6 → Bool) : ℕ :=
  (b 0).toNat + 2 * ((b 1).toNat + 2 * ((b 2).toNat + 2 * ((b 3).toNat + 2 *
  ((b 4).toNat + 2 * (b 5).toNat))))

private lemma testBit_encode6 (b : Fin 6 → Bool) (k : Fin 6) :
    Nat.testBit (encode6 b) k.val = b k := by
  have hs : ∀ (x : Bool) (n m : ℕ), Nat.testBit (x.toNat + 2 * n) (m + 1) = Nat.testBit n m :=
    fun x n m ↦ by cases x <;> simp [Nat.testBit_succ, Nat.add_div]
  have h0 : ∀ x : Bool, decide (x.toNat % 2 = 1) = x := by decide
  fin_cases k <;> simp [encode6, hs, h0]

private def checkMask6 (m : ℕ) : Bool :=
  let p (k : ℕ) : Bool := Nat.testBit m (k % 6)
  let r := List.range 6
  !(r.all fun i ↦ p i || p (i + 2) || p (i + 4)) ||
  !(r.all fun i ↦ !p i || p (i + 1) || p (i + 5)) ||
  !(r.all fun i ↦ p i || !p (i + 1) || !p (i + 5)) ||
  !(r.all fun i ↦ !(p i && p (i + 2) && p (i + 4))) ||
  !(r.all fun i ↦ !(p i && p (i + 1) && !p (i + 2) && !p (i + 5))) ||
  (r.any fun i ↦ r.all fun k ↦ p (i + k) == (k == 0 || k == 1 || k == 2 || k == 3)) ||
  (r.any fun i ↦ r.all fun k ↦ p (i + k) == (k == 5 || k == 0 || k == 1))

private lemma checkMask6_all : allBits6 6 checkMask6 0 = true := by decide

private lemma mem_S6_or_T6_of_D_sdiff_range {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (hDC5free : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 5))
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) {u : V} (hu : u ∈ P.D \ Set.range (fG f)) :
    (∃ j : Fin 6, u ∈ S6 P f j) ∨ (∃ j : Fin 6, u ∈ T6 P f j) := by
  classical
  let b : Fin 6 → Bool := fun k ↦ decide (G.Adj u (fG f k))
  let m := encode6 b
  have hm : m < 64 := by
    have : ∀ a0 a1 a2 a3 a4 a5 : Bool, a0.toNat + 2 * (a1.toNat + 2 * (a2.toNat + 2 * (a3.toNat +
        2 * (a4.toNat + 2 * a5.toNat)))) < 64 := by decide
    exact this _ _ _ _ _ _
  have hbit : ∀ (a c : ℕ) (ha : a < 6),
      Nat.testBit m ((a + c) % 6) = true ↔ G.Adj u (fG f (⟨a, ha⟩ + Fin.ofNat 6 c)) :=
    fun a c ha ↦ by
      have heq : (⟨(a + c) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = ⟨a, ha⟩ + Fin.ofNat 6 c :=
        Fin.ext (by simp [Fin.val_add])
      have h := testBit_encode6 b ⟨(a + c) % 6, Nat.mod_lt _ (by omega)⟩
      simp only [heq] at h; dsimp only [m]; rw [h]; simp [b]
  have hf0 : ∀ i (hi : i < 6), Nat.testBit m (i % 6) = true ↔ G.Adj u (fG f ⟨i, hi⟩) :=
    fun i hi ↦ by simpa using hbit i 0 hi
  have hc1 : ∀ x : Fin 6, x + Fin.ofNat 6 1 = x + 1 := fun _ ↦ rfl
  have hc2 : ∀ x : Fin 6, x + Fin.ofNat 6 2 = x + 2 := fun _ ↦ rfl
  have hc4 : ∀ x : Fin 6, x + Fin.ofNat 6 4 = x + 4 := fun _ ↦ rfl
  have hc5 : ∀ x : Fin 6, x + Fin.ofNat 6 5 = x + 5 := fun _ ↦ rfl
  have hs1 : ∀ x : Fin 6, x + Fin.ofNat 6 5 = x - 1 := fun x ↦ by rw [sub_eq_add_neg]; rfl
  have hs2 : ∀ x : Fin 6, x + Fin.ofNat 6 4 = x - 2 := fun x ↦ by rw [sub_eq_add_neg]; rfl
  have hchk := allBits6_true 6 checkMask6 0 checkMask6_all m (Nat.zero_le _) (by simpa using hm)
  simp only [checkMask6, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  have h1 : ((List.range 6).all fun i ↦ Nat.testBit m (i % 6) || Nat.testBit m ((i + 2) % 6) ||
      Nat.testBit m ((i + 4) % 6)) = true := List.all_eq_true.mpr fun i hi ↦ by
    have hi6 := List.mem_range.mp hi
    simp only [Bool.or_eq_true, hf0 i hi6, hbit i 2 hi6, hbit i 4 hi6, hc2, hs2]
    rcases complCycle_prop_i (by omega) hG.k3PlusP1 (fG f) u ⟨i, hi6⟩ with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  have h2 : ((List.range 6).all fun i ↦ !Nat.testBit m (i % 6) || Nat.testBit m ((i + 1) % 6) ||
      Nat.testBit m ((i + 5) % 6)) = true := List.all_eq_true.mpr fun i hi ↦ by
    have hi6 := List.mem_range.mp hi
    by_cases ha : Nat.testBit m (i % 6) = true
    · simp only [Bool.or_eq_true, hbit i 1 hi6, hbit i 5 hi6, hc1, hs1]
      exact (complCycle_prop_ii (by omega) hG.twoK2 (fG f) u ⟨i, hi6⟩ ((hf0 i hi6).mp ha)).elim
        (.inl ∘ .inr) .inr
    · simp [ha]
  have h3 : ((List.range 6).all fun i ↦ Nat.testBit m (i % 6) || !Nat.testBit m ((i + 1) % 6) ||
      !Nat.testBit m ((i + 5) % 6)) = true := List.all_eq_true.mpr fun i hi ↦ by
    have hi6 := List.mem_range.mp hi
    by_cases ha0 : Nat.testBit m (i % 6) = true
    · simp [ha0]
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      rcases complCycle_prop_iv (by omega) hG.k3PlusP1 (fG f) u ⟨i, hi6⟩
          (by rwa [← hf0 i hi6]) with h | h
      · exact .inl (.inr fun h' ↦ h (by have h'' := (hbit i 1 hi6).mp h'; rwa [hc1] at h''))
      · exact .inr fun h' ↦ h (by have h'' := (hbit i 5 hi6).mp h'; rwa [hs1] at h'')
  have h4 : ((List.range 6).all fun i ↦ !(Nat.testBit m (i % 6) &&
      Nat.testBit m ((i + 2) % 6) && Nat.testBit m ((i + 4) % 6))) = true :=
    List.all_eq_true.mpr fun i hi ↦ by
      have hi6 := List.mem_range.mp hi
      rw [Bool.not_eq_true', Bool.eq_false_iff]; intro ht
      simp only [Bool.and_eq_true, hf0 i hi6, hbit i 2 hi6, hbit i 4 hi6, hc2, hc4] at ht
      let j : Fin 6 := ⟨i, hi6⟩
      exact CliqueFree.not_four (P.D_cliqueFree_four hG hK6)
        (show (G.induce P.D).Adj ⟨u, hu.1⟩ (f j) from ht.1.1)
        (show (G.induce P.D).Adj ⟨u, hu.1⟩ (f (j + 2)) from ht.1.2)
        (show (G.induce P.D).Adj ⟨u, hu.1⟩ (f (j + 4)) from ht.2)
        (complCycle_adj_add f j 2 (by decide) (by decide) (by decide))
        (complCycle_adj_add f j 4 (by decide) (by decide) (by decide))
        (complCycle_adj_add_add f j 2 4 (by decide) (by decide) (by decide))
  have h5 : ((List.range 6).all fun i ↦ !(Nat.testBit m (i % 6) &&
      Nat.testBit m ((i + 1) % 6) && !Nat.testBit m ((i + 2) % 6) &&
      !Nat.testBit m ((i + 5) % 6))) = true :=
    List.all_eq_true.mpr fun i hi ↦ by
      have hi6 := List.mem_range.mp hi
      rw [Bool.not_eq_true', Bool.eq_false_iff]; intro ht
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at ht
      rw [hf0 i hi6, hbit i 1 hi6, hbit i 2 hi6, hbit i 5 hi6, hc1, hc2, hc5] at ht
      let j : Fin 6 := ⟨i, hi6⟩
      exact not_c5_of_free hDC5free
        (show (G.induce P.D).Adj ⟨u, hu.1⟩ (f (j + 0)) from by rw [add_zero]; exact ht.1.1.1)
        (complCycle_adj_add_add f j 0 2 (by decide) (by decide) (by decide))
        (complCycle_adj_add_add f j 2 5 (by decide) (by decide) (by decide))
        (complCycle_adj_add_add f j 5 1 (by decide) (by decide) (by decide))
        (show (G.induce P.D).Adj (f (j + 1)) ⟨u, hu.1⟩ from ht.1.1.2.symm)
        (show ¬ (G.induce P.D).Adj ⟨u, hu.1⟩ (f (j + 2)) from ht.1.2)
        (show ¬ (G.induce P.D).Adj ⟨u, hu.1⟩ (f (j + 5)) from ht.2)
        (complCycle_nadj_add_add (by omega) f j 0 5 (by decide))
        (complCycle_nadj_add_add (by omega) f j 0 1 (by decide))
        (complCycle_nadj_add_add (by omega) f j 2 1 (by decide))
  simp only [h1, h2, h3, h4, h5, Bool.true_eq_false, false_or, List.any_eq_true, List.all_eq_true,
    List.mem_range] at hchk
  have hfin : ∀ k : Fin 6, Fin.ofNat 6 k.val = k := fun k ↦ Fin.ext (by simp)
  rcases hchk with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩
  · refine .inl ⟨⟨i, hi⟩, hu, fun k ↦ ?_⟩
    have hpk := hp k.val k.isLt; simp only [beq_iff_eq] at hpk
    rw [← hfin k, ← hbit i k.val hi, hpk]; fin_cases k <;> decide
  · refine .inr ⟨⟨i, hi⟩, hu, fun k ↦ ?_⟩
    have hpk := hp k.val k.isLt; simp only [beq_iff_eq] at hpk
    rw [← hfin k, ← hbit i k.val hi, hpk]; fin_cases k <;> decide

private lemma D_part_case2 {P : C5Blowup G} (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (hDC5free : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 5))
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) :
    P.D = Set.range (fG f) ∪ (⋃ j : Fin 6, S6 P f j) ∪ (⋃ j : Fin 6, T6 P f j) := by
  refine Set.Subset.antisymm (fun u huD ↦ ?_) (fun u hu ↦ ?_)
  · by_cases hur : u ∈ Set.range (fG f)
    · exact .inl (.inl hur)
    · rcases mem_S6_or_T6_of_D_sdiff_range hG hK6 hDC5free f ⟨huD, hur⟩ with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact .inl (.inr (Set.mem_iUnion.mpr ⟨j, hj⟩))
      · exact .inr (Set.mem_iUnion.mpr ⟨j, hj⟩)
  · rcases hu with (⟨j, rfl⟩ | hS) | hT
    · exact fG_mem f j
    · obtain ⟨_, h⟩ := Set.mem_iUnion.mp hS; exact h.1.1
    · obtain ⟨_, h⟩ := Set.mem_iUnion.mp hT; exact h.1.1

private lemma S6_isIndepSet {P : C5Blowup G} (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) : G.IsIndepSet (S6 P f j) := by
  intro x hx y hy _ hadj
  exact CliqueFree.not_four (P.D_cliqueFree_four hG hK6)
    (show (G.induce P.D).Adj ⟨x, hx.1.1⟩ ⟨y, hy.1.1⟩ from hadj)
    (show (G.induce P.D).Adj ⟨x, hx.1.1⟩ (f (j + 0)) from S6_adj_shift j 0 0 (by simpa using hx))
    (show (G.induce P.D).Adj ⟨x, hx.1.1⟩ (f (j + 2)) from S6_adj_shift j 0 2 (by simpa using hx))
    (show (G.induce P.D).Adj ⟨y, hy.1.1⟩ (f (j + 0)) from S6_adj_shift j 0 0 (by simpa using hy))
    (show (G.induce P.D).Adj ⟨y, hy.1.1⟩ (f (j + 2)) from S6_adj_shift j 0 2 (by simpa using hy))
    (complCycle_adj_add_add f j 0 2 (by decide) (by decide) (by decide))

private lemma T6_isIndepSet {P : C5Blowup G} (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) : G.IsIndepSet (T6 P f j) := by
  intro x hx y hy _ hadj
  exact CliqueFree.not_four (P.D_cliqueFree_four hG hK6)
    (show (G.induce P.D).Adj ⟨x, hx.1.1⟩ ⟨y, hy.1.1⟩ from hadj)
    (show (G.induce P.D).Adj ⟨x, hx.1.1⟩ (f (j + 5)) from T6_adj_shift j 0 5 (by simpa using hx))
    (show (G.induce P.D).Adj ⟨x, hx.1.1⟩ (f (j + 1)) from T6_adj_shift j 0 1 (by simpa using hx))
    (show (G.induce P.D).Adj ⟨y, hy.1.1⟩ (f (j + 5)) from T6_adj_shift j 0 5 (by simpa using hy))
    (show (G.induce P.D).Adj ⟨y, hy.1.1⟩ (f (j + 1)) from T6_adj_shift j 0 1 (by simpa using hy))
    (complCycle_adj_add_add f j 5 1 (by decide) (by decide) (by decide))

private lemma W6_isIndepSet {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) : G.IsIndepSet (W6 P f j) := by
  intro x hx y hy _ hadj
  exact hG.not_k3PlusP1 hadj
    (W6_adj_shift j 0 0 (by simpa using hx)) (W6_adj_shift j 0 0 (by simpa using hy))
    (fun h ↦ W6_nadj_shift j 0 5 (by simpa using hx) h)
    (fun h ↦ W6_nadj_shift j 0 5 (by simpa using hy) h)
    (complCycle_nadj_add_add (by omega) (fG f) j 0 5 (by decide))

private lemma W6_complete_add_two {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) {b b' : V}
    (hb : b ∈ W6 P f j) (hb' : b' ∈ W6 P f (j + 2)) : G.Adj b b' := by
  by_contra hna
  exact hG.not_twoK2 (W6_adj_shift j 0 0 (by simpa using hb))
    (W6_adj_shift j 2 5 hb') hna (fun h ↦ W6_nadj_shift j 0 5 (by simpa using hb) h)
    (fun h ↦ W6_nadj_shift j 2 0 hb' h.symm)
    (complCycle_nadj_add_add (by omega) (fG f) j 0 5 (by decide))

private lemma W6_complete_add_or_sub_two {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) {b b' : V}
    (hb : b ∈ W6 P f j) (hb' : b' ∈ W6 P f (j + 2) ∪ W6 P f (j - 2)) : G.Adj b b' := by
  rcases hb' with hb2 | hbm2
  · exact W6_complete_add_two hG f j hb hb2
  · exact (W6_complete_add_two hG f (j - 2) hbm2 (by simpa using hb)).symm

private lemma fin6_even_odd_pair (a b : Fin 6)
    (ha : a = 0 ∨ a = 2 ∨ a = 4) (hb : b = 1 ∨ b = 3 ∨ b = 5) :
    ∃ j : Fin 6, ((a = j ∨ a = j + 1) ∧ (b = j ∨ b = j + 1)) ∨
      ((a = j ∨ a = j + 3) ∧ (b = j ∨ b = j + 3)) := by
  revert a b ha hb; decide

private lemma B_subset_W6_pair {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (i : Fin 5) :
    ∃ j : Fin 6, P.B i ⊆ W6 P f j ∪ W6 P f (j + 1) ∨
      P.B i ⊆ W6 P f j ∪ W6 P f (j + 3) := by
  classical
  let p : Fin 6 → Bool := fun k ↦ decide (∃ b ∈ P.B i, b ∈ W6 P f k)
  have hno2 : ∀ k : Fin 6, ¬ (p k = true ∧ p (k + 2) = true) := by
    rintro k ⟨h1, h2⟩
    obtain ⟨x, hxi, hxW⟩ := decide_eq_true_eq.mp h1
    obtain ⟨y, hyi, hyW⟩ := decide_eq_true_eq.mp h2
    have hne : x ≠ y := fun h ↦ Set.disjoint_left.mp (W6_disj f (fin6_ne_add_two k)) hxW (h ▸ hyW)
    exact P.B_isIndepSet hG i hxi hyi hne (W6_complete_add_two hG f k hxW hyW)
  have h3 : ∀ x : Fin 6, ∃ y : Fin 6, (y = x ∨ y = x + 2 ∨ y = x + 4) ∧
      (p x = true → x = y) ∧ (p (x + 2) = true → x + 2 = y) ∧
      (p (x + 4) = true → x + 4 = y) := fun x ↦ by
    by_cases h0 : p x = true
    · exact ⟨x, .inl rfl, fun _ ↦ rfl, fun h2 ↦ (hno2 x ⟨h0, h2⟩).elim,
        fun h4 ↦ (hno2 (x + 4) ⟨h4, by rw [show x + 4 + 2 = x by abel]; exact h0⟩).elim⟩
    · by_cases h2 : p (x + 2) = true
      · exact ⟨x + 2, .inr (.inl rfl), fun h ↦ absurd h h0, fun _ ↦ rfl,
          fun h4 ↦ (hno2 (x + 2) ⟨h2, by rw [show x + 2 + 2 = x + 4 by abel]; exact h4⟩).elim⟩
      · exact ⟨x + 4, .inr (.inr rfl), fun h ↦ absurd h h0, fun h ↦ absurd h h2, fun _ ↦ rfl⟩
  obtain ⟨a, ha, ha0, ha2, ha4⟩ := h3 0
  obtain ⟨b, hb, hb1, hb3, hb5⟩ := h3 1
  have hmem : ∀ c d x, x ∈ P.B i → ((a = c ∨ a = d) ∧ (b = c ∨ b = d)) →
      x ∈ W6 P f c ∪ W6 P f d := fun c d x hxi hcd ↦ by
    obtain ⟨k, hk⟩ := B_mem_W6 hG hK6 f (Set.mem_iUnion.mpr ⟨i, hxi⟩)
    have hpk : p k = true := decide_eq_true ⟨x, hxi, hk⟩
    have hkab : k = a ∨ k = b := by
      fin_cases k
      · exact .inl (ha0 hpk)
      · exact .inr (hb1 hpk)
      · exact .inl (ha2 hpk)
      · exact .inr (hb3 hpk)
      · exact .inl (ha4 hpk)
      · exact .inr (hb5 hpk)
    rcases hkab with rfl | rfl
    · rcases hcd.1 with rfl | rfl <;> [exact .inl hk; exact .inr hk]
    · rcases hcd.2 with rfl | rfl <;> [exact .inl hk; exact .inr hk]
  obtain ⟨j, hj | hj⟩ := fin6_even_odd_pair a b ha hb
  · exact ⟨j, .inl fun x hxi ↦ hmem j (j + 1) x hxi hj⟩
  · exact ⟨j, .inr fun x hxi ↦ hmem j (j + 3) x hxi hj⟩

private lemma maskS6_pair_45 (j k : Fin 6) :
    maskS6 (j + 4 - k) = true → maskS6 (j + 5 - k) = true →
    k = j + 2 ∨ k = j + 3 ∨ k = j + 4 := by
  revert j k; decide

private lemma B_adj_add_two_mem_W6 {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) {i : Fin 5} {j : Fin 6}
    {b b' : V} (hb : b ∈ P.B i) (hbW : b ∈ W6 P f j) (hb' : b' ∈ P.B (i + 2))
    (hbb' : G.Adj b b') :
    b' ∈ W6 P f (j + 2) ∪ W6 P f (j + 3) ∪ W6 P f (j + 4) := by
  obtain ⟨k, hk⟩ := B_mem_W6 hG hK6 f (Set.mem_iUnion.mpr ⟨i + 2, hb'⟩)
  have h4 := (P.B_adj_pair_dominates_D hG hb hb' hbb' (fG_mem f (j + 4))).resolve_left
    (fun h ↦ W6_nadj_shift j 0 4 (by simpa using hbW) h)
  have h5 := (P.B_adj_pair_dominates_D hG hb hb' hbb' (fG_mem f (j + 5))).resolve_left
    (fun h ↦ W6_nadj_shift j 0 5 (by simpa using hbW) h)
  rcases maskS6_pair_45 j k ((W6_adj_iff hk (j + 4)).mp h4)
      ((W6_adj_iff hk (j + 5)).mp h5) with rfl | rfl | rfl
  · exact .inl (.inl hk)
  · exact .inl (.inr hk)
  · exact .inr hk

private lemma S6_nonempty_imp {P : C5Blowup G} (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) (hne : (S6 P f j).Nonempty) :
    P.BSet = W6 P f j ∪ W6 P f (j + 2) ∪ W6 P f (j + 4) ∧
      (∀ s ∈ S6 P f j, ∀ b ∈ W6 P f (j + 2) ∪ W6 P f (j + 4), G.Adj s b) ∧
      (∀ s ∈ S6 P f j, ∀ b ∈ W6 P f j, ¬ G.Adj s b) := by
  obtain ⟨s₀, hs₀⟩ := hne
  have hs₀' : s₀ ∈ S6 P f (j + 0) := by simpa using hs₀
  have htri : ∀ {x} (hx : x ∈ P.D) (a c : Fin 6), G.Adj x (fG f (j + a)) →
      G.Adj x (fG f (j + c)) → G.Adj (fG f (j + a)) (fG f (j + c)) →
      ∀ {b}, b ∈ P.BSet →
        (¬ G.Adj b x ∧ G.Adj b (fG f (j + a)) ∧ G.Adj b (fG f (j + c))) ∨
        (G.Adj b x ∧ ¬ G.Adj b (fG f (j + a)) ∧ G.Adj b (fG f (j + c))) ∨
        (G.Adj b x ∧ G.Adj b (fG f (j + a)) ∧ ¬ G.Adj b (fG f (j + c))) := by
    intro x hx a c hxa hxc hac b hbB
    obtain ⟨_, hbi⟩ := Set.mem_iUnion.mp hbB
    exact (P.B_adj_two_of_triangle_in_D hG hK6 hx (fG_mem f (j + a)) (fG_mem f (j + c))
      hxa hxc hac hbi).1
  have hA1 : ∀ {s} (hs : s ∈ S6 P f j) {b} (hbB : b ∈ P.BSet), _ := fun {s} hs {b} hbB ↦
    htri hs.1.1 0 2 (S6_adj_shift j 0 0 (by simpa using hs))
      (S6_adj_shift j 0 2 (by simpa using hs))
      (complCycle_adj_add_add (fG f) j 0 2 (by decide) (by decide) (by decide)) hbB
  have hA2 : ∀ {b} (hbB : b ∈ P.BSet), _ := fun {b} hbB ↦
    htri hs₀.1.1 1 3 (S6_adj_shift j 0 1 hs₀') (S6_adj_shift j 0 3 hs₀')
      (complCycle_adj_add_add (fG f) j 1 3 (by decide) (by decide) (by decide)) hbB
  have hA3 : ∀ {b} (hbB : b ∈ P.BSet), _ := fun {b} hbB ↦
    htri hs₀.1.1 0 3 (S6_adj_shift j 0 0 hs₀') (S6_adj_shift j 0 3 hs₀')
      (complCycle_adj_add_add (fG f) j 0 3 (by decide) (by decide) (by decide)) hbB
  have hno1 : W6 P f (j + 1) = ∅ := Set.eq_empty_of_forall_notMem fun b hb ↦
    tri_nfst_23 (hA2 hb.1) (W6_adj_shift j 1 1 hb) (W6_adj_shift j 1 3 hb)
      (tri_fst_n2 (hA1 hs₀ hb.1) (fun h ↦ W6_nadj_shift j 1 0 hb h))
  have hno5 : W6 P f (j + 5) = ∅ := Set.eq_empty_of_forall_notMem fun b hb ↦
    tri_nfst_23 (hA1 hs₀ hb.1) (W6_adj_shift j 5 0 hb) (W6_adj_shift j 5 2 hb)
      (tri_fst_n3 (hA2 hb.1) (fun h ↦ W6_nadj_shift j 5 3 hb h))
  have hno3 : W6 P f (j + 3) = ∅ := Set.eq_empty_of_forall_notMem fun b hb ↦
    tri_nfst_23 (hA3 hb.1) (W6_adj_shift j 3 0 hb) (W6_adj_shift j 3 3 hb)
      (tri_fst_n3 (hA1 hs₀ hb.1) (fun h ↦ W6_nadj_shift j 3 2 hb h))
  refine ⟨Set.Subset.antisymm (fun b hbB ↦ ?_) (fun b hb ↦ ?_), fun s hs b hb ↦ ?_,
      fun s hs b hb hadj ↦ ?_⟩
  · obtain ⟨k, hk⟩ := B_mem_W6 hG hK6 f hbB
    rcases fin6_cases_add j k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (.inl hk)
    · rw [hno1] at hk; exact hk.elim
    · exact .inl (.inr hk)
    · rw [hno3] at hk; exact hk.elim
    · exact .inr hk
    · rw [hno5] at hk; exact hk.elim
  · rcases hb with (hb | hb) | hb <;> exact hb.1
  · rcases hb with hb2 | hb4
    · exact (tri_fst_n2 (hA1 hs hb2.1) (fun h ↦ W6_nadj_shift j 2 0 hb2 h)).symm
    · exact (tri_fst_n3 (hA1 hs hb4.1) (fun h ↦ W6_nadj_shift j 4 2 hb4 h)).symm
  · exact tri_nfst_23 (hA1 hs hb.1) (W6_adj_shift j 0 0 (by simpa using hb))
      (W6_adj_shift j 0 2 (by simpa using hb)) hadj.symm

private lemma T6_adj_W6 {P : C5Blowup G} (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) :
    (∀ t ∈ T6 P f j, ∀ b ∈ W6 P f j ∪ W6 P f (j + 1) ∪ W6 P f (j + 2) ∪ W6 P f (j + 3),
      G.Adj t b) ∧
    (∀ t ∈ T6 P f j, ∀ b ∈ W6 P f (j - 2) ∪ W6 P f (j - 1), ¬ G.Adj t b) := by
  have hA_of : ∀ {t} (ht : t ∈ T6 P f j) {b} (hbB : b ∈ P.BSet),
      (¬ G.Adj b t ∧ G.Adj b (fG f (j + 5)) ∧ G.Adj b (fG f (j + 1))) ∨
      (G.Adj b t ∧ ¬ G.Adj b (fG f (j + 5)) ∧ G.Adj b (fG f (j + 1))) ∨
      (G.Adj b t ∧ G.Adj b (fG f (j + 5)) ∧ ¬ G.Adj b (fG f (j + 1))) := by
    intro t ht b hbB
    obtain ⟨_, hbi⟩ := Set.mem_iUnion.mp hbB
    have ht' : t ∈ T6 P f (j + 0) := by simpa using ht
    exact (P.B_adj_two_of_triangle_in_D hG hK6 ht.1.1 (fG_mem f (j + 5)) (fG_mem f (j + 1))
      (T6_adj_shift j 0 5 ht') (T6_adj_shift j 0 1 ht')
      (complCycle_adj_add_add (fG f) j 5 1 (by decide) (by decide) (by decide)) hbi).1
  refine ⟨fun t ht b hb ↦ ?_, fun t ht b hb hadj ↦ ?_⟩
  · rcases hb with ((hb0 | hb1) | hb2) | hb3
    · exact (tri_fst_n2 (hA_of ht hb0.1)
        (fun h ↦ W6_nadj_shift j 0 5 (by simpa using hb0) h)).symm
    · exact (tri_fst_n2 (hA_of ht hb1.1) (fun h ↦ W6_nadj_shift j 1 5 hb1 h)).symm
    · exact (tri_fst_n3 (hA_of ht hb2.1) (fun h ↦ W6_nadj_shift j 2 1 hb2 h)).symm
    · exact (tri_fst_n3 (hA_of ht hb3.1) (fun h ↦ W6_nadj_shift j 3 1 hb3 h)).symm
  · rcases hb with hbm2 | hbm1
    · have hb4 : b ∈ W6 P f (j + 4) := by simpa [show j - 2 = j + 4 by abel] using hbm2
      exact tri_nfst_23 (hA_of ht hb4.1) (W6_adj_shift j 4 5 hb4) (W6_adj_shift j 4 1 hb4)
        hadj.symm
    · have hb5 : b ∈ W6 P f (j + 5) := by simpa [show j - 1 = j + 5 by abel] using hbm1
      exact tri_nfst_23 (hA_of ht hb5.1) (W6_adj_shift j 5 5 hb5) (W6_adj_shift j 5 1 hb5)
        hadj.symm

private lemma T6_adj_succ_imp {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6)
    {t t' : V} (ht : t ∈ T6 P f j) (ht' : t' ∈ T6 P f (j + 1)) (htt' : G.Adj t t') :
    P.BSet = W6 P f j ∪ W6 P f (j + 2) ∪ W6 P f (j + 4) := by
  have hno1 : W6 P f (j + 1) = ∅ := Set.eq_empty_of_forall_notMem fun b hb ↦ by
    obtain ⟨_, hbi⟩ := Set.mem_iUnion.mp hb.1
    have htb := (T6_adj_W6 hG hK6 f j).1 t ht b (.inl (.inl (.inr hb)))
    have ht'b := (T6_adj_W6 hG hK6 f (j + 1)).1 t' ht' b
      (.inl (.inl (.inl (by simpa using hb))))
    exact CliqueFree.not_three (P.D_N_b_cliqueFree_three hG hK6 hbi)
      (show (G.induce (P.D ∩ G.neighborSet b)).Adj
          ⟨t, ht.1.1, htb.symm⟩ ⟨t', ht'.1.1, ht'b.symm⟩ from htt')
      (show (G.induce (P.D ∩ G.neighborSet b)).Adj ⟨t, ht.1.1, htb.symm⟩
          ⟨fG f (j + 1), fG_mem f _, W6_adj_shift j 1 1 hb⟩ from
        T6_adj_shift j 0 1 (by simpa using ht))
      (show (G.induce (P.D ∩ G.neighborSet b)).Adj ⟨t', ht'.1.1, ht'b.symm⟩
          ⟨fG f (j + 1), fG_mem f _, W6_adj_shift j 1 1 hb⟩ from T6_adj_shift j 1 1 ht')
  have hno3 : W6 P f (j + 3) = ∅ := Set.eq_empty_of_forall_notMem fun b hb ↦ by
    obtain ⟨_, hbi⟩ := Set.mem_iUnion.mp hb.1
    have htb := (T6_adj_W6 hG hK6 f j).1 t ht b (.inr hb)
    have ht'b := (T6_adj_W6 hG hK6 f (j + 1)).1 t' ht' b
      (.inl (.inr (by simpa [show (j + 1) + 2 = j + 3 by abel] using hb)))
    have hrb : G.Adj b (fG f j) := by simpa using W6_adj_shift j 3 0 hb
    have htr : G.Adj t (fG f j) := by simpa using T6_adj_shift j 0 0 (by simpa using ht)
    exact CliqueFree.not_three (P.D_N_b_cliqueFree_three hG hK6 hbi)
      (show (G.induce (P.D ∩ G.neighborSet b)).Adj
          ⟨t, ht.1.1, htb.symm⟩ ⟨t', ht'.1.1, ht'b.symm⟩ from htt')
      (show (G.induce (P.D ∩ G.neighborSet b)).Adj
          ⟨t, ht.1.1, htb.symm⟩ ⟨fG f j, fG_mem f j, hrb⟩ from htr)
      (show (G.induce (P.D ∩ G.neighborSet b)).Adj
          ⟨t', ht'.1.1, ht'b.symm⟩ ⟨fG f j, fG_mem f j, hrb⟩ from
        by simpa using T6_adj_shift j 1 0 ht')
  have hno5 : W6 P f (j + 5) = ∅ := Set.eq_empty_of_forall_notMem fun b hb ↦ by
    obtain ⟨_, hbi⟩ := Set.mem_iUnion.mp hb.1
    have htb : ¬ G.Adj b t := fun h ↦ (T6_adj_W6 hG hK6 f j).2 t ht b
      (.inr (by simpa [show j - 1 = j + 5 by abel] using hb)) h.symm
    have ht'b : ¬ G.Adj b t' := fun h ↦ (T6_adj_W6 hG hK6 f (j + 1)).2 t' ht' b
      (.inl (by simpa [show (j + 1) - 2 = j + 5 by abel] using hb)) h.symm
    exact P.D_sdiff_N_isIndepSet hG hbi ⟨ht.1.1, htb⟩ ⟨ht'.1.1, ht'b⟩ htt'.ne htt'
  refine Set.Subset.antisymm (fun b hbB ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨k, hk⟩ := B_mem_W6 hG hK6 f hbB
    rcases fin6_cases_add j k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (.inl hk)
    · rw [hno1] at hk; exact hk.elim
    · exact .inl (.inr hk)
    · rw [hno3] at hk; exact hk.elim
    · exact .inr hk
    · rw [hno5] at hk; exact hk.elim
  · rcases hb with (hb | hb) | hb <;> exact hb.1

private def stepFin {n : ℕ} [NeZero n] (x : Fin n) (k : ℕ) : Fin n := x + Fin.ofNat n k

private lemma stepFin_zero {n : ℕ} [NeZero n] (x : Fin n) : stepFin x 0 = x := by
  apply Fin.ext; simp [stepFin]

private lemma stepFin_one {n : ℕ} [NeZero n] (x : Fin n) : stepFin x 1 = x + 1 := rfl

private lemma stepFin_succ {n : ℕ} [NeZero n] (x : Fin n) (k : ℕ) :
    stepFin x (k + 1) = stepFin x k + 1 := by
  apply Fin.ext
  simp [stepFin, Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

private lemma stepFin_ne {n : ℕ} [NeZero n] (x : Fin n) {a b : ℕ}
    (ha : a < n) (hb : b < n) (hab : a ≠ b) : stepFin x a ≠ stepFin x b := by
  intro h
  have hsub := congrArg (· - x) h
  simp only [stepFin, add_sub_cancel_left] at hsub
  have hv := congrArg Fin.val hsub
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hab hv

private lemma cycleGraph_adj_stepFin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) (k : ℕ) :
    (cycleGraph n).Adj (stepFin x k) (stepFin x (k + 1)) := by
  rw [stepFin_succ]; exact TauCeti.cycleGraph_adj_add_one hn _

private lemma cycleGraph_nadj_stepFin {n : ℕ} [NeZero n] (x : Fin n) {a b : ℕ}
    (ha : a + 1 < n) (hb : b + 1 < n) (h1 : a + 1 ≠ b) (h2 : b + 1 ≠ a) :
    ¬ (cycleGraph n).Adj (stepFin x a) (stepFin x b) := by
  intro hadj
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
  · exact stepFin_ne x ha (by omega) h1 (stepFin_succ x a ▸ h.symm)
  · exact stepFin_ne x hb (by omega) h2 (stepFin_succ x b ▸ h.symm)

private lemma cycleGraph_no_twins {n : ℕ} [NeZero n] (hn : 5 ≤ n) {u v : Fin n}
    (htw : ∀ w : Fin n, w ≠ u → w ≠ v → ((cycleGraph n).Adj u w ↔ (cycleGraph n).Adj v w)) :
    u = v := by
  by_contra huv
  let y : Fin n := u - 2
  have hy2 : stepFin y 2 = u := sub_add_cancel u 2
  have h1u : (cycleGraph n).Adj u (stepFin y 1) :=
    hy2 ▸ (cycleGraph_adj_stepFin (by omega) y 1).symm
  have h3u : (cycleGraph n).Adj u (stepFin y 3) := hy2 ▸ cycleGraph_adj_stepFin (by omega) y 2
  have h3ne : stepFin y 3 ≠ u := hy2 ▸ stepFin_ne y (by omega) (by omega) (by omega)
  by_cases hv1 : v = stepFin y 1
  · have h3v : stepFin y 3 ≠ v := hv1 ▸ stepFin_ne y (by omega) (by omega) (by omega)
    exact cycleGraph_nadj_stepFin y (by omega) (by omega) (by omega) (by omega)
      (hv1 ▸ (htw (stepFin y 3) h3ne h3v).mp h3u)
  · have h1ne : stepFin y 1 ≠ u := hy2 ▸ stepFin_ne y (by omega) (by omega) (by omega)
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
        ((htw (stepFin y 1) h1ne (fun h ↦ hv1 h.symm)).mp h1u) with h | h
    · have hv0 : v = stepFin y 0 := add_right_cancel (h.symm.trans (stepFin_succ y 0))
      have h3v : stepFin y 3 ≠ v := hv0 ▸ stepFin_ne y (by omega) (by omega) (by omega)
      exact cycleGraph_nadj_stepFin y (by omega) (by omega) (by omega) (by omega)
        (hv0 ▸ (htw (stepFin y 3) h3ne h3v).mp h3u)
    · exact huv ((h.trans (stepFin_succ y 1).symm).trans hy2).symm

private lemma cycleGraph_nonneighbor_adj_pair {n : ℕ} [NeZero n] (hn : 5 ≤ n) (i₀ : Fin n) :
    ∃ k₁ k₂ : Fin n, k₁ ≠ i₀ ∧ k₂ ≠ i₀ ∧
      ¬ (cycleGraph n).Adj i₀ k₁ ∧ ¬ (cycleGraph n).Adj i₀ k₂ ∧ (cycleGraph n).Adj k₁ k₂ := by
  have h0 : stepFin i₀ 0 = i₀ := stepFin_zero i₀
  exact ⟨stepFin i₀ 2, stepFin i₀ 3,
    fun h ↦ stepFin_ne i₀ (a := 2) (b := 0) (by omega) (by omega) (by omega) (h.trans h0.symm),
    fun h ↦ stepFin_ne i₀ (a := 3) (b := 0) (by omega) (by omega) (by omega) (h.trans h0.symm),
    fun h ↦ cycleGraph_nadj_stepFin i₀ (a := 0) (b := 2) (by omega) (by omega) (by omega) (by omega)
      (by rwa [h0]),
    fun h ↦ cycleGraph_nadj_stepFin i₀ (a := 0) (b := 3) (by omega) (by omega) (by omega) (by omega)
      (by rwa [h0]),
    cycleGraph_adj_stepFin (by omega) i₀ 2⟩

private lemma compl_cycleGraph_nonneighbor_adj_pair {n : ℕ} [NeZero n] (hn : 5 ≤ n) (i₀ : Fin n) :
    ∃ k₁ k₂ : Fin n, k₁ ≠ i₀ ∧ k₂ ≠ i₀ ∧
      ¬ (cycleGraph n)ᶜ.Adj i₀ k₁ ∧ ¬ (cycleGraph n)ᶜ.Adj i₀ k₂ ∧
      (cycleGraph n)ᶜ.Adj k₁ k₂ := by
  let x : Fin n := i₀ - 1
  have h1 : stepFin x 1 = i₀ := by rw [stepFin_one, sub_add_cancel]
  exact ⟨stepFin x 0, stepFin x 2,
    h1 ▸ stepFin_ne x (by omega) (by omega) (by omega),
    h1 ▸ stepFin_ne x (by omega) (by omega) (by omega),
    fun hc ↦ hc.2 (h1 ▸ (cycleGraph_adj_stepFin (by omega) x 0).symm),
    fun hc ↦ hc.2 (h1 ▸ cycleGraph_adj_stepFin (by omega) x 1),
    ⟨stepFin_ne x (by omega) (by omega) (by omega),
      cycleGraph_nadj_stepFin x (by omega) (by omega) (by omega) (by omega)⟩⟩

private lemma induce_D_isBerge {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (hbne : P.BSet.Nonempty)
    (hDC5free : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 5)) :
    PaperLib.SimpleGraph.IsBerge (G.induce P.D) := by
  rw [PaperLib.SimpleGraph.isBerge_iff_forall_isEmpty_cycleGraph_embedding]
  intro n hodd hn
  have : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · by_cases hn5 : n = 5
    · subst hn5; exact (isInducedSubgraphFree_iff _ _).mp hDC5free
    · have hn7 : 7 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
      refine ⟨fun g ↦ (hG.induce P.D).not_twoK2
        (g.map_adj_iff.mpr (cycleGraph_adj_stepFin (by omega) (0 : Fin n) 0))
        (g.map_adj_iff.mpr (cycleGraph_adj_stepFin (by omega) (0 : Fin n) 3))
        (mt g.map_adj_iff.mp
          (cycleGraph_nadj_stepFin (0 : Fin n) (by omega) (by omega) (by omega) (by omega)))
        (mt g.map_adj_iff.mp
          (cycleGraph_nadj_stepFin (0 : Fin n) (by omega) (by omega) (by omega) (by omega)))
        (mt g.map_adj_iff.mp
          (cycleGraph_nadj_stepFin (0 : Fin n) (by omega) (by omega) (by omega) (by omega)))
        (mt g.map_adj_iff.mp
          (cycleGraph_nadj_stepFin (0 : Fin n) (by omega) (by omega) (by omega) (by omega)))⟩
  · by_cases hn5 : n = 5
    · subst hn5
      refine ⟨fun g ↦ ((isInducedSubgraphFree_iff _ _).mp hDC5free).false
        ((compl_compl (G.induce P.D) ▸ Embedding.complEquiv g).comp
          cycleGraphFiveIsoCompl.toEmbedding)⟩
    · have hn7 : 7 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
      refine ⟨fun g ↦ (P.D_no_complCycle_ge_seven hG hK6 hbne hn7).false
        (compl_compl (G.induce P.D) ▸ Embedding.complEquiv g)⟩

private lemma W6_same_neighbors_in_D {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (hDC5free : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 5))
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) {b b' : V}
    (hb : b ∈ W6 P f j) (hb' : b' ∈ W6 P f j) {d : V} (hd : d ∈ P.D) :
    G.Adj b d ↔ G.Adj b' d := by
  by_cases hdr : d ∈ Set.range (fG f)
  · obtain ⟨k, rfl⟩ := hdr; exact (W6_adj_iff hb k).trans (W6_adj_iff hb' k).symm
  · rcases mem_S6_or_T6_of_D_sdiff_range hG hK6 hDC5free f ⟨hd, hdr⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨hBeq, hcomp, hanti⟩ := S6_nonempty_imp hG hK6 f k ⟨d, hk⟩
      rcases (hBeq ▸ hb.1 : b ∈ W6 P f k ∪ W6 P f (k + 2) ∪ W6 P f (k + 4)) with
          (hbk | hbk2) | hbk4
      · obtain rfl : j = k := by_contra fun h ↦ Set.disjoint_left.mp (W6_disj f h) hb hbk
        exact iff_of_false (fun h ↦ hanti d hk b hb h.symm) (fun h ↦ hanti d hk b' hb' h.symm)
      · obtain rfl : j = k + 2 := by_contra fun h ↦ Set.disjoint_left.mp (W6_disj f h) hb hbk2
        exact iff_of_true (hcomp d hk b (.inl hb)).symm (hcomp d hk b' (.inl hb')).symm
      · obtain rfl : j = k + 4 := by_contra fun h ↦ Set.disjoint_left.mp (W6_disj f h) hb hbk4
        exact iff_of_true (hcomp d hk b (.inr hb)).symm (hcomp d hk b' (.inr hb')).symm
    · obtain ⟨hcomp, hanti⟩ := T6_adj_W6 hG hK6 f k
      rcases fin6_cases_add k j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact iff_of_true (hcomp d hk b (.inl (.inl (.inl hb)))).symm
          (hcomp d hk b' (.inl (.inl (.inl hb')))).symm
      · exact iff_of_true (hcomp d hk b (.inl (.inl (.inr hb)))).symm
          (hcomp d hk b' (.inl (.inl (.inr hb')))).symm
      · exact iff_of_true (hcomp d hk b (.inl (.inr hb))).symm
          (hcomp d hk b' (.inl (.inr hb'))).symm
      · exact iff_of_true (hcomp d hk b (.inr hb)).symm (hcomp d hk b' (.inr hb')).symm
      · have hsub : b ∈ W6 P f (k - 2) := by simpa [show k - 2 = k + 4 by abel] using hb
        have hsub' : b' ∈ W6 P f (k - 2) := by simpa [show k - 2 = k + 4 by abel] using hb'
        exact iff_of_false (fun h ↦ hanti d hk b (.inl hsub) h.symm)
          (fun h ↦ hanti d hk b' (.inl hsub') h.symm)
      · have hsub : b ∈ W6 P f (k - 1) := by simpa [show k - 1 = k + 5 by abel] using hb
        have hsub' : b' ∈ W6 P f (k - 1) := by simpa [show k - 1 = k + 5 by abel] using hb'
        exact iff_of_false (fun h ↦ hanti d hk b (.inr hsub) h.symm)
          (fun h ↦ hanti d hk b' (.inr hsub') h.symm)

private lemma W6_union_D_colorable_three [Finite V] {P : C5Blowup G}
    (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6) (hbne : P.BSet.Nonempty)
    (hDC5free : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 5))
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) (j : Fin 6) :
    (G.induce (W6 P f j ∪ P.D)).Colorable 3 := by
  classical
  let X := W6 P f j ∪ P.D
  let H := G.induce X
  have htwins : ∀ u v : ↑X, u.1 ∈ W6 P f j → v.1 ∈ W6 P f j →
      ∀ w : ↑X, H.Adj u w ↔ H.Adj v w := by
    intro u v hu hv w
    rcases w.2 with hwW | hwD
    · exact iff_of_false (fun h ↦ W6_isIndepSet hG f j hu hwW (Subtype.coe_ne_coe.mpr h.ne) h)
        (fun h ↦ W6_isIndepSet hG f j hv hwW (Subtype.coe_ne_coe.mpr h.ne) h)
    · exact W6_same_neighbors_in_D hG hK6 hDC5free f j hu hv hwD
  have hDBerge := induce_D_isBerge hG hK6 hbne hDC5free
  have hBerge : PaperLib.SimpleGraph.IsBerge H := by
    rw [PaperLib.SimpleGraph.isBerge_iff_forall_isEmpty_cycleGraph_embedding]
    intro n hodd hn
    have : NeZero n := ⟨by omega⟩
    have hno_W : ∀ {G₀ : SimpleGraph (Fin n)},
        (∀ u v : Fin n, (∀ w : Fin n, w ≠ u → w ≠ v → (G₀.Adj u w ↔ G₀.Adj v w)) → u = v) →
        (∀ i₀ : Fin n, ∃ k₁ k₂ : Fin n, k₁ ≠ i₀ ∧ k₂ ≠ i₀ ∧
          ¬ G₀.Adj i₀ k₁ ∧ ¬ G₀.Adj i₀ k₂ ∧ G₀.Adj k₁ k₂) →
        ∀ (g : G₀ ↪g H) (i₀ : Fin n), (g i₀).1 ∉ W6 P f j := by
      intro G₀ hnotw hpair g i₀ hi₀
      have huniq : ∀ u v : Fin n, (g u).1 ∈ W6 P f j → (g v).1 ∈ W6 P f j → u = v :=
        fun u v hu hv ↦ hnotw u v fun w _ _ ↦ by
          rw [← g.map_adj_iff, ← g.map_adj_iff]; exact htwins (g u) (g v) hu hv (g w)
      obtain ⟨k₁, k₂, hk1ne, hk2ne, hn1, hn2, hk12⟩ := hpair i₀
      have hk1D : (g k₁).1 ∈ P.D := (g k₁).2.resolve_left fun h ↦ hk1ne (huniq k₁ i₀ h hi₀)
      have hk2D : (g k₂).1 ∈ P.D := (g k₂).2.resolve_left fun h ↦ hk2ne (huniq k₂ i₀ h hi₀)
      obtain ⟨_, hbi⟩ := Set.mem_iUnion.mp hi₀.1
      exact P.D_sdiff_N_isIndepSet hG hbi
        ⟨hk1D, fun h ↦ hn1 (g.map_adj_iff.mp (show H.Adj (g i₀) (g k₁) from h))⟩
        ⟨hk2D, fun h ↦ hn2 (g.map_adj_iff.mp (show H.Adj (g i₀) (g k₂) from h))⟩
        (Subtype.coe_ne_coe.mpr (g.injective.ne hk12.ne)) (g.map_adj_iff.mpr hk12)
    refine ⟨⟨fun g ↦ ?_⟩, ⟨fun g ↦ ?_⟩⟩
    · have hex := hno_W (fun _ _ ↦ cycleGraph_no_twins hn) (cycleGraph_nonneighbor_adj_pair hn) g
      let g' : cycleGraph n ↪g G.induce P.D :=
        { toFun := fun k ↦ ⟨(g k).1, (g k).2.resolve_left (hex k)⟩
          inj' := fun _ _ h ↦ g.injective (Subtype.ext (Subtype.mk.inj h))
          map_rel_iff' := g.map_adj_iff }
      exact ((PaperLib.SimpleGraph.isBerge_iff_forall_isEmpty_cycleGraph_embedding.mp hDBerge)
        n hodd hn).1.false g'
    · let gc : (cycleGraph n)ᶜ ↪g H := compl_compl H ▸ Embedding.complEquiv g
      have hex := hno_W (fun u v htw ↦ cycleGraph_no_twins hn fun w hwu hwv ↦ by
          have h := htw w hwu hwv
          simp only [compl_adj, hwu.symm, hwv.symm, ne_eq, not_false_eq_true, true_and,
            not_iff_not] at h
          exact h) (compl_cycleGraph_nonneighbor_adj_pair hn) gc
      let gc' : (cycleGraph n)ᶜ ↪g G.induce P.D :=
        { toFun := fun k ↦ ⟨(gc k).1, (gc k).2.resolve_left (hex k)⟩
          inj' := fun _ _ h ↦ gc.injective (Subtype.ext (Subtype.mk.inj h))
          map_rel_iff' := gc.map_adj_iff }
      exact ((PaperLib.SimpleGraph.isBerge_iff_forall_isEmpty_cycleGraph_embedding.mp hDBerge)
        n hodd hn).2.false (compl_compl (cycleGraph n) ▸ Embedding.complEquiv gc')
  have hcf4 : H.CliqueFree 4 := by
    intro s hs
    let sW := s.filter fun x ↦ x.1 ∈ W6 P f j
    rcases le_or_gt 2 sW.card with hge2 | _
    · obtain ⟨t, hts, ht2⟩ := Finset.exists_subset_card_eq hge2
      rcases Finset.card_eq_two.mp ht2 with ⟨u, v, huv, rfl⟩
      have hu := Finset.mem_filter.mp (hts (Finset.mem_insert.mpr (.inl rfl)))
      have hv := Finset.mem_filter.mp
        (hts (Finset.mem_insert.mpr (.inr (Finset.mem_singleton_self v))))
      exact W6_isIndepSet hG f j hu.2 hv.2 (Subtype.coe_ne_coe.mpr huv) (hs.1 hu.1 hv.1 huv)
    · by_cases h0 : sW.card = 0
      · have hsD : ∀ x ∈ s, x.1 ∈ P.D := fun x hx ↦ x.2.resolve_left fun hxW ↦
          Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp h0) x
            (Finset.mem_filter.mpr ⟨hx, hxW⟩)
        let fD : ↑P.D → ↑X := fun y ↦ ⟨y.1, .inr y.2⟩
        have hfD : Function.Injective fD :=
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↑X → V) h)
        let : Fintype ↑P.D := Fintype.ofFinite _
        let t : Finset ↑P.D := Finset.univ.filter fun y ↦ fD y ∈ s
        have himg : t.image fD = s := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, t]
          exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x.1, hsD x hx⟩, hx, rfl⟩⟩
        exact P.D_cliqueFree_four hG hK6 t
          ⟨fun _ ha _ hb hab ↦ hs.1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
            (hfD.ne hab), by rw [← Finset.card_image_of_injective t hfD, himg, hs.2]⟩
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by omega : sW.card = 1)
        have hbf := Finset.mem_filter.mp (hb ▸ Finset.mem_singleton_self b)
        obtain ⟨_, hbi⟩ := Set.mem_iUnion.mp hbf.2.1
        let fN : ↑(P.D ∩ G.neighborSet b.1) → ↑X := fun y ↦ ⟨y.1, .inr y.2.1⟩
        have hfN : Function.Injective fN :=
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↑X → V) h)
        let : Fintype ↑(P.D ∩ G.neighborSet b.1) := Fintype.ofFinite _
        let t : Finset ↑(P.D ∩ G.neighborSet b.1) := Finset.univ.filter fun y ↦ fN y ∈ s.erase b
        have himg : t.image fN = s.erase b := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, t]
          refine ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ?_⟩
          have hxs := (Finset.mem_erase.mp hx).2
          have hxne := (Finset.mem_erase.mp hx).1
          have hxD : x.1 ∈ P.D := x.2.resolve_left fun hxW ↦ hxne (by
            have h1 : x ∈ sW := Finset.mem_filter.mpr ⟨hxs, hxW⟩
            rwa [hb, Finset.mem_singleton] at h1)
          exact ⟨⟨x.1, hxD, hs.1 hbf.1 hxs hxne.symm⟩, hx, rfl⟩
        exact P.D_N_b_cliqueFree_three hG hK6 hbi t
          ⟨fun _ ha _ hc hac ↦ hs.1 (Finset.mem_erase.mp (Finset.mem_filter.mp ha).2).2
            (Finset.mem_erase.mp (Finset.mem_filter.mp hc).2).2 (hfN.ne hac),
            by rw [← Finset.card_image_of_injective t hfN, himg,
              Finset.card_erase_of_mem hbf.1, hs.2]⟩
  have hω3 : H.cliqueNum ≤ 3 := by
    obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
    by_contra! hgt
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (by rw [hs.2]; omega : 4 ≤ s.card)
    exact hcf4 t ⟨fun a ha b hb hab ↦ hs.1 (hts ha) (hts hb) hab, ht⟩
  exact hBerge.colorable_cliqueNum.mono hω3

private lemma no_dist2_adj_W6 {P : C5Blowup G} (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (f : (cycleGraph 6)ᶜ ↪g G.induce P.D) {i : Fin 5} {j k : Fin 6} {b b' : V}
    (hb : b ∈ P.B i) (hbW : b ∈ W6 P f j) (hb' : b' ∈ P.B (i + 2)) (hb'W : b' ∈ W6 P f k) :
    k ≠ j + 1 ∧ k ≠ j - 1 := by
  have hcomp_v : G.Adj b' (P.v (i - 1)) := by
    have hA := (P.B_adj_two_of_triangle_in_D hG hK6 (fG_mem f 0) (fG_mem f 2) (fG_mem f 4)
      (complCycle_adj_add (fG f) 0 2 (by decide) (by decide) (by decide))
      (complCycle_adj_add (fG f) 0 4 (by decide) (by decide) (by decide))
      (complCycle_adj_add_add (fG f) 0 2 4 (by decide) (by decide) (by decide)) hb').2.1
    exact hA _ (by rw [show (i + 2) + 2 = i - 1 by fin_cases i <;> decide]; exact P.v_mem _)
  have hnbv : ¬ G.Adj b (P.v (i - 1)) := hb.2.2.2.2.1 _ (P.v_mem _)
  have hstep : ∀ c₁ c₂ : Fin 6, G.Adj b' (fG f (j + c₁)) → ¬ G.Adj b (fG f (j + c₁)) →
      ¬ G.Adj b (fG f (j + c₂)) → ¬ G.Adj b' (fG f (j + c₂)) → False := by
    intro c₁ c₂ hc1 hn1 hn2 hn'2
    have hbb' : G.Adj b b' := by
      rcases triangle_dominating hG.k3PlusP1
          (P.D_complete_A hG (fG_mem f (j + c₁)) (P.v_mem (i - 1))).symm
          hcomp_v.symm hc1.symm b with h | h | h
      · exact absurd h hnbv
      · exact absurd h hn1
      · exact h
    rcases P.B_adj_pair_dominates_D hG hb hb' hbb' (fG_mem f (j + c₂)) with h | h
    · exact hn2 h
    · exact hn'2 h
  refine ⟨?_, ?_⟩ <;> rintro rfl
  · exact hstep 4 5 (W6_adj_shift j 1 4 hb'W) (fun h ↦ W6_nadj_shift j 0 4 (by simpa using hbW) h)
      (fun h ↦ W6_nadj_shift j 0 5 (by simpa using hbW) h) (fun h ↦ W6_nadj_shift j 1 5 hb'W h)
  · have hb'5 : b' ∈ W6 P f (j + 5) := by simpa [show j - 1 = j + 5 by abel] using hb'W
    exact hstep 5 4 (W6_adj_shift j 5 5 hb'5) (fun h ↦ W6_nadj_shift j 0 5 (by simpa using hbW) h)
      (fun h ↦ W6_nadj_shift j 0 4 (by simpa using hbW) h) (fun h ↦ W6_nadj_shift j 5 4 hb'5 h)

private lemma not_forall_B_not_subset_W6 {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (f : (cycleGraph 6)ᶜ ↪g G.induce P.D)
    (hno : ∀ i : Fin 5, ∀ j : Fin 6, ¬ (P.B i ⊆ W6 P f j)) : False := by
  classical
  let supp : Fin 5 → Fin 6 → Bool := fun i j ↦ decide (∃ b, b ∈ P.B i ∧ b ∈ W6 P f j)
  have hsupp : ∀ i j, supp i j = true ↔ ∃ b, b ∈ P.B i ∧ b ∈ W6 P f j := fun _ _ ↦
    decide_eq_true_iff
  have hsub_empty : ∀ i j₁, (∀ k ≠ j₁, supp i k = false) → False := fun i j₁ hk ↦ hno i j₁
    fun b hbi ↦ by
      obtain ⟨k, hk'⟩ := B_mem_W6 hG hK6 f (Set.mem_iUnion.mpr ⟨i, hbi⟩)
      by_cases hkj : k = j₁
      · exact hkj ▸ hk'
      · exact (Bool.false_ne_true ((hk k hkj).symm.trans ((hsupp i k).mpr ⟨b, hbi, hk'⟩))).elim
  have htwo : ∀ i : Fin 5, ∃ j₁ j₂ : Fin 6, j₁ ≠ j₂ ∧ supp i j₁ = true ∧ supp i j₂ = true := by
    intro i
    by_cases h1 : ∃ j₁ : Fin 6, supp i j₁ = true
    · obtain ⟨j₁, hj₁⟩ := h1
      refine ⟨j₁, ?_⟩; by_contra! huniq
      exact hsub_empty i j₁ fun k hkj ↦ Bool.eq_false_iff.mpr fun h ↦ huniq k hkj.symm hj₁ h
    · push Not at h1
      exact (hsub_empty i 0 fun k _ ↦ Bool.eq_false_iff.mpr (h1 k)).elim
  have hadj_disj : ∀ (i : Fin 5) (j : Fin 6), ¬ (supp i j = true ∧ supp (i + 1) j = true) := by
    rintro i j ⟨h1, h2⟩
    obtain ⟨b, hbi, hbW⟩ := (hsupp i j).mp h1
    obtain ⟨b', hb'i, hb'W⟩ := (hsupp (i + 1) j).mp h2
    have hne : b ≠ b' := fun h ↦
      Set.disjoint_left.mp (P.B_disj_B (fin5_ne_add_one i)) hbi (h ▸ hb'i)
    exact W6_isIndepSet hG f j hbW hb'W hne (P.B_complete_B_succ hG i hbi hb'i)
  have hd2_no : ∀ (i : Fin 5) (j k : Fin 6),
      supp i j = true → supp (i + 2) k = true → k ≠ j + 1 ∧ k ≠ j - 1 := by
    intro i j k h1 h2
    obtain ⟨b, hbi, hbW⟩ := (hsupp i j).mp h1
    obtain ⟨b', hb'i, hb'W⟩ := (hsupp (i + 2) k).mp h2
    exact no_dist2_adj_W6 hG hK6 f hbi hbW hb'i hb'W
  have hno_two : ∀ (i : Fin 5) (a : Fin 6), ¬ (supp i a = true ∧ supp i (a + 2) = true) := by
    rintro i a ⟨h1, h2⟩
    obtain ⟨x, hx0, hxW⟩ := (hsupp i a).mp h1
    obtain ⟨y, hy0, hyW⟩ := (hsupp i (a + 2)).mp h2
    have hne : x ≠ y := fun h ↦ Set.disjoint_left.mp (W6_disj f (fin6_ne_add_two a)) hxW (h ▸ hyW)
    exact P.B_isIndepSet hG i hx0 hy0 hne (W6_complete_add_two hG f a hxW hyW)
  have hdec_opp : ∀ x c : Fin 6, c ≠ x + 1 → c ≠ x - 1 → c ≠ (x + 3) + 1 →
      c ≠ (x + 3) - 1 → c = x ∨ c = x + 3 := by decide
  have hno_consec : ∀ (i : Fin 5) (j : Fin 6),
      ¬ (supp i j = true ∧ supp i (j + 1) = true) := by
    rintro i j ⟨h1, h2⟩
    have hd2_sub : ∀ k : Fin 6, supp (i + 2) k = true → k = j + 3 ∨ k = j + 4 := by
      intro k hk
      have p1 := hd2_no i j k h1 hk; have p2 := hd2_no i (j + 1) k h2 hk
      have hdec : ∀ a c : Fin 6, c ≠ a + 1 → c ≠ a - 1 → c ≠ (a + 1) + 1 →
          c ≠ (a + 1) - 1 → c = a + 3 ∨ c = a + 4 := by decide
      exact hdec j k p1.1 p1.2 p2.1 p2.2
    obtain ⟨x, y, hxy, hx, hy⟩ := htwo (i + 2)
    have h34 : supp (i + 2) (j + 3) = true ∧ supp (i + 2) (j + 4) = true := by
      rcases hd2_sub x hx with rfl | rfl <;> rcases hd2_sub y hy with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨hx, hy⟩
      · exact ⟨hy, hx⟩
      · exact absurd rfl hxy
    obtain ⟨z, _, _, hz, _⟩ := htwo (i + 4)
    have p3 := hd2_no (i + 2) (j + 3) z h34.1 ((fin5_add2_add2 i).symm ▸ hz)
    have p4 := hd2_no (i + 2) (j + 4) z h34.2 ((fin5_add2_add2 i).symm ▸ hz)
    have hdec2 : ∀ a c : Fin 6, c ≠ (a + 3) + 1 → c ≠ (a + 3) - 1 →
        c ≠ (a + 4) + 1 → c ≠ (a + 4) - 1 → c = a ∨ c = a + 1 := by decide
    rcases hdec2 j z p3.1 p3.2 p4.1 p4.2 with rfl | rfl
    · exact hadj_disj (i + 4) z ⟨hz, (fin5_add4_add1 i).symm ▸ h1⟩
    · exact hadj_disj (i + 4) (j + 1) ⟨hz, (fin5_add4_add1 i).symm ▸ h2⟩
  obtain ⟨a, b, hab, ha, hb⟩ := htwo 0
  have hb_eq : b = a + 3 := by
    have h1 : b ≠ a + 1 := fun h ↦ hno_consec 0 a ⟨ha, h ▸ hb⟩
    have h2 : a ≠ b + 1 := fun h ↦ hno_consec 0 b ⟨hb, h ▸ ha⟩
    have h3 : b ≠ a + 2 := fun h ↦ hno_two 0 a ⟨ha, h ▸ hb⟩
    have h4 : a ≠ b + 2 := fun h ↦ hno_two 0 b ⟨hb, h ▸ ha⟩
    have hdec : ∀ x y : Fin 6, x ≠ y → y ≠ x + 1 → x ≠ y + 1 → y ≠ x + 2 → x ≠ y + 2 →
        y = x + 3 := by decide
    exact hdec a b hab h1 h2 h3 h4
  subst hb_eq
  have hd2_02 : ∀ c : Fin 6, supp 2 c = true → c = a ∨ c = a + 3 := fun c hc ↦
    let p1 := hd2_no 0 a c ha hc; let p2 := hd2_no 0 (a + 3) c hb hc
    hdec_opp a c p1.1 p1.2 p2.1 p2.2
  obtain ⟨c₁, c₂, hc12, hc1, hc2⟩ := htwo 2
  have ha3_2 : supp 2 a = true ∧ supp 2 (a + 3) = true := by
    rcases hd2_02 c₁ hc1 with rfl | rfl <;> rcases hd2_02 c₂ hc2 with rfl | rfl
    · exact absurd rfl hc12
    · exact ⟨hc1, hc2⟩
    · exact ⟨hc2, hc1⟩
    · exact absurd rfl hc12
  obtain ⟨d, _, _, hd, _⟩ := htwo 4
  have p1 := hd2_no 2 a d ha3_2.1 (by simpa using hd)
  have p2 := hd2_no 2 (a + 3) d ha3_2.2 (by simpa using hd)
  rcases hdec_opp a d p1.1 p1.2 p2.1 p2.2 with rfl | rfl
  · exact hadj_disj 4 d ⟨hd, (show (4 : Fin 5) + 1 = 0 by decide) ▸ ha⟩
  · exact hadj_disj 4 (a + 3) ⟨hd, (show (4 : Fin 5) + 1 = 0 by decide) ▸ hb⟩

/-- **Case 2 of Lemma `\label{thm:ghasc5}`**: if `G` is
`(2K_2, K_3 + K_1, C_5 + K_1, K_6)`-free, `P : C5Blowup G`, `[B_i, B_{i+2}]` is
not anticomplete for any `i`, `G[D]` is `C_5`-free, and `G[D]` contains an induced
`\overline{C_6}`, then `G` is `7`-colorable. -/
theorem colorable_seven_of_case2 [Finite V] {G : SimpleGraph V} (P : C5Blowup G)
    (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (hBne : ∀ i : Fin 5, ¬ IsAntiCompleteBetween G (P.B i) (P.B (i + 2)))
    (hDC5free : (G.induce P.D).IsInducedSubgraphFree (cycleGraph 5))
    (hDC6bar : Nonempty ((cycleGraph 6)ᶜ ↪g G.induce P.D)) :
    G.Colorable 7 := by
  obtain ⟨f⟩ := hDC6bar
  have hBne0 : (P.B 0).Nonempty := by
    by_contra! h
    exact hBne 0 (by rw [h]; exact isAntiCompleteBetween_empty_left _)
  have hbne : P.BSet.Nonempty := let ⟨b, hb⟩ := hBne0; ⟨b, Set.mem_iUnion.mpr ⟨0, hb⟩⟩
  by_cases hsub : ∃ (i : Fin 5) (j : Fin 6), P.B i ⊆ W6 P f j
  · obtain ⟨i, j, hij⟩ := hsub
    have h3 : (G.induce (P.B i ∪ P.D)).Colorable 3 :=
      (W6_union_D_colorable_three hG hK6 hbne hDC5free f j).induce_mono
        (Set.union_subset_union_left P.D hij)
    let X : Set V := P.ASet ∪ (P.BSet \ P.B i)
    have hX_sub : X ⊆ P.ASet ∪ P.BSet :=
      Set.union_subset Set.subset_union_left (Set.sdiff_subset.trans Set.subset_union_right)
    have hX_disj : X ∩ P.B i = ∅ := Set.eq_empty_of_forall_notMem fun u ⟨huX, huB⟩ ↦ by
      rcases huX with huA | ⟨_, hnotB⟩
      · exact Set.disjoint_left.mp (P.B_disj_A i) huB huA
      · exact hnotB huB
    have hanti : IsAntiCompleteBetween G (X ∩ P.B i) (X ∩ P.B (i + 2)) := by
      rw [hX_disj]; exact isAntiCompleteBetween_empty_left _
    have h4 : (G.induce X).Colorable 4 :=
      (P.colorable_three_or_four_of_sub_AB hG hX_sub i hanti).1
    refine colorable_of_union_induce (fun u ↦ ?_) h4 h3
    rcases P.part_mem hG u with huA | huB | huD
    · exact .inl (.inl huA)
    · by_cases hbi : u ∈ P.B i
      · exact .inr (.inl hbi)
      · exact .inl (.inr ⟨huB, hbi⟩)
    · exact .inr (.inr huD)
  · push Not at hsub
    exact (not_forall_B_not_subset_W6 hG hK6 f hsub).elim

end Case2

end C5Blowup

end Papers.arxiv_2204_08631
