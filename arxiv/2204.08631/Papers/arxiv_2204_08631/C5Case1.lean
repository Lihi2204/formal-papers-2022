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

/-!
# Case 1 of Lemma `thm:ghasc5`: `G[D]` Contains a `C_5`

Formalization of Case 1 in the proof of Lemma `\label{thm:ghasc5}` from
Section 2.2 of `arXiv:2204.08631v1` (*Coloring ($P_5$, kite)-free graphs*, Huang–Ju–Karthick):
if `G` is `(2K_2, K_3 + K_1, C_5 + K_1, K_6)`-free with maximal `C_5`-blowup `P` such that
`P.D ≠ ∅`, `[P.B_i, P.B_{i+2}]` is not anticomplete for any `i`, and `G[P.D]` contains an induced
`C_5`, then `G` is `7`-colorable.

## Main declarations

- `Papers.arxiv_2204_08631.C5Blowup.colorable_seven_of_case1`

## Source correspondence

- `main.tex`, Section 2.2 (`\label{C5-case1}`, lines 667–730):
  Claims `(i)`–`(iv)`, Case 1.1, and Case 1.2.

## Formalization Notes

- None affecting provability (a minor index slip printing `B ∩ B'_2 ≠ ∅` instead of
  `B ∩ B'_4 ≠ ∅` in Case 1.2 at line 726 of `main.tex` is
  handled directly via Claim `(iv)` at `k + 3` for `k = 1`).
-/

public section

namespace Papers.arxiv_2204_08631

open SimpleGraph

namespace C5Blowup

section Case1Helpers

variable {V : Type*} {G : SimpleGraph V}

private lemma B_mem_ne {P : C5Blowup G} {i j : Fin 5} {x : V}
    (hi : x ∈ P.B i) (hj : x ∈ P.B j) (hij : i ≠ j) : False :=
  Set.disjoint_left.mp (P.B_disj_B hij) hi hj

private def c5Shift (P : C5Blowup G) (k : Fin 5) : C5Blowup G where
  A i := P.A (i + k)
  v i := P.v (i + k)
  v_mem i := P.v_mem (i + k)
  disj i j hij := P.disj (i + k) (j + k) fun h ↦ hij (add_right_cancel h)
  complete_adj i a ha b hb :=
    P.complete_adj (i + k) a ha b (by rwa [add_right_comm])
  anticomplete_nonadj i a ha b hb :=
    P.anticomplete_nonadj (i + k) a ha b (by rwa [add_right_comm])
  max_blowup i x hx h := by
    have hx' : x ∉ P.ASet := fun hA ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hA
      exact hx (Set.mem_iUnion.mpr ⟨j - k, by simpa [sub_add_cancel] using hj⟩)
    refine P.max_blowup (i + k) x hx' ⟨?_, ?_, h.2.2.1, ?_, ?_⟩
    · intro a ha; exact h.1 a (by rwa [sub_add_eq_add_sub])
    · intro a ha; exact h.2.1 a (by rwa [add_right_comm])
    · intro a ha; exact h.2.2.2.1 a (by rwa [add_right_comm])
    · intro a ha; exact h.2.2.2.2 a (by rwa [sub_add_eq_add_sub])

private lemma c5Shift_A (P : C5Blowup G) (k i : Fin 5) :
    (c5Shift P k).A i = P.A (i + k) := rfl

private lemma c5Shift_ASet (P : C5Blowup G) (k : Fin 5) :
    (c5Shift P k).ASet = P.ASet := by
  ext x
  refine ⟨fun hx ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp hx; Set.mem_iUnion.mpr ⟨j + k, hj⟩,
    fun hx ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      Set.mem_iUnion.mpr ⟨j - k, by simpa [c5Shift_A] using hj⟩⟩

private lemma c5Shift_B (P : C5Blowup G) (k i : Fin 5) :
    (c5Shift P k).B i = P.B (i + k) := by
  ext u
  change (u ∉ (c5Shift P k).ASet ∧ (∃ a ∈ (c5Shift P k).A i, G.Adj u a) ∧
      (∃ a ∈ (c5Shift P k).A (i - 2), G.Adj u a) ∧
      (∃ a ∈ (c5Shift P k).A (i + 2), G.Adj u a) ∧
      (∀ a ∈ (c5Shift P k).A (i - 1), ¬ G.Adj u a) ∧
      (∀ a ∈ (c5Shift P k).A (i + 1), ¬ G.Adj u a)) ↔
    (u ∉ P.ASet ∧ (∃ a ∈ P.A (i + k), G.Adj u a) ∧
      (∃ a ∈ P.A (i + k - 2), G.Adj u a) ∧ (∃ a ∈ P.A (i + k + 2), G.Adj u a) ∧
      (∀ a ∈ P.A (i + k - 1), ¬ G.Adj u a) ∧ (∀ a ∈ P.A (i + k + 1), ¬ G.Adj u a))
  rw [c5Shift_ASet]
  simp only [c5Shift_A, add_right_comm, sub_add_eq_add_sub]

private lemma c5Shift_BSet (P : C5Blowup G) (k : Fin 5) :
    (c5Shift P k).BSet = P.BSet := by
  ext x
  refine ⟨fun hx ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      Set.mem_iUnion.mpr ⟨j + k, c5Shift_B P k j ▸ hj⟩,
    fun hx ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      Set.mem_iUnion.mpr ⟨j - k, by rw [c5Shift_B, sub_add_cancel]; exact hj⟩⟩

private lemma c5Shift_D (P : C5Blowup G) (k : Fin 5) :
    (c5Shift P k).D = P.D := by
  ext u
  change (u ∉ (c5Shift P k).ASet ∧ ∀ i, ∃ a ∈ (c5Shift P k).A i, G.Adj u a) ↔
    (u ∉ P.ASet ∧ ∀ i, ∃ a ∈ P.A i, G.Adj u a)
  rw [c5Shift_ASet]
  exact and_congr_right fun _ ↦
    ⟨fun h i ↦ by simpa [c5Shift_A, sub_add_cancel] using h (i - k), fun h i ↦ h (i + k)⟩

private lemma c5Shift_B_anticomplete_neg {P : C5Blowup G}
    (hBne : ∀ i : Fin 5, ¬ IsAntiCompleteBetween G (P.B i) (P.B (i + 2))) (k : Fin 5) :
    ∀ i : Fin 5, ¬ IsAntiCompleteBetween G ((c5Shift P k).B i) ((c5Shift P k).B (i + 2)) :=
  fun i ↦ by simpa [c5Shift_B, add_right_comm] using hBne (i + k)

private def c5Reverse (P : C5Blowup G) : C5Blowup G where
  A i := P.A (-i)
  v i := P.v (-i)
  v_mem i := P.v_mem (-i)
  disj i j hij := P.disj (-i) (-j) fun h ↦ hij (neg_inj.mp h)
  complete_adj i a ha b hb :=
    P.complete_sub (-i) ha (by rwa [show (-i) - 1 = -(i + 1) by fin_cases i <;> decide])
  anticomplete_nonadj i a ha b hb :=
    P.anticomplete_sub2 (-i) ha (by rwa [show (-i) - 2 = -(i + 2) by fin_cases i <;> decide])
  max_blowup i x hx h := by
    have hx' : x ∉ P.ASet := fun hA ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hA
      exact hx (Set.mem_iUnion.mpr ⟨-j, by simpa using hj⟩)
    refine P.max_blowup (-i) x hx' ⟨?_, ?_, h.2.2.1, ?_, ?_⟩
    · intro a ha; exact h.2.1 a (by rwa [show -(i + 1) = -i - 1 by fin_cases i <;> decide])
    · intro a ha; exact h.1 a (by rwa [show -(i - 1) = -i + 1 by fin_cases i <;> decide])
    · intro a ha; exact h.2.2.2.2 a (by rwa [show -(i - 2) = -i + 2 by fin_cases i <;> decide])
    · intro a ha; exact h.2.2.2.1 a (by rwa [show -(i + 2) = -i - 2 by fin_cases i <;> decide])

private lemma c5Reverse_A (P : C5Blowup G) (i : Fin 5) :
    (c5Reverse P).A i = P.A (-i) := rfl

private lemma c5Reverse_ASet (P : C5Blowup G) :
    (c5Reverse P).ASet = P.ASet := by
  ext x
  refine ⟨fun hx ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp hx; Set.mem_iUnion.mpr ⟨-j, hj⟩,
    fun hx ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      Set.mem_iUnion.mpr ⟨-j, by simpa [c5Reverse_A] using hj⟩⟩

private lemma c5Reverse_B (P : C5Blowup G) (i : Fin 5) :
    (c5Reverse P).B i = P.B (-i) := by
  ext u
  have h1 : -(i - 2) = -i + 2 := by fin_cases i <;> decide
  have h2 : -(i + 2) = -i - 2 := by fin_cases i <;> decide
  have h3 : -(i - 1) = -i + 1 := by fin_cases i <;> decide
  have h4 : -(i + 1) = -i - 1 := by fin_cases i <;> decide
  change (u ∉ (c5Reverse P).ASet ∧ (∃ a ∈ (c5Reverse P).A i, G.Adj u a) ∧
      (∃ a ∈ (c5Reverse P).A (i - 2), G.Adj u a) ∧
      (∃ a ∈ (c5Reverse P).A (i + 2), G.Adj u a) ∧
      (∀ a ∈ (c5Reverse P).A (i - 1), ¬ G.Adj u a) ∧
      (∀ a ∈ (c5Reverse P).A (i + 1), ¬ G.Adj u a)) ↔
    (u ∉ P.ASet ∧ (∃ a ∈ P.A (-i), G.Adj u a) ∧
      (∃ a ∈ P.A (-i - 2), G.Adj u a) ∧ (∃ a ∈ P.A (-i + 2), G.Adj u a) ∧
      (∀ a ∈ P.A (-i - 1), ¬ G.Adj u a) ∧ (∀ a ∈ P.A (-i + 1), ¬ G.Adj u a))
  rw [c5Reverse_ASet]
  simp only [c5Reverse_A, h1, h2, h3, h4]
  tauto

private lemma c5Reverse_BSet (P : C5Blowup G) :
    (c5Reverse P).BSet = P.BSet := by
  ext x
  refine ⟨fun hx ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      Set.mem_iUnion.mpr ⟨-j, c5Reverse_B P j ▸ hj⟩,
    fun hx ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      Set.mem_iUnion.mpr ⟨-j, by rw [c5Reverse_B, neg_neg]; exact hj⟩⟩

private lemma c5Reverse_D (P : C5Blowup G) :
    (c5Reverse P).D = P.D := by
  ext u
  change (u ∉ (c5Reverse P).ASet ∧ ∀ i, ∃ a ∈ (c5Reverse P).A i, G.Adj u a) ↔
    (u ∉ P.ASet ∧ ∀ i, ∃ a ∈ P.A i, G.Adj u a)
  rw [c5Reverse_ASet]
  exact and_congr_right fun _ ↦
    ⟨fun h i ↦ by simpa [c5Reverse_A] using h (-i), fun h i ↦ h (-i)⟩

private lemma fin5_cycle_no_alt (p : Fin 5 → Prop) (hp : ∀ i : Fin 5, p i ↔ ¬ p (i + 1)) :
    False := by
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3; have h4 := hp 4
  rw [show (4 + 1 : Fin 5) = 0 by decide] at h4
  tauto

private lemma fin5_bool_classify (b0 b1 b2 b3 b4 : Bool)
    (h : ∀ r : Fin 5, !(![b0, b1, b2, b3, b4] r && ![b0, b1, b2, b3, b4] (r + 1)) = true) :
    (∀ r : Fin 5, ![b0, b1, b2, b3, b4] r = false) ∨
    (∃ a : Fin 5, ![b0, b1, b2, b3, b4] a = true ∧
      ∀ r : Fin 5, ![b0, b1, b2, b3, b4] r = true → r = a) ∨
    (∃ k : Fin 5, ![b0, b1, b2, b3, b4] k = true ∧ ![b0, b1, b2, b3, b4] (k + 2) = true ∧
      ∀ r : Fin 5, ![b0, b1, b2, b3, b4] r = true → r = k ∨ r = k + 2) := by
  revert b0 b1 b2 b3 b4 h; decide

private lemma fin5_bool_subset_pair (b0 b1 b2 b3 b4 : Bool)
    (h : ∀ r : Fin 5, !(![b0, b1, b2, b3, b4] r && ![b0, b1, b2, b3, b4] (r + 1)) = true) :
    ∃ j : Fin 5, ∀ r : Fin 5, ![b0, b1, b2, b3, b4] r = true → r = j ∨ r = j + 2 := by
  revert b0 b1 b2 b3 b4 h; decide

private lemma fin5_indep_nonconsec {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    {S : Set V} (hS : G.IsIndepSet S) (p : Fin 5 → Bool)
    (hp : ∀ r : Fin 5, p r = true ↔ (S ∩ P.B r).Nonempty) :
    ∀ r : Fin 5, !(p r && p (r + 1)) = true := by
  intro r; by_contra h
  have h1 : p r = true ∧ p (r + 1) = true := by
    revert h; cases p r <;> cases p (r + 1) <;> decide
  obtain ⟨x, hxS, hxB⟩ := (hp r).mp h1.1
  obtain ⟨y, hyS, hyB⟩ := (hp (r + 1)).mp h1.2
  have hadj := P.B_complete_B_succ hG r hxB hyB
  exact hS hxS hyS hadj.ne hadj

private lemma fin5_indep_BSet_subset {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    {S : Set V} (hSind : G.IsIndepSet S) (hSB : S ⊆ P.BSet) :
    ∃ j : Fin 5, S ⊆ P.B j ∪ P.B (j + 2) := by
  classical
  let p : Fin 5 → Bool := fun r ↦ decide (S ∩ P.B r).Nonempty
  have hp_eq : ![p 0, p 1, p 2, p 3, p 4] = p := by ext i; fin_cases i <;> rfl
  have hp_iff : ∀ r : Fin 5, p r = true ↔ (S ∩ P.B r).Nonempty :=
    fun _ ↦ ⟨of_decide_eq_true, decide_eq_true⟩
  have hnc := fin5_indep_nonconsec (P := P) hG hSind p hp_iff
  obtain ⟨j, hj⟩ := fin5_bool_subset_pair (p 0) (p 1) (p 2) (p 3) (p 4)
    (by simpa [hp_eq] using hnc)
  refine ⟨j, fun x hx ↦ ?_⟩
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hSB hx)
  have hpr : p r = true := (hp_iff r).mpr ⟨x, hx, hr⟩
  rcases hj r (by simpa [hp_eq] using hpr) with rfl | rfl
  · exact .inl hr
  · exact .inr hr

private lemma fin5_pair_disjoint_cases {a b : Fin 5} (hab : a ≠ b) :
    ∃ k m : Fin 5, (a = k ∨ a = k + 2) ∧ (b = m ∨ b = m + 2) ∧
      k ≠ m ∧ k ≠ m + 2 ∧ k + 2 ≠ m ∧ k + 2 ≠ m + 2 := by
  revert a b hab; decide

private lemma fin5_sing_pair_disjoint {a m : Fin 5} (h1 : a ≠ m) (h2 : a ≠ m + 2) :
    ∃ k : Fin 5, (a = k ∨ a = k + 2) ∧ k ≠ m ∧ k ≠ m + 2 ∧ k + 2 ≠ m ∧ k + 2 ≠ m + 2 := by
  revert a m h1 h2; decide

private lemma fin5_disj_pairs_rel {k m : Fin 5} (h1 : k ≠ m) (h2 : k ≠ m + 2)
    (h3 : k + 2 ≠ m) (h4 : k + 2 ≠ m + 2) : m = k + 1 ∨ m = k - 1 := by
  revert k m h1 h2 h3 h4; decide

private lemma fin5_ne_cases {i j : Fin 5} (hji : j ≠ i) :
    j = i + 1 ∨ j = i + 2 ∨ j = i - 1 ∨ j = i - 2 := by
  revert i j hji; decide

private lemma fin5_ne_split {k m : Fin 5} (hkm : m ≠ k) :
    (m = k + 1 ∨ m = k + 3) ∨ (m = k + 2 ∨ m = k + 4) := by
  revert k m hkm; decide

private lemma fin5_consec_same_bool (b0 b1 b2 b3 b4 : Bool) :
    ∃ j : Fin 5, ![b0, b1, b2, b3, b4] j = ![b0, b1, b2, b3, b4] (j + 1) := by
  revert b0 b1 b2 b3 b4; decide

private lemma fin5_align_two_indep_BSet {P : C5Blowup G} (hG : IsReducedP5KiteFree G)
    {S₁ S₂ : Set V} (h1 : G.IsIndepSet S₁) (h2 : G.IsIndepSet S₂)
    (h1B : S₁ ⊆ P.BSet) (h2B : S₂ ⊆ P.BSet)
    (hcomp : ∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y) :
    ∃ P' : C5Blowup G, P'.ASet = P.ASet ∧ P'.BSet = P.BSet ∧ P'.D = P.D ∧
      S₁ ⊆ P'.B 0 ∪ P'.B 2 ∧ S₂ ⊆ P'.B 1 ∪ P'.B 3 := by
  classical
  let u : Fin 5 → Bool := fun r ↦ decide (S₁ ∩ P.B r).Nonempty
  let w : Fin 5 → Bool := fun r ↦ decide (S₂ ∩ P.B r).Nonempty
  have hu_eq : ![u 0, u 1, u 2, u 3, u 4] = u := by ext i; fin_cases i <;> rfl
  have hw_eq : ![w 0, w 1, w 2, w 3, w 4] = w := by ext i; fin_cases i <;> rfl
  have hu_iff : ∀ r : Fin 5, u r = true ↔ (S₁ ∩ P.B r).Nonempty :=
    fun _ ↦ ⟨of_decide_eq_true, decide_eq_true⟩
  have hw_iff : ∀ r : Fin 5, w r = true ↔ (S₂ ∩ P.B r).Nonempty :=
    fun _ ↦ ⟨of_decide_eq_true, decide_eq_true⟩
  have hdisj_uw : ∀ r : Fin 5, u r = true → w r = true → False := fun r hur hwr ↦ by
    obtain ⟨x, hx1, hxB⟩ := (hu_iff r).mp hur
    obtain ⟨y, hy2, hyB⟩ := (hw_iff r).mp hwr
    have hadj := hcomp x hx1 y hy2
    exact P.B_isIndepSet hG r hxB hyB hadj.ne hadj
  have hcu := fin5_bool_classify (u 0) (u 1) (u 2) (u 3) (u 4)
    (by simpa [hu_eq] using fin5_indep_nonconsec (P := P) hG h1 u hu_iff)
  have hcw := fin5_bool_classify (w 0) (w 1) (w 2) (w 3) (w 4)
    (by simpa [hw_eq] using fin5_indep_nonconsec (P := P) hG h2 w hw_iff)
  rw [hu_eq] at hcu; rw [hw_eq] at hcw
  have hpair : ∃ k m : Fin 5, (∀ r, u r = true → r = k ∨ r = k + 2) ∧
      (∀ r, w r = true → r = m ∨ r = m + 2) ∧
      k ≠ m ∧ k ≠ m + 2 ∧ k + 2 ≠ m ∧ k + 2 ≠ m + 2 := by
    rcases hcu with hu0 | ⟨a, hua_t, hua⟩ | ⟨k, huk, huk2, hukp⟩
    · rcases hcw with hw0 | ⟨b, _, hwb⟩ | ⟨m, _, _, hwmp⟩
      · exact ⟨0, 1, fun r hr ↦ by simp [hu0] at hr, fun r hr ↦ by simp [hw0] at hr,
          by decide, by decide, by decide, by decide⟩
      · refine ⟨b + 1, b, fun r hr ↦ by simp [hu0] at hr, fun r hr ↦ .inl (hwb r hr),
          ?_, ?_, ?_, ?_⟩ <;> fin_cases b <;> decide
      · refine ⟨m + 1, m, fun r hr ↦ by simp [hu0] at hr, hwmp, ?_, ?_, ?_, ?_⟩ <;>
          fin_cases m <;> decide
    · rcases hcw with hw0 | ⟨b, hwb_t, hwb⟩ | ⟨m, hwm, hwm2, hwmp⟩
      · refine ⟨a, a + 1, fun r hr ↦ .inl (hua r hr), fun r hr ↦ by simp [hw0] at hr,
          ?_, ?_, ?_, ?_⟩ <;> fin_cases a <;> decide
      · have hab : a ≠ b := fun h ↦ hdisj_uw a hua_t (h ▸ hwb_t)
        obtain ⟨k, m, hak, hbm, h1', h2', h3', h4'⟩ := fin5_pair_disjoint_cases hab
        exact ⟨k, m, fun r hr ↦ (hua r hr).symm ▸ hak, fun r hr ↦ (hwb r hr).symm ▸ hbm,
          h1', h2', h3', h4'⟩
      · have ham1 : a ≠ m := fun h ↦ hdisj_uw a hua_t (h ▸ hwm)
        have ham2 : a ≠ m + 2 := fun h ↦ hdisj_uw a hua_t (h ▸ hwm2)
        obtain ⟨k, hak, h1', h2', h3', h4'⟩ := fin5_sing_pair_disjoint ham1 ham2
        exact ⟨k, m, fun r hr ↦ (hua r hr).symm ▸ hak, hwmp, h1', h2', h3', h4'⟩
    · rcases hcw with hw0 | ⟨b, hwb_t, hwb⟩ | ⟨m, hwm, hwm2, hwmp⟩
      · refine ⟨k, k + 1, hukp, fun r hr ↦ by simp [hw0] at hr, ?_, ?_, ?_, ?_⟩ <;>
          fin_cases k <;> decide
      · have hbk1 : b ≠ k := fun h ↦ hdisj_uw b (h ▸ huk) hwb_t
        have hbk2 : b ≠ k + 2 := fun h ↦ hdisj_uw b (h ▸ huk2) hwb_t
        obtain ⟨m, hbm, h1', h2', h3', h4'⟩ := fin5_sing_pair_disjoint hbk1 hbk2
        exact ⟨k, m, hukp, fun r hr ↦ (hwb r hr).symm ▸ hbm,
          h1'.symm, h3'.symm, h2'.symm, h4'.symm⟩
      · exact ⟨k, m, hukp, hwmp, fun h ↦ hdisj_uw k huk (h ▸ hwm),
          fun h ↦ hdisj_uw k huk (h ▸ hwm2), fun h ↦ hdisj_uw (k + 2) huk2 (h ▸ hwm),
          fun h ↦ hdisj_uw (k + 2) huk2 (h ▸ hwm2)⟩
  obtain ⟨k, m, hu_sub, hw_sub, hkm1, hkm2, hkm3, hkm4⟩ := hpair
  rcases fin5_disj_pairs_rel hkm1 hkm2 hkm3 hkm4 with hmk | hmk
  · refine ⟨c5Shift P k, c5Shift_ASet P k, c5Shift_BSet P k, c5Shift_D P k, ?_, ?_⟩
    · intro x hx; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (h1B hx)
      rcases hu_sub r (decide_eq_true ⟨x, hx, hr⟩) with hrk | hrk
      · rw [hrk] at hr; exact .inl (by simpa [c5Shift_B] using hr)
      · rw [hrk] at hr; exact .inr (by simpa [c5Shift_B, add_comm] using hr)
    · intro x hx; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (h2B hx)
      rcases hw_sub r (decide_eq_true ⟨x, hx, hr⟩) with hrm | hrm
      · rw [hrm, hmk] at hr; exact .inl (by simpa [c5Shift_B, add_comm] using hr)
      · rw [hrm, hmk] at hr; exact .inr (by
          rw [c5Shift_B, show (3 : Fin 5) + k = k + 1 + 2 by fin_cases k <;> decide]; exact hr)
  · refine ⟨c5Shift (c5Reverse P) (-(k + 2)),
      by rw [c5Shift_ASet, c5Reverse_ASet], by rw [c5Shift_BSet, c5Reverse_BSet],
      by rw [c5Shift_D, c5Reverse_D], ?_, ?_⟩
    · intro x hx; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (h1B hx)
      rcases hu_sub r (decide_eq_true ⟨x, hx, hr⟩) with hrk | hrk
      · rw [hrk] at hr; exact .inr (by
          rw [c5Shift_B, c5Reverse_B, show -(2 + -(k + 2)) = k by fin_cases k <;> decide]
          exact hr)
      · rw [hrk] at hr; exact .inl (by
          rw [c5Shift_B, c5Reverse_B, show -(0 + -(k + 2)) = k + 2 by fin_cases k <;> decide]
          exact hr)
    · intro x hx; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (h2B hx)
      rcases hw_sub r (decide_eq_true ⟨x, hx, hr⟩) with hrm | hrm
      · rw [hrm, hmk] at hr; exact .inr (by
          rw [c5Shift_B, c5Reverse_B, show -(3 + -(k + 2)) = k - 1 by fin_cases k <;> decide]
          exact hr)
      · rw [hrm, hmk] at hr; exact .inl (by
          rw [c5Shift_B, c5Reverse_B,
            show -(1 + -(k + 2)) = k - 1 + 2 by fin_cases k <;> decide]; exact hr)

private lemma colorable_three_compl_D_B_pair (P : C5Blowup G) (hG : IsReducedP5KiteFree G)
    (a : Fin 5) :
    (G.induce (P.D ∪ P.B a ∪ P.B (a + 1))ᶜ).Colorable 3 := by
  have hXc_sub : (P.D ∪ P.B a ∪ P.B (a + 1))ᶜ ⊆ P.ASet ∪ P.BSet := by
    intro x hx
    rcases P.part_mem hG x with hA | hB | hD
    · exact .inl hA
    · exact .inr hB
    · exact False.elim (hx (.inl (.inl hD)))
  have hXc_disj : Disjoint (P.D ∪ P.B a ∪ P.B (a + 1))ᶜ (P.B ((a - 1) + 1)) := by
    rw [sub_add_cancel]
    exact Set.disjoint_left.mpr fun _ hx h ↦ hx (.inl (.inr h))
  refine (P.colorable_three_or_four_of_sub_AB hG hXc_sub (a - 1) ?_).2 hXc_disj
  rw [isAntiCompleteBetween_iff]
  intro _ _ y ⟨hy, hy1⟩ _
  rw [show (a - 1) + 2 = a + 1 by fin_cases a <;> decide] at hy1
  exact hy (.inr hy1)

/-- Claim (i): `P'.ASet ⊆ P.D` and `P.ASet ⊆ P'.D`. -/
private lemma c5_case1_claim_a_sub_d {P P' : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hv' : ∀ i : Fin 5, P'.v i ∈ P.D) :
    P'.ASet ⊆ P.D ∧ P.ASet ⊆ P'.D := by
  have h1 : P'.ASet ⊆ P.D := by
    intro u hu
    obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu
    have hna2 : ¬ G.Adj u (P'.v (i + 2)) :=
      P'.anticomplete_nonadj i u hui (P'.v (i + 2)) (P'.v_mem _)
    have hnam2 : ¬ G.Adj u (P'.v (i - 2)) := P'.anticomplete_sub2 i hui (P'.v_mem _)
    rcases P.part_mem hG u with huA | huB | huD
    · obtain ⟨k, huk⟩ := Set.mem_iUnion.mp huA
      exact absurd (P.D_complete_A hG (hv' (i + 2)) huk).symm hna2
    · obtain ⟨k, huk⟩ := Set.mem_iUnion.mp huB
      have hadj : G.Adj (P'.v (i + 2)) (P'.v (i - 2)) := P'.complete_adj (i + 2) _ (P'.v_mem _)
        _ (by rw [show (i + 2) + 1 = i - 2 by fin_cases i <;> decide]; exact P'.v_mem _)
      exact absurd hadj ((P.D_sdiff_N_isIndepSet hG huk) ⟨hv' (i + 2), hna2⟩
        ⟨hv' (i - 2), hnam2⟩ hadj.ne)
    · exact huD
  refine ⟨h1, fun a ha ↦ ⟨fun ha' ↦ Set.disjoint_left.mp P.D_disj_A (h1 ha') ha, fun i ↦ ?_⟩⟩
  obtain ⟨k, hak⟩ := Set.mem_iUnion.mp ha
  exact ⟨P'.v i, P'.v_mem i, (P.D_complete_A hG (hv' i) hak).symm⟩

/-- Claim (ii): `Disjoint P.D P'.D`. -/
private lemma c5_case1_claim_d_disj {P P' : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6)
    (hBne : ∀ i : Fin 5, ¬ IsAntiCompleteBetween G (P.B i) (P.B (i + 2)))
    (hv' : ∀ i : Fin 5, P'.v i ∈ P.D) :
    Disjoint P.D P'.D := by
  refine Set.disjoint_left.mpr fun d hdP hdP' ↦ ?_
  have hnb : ∀ {j : Fin 5} {b : V}, b ∈ P.B j → ¬ G.Adj b d := fun {j b} hb hbd ↦
    fin5_cycle_no_alt (fun i ↦ G.Adj b (P'.v i)) fun i ↦ by
      obtain ⟨htwo, _⟩ := P.B_adj_two_of_triangle_in_D hG hK6 hdP (hv' i) (hv' (i + 1))
        (P'.D_complete_A hG hdP' (P'.v_mem i)) (P'.D_complete_A hG hdP' (P'.v_mem (i + 1)))
        (P'.complete_adj i _ (P'.v_mem i) _ (P'.v_mem (i + 1))) hb
      rcases htwo with ⟨hnd, _, _⟩ | ⟨_, hn1, h2⟩ | ⟨_, h1, hn2⟩
      · exact absurd hbd hnd
      · exact ⟨fun h ↦ absurd h hn1, fun nh ↦ absurd h2 nh⟩
      · exact ⟨fun _ ↦ hn2, fun _ ↦ h1⟩
  have h0 := hBne 0
  rw [isAntiCompleteBetween_iff] at h0; push Not at h0
  obtain ⟨b, hb, b', hb', hbb'⟩ := h0
  rcases P.B_adj_pair_dominates_D hG hb hb' hbb' hdP with hbd | hb'd
  · exact hnb hb hbd
  · exact hnb hb' hb'd

/-- Claim (iii): if `(P₁.D ∩ P₂.BSet).Nonempty`, then
`P₂.D ∩ P₁.BSet` is a stable set. -/
private lemma c5_case1_claim_inter_indep {P₁ P₂ : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (hA₂ : P₂.ASet ⊆ P₁.D) (hne : (P₁.D ∩ P₂.BSet).Nonempty) :
    G.IsIndepSet (P₂.D ∩ P₁.BSet) := by
  obtain ⟨d, hd₁, hdB⟩ := hne
  obtain ⟨i, hdi⟩ := Set.mem_iUnion.mp hdB
  obtain ⟨a, ha, hda⟩ := hdi.2.2.2.1
  obtain ⟨a', ha', hda'⟩ := hdi.2.2.1
  have haD : a ∈ P₁.D := hA₂ (Set.mem_iUnion.mpr ⟨i + 2, ha⟩)
  have ha'D : a' ∈ P₁.D := hA₂ (Set.mem_iUnion.mpr ⟨i - 2, ha'⟩)
  have haa' : G.Adj a a' := P₂.complete_adj (i + 2) a ha a'
    (by rw [show (i + 2) + 1 = i - 2 by fin_cases i <;> decide]; exact ha')
  have hnot_d : ∀ {x : V}, x ∈ P₂.D → x ∈ P₁.BSet → ¬ G.Adj x d := fun hxD hxB ↦ by
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxB
    obtain ⟨htwo, _⟩ := P₁.B_adj_two_of_triangle_in_D hG hK6 haD ha'D hd₁ haa'
      hda.symm hda'.symm hxj
    rcases htwo with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
    · exact absurd (P₂.D_complete_A hG hxD ha) h
    · exact absurd (P₂.D_complete_A hG hxD ha') h
    · exact h
  intro b hb b' hb' _ hbb'
  exact hG.not_k3PlusP1 hbb' (P₂.D_complete_A hG hb.1 (P₂.v_mem (i + 1)))
    (P₂.D_complete_A hG hb'.1 (P₂.v_mem (i + 1))) (hnot_d hb.1 hb.2) (hnot_d hb'.1 hb'.2)
    (fun h ↦ hdi.2.2.2.2.2 _ (P₂.v_mem _) h.symm)

/-- Claim (iv), part 1: `P.BSet ∩ P'.B i` is complete to
`P.D ∩ (P'.BSet \ P'.B i)`. -/
private lemma c5_case1_claim_complete {P P' : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hA'D : P'.ASet ⊆ P.D) (i : Fin 5) {b d : V}
    (hb : b ∈ P.BSet ∩ P'.B i) (hd : d ∈ P.D ∩ (P'.BSet \ P'.B i)) :
    G.Adj b d := by
  by_contra hnbd
  obtain ⟨k, hbk⟩ := Set.mem_iUnion.mp hb.1
  obtain ⟨j, hdj⟩ := Set.mem_iUnion.mp hd.2.1
  have hji : j ≠ i := fun h ↦ hd.2.2 (h ▸ hdj)
  have ha : ∃ a ∈ P'.ASet, G.Adj d a ∧ ¬ G.Adj b a := by
    rcases fin5_ne_cases hji with rfl | rfl | rfl | rfl
    · obtain ⟨a, ha, hda⟩ := hdj.2.2.1
      have ha' : a ∈ P'.A (i - 1) := by
        simpa [show (i + 1) - 2 = i - 1 by fin_cases i <;> decide] using ha
      exact ⟨a, Set.mem_iUnion.mpr ⟨i - 1, ha'⟩, hda, hb.2.2.2.2.2.1 a ha'⟩
    · obtain ⟨a, ha, hda⟩ := hdj.2.2.2.1
      have ha' : a ∈ P'.A (i - 1) := by
        simpa [show (i + 2) + 2 = i - 1 by fin_cases i <;> decide] using ha
      exact ⟨a, Set.mem_iUnion.mpr ⟨i - 1, ha'⟩, hda, hb.2.2.2.2.2.1 a ha'⟩
    · obtain ⟨a, ha, hda⟩ := hdj.2.2.2.1
      have ha' : a ∈ P'.A (i + 1) := by
        simpa [show (i - 1) + 2 = i + 1 by fin_cases i <;> decide] using ha
      exact ⟨a, Set.mem_iUnion.mpr ⟨i + 1, ha'⟩, hda, hb.2.2.2.2.2.2 a ha'⟩
    · obtain ⟨a, ha, hda⟩ := hdj.2.2.1
      have ha' : a ∈ P'.A (i + 1) := by
        simpa [show (i - 2) - 2 = i + 1 by fin_cases i <;> decide] using ha
      exact ⟨a, Set.mem_iUnion.mpr ⟨i + 1, ha'⟩, hda, hb.2.2.2.2.2.2 a ha'⟩
  obtain ⟨a, haA, hda, hnba⟩ := ha
  exact (P.D_sdiff_N_isIndepSet hG hbk) ⟨hd.1, hnbd⟩ ⟨hA'D haA, hnba⟩ hda.ne hda

private lemma c5_case1_anti_triple {P P' : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (hA'D : P'.ASet ⊆ P.D) {i r₁ r₂ r₃ : Fin 5}
    (hr1 : r₁ ≠ i) (hr2 : r₂ ≠ i) (hr3 : r₃ ≠ i) (h12 : r₂ = r₁ + 1) (h23 : r₃ = r₂ + 1)
    {b d₂ : V} (hb : b ∈ P.BSet ∩ P'.B i) (hd₂ : d₂ ∈ P.D ∩ P'.B r₂) :
    IsAntiCompleteBetween G (P.D ∩ P'.B r₁) (P.D ∩ P'.B r₃) := by
  rw [isAntiCompleteBetween_iff]
  intro d₁ hd₁ d₃ hd₃ h13
  obtain ⟨k, hbk⟩ := Set.mem_iUnion.mp hb.1
  have hb1 := c5_case1_claim_complete hG hA'D i hb
    ⟨hd₁.1, Set.mem_iUnion.mpr ⟨r₁, hd₁.2⟩, Set.disjoint_left.mp (P'.B_disj_B hr1) hd₁.2⟩
  have hb2 := c5_case1_claim_complete hG hA'D i hb
    ⟨hd₂.1, Set.mem_iUnion.mpr ⟨r₂, hd₂.2⟩, Set.disjoint_left.mp (P'.B_disj_B hr2) hd₂.2⟩
  have hb3 := c5_case1_claim_complete hG hA'D i hb
    ⟨hd₃.1, Set.mem_iUnion.mpr ⟨r₃, hd₃.2⟩, Set.disjoint_left.mp (P'.B_disj_B hr3) hd₃.2⟩
  exact CliqueFree.not_three (P.D_N_b_cliqueFree_three hG hK6 hbk)
    (show (G.induce (P.D ∩ G.neighborSet b)).Adj ⟨d₁, hd₁.1, hb1⟩ ⟨d₂, hd₂.1, hb2⟩ from
      P'.B_complete_B_succ hG r₁ hd₁.2 (h12 ▸ hd₂.2))
    (show (G.induce (P.D ∩ G.neighborSet b)).Adj ⟨d₁, hd₁.1, hb1⟩ ⟨d₃, hd₃.1, hb3⟩ from h13)
    (show (G.induce (P.D ∩ G.neighborSet b)).Adj ⟨d₂, hd₂.1, hb2⟩ ⟨d₃, hd₃.1, hb3⟩ from
      P'.B_complete_B_succ hG r₂ hd₂.2 (h23 ▸ hd₃.2))

/-- Claim (iv), part 2: `+2` branch. -/
private lemma c5_case1_claim_anti_add {P P' : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (hA'D : P'.ASet ⊆ P.D) {i : Fin 5}
    (hbne : (P.BSet ∩ P'.B i).Nonempty) (hd2ne : (P.D ∩ P'.B (i + 2)).Nonempty) :
    IsAntiCompleteBetween G (P.D ∩ P'.B (i + 1)) (P.D ∩ P'.B (i + 3)) := by
  obtain ⟨b, hb⟩ := hbne; obtain ⟨d₂, hd₂⟩ := hd2ne
  exact c5_case1_anti_triple hG hK6 hA'D (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) hb hd₂

/-- Claim (iv), part 2: `-2` branch. -/
private lemma c5_case1_claim_anti_sub {P P' : C5Blowup G} (hG : IsReducedP5KiteFree G)
    (hK6 : G.CliqueFree 6) (hA'D : P'.ASet ⊆ P.D) {i : Fin 5}
    (hbne : (P.BSet ∩ P'.B i).Nonempty) (hdm2ne : (P.D ∩ P'.B (i - 2)).Nonempty) :
    IsAntiCompleteBetween G (P.D ∩ P'.B (i - 1)) (P.D ∩ P'.B (i - 3)) := by
  obtain ⟨b, hb⟩ := hbne; obtain ⟨d₂, hd₂⟩ := hdm2ne
  exact (c5_case1_anti_triple hG hK6 hA'D (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) hb hd₂).symm

private lemma colorable_seven_of_case1_1 {P P' : C5Blowup G}
    (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (hA'D : P'.ASet ⊆ P.D) (hAD' : P.ASet ⊆ P'.D) (hDD' : Disjoint P.D P'.D)
    (h1 : (P.D ∩ P'.BSet).Nonempty) (h2 : (P'.D ∩ P.BSet).Nonempty) :
    G.Colorable 7 := by
  have hindD'B := c5_case1_claim_inter_indep hG hK6 hA'D h1
  have hindDB' := c5_case1_claim_inter_indep hG hK6 hAD' h2
  obtain ⟨j, hj⟩ := fin5_indep_BSet_subset hG hindD'B Set.inter_subset_right
  let P₁ := c5Shift P j
  have hP₁D : P₁.D = P.D := c5Shift_D P j
  have hP₁BSet : P₁.BSet = P.BSet := c5Shift_BSet P j
  have hD'B1 : P'.D ∩ P₁.BSet ⊆ P₁.B 0 ∪ P₁.B 2 := fun x ⟨hxD', hxB⟩ ↦ by
    rcases hj ⟨hxD', hP₁BSet ▸ hxB⟩ with h | h
    · exact .inl (by simpa [P₁, c5Shift_B] using h)
    · exact .inr (by simpa [P₁, c5Shift_B, add_comm] using h)
  have hBi_sub : ∀ s : Fin 5, s ≠ 0 → s ≠ 2 → P₁.B s ⊆ P'.BSet := fun s hs0 hs2 x hxs ↦ by
    rcases P'.part_mem hG x with hxA' | hxB' | hxD'
    · exact absurd (hA'D hxA') (Set.disjoint_left.mp (P₁.B_disj_D s) hxs ∘ (hP₁D ▸ ·))
    · exact hxB'
    · rcases hD'B1 ⟨hxD', Set.mem_iUnion.mpr ⟨s, hxs⟩⟩ with h0 | h2
      · exact False.elim (B_mem_ne hxs h0 hs0)
      · exact False.elim (B_mem_ne hxs h2 hs2)
  have hB3_sub := hBi_sub 3 (by decide) (by decide)
  have hB4_sub := hBi_sub 4 (by decide) (by decide)
  obtain ⟨P'₁, _, hP'₁BSet, hP'₁D, hB3_align, hB4_align⟩ :=
    fin5_align_two_indep_BSet hG (P₁.B_isIndepSet hG 3) (P₁.B_isIndepSet hG 4)
      hB3_sub hB4_sub (fun _ hx3 _ hx4 ↦ P₁.B_complete_B_succ hG 3 hx3 hx4)
  let X : Set V := P₁.D ∪ P₁.B 3 ∪ P₁.B 4
  have hX_sub : X ⊆ P'₁.ASet ∪ P'₁.BSet := by
    rintro x ((hxD | hx3) | hx4)
    · have hxP' := P'₁.part_mem hG x; rw [hP'₁D] at hxP'
      rcases hxP' with h | h | h
      · exact .inl h
      · exact .inr h
      · exact False.elim (Set.disjoint_left.mp hDD' (hP₁D ▸ hxD) h)
    · exact .inr (hP'₁BSet ▸ hB3_sub hx3)
    · exact .inr (hP'₁BSet ▸ hB4_sub hx4)
  have hX_4 : (G.induce X).Colorable 4 := by
    by_cases hD4 : P₁.D ∩ P'₁.B 4 = ∅
    · refine (P'₁.colorable_three_or_four_of_sub_AB hG hX_sub 2 ?_).1
      rw [isAntiCompleteBetween_iff]
      intro _ _ y ⟨hyX, hy4⟩ _
      have hy4_emp : y ∈ P₁.D ∩ P'₁.B 4 := by
        rcases hyX with (hyD | hy3) | hy4'
        · exact ⟨hyD, hy4⟩
        · rcases hB3_align hy3 with h0 | h2 <;> exact False.elim (B_mem_ne hy4 ‹_› (by decide))
        · rcases hB4_align hy4' with h1 | h3 <;> exact False.elim (B_mem_ne hy4 ‹_› (by decide))
      rw [hD4] at hy4_emp; exact hy4_emp.elim
    · obtain ⟨d4, hd4D, hd4B⟩ := Set.nonempty_iff_ne_empty.mpr hD4
      have hindDB'₁ : G.IsIndepSet (P₁.D ∩ P'₁.BSet) := by rwa [hP₁D, hP'₁BSet]
      obtain ⟨r, hr⟩ := fin5_indep_BSet_subset hG hindDB'₁ Set.inter_subset_right
      have hr4 : r = 4 ∨ r = 2 := by
        rcases hr ⟨hd4D, Set.mem_iUnion.mpr ⟨4, hd4B⟩⟩ with h4 | h4
        · exact .inl (by_contra fun hne ↦ B_mem_ne hd4B h4 (Ne.symm hne))
        · exact .inr (by_contra fun hne ↦ B_mem_ne hd4B h4
            fun heq ↦ hne ((eq_sub_of_add_eq heq.symm).trans (by decide)))
      rcases hr4 with rfl | rfl
      · refine (P'₁.colorable_three_or_four_of_sub_AB hG hX_sub 0 ?_).1
        rw [isAntiCompleteBetween_iff]; intro x ⟨hxX, hx0⟩ y ⟨hyX, hy2⟩ hadj
        have h_in3 : ∀ {z : V} {k : Fin 5}, z ∈ X → z ∈ P'₁.B k →
            k = 0 ∨ k = 2 → z ∈ P₁.B 3 := by
          intro z k hzX hzk hk
          rcases hzX with (hzD | hz3) | hz4
          · rcases hr ⟨hzD, Set.mem_iUnion.mpr ⟨k, hzk⟩⟩ with h | h <;>
              exact False.elim (B_mem_ne hzk ‹_› (by rcases hk with rfl | rfl <;> decide))
          · exact hz3
          · rcases hB4_align hz4 with h | h <;>
              exact False.elim (B_mem_ne hzk ‹_› (by rcases hk with rfl | rfl <;> decide))
        exact P₁.B_isIndepSet hG 3 (h_in3 hxX hx0 (.inl rfl))
          (h_in3 hyX hy2 (.inr rfl)) hadj.ne hadj
      · refine (P'₁.colorable_three_or_four_of_sub_AB hG hX_sub 1 ?_).1
        rw [isAntiCompleteBetween_iff]; intro x ⟨hxX, hx1⟩ y ⟨hyX, hy3⟩ hadj
        have h_in4 : ∀ {z : V} {k : Fin 5}, z ∈ X → z ∈ P'₁.B k →
            k = 1 ∨ k = 3 → z ∈ P₁.B 4 := by
          intro z k hzX hzk hk
          rcases hzX with (hzD | hz3) | hz4
          · rcases hr ⟨hzD, Set.mem_iUnion.mpr ⟨k, hzk⟩⟩ with h | h <;>
              exact False.elim (B_mem_ne hzk ‹_› (by rcases hk with rfl | rfl <;> decide))
          · rcases hB3_align hz3 with h | h <;>
              exact False.elim (B_mem_ne hzk ‹_› (by rcases hk with rfl | rfl <;> decide))
          · exact hz4
        exact P₁.B_isIndepSet hG 4 (h_in4 hxX hx1 (.inl rfl))
          (h_in4 hyX hy3 (.inr rfl)) hadj.ne hadj
  exact colorable_add_induce_compl X hX_4 (colorable_three_compl_D_B_pair P₁ hG 3)

private lemma colorable_seven_of_inter_BSet_empty {P₁ P₂ : C5Blowup G}
    (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (hBne₁ : ∀ i : Fin 5, ¬ IsAntiCompleteBetween G (P₁.B i) (P₁.B (i + 2)))
    (hA21 : P₂.ASet ⊆ P₁.D) (hA12 : P₁.ASet ⊆ P₂.D) (hDD : Disjoint P₁.D P₂.D)
    (hempty : P₂.D ∩ P₁.BSet = ∅) :
    G.Colorable 7 := by
  have hsub2 : P₁.D ∪ P₁.BSet ⊆ P₂.ASet ∪ P₂.BSet := fun x hx ↦ by
    rcases P₂.part_mem hG x with hA | hB | hD
    · exact .inl hA
    · exact .inr hB
    · rcases hx with hxD | hxB
      · exact False.elim (Set.disjoint_left.mp hDD hxD hD)
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hD, hxB⟩)
  by_cases h_emp_i : ∃ i : Fin 5, P₁.D ∩ P₂.B i = ∅
  · obtain ⟨i, hi⟩ := h_emp_i
    have hB2_sub : P₂.B i ⊆ P₁.BSet := fun x hx ↦ by
      rcases P₁.part_mem hG x with hA | hB | hD
      · exact False.elim (Set.disjoint_left.mp (P₂.B_disj_D i) hx (hA12 hA))
      · exact hB
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hi x ⟨hD, hx⟩)
    obtain ⟨j, hj⟩ := fin5_indep_BSet_subset hG (P₂.B_isIndepSet hG i) hB2_sub
    let X : Set V := P₁.D ∪ P₁.B (j - 2) ∪ P₁.B (j - 1)
    have hX_sub : X ⊆ P₂.ASet ∪ P₂.BSet := Set.Subset.trans (by
      rintro x ((hD | h1) | h2)
      · exact .inl hD
      · exact .inr (Set.mem_iUnion.mpr ⟨_, h1⟩)
      · exact .inr (Set.mem_iUnion.mpr ⟨_, h2⟩)) hsub2
    have hX_disj : Disjoint X (P₂.B i) := Set.disjoint_left.mpr fun x hxX hxBi ↦ by
      rcases hxX with (hxD | hjm2) | hjm1
      · exact Set.eq_empty_iff_forall_notMem.mp hi x ⟨hxD, hxBi⟩
      · rcases hj hxBi with h0 | h2 <;> exact B_mem_ne hjm2 ‹_› (by fin_cases j <;> decide)
      · rcases hj hxBi with h0 | h2 <;> exact B_mem_ne hjm1 ‹_› (by fin_cases j <;> decide)
    have hX_4 : (G.induce X).Colorable 4 := by
      refine (P₂.colorable_three_or_four_of_sub_AB hG hX_sub (i - 2) ?_).1
      rw [isAntiCompleteBetween_iff]; intro _ _ y ⟨hyX, hyBi⟩ _
      rw [sub_add_cancel] at hyBi; exact Set.disjoint_left.mp hX_disj hyX hyBi
    have hX_eq : X = P₁.D ∪ P₁.B (j - 2) ∪ P₁.B ((j - 2) + 1) := by
      rw [show (j - 2 : Fin 5) + 1 = j - 1 by fin_cases j <;> decide]
    have hXc_3 : (G.induce Xᶜ).Colorable 3 := by
      rw [hX_eq]; exact colorable_three_compl_D_B_pair P₁ hG (j - 2)
    exact colorable_add_induce_compl X hX_4 hXc_3
  · push Not at h_emp_i
    classical
    let f : Fin 5 → Bool := fun j ↦ decide (∃ i : Fin 5, P₁.B j ⊆ P₂.B i)
    have hf_eq : ![f 0, f 1, f 2, f 3, f 4] = f := by ext i; fin_cases i <;> rfl
    obtain ⟨j, hj⟩ := fin5_consec_same_bool (f 0) (f 1) (f 2) (f 3) (f 4)
    rw [hf_eq] at hj
    let Q₁ := c5Shift P₁ j
    have hQ₁D : Q₁.D = P₁.D := c5Shift_D P₁ j
    have hQ₁BSet : Q₁.BSet = P₁.BSet := c5Shift_BSet P₁ j
    have hBneQ := c5Shift_B_anticomplete_neg hBne₁ j
    have hA2Q : P₂.ASet ⊆ Q₁.D := hQ₁D ▸ hA21
    have hQsub2 : Q₁.D ∪ Q₁.BSet ⊆ P₂.ASet ∪ P₂.BSet := by rwa [hQ₁D, hQ₁BSet]
    have hQB_sub : ∀ r : Fin 5, Q₁.B r ⊆ P₂.BSet := fun r x hxr ↦ by
      rcases hQsub2 (.inr (Set.mem_iUnion.mpr ⟨r, hxr⟩)) with hA | hB
      · exact False.elim (Set.disjoint_left.mp (Q₁.B_disj_D r) hxr (hA2Q hA))
      · exact hB
    have hQ_ne : ∀ r : Fin 5, (Q₁.B r).Nonempty := fun r ↦ by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      exact hBneQ r (by rw [h]; exact isAntiCompleteBetween_empty_left _)
    have hD_ne : ∀ i : Fin 5, (Q₁.D ∩ P₂.B i).Nonempty := fun i ↦ by
      rw [hQ₁D]; exact h_emp_i i
    by_cases hfj : f j = true
    · have hfj1 : f (j + 1) = true := hj ▸ hfj
      obtain ⟨k, hk⟩ := of_decide_eq_true hfj; obtain ⟨m, hm⟩ := of_decide_eq_true hfj1
      have hB0 : Q₁.B 0 ⊆ P₂.B k := by simpa [Q₁, c5Shift_B] using hk
      have hB1 : Q₁.B 1 ⊆ P₂.B m := by simpa [Q₁, c5Shift_B, add_comm] using hm
      have hkm : k ≠ m := by
        rintro rfl
        obtain ⟨x, hx0⟩ := hQ_ne 0; obtain ⟨y, hy1⟩ := hQ_ne 1
        have hadj := Q₁.B_complete_B_succ hG 0 hx0 hy1
        exact P₂.B_isIndepSet hG k (hB0 hx0) (hB1 hy1) hadj.ne hadj
      have hQB_k : (Q₁.BSet ∩ P₂.B k).Nonempty :=
        let ⟨x, hx0⟩ := hQ_ne 0; ⟨x, Set.mem_iUnion.mpr ⟨0, hx0⟩, hB0 hx0⟩
      have hanti_13 := c5_case1_claim_anti_add hG hK6 hA2Q hQB_k (hD_ne (k + 2))
      have hanti_24 : IsAntiCompleteBetween G (Q₁.D ∩ P₂.B (k + 4)) (Q₁.D ∩ P₂.B (k + 2)) := by
        have h := c5_case1_claim_anti_sub hG hK6 hA2Q hQB_k (hD_ne (k - 2))
        rwa [show k - 1 = k + 4 by fin_cases k <;> decide,
          show k - 3 = k + 2 by fin_cases k <;> decide] at h
      let X : Set V := Q₁.D ∪ Q₁.B 0 ∪ Q₁.B 1
      have hX_sub : X ⊆ P₂.ASet ∪ P₂.BSet := Set.Subset.trans (by
        rintro x ((hD | h0) | h1)
        · exact .inl hD
        · exact .inr (Set.mem_iUnion.mpr ⟨0, h0⟩)
        · exact .inr (Set.mem_iUnion.mpr ⟨1, h1⟩)) hQsub2
      have hX_4 : (G.induce X).Colorable 4 := by
        rcases fin5_ne_split hkm.symm with hm_odd | hm_even
        · refine (P₂.colorable_three_or_four_of_sub_AB hG hX_sub (k + 2) ?_).1
          rw [show (k + 2) + 2 = k + 4 by fin_cases k <;> decide]
          have hsub : ∀ {s : Fin 5}, (s = k + 2 ∨ s = k + 4) →
              X ∩ P₂.B s ⊆ Q₁.D ∩ P₂.B s := by
            rintro s hs x ⟨(hxD | hx0) | hx1, hxB⟩
            · exact ⟨hxD, hxB⟩
            · exact False.elim (B_mem_ne (hB0 hx0) hxB
                (by rcases hs with rfl | rfl <;> fin_cases k <;> decide))
            · exact False.elim (B_mem_ne (hB1 hx1) hxB
                (by rcases hm_odd with rfl | rfl <;> rcases hs with rfl | rfl <;>
                  fin_cases k <;> decide))
          exact hanti_24.symm.mono (hsub (.inl rfl)) (hsub (.inr rfl))
        · refine (P₂.colorable_three_or_four_of_sub_AB hG hX_sub (k + 1) ?_).1
          rw [show (k + 1) + 2 = k + 3 by fin_cases k <;> decide]
          have hsub : ∀ {s : Fin 5}, (s = k + 1 ∨ s = k + 3) →
              X ∩ P₂.B s ⊆ Q₁.D ∩ P₂.B s := by
            rintro s hs x ⟨(hxD | hx0) | hx1, hxB⟩
            · exact ⟨hxD, hxB⟩
            · exact False.elim (B_mem_ne (hB0 hx0) hxB
                (by rcases hs with rfl | rfl <;> fin_cases k <;> decide))
            · exact False.elim (B_mem_ne (hB1 hx1) hxB
                (by rcases hm_even with rfl | rfl <;> rcases hs with rfl | rfl <;>
                  fin_cases k <;> decide))
          exact hanti_13.mono (hsub (.inl rfl)) (hsub (.inr rfl))
      exact colorable_add_induce_compl X hX_4 (colorable_three_compl_D_B_pair Q₁ hG 0)
    · have hfj1 : ¬ f (j + 1) = true := fun h ↦ hfj (hj ▸ h)
      have hnf0 : ∀ i : Fin 5, ¬ (Q₁.B 0 ⊆ P₂.B i) := fun i hi ↦
        hfj (decide_eq_true ⟨i, by simpa [Q₁, c5Shift_B] using hi⟩)
      have hnf1 : ∀ i : Fin 5, ¬ (Q₁.B 1 ⊆ P₂.B i) := fun i hi ↦
        hfj1 (decide_eq_true ⟨i, by simpa [Q₁, c5Shift_B, add_comm] using hi⟩)
      obtain ⟨k, hk⟩ := fin5_indep_BSet_subset hG (Q₁.B_isIndepSet hG 0) (hQB_sub 0)
      obtain ⟨m, hm⟩ := fin5_indep_BSet_subset hG (Q₁.B_isIndepSet hG 1) (hQB_sub 1)
      have hit_pair : ∀ {S : Set V} {r : Fin 5},
          (∀ i : Fin 5, ¬ (S ⊆ P₂.B i)) → (S ⊆ P₂.B r ∪ P₂.B (r + 2)) →
          (S ∩ P₂.B r).Nonempty ∧ (S ∩ P₂.B (r + 2)).Nonempty := fun hnf hsub ↦
        ⟨by_contra fun h ↦ hnf (_ + 2) fun x hx ↦ (hsub hx).elim
          (fun h1 ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp
            (Set.not_nonempty_iff_eq_empty.mp h) x ⟨hx, h1⟩)) id,
         by_contra fun h ↦ hnf _ fun x hx ↦ (hsub hx).elim id
          (fun h2 ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp
            (Set.not_nonempty_iff_eq_empty.mp h) x ⟨hx, h2⟩))⟩
      obtain ⟨hB0_k, hB0_k2⟩ := hit_pair hnf0 hk
      obtain ⟨hB1_m, hB1_m2⟩ := hit_pair hnf1 hm
      have hdisj_km : ∀ {r s : Fin 5}, (Q₁.B 0 ∩ P₂.B r).Nonempty →
          (Q₁.B 1 ∩ P₂.B s).Nonempty → r ≠ s := by
        rintro r s ⟨x, hx0, hxr⟩ ⟨y, hy1, hys⟩ rfl
        have hadj := Q₁.B_complete_B_succ hG 0 hx0 hy1
        exact P₂.B_isIndepSet hG r hxr hys hadj.ne hadj
      have hanti : IsAntiCompleteBetween G (Q₁.D ∩ P₂.B k) (Q₁.D ∩ P₂.B (k + 2)) := by
        rcases fin5_disj_pairs_rel (hdisj_km hB0_k hB1_m) (hdisj_km hB0_k hB1_m2)
            (hdisj_km hB0_k2 hB1_m) (hdisj_km hB0_k2 hB1_m2) with hmk | hmk
        · obtain ⟨y, hy1, hy3⟩ := hB1_m2; rw [hmk] at hy3
          have h := c5_case1_claim_anti_sub hG hK6 hA2Q ⟨y, Set.mem_iUnion.mpr ⟨1, hy1⟩, hy3⟩
            (by rw [show (k + 1 + 2) - 2 = k + 1 by fin_cases k <;> decide]; exact hD_ne (k + 1))
          rw [show (k + 1 + 2) - 1 = k + 2 by fin_cases k <;> decide,
            show (k + 1 + 2) - 3 = k by fin_cases k <;> decide] at h
          exact h.symm
        · obtain ⟨y, hy1, hy3⟩ := hB1_m; rw [hmk] at hy3
          have h := c5_case1_claim_anti_add hG hK6 hA2Q ⟨y, Set.mem_iUnion.mpr ⟨1, hy1⟩, hy3⟩
            (by rw [show (k - 1) + 2 = k + 1 by fin_cases k <;> decide]; exact hD_ne (k + 1))
          rwa [show (k - 1) + 1 = k by fin_cases k <;> decide,
            show (k - 1) + 3 = k + 2 by fin_cases k <;> decide] at h
      obtain ⟨b₁, hb1_0, hb1_k⟩ := hB0_k; obtain ⟨b₂, hb2_0, hb2_k2⟩ := hB0_k2
      obtain ⟨d₁, hd1_D, hd1_k⟩ := hD_ne k; obtain ⟨d₂, hd2_D, hd2_k2⟩ := hD_ne (k + 2)
      have h_b1d2 := c5_case1_claim_complete hG hA2Q k ⟨Set.mem_iUnion.mpr ⟨0, hb1_0⟩, hb1_k⟩
        ⟨hd2_D, Set.mem_iUnion.mpr ⟨k + 2, hd2_k2⟩,
          Set.disjoint_left.mp (P₂.B_disj_B (by fin_cases k <;> decide)) hd2_k2⟩
      have h_b2d1 := c5_case1_claim_complete hG hA2Q (k + 2)
        ⟨Set.mem_iUnion.mpr ⟨0, hb2_0⟩, hb2_k2⟩
        ⟨hd1_D, Set.mem_iUnion.mpr ⟨k, hd1_k⟩,
          Set.disjoint_left.mp (P₂.B_disj_B (by fin_cases k <;> decide)) hd1_k⟩
      exact False.elim (hG.not_twoK2 h_b1d2 h_b2d1
        (fun h ↦ Q₁.B_isIndepSet hG 0 hb1_0 hb2_0 h.ne h)
        (fun h ↦ P₂.B_isIndepSet hG k hb1_k hd1_k h.ne h)
        (fun h ↦ P₂.B_isIndepSet hG (k + 2) hd2_k2 hb2_k2 h.ne h)
        (fun h ↦ (isAntiCompleteBetween_iff.mp hanti ⟨hd1_D, hd1_k⟩ ⟨hd2_D, hd2_k2⟩) h.symm))

end Case1Helpers

/-- Case 1 of Lemma `\label{thm:ghasc5}`: if `G` is
`(2K_2, K_3 + K_1, C_5 + K_1, K_6)`-free with maximal `C_5`-blowup `P` such that
`[P.B_i, P.B_{i+2}]` is not anticomplete for any `i`, and `G[P.D]` contains an induced `C_5`,
then `G` is `7`-colorable. -/
theorem colorable_seven_of_case1 {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : C5Blowup G) (hG : IsReducedP5KiteFree G) (hK6 : G.CliqueFree 6)
    (hBne : ∀ i : Fin 5, ¬ IsAntiCompleteBetween G (P.B i) (P.B (i + 2)))
    (hDC5 : Nonempty (cycleGraph 5 ↪g G.induce P.D)) :
    G.Colorable 7 := by
  obtain ⟨f'⟩ := hDC5
  let f : cycleGraph 5 ↪g G :=
    { toFun := fun i ↦ (f' i).1
      inj' := fun i j h ↦ f'.injective (Subtype.ext h)
      map_rel_iff' := f'.map_rel_iff' }
  obtain ⟨P', hv'eq⟩ := exists_maximal_c5Blowup_with_v f
  have hv' : ∀ i : Fin 5, P'.v i ∈ P.D := fun i ↦ by rw [hv'eq]; exact (f' i).2
  obtain ⟨hA'D, hAD'⟩ := c5_case1_claim_a_sub_d hG hv'
  have hDD' : Disjoint P.D P'.D := c5_case1_claim_d_disj hG hK6 hBne hv'
  by_cases h1 : (P.D ∩ P'.BSet).Nonempty
  · by_cases h2 : (P'.D ∩ P.BSet).Nonempty
    · exact colorable_seven_of_case1_1 hG hK6 hA'D hAD' hDD' h1 h2
    · rw [Set.not_nonempty_iff_eq_empty] at h2
      exact colorable_seven_of_inter_BSet_empty hG hK6 hBne hA'D hAD' hDD' h2
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    by_cases hD' : P'.D = ∅
    · exact P'.colorable_seven_of_D_empty hG hD'
    · by_cases hBanti' : ∃ i : Fin 5, IsAntiCompleteBetween G (P'.B i) (P'.B (i + 2))
      · obtain ⟨i, hi⟩ := hBanti'
        exact P'.colorable_seven_of_B_anticomplete hG hK6 hi
      · push Not at hBanti'
        exact colorable_seven_of_inter_BSet_empty hG hK6 hBanti' hAD' hA'D hDD'.symm h1

end C5Blowup

end Papers.arxiv_2204_08631
