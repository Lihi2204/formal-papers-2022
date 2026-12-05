module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2211_07039.DynamicAlgoCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Insertion Algorithm and Amortized Complexity (`arXiv:2211.07039`, §3.4 & Appendix B)

Formalizes Phases 4–5 and the main entrypoints of Algorithm 3 (`alg:insert`, `main.tex:757-776`)
and Theorem `thm:insertion` (`main.tex:531-533, 778-792`): maintaining a 3-approximation of the
`λ`-low-density value under segment insertions in `O(log n + λ n)` worst-case time per insertion
and `O(log n + λ²)` amortized time per insertion.

## Main definitions

- `Papers.arxiv_2211_07039.dynamicInsert`: Algorithm 3 (`alg:insert`, `main.tex:757-776`).
- `Papers.arxiv_2211_07039.dynamicInsertAll`: sequential insertion of a list of segments starting
  from `DynamicLowDensityState.empty`.

## Main results

- `Papers.arxiv_2211_07039.dynamicInsert_spec`: full invariant preservation and potential-based
  step time bound for `dynamicInsert`.
- `Papers.arxiv_2211_07039.thm_insertion_worstCase`: single-insertion correctness and
  `O(log n + λ n)` worst-case time bound (`main.tex:778-788`).
- `Papers.arxiv_2211_07039.thm_insertion`: Theorem `thm:insertion` (`main.tex:531-533, 778-792`):
  maintains a 3-approximation after every insertion in `O(log n + λ²)` amortized time per segment.
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-! ### Phase 4: Incremental Update of Affected Old-Segment Ball Counts -/

private noncomputable def bumpSegBalls (s_old s : Segment) :
    List (Fin 48600) → (Fin 48600 → ℕ) → ℕ → TimeM ℕ ((Fin 48600 → ℕ) × ℕ)
  | [], f, est => return (f, est)
  | k :: ks, f, est => do
    TimeM.tick 1
    let B := (balls3Approx s_old)[k.val]'(by rw [balls3Approx_length]; exact k.isLt)
    if densityIntersectsBool s B then
      let c' := f k + 1
      bumpSegBalls s_old s ks (Function.update f k c') (max est c')
    else
      bumpSegBalls s_old s ks f est

private noncomputable def propIte {α : Type*} (P : Prop) (a b : α) : α := by
  classical
  exact if P then a else b

private lemma propIte_eq {α : Type*} (P : Prop) [Decidable P] (a b : α) :
    propIte P a b = if P then a else b := by
  by_cases h : P <;> simp [propIte, h]

private noncomputable def segUpdate {α : Type*} (f : Segment → α) (s : Segment) (v : α) :
    Segment → α := by
  classical
  exact Function.update f s v

private lemma segUpdate_eq {α : Type*} [DecidableEq Segment] (f : Segment → α) (s : Segment)
    (v : α) : segUpdate f s v = Function.update f s v := by
  ext x
  by_cases h : x = s <;> simp [segUpdate, h]

private lemma bumpSegBalls_spec (s_old s : Segment) (ks : List (Fin 48600)) (hnd : ks.Nodup)
    (f : Fin 48600 → ℕ) (est : ℕ) :
    let res := ⟪bumpSegBalls s_old s ks f est⟫
    (∀ k ∈ ks, res.1 k = f k +
      propIte (s.densityIntersects
        ((balls3Approx s_old)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))) 1 0) ∧
    (∀ k, k ∉ ks → res.1 k = f k) ∧
    est ≤ res.2 ∧
    (∀ k, f k ≤ est → res.1 k ≤ res.2) ∧
    (∀ B_max, est ≤ B_max → (∀ k ∈ ks,
      f k + propIte (s.densityIntersects
        ((balls3Approx s_old)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))) 1 0 ≤ B_max) →
      res.2 ≤ B_max) ∧
    (bumpSegBalls s_old s ks f est).time = ks.length := by
  classical
  simp only [propIte_eq]
  induction ks generalizing f est with
  | nil =>
    refine ⟨fun _ h ↦ (List.not_mem_nil h).elim, fun _ _ ↦ by simp [bumpSegBalls],
      le_rfl, fun _ h ↦ by simpa [bumpSegBalls] using h,
      fun _ h _ ↦ by simpa [bumpSegBalls] using h,
      rfl⟩
  | cons k rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [bumpSegBalls, ret_bind, time_bind, time_tick, List.length_cons]
    let B := (balls3Approx s_old)[k.val]'(by rw [balls3Approx_length]; exact k.isLt)
    split_ifs with hb
    · have hbi : s.densityIntersects B := (densityIntersectsBool_eq_true s B).mp hb
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ih hnd.2 (Function.update f k (f k + 1)) (max est (f k + 1))
      refine ⟨?_, ?_, le_trans (le_max_left _ _) h3, ?_, ?_, by omega⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hjr
        · rw [h2 j hnd.1, Function.update_self]; simp [B, hbi]
        · have hne : j ≠ k := fun h ↦ hnd.1 (h ▸ hjr)
          rw [h1 j hjr, Function.update_of_ne hne]
      · intro j hnj
        have hne : j ≠ k := fun h ↦ hnj (h ▸ List.mem_cons_self)
        rw [h2 j (fun h ↦ hnj (List.mem_cons_of_mem _ h)), Function.update_of_ne hne]
      · intro j hfj
        apply h4 j
        by_cases hjk : j = k
        · rw [hjk, Function.update_self]; exact le_max_right _ _
        · rw [Function.update_of_ne hjk]; exact le_trans hfj (le_max_left _ _)
      · intro B_max hB hks
        apply h5 B_max
        · have hkB := hks k List.mem_cons_self
          simp only [B, hbi, ↓reduceIte] at hkB
          exact max_le hB hkB
        · intro j hj
          have hne : j ≠ k := fun h ↦ hnd.1 (h ▸ hj)
          rw [Function.update_of_ne hne]
          exact hks j (List.mem_cons_of_mem _ hj)
    · have hnbi : ¬ s.densityIntersects B := fun h ↦ hb ((densityIntersectsBool_eq_true s B).mpr h)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hnd.2 f est
      refine ⟨?_, ?_, h3, h4, ?_, by omega⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hjr
        · rw [h2 j hnd.1]; simp [B, hnbi]
        · exact h1 j hjr
      · intro j hnj
        exact h2 j (fun h ↦ hnj (List.mem_cons_of_mem _ h))
      · intro B_max hB hks
        exact h5 B_max hB (fun j hj ↦ hks j (List.mem_cons_of_mem _ hj))

private noncomputable def updateAssocListBalls (s : Segment) :
    List Segment → (Segment → Bool) → (Segment → Fin 48600 → ℕ) → ℕ →
      TimeM ℕ ((Segment → Bool) × (Segment → Fin 48600 → ℕ) × ℕ)
  | [], seen, bc, est => return (seen, bc, est)
  | s_old :: rest, seen, bc, est => do
    TimeM.tick 1
    if decide (s_old.length ≤ s.length) && !seen s_old then
      let (f', est') ← bumpSegBalls s_old s allBallIndices (bc s_old) est
      updateAssocListBalls s rest (segUpdate seen s_old true)
        (segUpdate bc s_old f') est'
    else
      updateAssocListBalls s rest seen bc est

private noncomputable def updateAffectedBalls (s : Segment)
    (assoc : CanonicalSquare → List Segment) :
    List CanonicalSquare → (Segment → Bool) → (Segment → Fin 48600 → ℕ) → ℕ →
      TimeM ℕ ((Segment → Bool) × (Segment → Fin 48600 → ℕ) × ℕ)
  | [], seen, bc, est => return (seen, bc, est)
  | d :: ds, seen, bc, est => do
    TimeM.tick 1
    let (seen1, bc1, est1) ← updateAssocListBalls s (assoc d) seen bc est
    updateAffectedBalls s assoc ds seen1 bc1 est1

private lemma updateAssocListBalls_spec (s : Segment) (L : List Segment)
    (seen : Segment → Bool) (bc : Segment → Fin 48600 → ℕ) (est : ℕ)
    (B_max : ℕ) (hB : est ≤ B_max)
    (hbc_le : ∀ s_old ∈ L, s_old.length ≤ s.length → seen s_old = false →
      ∀ k : Fin 48600,
        bc s_old k + propIte (s.densityIntersects
          ((balls3Approx s_old)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))) 1 0 ≤
            B_max) :
    let res := ⟪updateAssocListBalls s L seen bc est⟫
    (∀ t, res.1 t = true ↔ seen t = true ∨ (t ∈ L ∧ t.length ≤ s.length)) ∧
    (∀ t k, res.2.1 t k =
      propIte (t ∈ L ∧ t.length ≤ s.length ∧ seen t = false)
        (bc t k + propIte (s.densityIntersects
          ((balls3Approx t)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))) 1 0)
        (bc t k)) ∧
    est ≤ res.2.2 ∧
    res.2.2 ≤ B_max ∧
    (∀ t k, bc t k ≤ est → res.2.1 t k ≤ res.2.2) ∧
    (updateAssocListBalls s L seen bc est).time ≤ 48601 * L.length := by
  classical
  simp only [propIte_eq] at hbc_le ⊢
  induction L generalizing seen bc est with
  | nil =>
    refine ⟨fun t ↦ by simp [updateAssocListBalls], fun t k ↦ by simp [updateAssocListBalls],
      le_rfl, hB, fun t k h ↦ by simpa [updateAssocListBalls] using h,
      by simp [updateAssocListBalls]⟩
  | cons a rest ih =>
    simp only [updateAssocListBalls, segUpdate_eq, ret_bind, time_bind, time_tick, List.length_cons]
    split_ifs with hcond
    · simp only [ret_bind, time_bind]
      have ha_le : a.length ≤ s.length := by
        have h1 := (Bool.and_eq_true ..).mp hcond
        exact of_decide_eq_true h1.1
      have ha_ns : seen a = false := by
        cases h : seen a
        · rfl
        · simp [h] at hcond
      obtain ⟨hb_mem, _, hb_ge, hb_upd, hb_leB, hb_time⟩ :=
        bumpSegBalls_spec a s allBallIndices allBallIndices_nodup (bc a) est
      simp only [propIte_eq] at hb_mem hb_leB
      let p1 := ⟪bumpSegBalls a s allBallIndices (bc a) est⟫
      have hB1 : p1.2 ≤ B_max :=
        hb_leB B_max hB (fun k _ ↦ hbc_le a List.mem_cons_self ha_le ha_ns k)
      have hbc_le1 : ∀ t ∈ rest, t.length ≤ s.length →
          Function.update seen a true t = false → ∀ k : Fin 48600,
          Function.update bc a p1.1 t k + (if s.densityIntersects
            ((balls3Approx t)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))
            then 1 else 0) ≤ B_max := by
        intro t ht htle hst k
        have hta : t ≠ a := by rintro rfl; simp at hst
        rw [Function.update_of_ne hta] at hst ⊢
        exact hbc_le t (List.mem_cons_of_mem _ ht) htle hst k
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ih (Function.update seen a true) (Function.update bc a p1.1) p1.2 hB1 hbc_le1
      refine ⟨?_, ?_, hb_ge.trans h3, h4, ?_, ?_⟩
      · intro t
        rw [h1 t]
        by_cases hta : t = a
        · subst hta; simp [ha_le]
        · rw [Function.update_of_ne hta, List.mem_cons]; simp [hta]
      · intro t k
        rw [h2 t k]
        by_cases hta : t = a
        · subst hta
          simp only [Function.update_self, Bool.true_eq_false, and_false, ↓reduceIte,
            List.mem_cons_self, ha_le, ha_ns, and_self]
          exact hb_mem k (mem_allBallIndices k)
        · rw [Function.update_of_ne hta, Function.update_of_ne hta]
          simp [hta]
      · intro t k hle
        apply h5 t k
        by_cases hta : t = a
        · subst hta; rw [Function.update_self]; exact hb_upd k hle
        · rw [Function.update_of_ne hta]; exact le_trans hle hb_ge
      · rw [allBallIndices_length] at hb_time
        dsimp only [p1] at h6
        omega
    · have hnot : ¬ (a.length ≤ s.length ∧ seen a = false) := by
        intro ⟨hle, hsf⟩
        apply hcond
        simp [hle, hsf]
      have hbc_le1 : ∀ t ∈ rest, t.length ≤ s.length → seen t = false → ∀ k : Fin 48600,
          bc t k + (if s.densityIntersects
            ((balls3Approx t)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))
            then 1 else 0) ≤ B_max :=
        fun t ht ↦ hbc_le t (List.mem_cons_of_mem _ ht)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih seen bc est hB hbc_le1
      refine ⟨?_, ?_, h3, h4, h5, by omega⟩
      · intro t
        rw [h1 t, List.mem_cons]
        constructor
        · rintro (hs | ⟨hr, hl⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨Or.inr hr, hl⟩
        · rintro (hs | ⟨rfl | hr, hl⟩)
          · exact Or.inl hs
          · cases hst : seen t
            · exact (hnot ⟨hl, hst⟩).elim
            · exact Or.inl rfl
          · exact Or.inr ⟨hr, hl⟩
      · intro t k
        rw [h2 t k]
        by_cases hta : t = a
        · subst hta
          by_cases hcond_t : t.length ≤ s.length ∧ seen t = false
          · exact (hnot hcond_t).elim
          · have h1' : ¬ (t ∈ rest ∧ t.length ≤ s.length ∧ seen t = false) :=
              fun ⟨_, h⟩ ↦ hcond_t h
            have h2' : ¬ (t ∈ t :: rest ∧ t.length ≤ s.length ∧ seen t = false) :=
              fun ⟨_, h⟩ ↦ hcond_t h
            simp only [h1', h2', ↓reduceIte]
        · simp [hta]

private lemma updateAffectedBalls_spec (s : Segment)
    (assoc : CanonicalSquare → List Segment) (M : ℕ) (hM : ∀ d, (assoc d).length ≤ M)
    (ds : List CanonicalSquare) (seen : Segment → Bool)
    (bc : Segment → Fin 48600 → ℕ) (est B_max : ℕ) (hB : est ≤ B_max)
    (hbc_le : ∀ d ∈ ds, ∀ t ∈ assoc d, t.length ≤ s.length → seen t = false → ∀ k : Fin 48600,
      bc t k + propIte (s.densityIntersects
        ((balls3Approx t)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))) 1 0 ≤ B_max) :
    let res := ⟪updateAffectedBalls s assoc ds seen bc est⟫
    (∀ t, res.1 t = true ↔ seen t = true ∨ (∃ d ∈ ds, t ∈ assoc d) ∧ t.length ≤ s.length) ∧
    (∀ t k, res.2.1 t k =
      propIte ((∃ d ∈ ds, t ∈ assoc d) ∧ t.length ≤ s.length ∧ seen t = false)
        (bc t k + propIte (s.densityIntersects
          ((balls3Approx t)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))) 1 0)
        (bc t k)) ∧
    est ≤ res.2.2 ∧
    res.2.2 ≤ B_max ∧
    (∀ t k, bc t k ≤ est → res.2.1 t k ≤ res.2.2) ∧
    (updateAffectedBalls s assoc ds seen bc est).time ≤ ds.length * (48601 * M + 1) := by
  classical
  simp only [propIte_eq] at hbc_le ⊢
  induction ds generalizing seen bc est with
  | nil =>
    refine ⟨fun t ↦ by simp [updateAffectedBalls], fun t k ↦ by simp [updateAffectedBalls],
      le_rfl, hB, fun t k h ↦ by simpa [updateAffectedBalls] using h,
      by simp [updateAffectedBalls]⟩
  | cons d rest ih =>
    obtain ⟨h1_s, h1_bc, h1_ge, h1_leB, h1_upd, h1_t⟩ :=
      updateAssocListBalls_spec s (assoc d) seen bc est B_max hB
        (by
          intro t ht htle hsf k
          rw [propIte_eq]
          exact hbc_le d List.mem_cons_self t ht htle hsf k)
    simp only [propIte_eq] at h1_bc
    let p1 := ⟪updateAssocListBalls s (assoc d) seen bc est⟫
    have hbc_le1 : ∀ d' ∈ rest, ∀ t ∈ assoc d', t.length ≤ s.length → p1.1 t = false →
        ∀ k : Fin 48600,
          p1.2.1 t k + (if s.densityIntersects
            ((balls3Approx t)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))
            then 1 else 0) ≤ B_max := by
      intro d' hd' t ht htle hst k
      have hnt : ¬ (seen t = true ∨ (t ∈ assoc d ∧ t.length ≤ s.length)) := by
        intro h; have := (h1_s t).mpr h; rw [hst] at this; cases this
      have hsf : seen t = false := Bool.eq_false_iff.mpr (fun h ↦ hnt (Or.inl h))
      have hnd : t ∉ assoc d := fun h ↦ hnt (Or.inr ⟨h, htle⟩)
      have hbc_eq : p1.2.1 t k = bc t k := by
        rw [h1_bc t k]; simp [hnd]
      rw [hbc_eq]
      exact hbc_le d' (List.mem_cons_of_mem _ hd') t ht htle hsf k
    obtain ⟨h2_s, h2_bc, h2_ge, h2_leB, h2_upd, h2_t⟩ :=
      ih p1.1 p1.2.1 p1.2.2 h1_leB hbc_le1
    simp only [updateAffectedBalls, ret_bind, time_bind, time_tick, List.length_cons]
    refine ⟨?_, ?_, h1_ge.trans h2_ge, h2_leB, fun t k h ↦ h2_upd t k (h1_upd t k h), ?_⟩
    · intro t
      rw [h2_s t, h1_s t]
      constructor
      · rintro ((hs | ⟨hd, hl⟩) | ⟨⟨d', hd', ht⟩, hl⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨⟨d, List.mem_cons_self, hd⟩, hl⟩
        · exact Or.inr ⟨⟨d', List.mem_cons_of_mem _ hd', ht⟩, hl⟩
      · rintro (hs | ⟨⟨d', hd', ht⟩, hl⟩)
        · exact Or.inl (Or.inl hs)
        · rcases List.mem_cons.mp hd' with rfl | hdr
          · exact Or.inl (Or.inr ⟨ht, hl⟩)
          · exact Or.inr ⟨⟨d', hdr, ht⟩, hl⟩
    · intro t k
      rw [h2_bc t k, h1_bc t k]
      by_cases hsf : seen t = false
      · by_cases htl : t.length ≤ s.length
        · by_cases htd : t ∈ assoc d
          · have hp1t : p1.1 t = true := (h1_s t).mpr (Or.inr ⟨htd, htl⟩)
            simp [hp1t, hsf, htl, htd]
          · have hp1f : p1.1 t = false := Bool.eq_false_iff.mpr fun h ↦ by
              rcases (h1_s t).mp h with hs | ⟨hd, _⟩
              · rw [hsf] at hs; cases hs
              · exact htd hd
            have hex : (∃ d' ∈ d :: rest, t ∈ assoc d') ↔ (∃ d' ∈ rest, t ∈ assoc d') := by
              constructor
              · rintro ⟨d', hd', ht⟩
                rcases List.mem_cons.mp hd' with rfl | hdr
                · exact (htd ht).elim
                · exact ⟨d', hdr, ht⟩
              · rintro ⟨d', hdr, ht⟩; exact ⟨d', List.mem_cons_of_mem _ hdr, ht⟩
            simp [hp1f, hsf, htl, htd]
        · simp [htl]
      · have hst : seen t = true := Bool.eq_true_of_not_eq_false hsf
        have hp1t : p1.1 t = true := (h1_s t).mpr (Or.inl hst)
        simp [hsf, hp1t]
    · have hmd : (assoc d).length ≤ M := hM d
      have ht1 : (updateAssocListBalls s (assoc d) seen bc est).time ≤ 48601 * M :=
        h1_t.trans (Nat.mul_le_mul_left 48601 hmd)
      change 1 + ((updateAssocListBalls s (assoc d) seen bc est).time +
        (updateAffectedBalls s assoc rest p1.1 p1.2.1 p1.2.2).time) ≤ _
      have hmul : (rest.length + 1) * (48601 * M + 1) =
          (48601 * M + 1) + rest.length * (48601 * M + 1) := by ring
      omega

/-! ### Phase 5: Candidate Collection and Ball Evaluation for the New Segment -/

private noncomputable def collectDedupList (minLen : ℝ) :
    List Segment → (Segment → Bool) → List Segment →
      TimeM ℕ ((Segment → Bool) × List Segment)
  | [], seen, acc => return (seen, acc)
  | t :: ts, seen, acc => do
    TimeM.tick 1
    if decide (minLen ≤ t.length) && !seen t then
      collectDedupList minLen ts (segUpdate seen t true) (t :: acc)
    else
      collectDedupList minLen ts seen acc

private noncomputable def collectCandCover (minLen : ℝ)
    (inter : CanonicalSquare → List Segment) :
    List CanonicalSquare → (Segment → Bool) → List Segment →
      TimeM ℕ ((Segment → Bool) × List Segment)
  | [], seen, acc => return (seen, acc)
  | c :: cs, seen, acc => do
    TimeM.tick 1
    let (seen1, acc1) ← collectDedupList minLen (inter c) seen acc
    collectCandCover minLen inter cs seen1 acc1

private noncomputable def evalSegBalls (s : Segment) (cand : List Segment) :
    List (Fin 48600) → (Fin 48600 → ℕ) → ℕ → TimeM ℕ ((Fin 48600 → ℕ) × ℕ)
  | [], f, est => return (f, est)
  | k :: ks, f, est => do
    let B := (balls3Approx s)[k.val]'(by rw [balls3Approx_length]; exact k.isLt)
    let c ← countIntersectingTime cand B
    TimeM.tick 1
    evalSegBalls s cand ks (Function.update f k c) (max est c)

private lemma collectDedupList_spec (minLen : ℝ) (L : List Segment)
    (seen : Segment → Bool) (acc : List Segment) (hnd : acc.Nodup)
    (hacc : ∀ t, t ∈ acc ↔ seen t = true) :
    let res := ⟪collectDedupList minLen L seen acc⟫
    res.2.Nodup ∧
    (∀ t, t ∈ res.2 ↔ res.1 t = true) ∧
    (∀ t, t ∈ res.2 ↔ (t ∈ L ∧ minLen ≤ t.length) ∨ t ∈ acc) ∧
    res.2.length ≤ acc.length + L.length ∧
    (collectDedupList minLen L seen acc).time = L.length := by
  classical
  dsimp only
  induction L generalizing seen acc with
  | nil =>
    refine ⟨hnd, hacc, fun t ↦ by simp [collectDedupList], by simp [collectDedupList], rfl⟩
  | cons a rest ih =>
    simp only [collectDedupList, segUpdate_eq, ret_bind, time_bind, time_tick, List.length_cons]
    split_ifs with hcond
    · have ha_le : minLen ≤ a.length := of_decide_eq_true ((Bool.and_eq_true ..).mp hcond).1
      have ha_ns : seen a = false := by
        cases h : seen a
        · rfl
        · simp [h] at hcond
      have ha_na : a ∉ acc := fun h ↦ by have := (hacc a).mp h; rw [ha_ns] at this; cases this
      have hacc1 : ∀ t, t ∈ a :: acc ↔ Function.update seen a true t = true := by
        intro t
        by_cases hta : t = a
        · subst hta; simp
        · rw [Function.update_of_ne hta, List.mem_cons]; simp [hta, hacc t]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (Function.update seen a true) (a :: acc)
        (List.nodup_cons.mpr ⟨ha_na, hnd⟩) hacc1
      refine ⟨h1, h2, ?_, by simp only [List.length_cons] at h4; omega, by omega⟩
      intro t
      rw [h3 t, List.mem_cons, List.mem_cons]
      constructor
      · rintro (⟨hr, hl⟩ | rfl | ha)
        · exact Or.inl ⟨Or.inr hr, hl⟩
        · exact Or.inl ⟨Or.inl rfl, ha_le⟩
        · exact Or.inr ha
      · rintro (⟨rfl | hr, hl⟩ | ha)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨hr, hl⟩
        · exact Or.inr (Or.inr ha)
    · have hnot : ¬ (minLen ≤ a.length ∧ seen a = false) := fun ⟨h1, h2⟩ ↦ by
        apply hcond; simp [h1, h2]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih seen acc hnd hacc
      refine ⟨h1, h2, ?_, by omega, by omega⟩
      intro t
      rw [h3 t, List.mem_cons]
      constructor
      · rintro (⟨hr, hl⟩ | ha)
        · exact Or.inl ⟨Or.inr hr, hl⟩
        · exact Or.inr ha
      · rintro (⟨rfl | hr, hl⟩ | ha)
        · cases hst : seen t
          · exact (hnot ⟨hl, hst⟩).elim
          · exact Or.inr ((hacc t).mpr hst)
        · exact Or.inl ⟨hr, hl⟩
        · exact Or.inr ha

private lemma collectCandCover_spec (minLen : ℝ) (inter : CanonicalSquare → List Segment)
    (lam : ℕ) (hlam : ∀ c, (inter c).length ≤ lam) (cs : List CanonicalSquare)
    (seen : Segment → Bool) (acc : List Segment) (hnd : acc.Nodup)
    (hacc : ∀ t, t ∈ acc ↔ seen t = true) :
    let res := ⟪collectCandCover minLen inter cs seen acc⟫
    res.2.Nodup ∧
    (∀ t, t ∈ res.2 ↔ (∃ c ∈ cs, t ∈ inter c ∧ minLen ≤ t.length) ∨ t ∈ acc) ∧
    res.2.length ≤ acc.length + cs.length * lam ∧
    (collectCandCover minLen inter cs seen acc).time ≤ cs.length * (lam + 1) := by
  dsimp only
  induction cs generalizing seen acc with
  | nil =>
    refine ⟨hnd, fun t ↦ by simp [collectCandCover], by simp [collectCandCover],
      by simp [collectCandCover]⟩
  | cons c rest ih =>
    obtain ⟨h1_nd, h1_s, h1_mem, h1_len, h1_t⟩ :=
      collectDedupList_spec minLen (inter c) seen acc hnd hacc
    let p1 := ⟪collectDedupList minLen (inter c) seen acc⟫
    obtain ⟨h2_nd, h2_mem, h2_len, h2_t⟩ := ih p1.1 p1.2 h1_nd h1_s
    simp only [collectCandCover, ret_bind, time_bind, time_tick, List.length_cons]
    refine ⟨h2_nd, ?_, ?_, ?_⟩
    · intro t
      rw [h2_mem t, h1_mem t]
      constructor
      · rintro (⟨c', hc', hti, htl⟩ | ⟨hti, htl⟩ | ha)
        · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', hti, htl⟩
        · exact Or.inl ⟨c, List.mem_cons_self, hti, htl⟩
        · exact Or.inr ha
      · rintro (⟨c', hc', hti, htl⟩ | ha)
        · rcases List.mem_cons.mp hc' with rfl | hcr
          · exact Or.inr (Or.inl ⟨hti, htl⟩)
          · exact Or.inl ⟨c', hcr, hti, htl⟩
        · exact Or.inr (Or.inr ha)
    · have hc_le := hlam c
      dsimp only [p1] at h2_len
      have hmul : (rest.length + 1) * lam = lam + rest.length * lam := by ring
      omega
    · have hc_le := hlam c
      dsimp only [p1] at h2_t
      have hmul : (rest.length + 1) * (lam + 1) = (lam + 1) + rest.length * (lam + 1) := by ring
      omega

private lemma evalSegBalls_spec (s : Segment) (cand : List Segment)
    (ks : List (Fin 48600)) (hnd : ks.Nodup) (f : Fin 48600 → ℕ) (est B_max : ℕ)
    (hB : est ≤ B_max)
    (hc_le : ∀ k ∈ ks, (countIntersectingTime cand
      ((balls3Approx s)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))).ret ≤ B_max) :
    let res := ⟪evalSegBalls s cand ks f est⟫
    (∀ k ∈ ks, res.1 k = (countIntersectingTime cand
      ((balls3Approx s)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))).ret) ∧
    est ≤ res.2 ∧
    res.2 ≤ B_max ∧
    (∀ k ∈ ks, res.1 k ≤ res.2) ∧
    (evalSegBalls s cand ks f est).time = ks.length * (cand.length + 1) := by
  dsimp only
  induction ks generalizing f est with
  | nil =>
    refine ⟨fun _ h ↦ (List.not_mem_nil h).elim, le_rfl, hB, fun _ h ↦ (List.not_mem_nil h).elim,
      by simp [evalSegBalls]⟩
  | cons k rest ih =>
    rw [List.nodup_cons] at hnd
    let B := (balls3Approx s)[k.val]'(by rw [balls3Approx_length]; exact k.isLt)
    let c := (countIntersectingTime cand B).ret
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hnd.2 (Function.update f k c) (max est c)
      (max_le hB (hc_le k List.mem_cons_self)) (fun j hj ↦ hc_le j (List.mem_cons_of_mem _ hj))
    simp only [evalSegBalls, ret_bind, time_bind, time_tick, List.length_cons,
      countIntersectingTime_time]
    have hkeep : ∀ (rs : List (Fin 48600)) (g : Fin 48600 → ℕ) (e : ℕ),
        k ∉ rs → ⟪evalSegBalls s cand rs g e⟫.1 k = g k := by
      intro rs
      induction rs with
      | nil => intro g e _; simp [evalSegBalls]
      | cons r rs' ihr =>
        intro g e hnr
        simp only [evalSegBalls, ret_bind]
        have hkr : k ≠ r := fun h ↦ hnr (h ▸ List.mem_cons_self)
        rw [ihr _ _ (fun h ↦ hnr (List.mem_cons_of_mem _ h)), Function.update_of_ne hkr]
    refine ⟨?_, le_trans (le_max_left _ _) h2, h3, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with hjk | hjr
      · subst hjk
        rw [hkeep rest _ _ hnd.1, Function.update_self]
      · exact h1 j hjr
    · intro j hj
      rcases List.mem_cons.mp hj with hjk | hjr
      · subst hjk
        rw [hkeep rest _ _ hnd.1, Function.update_self]
        exact le_trans (le_max_right _ _) h2
      · exact h4 j hjr
    · change cand.length +
        (1 + (evalSegBalls s cand rest (Function.update f k c) (max est c)).time) = _
      rw [h5]; ring

/-! ### Algorithm 3 (`alg:insert`) and Theorem `thm:insertion` (`main.tex:531-533, 757-792`) -/

/-- Algorithm 3 (`alg:insert`, `main.tex:757-776`): inserts a fresh segment `s` (with
`Q_s ⊂ (0, 1)²`) into `st`, updating the dynamic compressed quadtree, intersecting/associated lists,
candidate ball counts, and the maintained 3-approximation `estLambda`. -/
noncomputable def dynamicInsert (st : DynamicLowDensityState) (s : Segment)
    (hs : s.InOpenUnitSquareQs) : TimeM ℕ DynamicLowDensityState := do
  let cs := coverCanonicalSquares s hs
  let (qt1, inter1) ← insertCoverAndInherit cs st.qt st.inter
  let assoc1 ← updateAssocCover s cs st.assoc
  let (inter2, visited) ← dynPushCover qt1 s cs inter1 []
  let (_, bc1, est1) ← updateAffectedBalls s st.assoc visited (fun _ ↦ false) st.ballCounts
    st.estLambda
  let (_, candNew) ← collectCandCover s.length inter2 cs (fun _ ↦ false) []
  let (fNew, est2) ← evalSegBalls s candNew allBallIndices (fun _ ↦ 0) est1
  return {
    segments := s :: st.segments
    qt := qt1
    inter := inter2
    assoc := assoc1
    ballCounts := segUpdate bc1 s fNew
    estLambda := est2
  }

/-- Complete invariant preservation and amortized/worst-case step bound for `dynamicInsert`. -/
theorem dynamicInsert_spec {st : DynamicLowDensityState} (hst : st.Valid)
    (s : Segment) (hs : s.InOpenUnitSquareQs) (hfresh : s ∉ st.segments) :
    let st' := ⟪dynamicInsert st s hs⟫
    let lam' := lowDensityValue (segmentListToFinset (s :: st.segments))
    st'.Valid ∧
    st'.segments = s :: st.segments ∧
    ∃ k : ℕ,
      totalDynInterLen st + k ≤ totalDynInterLen st' ∧
      k ≤ st'.qt.tree.elements.card ∧
      (dynamicInsert st s hs).time ≤
        2904 * Nat.log 2 (242 * st.segments.length + 245) +
        5881568 * lam' + 51869 + (10935226 * lam' + 6) * k := by
  classical
  dsimp only
  let cs := coverCanonicalSquares s hs
  have hsp := lemma_split_constant s hs
  have hcs_nd : cs.Nodup := hsp.1
  have hcs_len : cs.length ≤ 121 := hsp.2.1
  let Sf := segmentListToFinset st.segments
  let Sf' := segmentListToFinset (s :: st.segments)
  let lam := lowDensityValue Sf
  let lam' := lowDensityValue Sf'
  have hlam_le : lam ≤ lam' := lowDensityValue_mono (fun x hx ↦ by
    rw [mem_segmentListToFinset] at hx ⊢; exact List.mem_cons_of_mem _ hx)
  -- Phase 1: insert covering squares and inherit `inter`.
  have hcov_in : ∀ s' ∈ st.segments, ∀ (hs' : s'.InOpenUnitSquareQs),
      ∀ c ∈ coverCanonicalSquares s' hs', c ∈ st.qt.tree.elements := fun s' hs' hsu' c hc ↦
    hst.qt_valid.stored_sub ((hst.stored_eq c).mpr ⟨s', hs', hsu', hc⟩)
  obtain ⟨hqt1_val, hqt1_sub, hqt1_card, hqt1_st, hi1_nd, hi1_dec, hi1_ex, hi1_nm, hi1_old,
    hi1_lam, ht1⟩ :=
    insertCoverAndInherit_spec st.segments hcov_in cs st.inter lam hst.qt_valid hst.inter_nodup
      hst.inter_dec hst.inter_exact hst.inter_notMem (fun v _ ↦ hst.inter_length_le v)
  set qt1 := ⟪insertCoverAndInherit cs st.qt st.inter⟫.1
  set inter1 := ⟪insertCoverAndInherit cs st.qt st.inter⟫.2
  -- Phase 2: update `assoc`.
  have hassoc_fresh : ∀ c ∈ cs, s ∉ st.assoc c := fun c _ h ↦
    hfresh ((hst.assoc_exact c s).mp h).1
  obtain ⟨ha1_nd, ha1_mem, ht2⟩ := updateAssocCover_spec s cs hcs_nd st.assoc hassoc_fresh
  set assoc1 := ⟪updateAssocCover s cs st.assoc⟫
  -- Phase 3: DFS push-down of `s` across disjoint subtrees of `cs`.
  have hcs_in1 : ∀ c ∈ cs, c ∈ qt1.tree.elements := fun c hc ↦
    hqt1_val.stored_sub ((hqt1_st c).mpr (Or.inl hc))
  have hcs_disj :
      cs.Pairwise (fun u v ↦
        ∀ w : CanonicalSquare, ¬ (u.toPath <+: w.toPath ∧ v.toPath <+: w.toPath)) := by
    refine hcs_nd.imp_of_mem fun {u v} hu hv hne w ⟨huw, hvw⟩ ↦ ?_
    have hlu := (hsp.2.2.1 u hu).1
    have hlv := (hsp.2.2.1 v hv).1
    have hlen_eq : u.toPath.length = v.toPath.length := by
      rw [CanonicalSquare.toPath_length, CanonicalSquare.toPath_length, hlu, hlv]
    rcases huw with ⟨tu, htu⟩
    rcases hvw with ⟨tv, htv⟩
    exact hne (CanonicalSquare.toPath_injective (List.append_inj_left (htu.trans htv.symm) hlen_eq))
  have hi1_fresh : ∀ c ∈ cs, ∀ w, c.toPath <+: w.toPath → s ∉ inter1 w := by
    intro c _ w _ hmem
    by_cases hwV : w ∈ qt1.tree.elements
    · exact hfresh ((hi1_ex w hwV s).mp hmem).1
    · rw [hi1_nm w hwV] at hmem; cases hmem
  obtain ⟨hi2_nd, hi2_dec, hi2_perm, hi2_eq, hi2_nm, hvis_nd, hvis_mem, _, ht3⟩ :=
    dynPushCover_spec hqt1_val s lam cs hcs_in1 hcs_disj inter1 [] hi1_nd hi1_dec hi1_fresh
      (fun _ _ w hw _ ↦ hi1_lam w hw) hi1_nm List.nodup_nil
      (fun _ _ _ h ↦ (List.not_mem_nil h).elim)
  set inter2 := ⟪dynPushCover qt1 s cs inter1 []⟫.1
  set visited := ⟪dynPushCover qt1 s cs inter1 []⟫.2
  have hi2_exact : ∀ v ∈ qt1.tree.elements, ∀ s',
      s' ∈ inter2 v ↔
        s' ∈ s :: st.segments ∧
        (∃ hs' : s'.InOpenUnitSquareQs,
          ∃ c ∈ coverCanonicalSquares s' hs', c.toPath <+: v.toPath) ∧
        (s'.points ∩ v.toSet).Nonempty := by
    intro v hvV s'
    by_cases hcond : v ∈ qt1.tree.elements ∧ (∃ c ∈ cs, c.toPath <+: v.toPath) ∧
        (s.points ∩ v.toSet).Nonempty
    · rw [(hi2_perm v hcond).mem_iff, List.mem_cons, hi1_ex v hvV s']
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨List.mem_cons_self, ⟨hs, hcond.2.1⟩, hcond.2.2⟩
        · exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases List.mem_cons.mp h1 with rfl | h1'
        · exact Or.inl rfl
        · exact Or.inr ⟨h1', h2, h3⟩
    · rw [hi2_eq v hcond, hi1_ex v hvV s']
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases List.mem_cons.mp h1 with rfl | h1'
        · exact (hcond ⟨hvV, h2.2, h3⟩).elim
        · exact ⟨h1', h2, h3⟩
  have hi2_lam' : ∀ v, (inter2 v).length ≤ lam' := by
    intro v
    by_cases hv : v ∈ qt1.tree.elements
    · have hsub : (inter2 v).toFinset ⊆ segmentsIntersectingSet Sf' v.side v.toSet := by
        intro s' hs'
        rw [List.mem_toFinset, hi2_exact v hv s'] at hs'
        rcases hs' with ⟨hs'_mem, ⟨hsu', c, hc_cov, hcv⟩, hinter⟩
        have hc_side : c.side ≤ s'.length := ((lemma_split_constant s' hsu').2.2.1 c hc_cov).2.1
        have hv_side : v.side ≤ c.side := by
          rw [CanonicalSquare.side_le_iff]
          have := hcv.length_le
          rwa [CanonicalSquare.toPath_length, CanonicalSquare.toPath_length] at this
        exact mem_segmentsIntersectingSet.mpr
          ⟨mem_segmentListToFinset.mpr hs'_mem, hv_side.trans hc_side, hinter⟩
      calc (inter2 v).length
          = (inter2 v).toFinset.card := (List.toFinset_card_of_nodup (hi2_nd v)).symm
        _ ≤ (segmentsIntersectingSet Sf' v.side v.toSet).card := Finset.card_le_card hsub
        _ ≤ lam' :=
          CanonicalSquare.card_segmentsIntersecting_le (isLowDensity_lowDensityValue Sf') v
    · rw [hi2_nm v hv]; simp
  -- Exact relation between `dynCandSet` before and after inserting `s` for `t ∈ st.segments`.
  let st_next_cand (t : Segment) (ht : t.InOpenUnitSquareQs) : Finset Segment :=
    Sf'.filter fun u ↦ t.length ≤ u.length ∧ ∃ c ∈ coverCanonicalSquares t ht, u ∈ inter2 c
  have hcand_old_eq : ∀ t ∈ st.segments, ∀ (ht : t.InOpenUnitSquareQs),
      st_next_cand t ht =
        if (∃ d ∈ visited, t ∈ st.assoc d) ∧ t.length ≤ s.length then
          insert s (dynCandSet st t ht)
        else dynCandSet st t ht := by
    intro t ht_mem ht
    have haff : (∃ d ∈ visited, t ∈ st.assoc d) ↔
        ∃ c ∈ coverCanonicalSquares t ht, s ∈ inter2 c := by
      constructor
      · rintro ⟨d, hd_vis, hd_ass⟩
        rcases (hst.assoc_exact d t).mp hd_ass with ⟨_, _, hd_cov⟩
        have hd_c := ((hvis_mem d).mp hd_vis).resolve_right List.not_mem_nil
        refine ⟨d, hd_cov, (hi2_perm d hd_c).mem_iff.mpr List.mem_cons_self⟩
      · rintro ⟨c, hc_cov, hs_in⟩
        have hcV : c ∈ qt1.tree.elements := hqt1_sub (hcov_in t ht_mem ht c hc_cov)
        have hcond : c ∈ qt1.tree.elements ∧ (∃ c' ∈ cs, c'.toPath <+: c.toPath) ∧
            (s.points ∩ c.toSet).Nonempty := by
          rcases (hi2_exact c hcV s).mp hs_in with ⟨_, ⟨_, c', hc', hpre⟩, hint⟩
          exact ⟨hcV, ⟨c', hc', hpre⟩, hint⟩
        exact ⟨c, (hvis_mem c).mpr (Or.inl hcond), (hst.assoc_exact c t).mpr ⟨ht_mem, ht, hc_cov⟩⟩
    ext u
    simp only [st_next_cand, Sf', Finset.mem_filter, mem_segmentListToFinset]
    split_ifs with hcond
    · simp only [Finset.mem_insert, mem_dynCandSet]
      constructor
      · rintro ⟨hu_mem, hlen, c, hc_cov, hu_in⟩
        rcases List.mem_cons.mp hu_mem with rfl | hu_old
        · exact Or.inl rfl
        · refine Or.inr ⟨hu_old, hlen, c, hc_cov, ?_⟩
          have hcV0 : c ∈ st.qt.tree.elements := hcov_in t ht_mem ht c hc_cov
          have hcV1 : c ∈ qt1.tree.elements := hqt1_sub hcV0
          have hu_ne_s : u ≠ s := fun h ↦ hfresh (h ▸ hu_old)
          have hu_i1 : u ∈ inter1 c := by
            by_cases hcv : c ∈ qt1.tree.elements ∧ (∃ c' ∈ cs, c'.toPath <+: c.toPath) ∧
                (s.points ∩ c.toSet).Nonempty
            · exact (List.mem_cons.mp ((hi2_perm c hcv).mem_iff.mp hu_in)).resolve_left hu_ne_s
            · rwa [hi2_eq c hcv] at hu_in
          rwa [hi1_old c hcV0] at hu_i1
      · rintro (rfl | ⟨hu_old, hlen, c, hc_cov, hu_in⟩)
        · exact ⟨List.mem_cons_self, hcond.2, haff.mp hcond.1⟩
        · have hcV0 : c ∈ st.qt.tree.elements := hcov_in t ht_mem ht c hc_cov
          have hu_i1 : u ∈ inter1 c := by rwa [hi1_old c hcV0]
          refine ⟨List.mem_cons_of_mem _ hu_old, hlen, c, hc_cov, ?_⟩
          by_cases hcv : c ∈ qt1.tree.elements ∧ (∃ c' ∈ cs, c'.toPath <+: c.toPath) ∧
              (s.points ∩ c.toSet).Nonempty
          · exact (hi2_perm c hcv).mem_iff.mpr (List.mem_cons_of_mem _ hu_i1)
          · rwa [hi2_eq c hcv]
    · simp only [mem_dynCandSet]
      constructor
      · rintro ⟨hu_mem, hlen, c, hc_cov, hu_in⟩
        rcases List.mem_cons.mp hu_mem with rfl | hu_old
        · exact (hcond ⟨haff.mpr ⟨c, hc_cov, hu_in⟩, hlen⟩).elim
        · refine ⟨hu_old, hlen, c, hc_cov, ?_⟩
          have hcV0 : c ∈ st.qt.tree.elements := hcov_in t ht_mem ht c hc_cov
          have hu_ne_s : u ≠ s := fun h ↦ hfresh (h ▸ hu_old)
          have hu_i1 : u ∈ inter1 c := by
            by_cases hcv : c ∈ qt1.tree.elements ∧ (∃ c' ∈ cs, c'.toPath <+: c.toPath) ∧
                (s.points ∩ c.toSet).Nonempty
            · exact (List.mem_cons.mp ((hi2_perm c hcv).mem_iff.mp hu_in)).resolve_left hu_ne_s
            · rwa [hi2_eq c hcv] at hu_in
          rwa [hi1_old c hcV0] at hu_i1
      · rintro ⟨hu_old, hlen, c, hc_cov, hu_in⟩
        have hcV0 : c ∈ st.qt.tree.elements := hcov_in t ht_mem ht c hc_cov
        have hu_i1 : u ∈ inter1 c := by rwa [hi1_old c hcV0]
        refine ⟨List.mem_cons_of_mem _ hu_old, hlen, c, hc_cov, ?_⟩
        by_cases hcv : c ∈ qt1.tree.elements ∧ (∃ c' ∈ cs, c'.toPath <+: c.toPath) ∧
            (s.points ∩ c.toSet).Nonempty
        · exact (hi2_perm c hcv).mem_iff.mpr (List.mem_cons_of_mem _ hu_i1)
        · rwa [hi2_eq c hcv]
  -- Phase 4: update affected old segments' ball counts.
  have hcard_old_bump : ∀ d ∈ visited, ∀ t ∈ st.assoc d, t.length ≤ s.length →
      ∀ k : Fin 48600,
        st.ballCounts t k + (if s.densityIntersects
          ((balls3Approx t)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))
          then 1 else 0) ≤ lam' := by
    intro d hd t ht htle k
    have ht_mem : t ∈ st.segments := ((hst.assoc_exact d t).mp ht).1
    have htu : t.InOpenUnitSquareQs := hst.segs_inUnit t ht_mem
    set B := (balls3Approx t)[k.val]'(by rw [balls3Approx_length]; exact k.isLt)
    have hcand_ins : st_next_cand t htu = insert s (dynCandSet st t htu) := by
      have hcond_ex : (∃ d ∈ visited, t ∈ st.assoc d) ∧ t.length ≤ s.length := ⟨⟨d, hd, ht⟩, htle⟩
      rw [hcand_old_eq t ht_mem htu]; simp [hcond_ex]
    have hs_not_cand : s ∉ dynCandSet st t htu := by
      simp [mem_dynCandSet, hfresh]
    have hcard_eq : (intersectingSegments (st_next_cand t htu) B).card =
        st.ballCounts t k + (if s.densityIntersects B then 1 else 0) := by
      rw [hst.ballCounts_exact t ht_mem htu k, hcand_ins]
      by_cases hdi : s.densityIntersects B
      · have hset : intersectingSegments (insert s (dynCandSet st t htu)) B =
            insert s (intersectingSegments (dynCandSet st t htu) B) := by
          ext x
          simp only [mem_intersectingSegments, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxi⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxi⟩
          · rintro (rfl | ⟨hx, hxi⟩)
            · exact ⟨Or.inl rfl, hdi⟩
            · exact ⟨Or.inr hx, hxi⟩
        have hs_not_i : s ∉ intersectingSegments (dynCandSet st t htu) B := fun h ↦
          hs_not_cand (mem_intersectingSegments.mp h).1
        rw [hset, Finset.card_insert_of_notMem hs_not_i]; simp only [hdi, ↓reduceIte]; rfl
      · have hset : intersectingSegments (insert s (dynCandSet st t htu)) B =
            intersectingSegments (dynCandSet st t htu) B := by
          ext x
          simp only [mem_intersectingSegments, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxi⟩
            · exact (hdi hxi).elim
            · exact ⟨hx, hxi⟩
          · rintro ⟨hx, hxi⟩; exact ⟨Or.inr hx, hxi⟩
        rw [hset]; simp only [hdi, ↓reduceIte, add_zero]; rfl
    rw [← hcard_eq]
    have hsub : intersectingSegments (st_next_cand t htu) B ⊆ intersectingSegments Sf' B :=
      fun x hx ↦ mem_intersectingSegments.mpr
        ⟨(Finset.mem_filter.mp (mem_intersectingSegments.mp hx).1).1,
         (mem_intersectingSegments.mp hx).2⟩
    exact (Finset.card_le_card hsub).trans ((isLowDensity_lowDensityValue Sf').card_le B)
  obtain ⟨_, hbc1_eq, hest1_ge, hest1_le, hbc1_le_est, ht4⟩ :=
    updateAffectedBalls_spec s st.assoc (225 * lam) (fun d ↦ hst.assoc_length_le d) visited
      (fun _ ↦ false) st.ballCounts st.estLambda lam' (hst.estLambda_le.trans hlam_le)
      (by
        intro d hd t ht htl _ k
        rw [propIte_eq]
        exact hcard_old_bump d hd t ht htl k)
  simp only [propIte_eq] at hbc1_eq
  set bc1 := ⟪updateAffectedBalls s st.assoc visited (fun _ ↦ false) st.ballCounts st.estLambda⟫.2.1
  set est1 :=
    ⟪updateAffectedBalls s st.assoc visited (fun _ ↦ false) st.ballCounts st.estLambda⟫.2.2
  -- Phase 5: collect candidates for `s` and evaluate all 48,600 balls of `s`.
  obtain ⟨hcand_nd, hcand_mem, hcand_len, ht5a⟩ :=
    collectCandCover_spec s.length inter2 lam' hi2_lam' cs (fun _ ↦ false) []
      List.nodup_nil (fun _ ↦ by simp)
  set candNew := ⟪collectCandCover s.length inter2 cs (fun _ ↦ false) []⟫.2
  have hcandNew_eq : segmentListToFinset candNew = st_next_cand s hs := by
    ext t
    simp only [mem_segmentListToFinset, hcand_mem t, List.not_mem_nil, or_false,
      st_next_cand, Sf', Finset.mem_filter]
    constructor
    · rintro ⟨c, hc_cov, ht_in, hlen⟩
      have hcV : c ∈ qt1.tree.elements := hcs_in1 c hc_cov
      exact ⟨((hi2_exact c hcV t).mp ht_in).1, hlen, c, hc_cov, ht_in⟩
    · rintro ⟨_, hlen, c, hc_cov, ht_in⟩
      exact ⟨c, hc_cov, ht_in, hlen⟩
  have heval_le : ∀ k ∈ allBallIndices,
      (countIntersectingTime candNew
        ((balls3Approx s)[k.val]'(by rw [balls3Approx_length]; exact k.isLt))).ret ≤ lam' := by
    intro k _
    let B := (balls3Approx s)[k.val]'(by rw [balls3Approx_length]; exact k.isLt)
    rw [countIntersectingTime_ret_nodup hcand_nd B, hcandNew_eq]
    have hsub : intersectingSegments (st_next_cand s hs) B ⊆ intersectingSegments Sf' B :=
      fun x hx ↦ mem_intersectingSegments.mpr
        ⟨(Finset.mem_filter.mp (mem_intersectingSegments.mp hx).1).1,
         (mem_intersectingSegments.mp hx).2⟩
    exact (Finset.card_le_card hsub).trans ((isLowDensity_lowDensityValue Sf').card_le B)
  obtain ⟨hfNew_eq, hest2_ge, hest2_le, hfNew_le_est, ht5b⟩ :=
    evalSegBalls_spec s candNew allBallIndices allBallIndices_nodup (fun _ ↦ 0)
      est1 lam' hest1_le heval_le
  set fNew := ⟪evalSegBalls s candNew allBallIndices (fun _ ↦ 0) est1⟫.1
  set est2 := ⟪evalSegBalls s candNew allBallIndices (fun _ ↦ 0) est1⟫.2
  have hret_eq : ⟪dynamicInsert st s hs⟫ = {
      segments := s :: st.segments
      qt := qt1
      inter := inter2
      assoc := assoc1
      ballCounts := Function.update bc1 s fNew
      estLambda := est2 } := by
    simp only [dynamicInsert, segUpdate_eq, ret_bind, ret_pure]
    rfl
  rw [hret_eq]
  refine ⟨?_, rfl, visited.length, ?_, ?_, ?_⟩
  · -- Verify all 13 fields of `DynamicLowDensityState.Valid`.
    refine ⟨List.nodup_cons.mpr ⟨hfresh, hst.segs_nodup⟩, ?_, hqt1_val, ?_, hi2_nd, hi2_dec,
      hi2_exact, hi2_nm, fun v ↦ ha1_nd v (hst.assoc_nodup v), ?_, ?_, hest2_le, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hs
      · exact hst.segs_inUnit t ht'
    · intro c
      rw [hqt1_st c, hst.stored_eq c]
      constructor
      · rintro (hc | ⟨t, ht, htu, hct⟩)
        · exact ⟨s, List.mem_cons_self, hs, hc⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, htu, hct⟩
      · rintro ⟨t, ht, htu, hct⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hct
        · exact Or.inr ⟨t, ht', htu, hct⟩
    · intro v t
      rw [ha1_mem v t, hst.assoc_exact v t]
      constructor
      · rintro (⟨rfl, hvc⟩ | ⟨ht, htu, hvc⟩)
        · exact ⟨List.mem_cons_self, hs, hvc⟩
        · exact ⟨List.mem_cons_of_mem _ ht, htu, hvc⟩
      · rintro ⟨ht, htu, hvc⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl ⟨rfl, hvc⟩
        · exact Or.inr ⟨ht', htu, hvc⟩
    · intro t ht htu k
      have hst_next_eq : dynCandSet {
          segments := s :: st.segments, qt := qt1, inter := inter2, assoc := assoc1,
          ballCounts := Function.update bc1 s fNew, estLambda := est2 } t htu =
          st_next_cand t htu := by
        ext x
        simp [mem_dynCandSet, st_next_cand, Sf', mem_segmentListToFinset]
      dsimp only
      rw [hst_next_eq]
      rcases List.mem_cons.mp ht with rfl | ht_old
      · rw [Function.update_self, hfNew_eq k (mem_allBallIndices k),
          countIntersectingTime_ret_nodup hcand_nd, hcandNew_eq]
      · have hts : t ≠ s := fun h ↦ hfresh (h ▸ ht_old)
        rw [Function.update_of_ne hts, hbc1_eq t k]
        simp only [and_true]
        set B := (balls3Approx t)[k.val]'(by rw [balls3Approx_length]; exact k.isLt)
        rw [hcand_old_eq t ht_old htu]
        by_cases hcond : (∃ d ∈ visited, t ∈ st.assoc d) ∧ t.length ≤ s.length
        · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
          have hs_not_cand : s ∉ dynCandSet st t htu := by
            simp [mem_dynCandSet, hfresh]
          rw [hst.ballCounts_exact t ht_old htu k]
          by_cases hdi : s.densityIntersects B
          · have hset : intersectingSegments (insert s (dynCandSet st t htu)) B =
                insert s (intersectingSegments (dynCandSet st t htu) B) := by
              ext x
              simp only [mem_intersectingSegments, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hx, hxi⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hx, hxi⟩
              · rintro (rfl | ⟨hx, hxi⟩)
                · exact ⟨Or.inl rfl, hdi⟩
                · exact ⟨Or.inr hx, hxi⟩
            have hs_not_i : s ∉ intersectingSegments (dynCandSet st t htu) B := fun h ↦
              hs_not_cand (mem_intersectingSegments.mp h).1
            rw [hset, Finset.card_insert_of_notMem hs_not_i]; simp only [hdi, ↓reduceIte]; rfl
          · have hset : intersectingSegments (insert s (dynCandSet st t htu)) B =
                intersectingSegments (dynCandSet st t htu) B := by
              ext x
              simp only [mem_intersectingSegments, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hx, hxi⟩
                · exact (hdi hxi).elim
                · exact ⟨hx, hxi⟩
              · rintro ⟨hx, hxi⟩; exact ⟨Or.inr hx, hxi⟩
            rw [hset]; simp only [hdi, ↓reduceIte, add_zero]; rfl
        · simp only [hcond, ↓reduceIte]
          exact hst.ballCounts_exact t ht_old htu k
    · intro t ht k
      dsimp only
      rcases List.mem_cons.mp ht with rfl | ht_old
      · rw [Function.update_self]; exact hfNew_le_est k (mem_allBallIndices k)
      · have hts : t ≠ s := fun h ↦ hfresh (h ▸ ht_old)
        rw [Function.update_of_ne hts]
        exact le_trans (hbc1_le_est t k (hst.estLambda_ge t ht_old k)) hest2_ge
  · -- Potential increase: `totalDynInterLen st + visited.length ≤ totalDynInterLen st'`.
    rw [totalDynInterLen_eq, totalDynInterLen_eq]
    dsimp only
    have hsum1 : ∑ v ∈ st.qt.tree.elements, (st.inter v).length ≤
        ∑ v ∈ qt1.tree.elements, (inter1 v).length := by
      calc ∑ v ∈ st.qt.tree.elements, (st.inter v).length
          = ∑ v ∈ st.qt.tree.elements, (inter1 v).length :=
            Finset.sum_congr rfl fun v hv ↦ congrArg List.length (hi1_old v hv).symm
        _ ≤ ∑ v ∈ qt1.tree.elements, (inter1 v).length := Finset.sum_le_sum_of_subset hqt1_sub
    have hvis_sub : visited.toFinset ⊆ qt1.tree.elements := fun v hv ↦
      (((hvis_mem v).mp (List.mem_toFinset.mp hv)).resolve_right List.not_mem_nil).1
    have hsum2 : (∑ v ∈ qt1.tree.elements, (inter1 v).length) + visited.length =
        ∑ v ∈ qt1.tree.elements, (inter2 v).length := by
      have hpoint : ∀ v ∈ qt1.tree.elements,
          (inter2 v).length = (inter1 v).length + if v ∈ visited.toFinset then 1 else 0 := by
        intro v hvV
        by_cases hvv : v ∈ visited.toFinset
        · have hv_c := ((hvis_mem v).mp (List.mem_toFinset.mp hvv)).resolve_right List.not_mem_nil
          rw [(hi2_perm v hv_c).length_eq, List.length_cons]; simp [hvv]
        · have hnot : ¬ (v ∈ qt1.tree.elements ∧ (∃ c ∈ cs, c.toPath <+: v.toPath) ∧
              (s.points ∩ v.toSet).Nonempty) := fun h ↦
            hvv (List.mem_toFinset.mpr ((hvis_mem v).mpr (Or.inl h)))
          rw [hi2_eq v hnot]; simp [hvv]
      calc (∑ v ∈ qt1.tree.elements, (inter1 v).length) + visited.length
          = (∑ v ∈ qt1.tree.elements, (inter1 v).length) + visited.toFinset.card := by
            rw [List.toFinset_card_of_nodup hvis_nd]
        _ = (∑ v ∈ qt1.tree.elements, (inter1 v).length) +
              ∑ v ∈ qt1.tree.elements, if v ∈ visited.toFinset then 1 else 0 := by
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hvis_sub]
            simp
        _ = ∑ v ∈ qt1.tree.elements, ((inter1 v).length + if v ∈ visited.toFinset then 1 else 0) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ v ∈ qt1.tree.elements, (inter2 v).length :=
            Finset.sum_congr rfl fun v hv ↦ (hpoint v hv).symm
    omega
  · -- `visited.length ≤ qt1.tree.elements.card`.
    have hvis_sub : visited.toFinset ⊆ qt1.tree.elements := fun v hv ↦
      (((hvis_mem v).mp (List.mem_toFinset.mp hv)).resolve_right List.not_mem_nil).1
    rw [← List.toFinset_card_of_nodup hvis_nd]
    exact Finset.card_le_card hvis_sub
  · -- Total step count bound.
    have htime_all : (dynamicInsert st s hs).time =
        (insertCoverAndInherit cs st.qt st.inter).time +
        (updateAssocCover s cs st.assoc).time +
        (dynPushCover qt1 s cs inter1 []).time +
        (updateAffectedBalls s st.assoc visited (fun _ ↦ false) st.ballCounts st.estLambda).time +
        (collectCandCover s.length inter2 cs (fun _ ↦ false) []).time +
        (evalSegBalls s candNew allBallIndices (fun _ ↦ 0) est1).time := by
      simp only [dynamicInsert, time_bind, time_pure, add_zero, add_assoc]
      rfl
    rw [htime_all]
    have htree_le := hst.card_tree_le
    have hlog_le : Nat.log 2 (st.qt.tree.elements.card + 2 * cs.length + 2) ≤
        Nat.log 2 (242 * st.segments.length + 245) := Nat.log_mono_right (by omega)
    have ht1' : (insertCoverAndInherit cs st.qt st.inter).time ≤
        121 * (24 * Nat.log 2 (242 * st.segments.length + 245) + 24 + 2 * lam') :=
      ht1.trans (Nat.mul_le_mul hcs_len (by omega))
    have ht3' : (dynPushCover qt1 s cs inter1 []).time ≤ 121 + (lam' + 5) * visited.length := by
      simp only [List.length_nil, Nat.sub_zero] at ht3
      exact ht3.trans (Nat.add_le_add hcs_len (Nat.mul_le_mul_right _ (by omega)))
    have ht4' : (updateAffectedBalls s st.assoc visited (fun _ ↦ false) st.ballCounts
          st.estLambda).time ≤ visited.length * (48601 * (225 * lam') + 1) :=
      ht4.trans (Nat.mul_le_mul_left _ (by omega))
    have ht5a' : (collectCandCover s.length inter2 cs (fun _ ↦ false) []).time ≤
        121 * (lam' + 1) := ht5a.trans (Nat.mul_le_mul_right _ hcs_len)
    have hcand_le : candNew.length ≤ 121 * lam' := by
      simp only [List.length_nil, zero_add] at hcand_len
      exact hcand_len.trans (Nat.mul_le_mul_right lam' hcs_len)
    have ht5b' : (evalSegBalls s candNew allBallIndices (fun _ ↦ 0) est1).time ≤
        48600 * (121 * lam' + 1) := by
      rw [ht5b, allBallIndices_length]
      exact Nat.mul_le_mul_left 48600 (Nat.add_le_add_right hcand_le 1)
    nlinarith

/-- Worst-case single-insertion bound (`main.tex:778-788`): Algorithm 3 maintains a 3-approximation
in `O(log n + λ n)` worst-case time per insertion. -/
theorem thm_insertion_worstCase {st : DynamicLowDensityState} (hst : st.Valid)
    (s : Segment) (hs : s.InOpenUnitSquareQs) (hfresh : s ∉ st.segments) :
    let st' := ⟪dynamicInsert st s hs⟫
    let n := st.segments.length
    let lam' := lowDensityValue (segmentListToFinset (s :: st.segments))
    st'.Valid ∧
    IsApproxLowDensity 3 (segmentListToFinset (s :: st.segments)) st'.estLambda ∧
    (dynamicInsert st s hs).time ≤
      2904 * Nat.log 2 (242 * n + 245) +
      (2646324692 * n + 2663141486) * lam' + 1452 * n + 53327 := by
  dsimp only
  obtain ⟨hval', hsegs', k, _, hk_le, htime⟩ := dynamicInsert_spec hst s hs hfresh
  have hcard' :
      ⟪dynamicInsert st s hs⟫.qt.tree.elements.card ≤ 242 * (st.segments.length + 1) + 1 := by
    have := hval'.card_tree_le
    rwa [hsegs', List.length_cons] at this
  have hk_bound : k ≤ 242 * st.segments.length + 243 := by omega
  refine ⟨hval', hsegs' ▸ hval'.isApproxLowDensity, ?_⟩
  nlinarith

/-- Sequential insertion of a list `S` of segments into `st` via Algorithm 3 (`alg:insert`). -/
noncomputable def dynamicInsertAll (st : DynamicLowDensityState) :
    (S : List Segment) → (∀ s ∈ S, s.InOpenUnitSquareQs) → TimeM ℕ DynamicLowDensityState
  | [], _ => return st
  | s :: rest, hS => do
    let st1 ← dynamicInsert st s (hS s List.mem_cons_self)
    dynamicInsertAll st1 rest (fun t ht ↦ hS t (List.mem_cons_of_mem _ ht))

private lemma dynamicInsertAll_spec (st : DynamicLowDensityState) (hst : st.Valid)
    (S : List Segment) (hS : ∀ s ∈ S, s.InOpenUnitSquareQs)
    (hnd : S.Nodup) (hdisj : ∀ s ∈ S, s ∉ st.segments) :
    let stFinal := ⟪dynamicInsertAll st S hS⟫
    let lamF := lowDensityValue (segmentListToFinset (S ++ st.segments))
    let N := S.length + st.segments.length
    stFinal.Valid ∧
    stFinal.segments.Perm (S ++ st.segments) ∧
    (dynamicInsertAll st S hS).time ≤
      S.length * (2904 * Nat.log 2 (242 * N + 245) + 5881568 * lamF + 51869) +
      (10935226 * lamF + 6) * (totalDynInterLen stFinal - totalDynInterLen st) ∧
    totalDynInterLen st ≤ totalDynInterLen stFinal := by
  dsimp only
  induction S generalizing st with
  | nil =>
    refine ⟨hst, List.Perm.refl _, by simp [dynamicInsertAll], by simp [dynamicInsertAll]⟩
  | cons s rest ih =>
    rw [List.nodup_cons] at hnd
    have hs_fresh : s ∉ st.segments := hdisj s List.mem_cons_self
    obtain ⟨hval1, hsegs1, k, hpot1, _, htime1⟩ :=
      dynamicInsert_spec hst s (hS s List.mem_cons_self) hs_fresh
    let st1 := ⟪dynamicInsert st s (hS s List.mem_cons_self)⟫
    have hdisj1 : ∀ t ∈ rest, t ∉ st1.segments := by
      intro t ht hmem
      rw [hsegs1, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact hnd.1 ht
      · exact hdisj t (List.mem_cons_of_mem _ ht) hmem'
    obtain ⟨hvalF, hpermF, htimeF, hpotF⟩ :=
      ih st1 hval1 (fun t ht ↦ hS t (List.mem_cons_of_mem _ ht)) hnd.2 hdisj1
    have hperm_all : (rest ++ st1.segments).Perm ((s :: rest) ++ st.segments) := by
      rw [hsegs1, List.cons_append]
      exact (List.perm_middle (l₁ := rest) (l₂ := st.segments) (a := s))
    have hset_eq : segmentListToFinset (rest ++ st1.segments) =
        segmentListToFinset ((s :: rest) ++ st.segments) := by
      ext x; simp only [mem_segmentListToFinset]; exact hperm_all.mem_iff
    have hlam1_le : lowDensityValue (segmentListToFinset (s :: st.segments)) ≤
        lowDensityValue (segmentListToFinset ((s :: rest) ++ st.segments)) := by
      apply lowDensityValue_mono
      intro x hx
      rw [mem_segmentListToFinset] at hx ⊢
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx')
    have hlen_eq : rest.length + st1.segments.length =
        (s :: rest).length + st.segments.length := by
      rw [hsegs1, List.length_cons, List.length_cons]; omega
    simp only [dynamicInsertAll, ret_bind, time_bind, List.length_cons]
    refine ⟨hvalF, hpermF.trans hperm_all, ?_, by dsimp only [st1] at hpotF; omega⟩
    rw [hset_eq, hlen_eq] at htimeF
    have hlog_le : Nat.log 2 (242 * st.segments.length + 245) ≤
        Nat.log 2 (242 * (rest.length + 1 + st.segments.length) + 245) :=
      Nat.log_mono_right (by omega)
    let lamF := lowDensityValue (segmentListToFinset ((s :: rest) ++ st.segments))
    let A := 2904 * Nat.log 2 (242 * (rest.length + 1 + st.segments.length) + 245) +
      5881568 * lamF + 51869
    have ht1_le : (dynamicInsert st s (hS s List.mem_cons_self)).time ≤
        A + (10935226 * lamF + 6) * k := by
      change _ ≤ (2904 * Nat.log 2 (242 * (rest.length + 1 + st.segments.length) + 245) +
        5881568 * lamF + 51869) + (10935226 * lamF + 6) * k
      have hle1 : lowDensityValue (segmentListToFinset (s :: st.segments)) ≤ lamF := hlam1_le
      nlinarith
    have hmul_A : (rest.length + 1) * A = A + rest.length * A := by ring
    have hmul_k : (10935226 * lamF + 6) * k +
        (10935226 * lamF + 6) *
          (totalDynInterLen
              ⟪dynamicInsertAll st1 rest (fun t ht ↦ hS t (List.mem_cons_of_mem _ ht))⟫ -
            totalDynInterLen st1) ≤
        (10935226 * lamF + 6) *
          (totalDynInterLen
              ⟪dynamicInsertAll st1 rest (fun t ht ↦ hS t (List.mem_cons_of_mem _ ht))⟫ -
            totalDynInterLen st) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by dsimp only [st1] at hpotF ⊢; omega)
    simp only [List.length_cons] at htimeF
    change (dynamicInsertAll st1 rest (fun t ht ↦ hS t (List.mem_cons_of_mem _ ht))).time ≤
      rest.length * A +
        (10935226 * lamF + 6) *
          (totalDynInterLen
              ⟪dynamicInsertAll st1 rest (fun t ht ↦ hS t (List.mem_cons_of_mem _ ht))⟫ -
            totalDynInterLen st1) at htimeF
    change (dynamicInsert st s (hS s List.mem_cons_self)).time +
      (dynamicInsertAll st1 rest (fun t ht ↦ hS t (List.mem_cons_of_mem _ ht))).time ≤
      (rest.length + 1) * A +
        (10935226 * lamF + 6) *
          (totalDynInterLen
              ⟪dynamicInsertAll st1 rest (fun t ht ↦ hS t (List.mem_cons_of_mem _ ht))⟫ -
            totalDynInterLen st)
    omega

/-- Theorem `thm:insertion` (`main.tex:531-533, 778-792`): inserting `n` distinct segments `S`
(with `Q_s ⊂ (0, 1)²`) sequentially via Algorithm 3 (`alg:insert`) maintains a 3-approximation of
the `λ`-low-density value at every step and takes total time `O(n (log n + λ²))`, i.e.,
`O(log n + λ²)` amortized time per insertion. -/
theorem thm_insertion {S : List Segment} (hnd : S.Nodup)
    (hS : ∀ s ∈ S, s.InOpenUnitSquareQs) :
    let res := dynamicInsertAll DynamicLowDensityState.empty S hS
    let Sf := segmentListToFinset S
    let lam := lowDensityValue Sf
    let n := S.length
    res.ret.Valid ∧
    IsApproxLowDensity 3 Sf res.ret.estLambda ∧
    res.time ≤
      n * (2904 * Nat.log 2 (242 * n + 245) + 5881568 * lam + 51869) +
      (10935226 * lam + 6) * ((242 * n + 1) * lam) := by
  dsimp only
  obtain ⟨hval, hperm, htime, _⟩ :=
    dynamicInsertAll_spec DynamicLowDensityState.empty DynamicLowDensityState.empty_valid
      S hS hnd (fun _ _ ↦ by simp)
  simp only [DynamicLowDensityState.empty_segments, List.append_nil, List.length_nil,
    add_zero] at hperm htime
  have hset_eq : segmentListToFinset ⟪dynamicInsertAll DynamicLowDensityState.empty S hS⟫.segments =
      segmentListToFinset S := by
    ext x; simp only [mem_segmentListToFinset]; exact hperm.mem_iff
  have htot0 : totalDynInterLen DynamicLowDensityState.empty = 0 := totalDynInterLen_empty
  have htotF : totalDynInterLen ⟪dynamicInsertAll DynamicLowDensityState.empty S hS⟫ ≤
      (242 * S.length + 1) * lowDensityValue (segmentListToFinset S) := by
    have h := hval.totalDynInterLen_le
    rw [hperm.length_eq, hset_eq] at h
    exact h
  rw [htot0, Nat.sub_zero] at htime
  refine ⟨hval, hset_eq ▸ hval.isApproxLowDensity, ?_⟩
  exact htime.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ htotF) _)

end Papers.arxiv_2211_07039
