module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongsheng Wu, Xiande Zhang, "Balanced
   reconstruction codes for single edits", arXiv:2207.00832 (v1),
   https://arxiv.org/abs/2207.00832. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00832.Defs

/-!
# Run Counts and Enumeration in Balanced and Deletion-Ball Ambient Spaces

Formalizes the run-count function $r(\mathbf{x})$, monotonicity under single deletion,
$|B^{\mathrm{D}}(\mathbf{x})| = r(\mathbf{x})$, and Lemma `Vruns` (`main.tex:424-429`) of Wu and
Zhang (`arXiv:2207.00832v1`).

## Main declarations

- `Papers.arxiv_2207_00832.runCount`, `runCount_zero`, `runCount_succ`, `one_le_runCount`,
  `runCount_le_length`, `runCount_deleteAt_le`, `card_ballD_eq_runCount`:
  number of maximal constant runs $r(\mathbf{x})$ and $|B^{\mathrm{D}}(\mathbf{x})| =
  r(\mathbf{x})$.
- `Papers.arxiv_2207_00832.card_balancedWords_runCount_eq`,
  `card_delBallAmbient_runCount_eq`: run-count enumeration in $U_n$ and $V_{n-1}$
  (Lemma `Vruns`, `main.tex:424-429`).
-/

public section

namespace Papers.arxiv_2207_00832

open Finset

/-! ### Run count $r(\mathbf{x})$ and Lemma `Vruns` -/

/-- The number of maximal constant runs $r(\mathbf{x})$ of a binary word
$\mathbf{x} \in \mathbb{F}_2^n$. -/
def runCount : {n : ℕ} → (Fin n → ZMod 2) → ℕ
  | 0, _ => 0
  | m + 1, x => 1 + (Finset.univ.filter fun k : Fin m ↦ x k.castSucc ≠ x k.succ).card

theorem runCount_zero (x : Fin 0 → ZMod 2) : runCount x = 0 := by
  unfold runCount
  rfl

theorem runCount_succ {m : ℕ} (x : Fin (m + 1) → ZMod 2) :
    runCount x = 1 + (Finset.univ.filter fun k : Fin m ↦ x k.castSucc ≠ x k.succ).card := by
  unfold runCount
  rfl

theorem one_le_runCount {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod 2) : 1 ≤ runCount x := by
  cases n with
  | zero => omega
  | succ m => rw [runCount_succ]; omega

theorem runCount_le_length {n : ℕ} (x : Fin n → ZMod 2) : runCount x ≤ n := by
  cases n with
  | zero => rw [runCount_zero]
  | succ m =>
    rw [runCount_succ]
    have h := Finset.card_filter_le Finset.univ (fun k : Fin m ↦ x k.castSucc ≠ x k.succ)
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega

/-- Deleting one coordinate cannot increase the number of runs:
$r(\mathbf{x}') \le r(\mathbf{x})$. -/
theorem runCount_deleteAt_le {n : ℕ} (x : Fin n → ZMod 2) (d : Fin n) :
    runCount (TauCeti.deleteAt x d) ≤ runCount x := by
  cases n with
  | zero => exact Fin.elim0 d
  | succ m =>
    cases m with
    | zero => rw [runCount_zero, runCount_succ]; omega
    | succ r =>
      rw [runCount_succ, runCount_succ]
      refine Nat.add_le_add_left ?_ 1
      let S := Finset.univ.filter fun j : Fin r ↦
        (TauCeti.deleteAt x d) j.castSucc ≠ (TauCeti.deleteAt x d) j.succ
      let T := Finset.univ.filter fun k : Fin (r + 1) ↦ x k.castSucc ≠ x k.succ
      let f : Fin r → Fin (r + 1) := fun j ↦
        if j.val + 1 < d.val then j.castSucc
        else if d.val ≤ j.val then j.succ
        else if x j.castSucc.castSucc ≠ x d then j.castSucc else j.succ
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro j hj
        have hj' : (TauCeti.deleteAt x d) j.castSucc ≠ (TauCeti.deleteAt x d) j.succ :=
          (mem_filter.mp (mem_coe.mp hj)).2
        simp only [TauCeti.deleteAt_apply] at hj'
        simp only [mem_coe, mem_filter, mem_univ, true_and]
        dsimp [f]
        split_ifs with h1 h2 h3
        · have hc : Fin.deleteIdx d j.castSucc = j.castSucc.castSucc := by
            ext; rw [Fin.deleteIdx_of_lt (by simp; omega)]; simp
          have hs : Fin.deleteIdx d j.succ = j.castSucc.succ := by
            ext; rw [Fin.deleteIdx_of_lt (by simp; omega)]; simp
          rwa [hc, hs] at hj'
        · have hc : Fin.deleteIdx d j.castSucc = j.succ.castSucc := by
            ext; rw [Fin.deleteIdx_of_ge (by simp; omega)]; simp
          have hs : Fin.deleteIdx d j.succ = j.succ.succ := by
            ext; rw [Fin.deleteIdx_of_ge (by simp; omega)]; simp
          rwa [hc, hs] at hj'
        · have hc : Fin.deleteIdx d j.castSucc = j.castSucc.castSucc := by
            ext; rw [Fin.deleteIdx_of_lt (by simp; omega)]; simp
          have hs : Fin.deleteIdx d j.succ = j.succ.succ := by
            ext; rw [Fin.deleteIdx_of_ge (by simp; omega)]; simp
          have hd : d = j.castSucc.succ := by ext; simp; omega
          rw [hc, hs] at hj'
          rw [hd] at h3
          change x j.castSucc.castSucc = x j.castSucc.succ at h3
          rw [h3] at hj'
          exact hj'
        · have hd : d = j.castSucc.succ := by ext; simp; omega
          rwa [hd] at h3
      · intro j₁ _ j₂ _ heq
        dsimp [f] at heq
        by_cases h1 : j₁.val + 1 < d.val <;> by_cases h2 : j₂.val + 1 < d.val <;>
          by_cases g1 : d.val ≤ j₁.val <;> by_cases g2 : d.val ≤ j₂.val <;>
          simp only [h1, h2, g1, g2, ↓reduceIte] at heq
        all_goals (try split_ifs at heq)
        all_goals (have hv := congrArg Fin.val heq; simp at hv; ext; omega)

/-- The cardinality of the single-deletion ball equals the number of runs:
$|B^{\mathrm{D}}(\mathbf{x})| = r(\mathbf{x})$ for $n \ge 1$. -/
theorem card_ballD_eq_runCount {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod 2) :
    (ballD x).card = runCount x := by
  cases n with
  | zero => omega
  | succ m =>
    rw [runCount_succ]
    let starts : Finset (Fin (m + 1)) :=
      insert 0 ((Finset.univ.filter fun k : Fin m ↦ x k.castSucc ≠ x k.succ).image Fin.succ)
    have hcard_starts : starts.card =
        1 + (Finset.univ.filter fun k : Fin m ↦ x k.castSucc ≠ x k.succ).card := by
      have h0 : (0 : Fin (m + 1)) ∉
          (Finset.univ.filter fun k : Fin m ↦ x k.castSucc ≠ x k.succ).image Fin.succ := by
        simp
      rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ (Fin.succ_injective m),
        add_comm]
    have himg : ballD x = starts.image (fun d ↦ TauCeti.deleteAt x d) := by
      ext y
      simp only [mem_ballD, mem_image]
      constructor
      · rintro ⟨d, rfl⟩
        induction d using Fin.induction with
        | zero => exact ⟨0, by simp [starts], rfl⟩
        | succ k ih =>
          by_cases h : x k.castSucc = x k.succ
          · rw [← TauCeti.deleteAt_eq_deleteAt_of_adj_eq x k h]
            exact ih
          · refine ⟨k.succ, ?_, rfl⟩
            simp [starts, h]
      · rintro ⟨d, _, rfl⟩
        exact ⟨d, rfl⟩
    rw [himg, Finset.card_image_of_injOn, hcard_starts]
    have hkey : ∀ a ∈ starts, ∀ b ∈ starts, a < b →
        TauCeti.deleteAt x a ≠ TauCeti.deleteAt x b := by
      intro a ha b hb hlt heq
      obtain ⟨k, rfl⟩ : ∃ k : Fin m, b = k.succ := by
        have hb_pos : 0 < b.val := lt_of_le_of_lt (Nat.zero_le _) hlt
        exact ⟨⟨b.val - 1, by omega⟩, by ext; simp; omega⟩
      have hk : x k.castSucc ≠ x k.succ := by
        simp only [starts, mem_insert, Fin.succ_ne_zero, false_or, mem_image, mem_filter, mem_univ,
          true_and] at hb
        obtain ⟨k', hk', heqk⟩ := hb
        have := Fin.succ_injective m heqk
        subst this
        exact hk'
      have hval := congrFun heq ⟨k.val, by omega⟩
      simp only [TauCeti.deleteAt_apply] at hval
      have hc1 : Fin.deleteIdx a ⟨k.val, by omega⟩ = k.succ := by
        ext
        have ha_le : a.val ≤ (⟨k.val, by omega⟩ : Fin m).val := by
          simp only [Fin.lt_def, Fin.val_succ] at hlt
          change a.val ≤ k.val
          omega
        rw [Fin.deleteIdx_of_ge ha_le]
        simp
      have hc2 : Fin.deleteIdx k.succ ⟨k.val, by omega⟩ = k.castSucc := by
        ext
        have hlt_k : (⟨k.val, by omega⟩ : Fin m).val < k.succ.val := by simp
        rw [Fin.deleteIdx_of_lt hlt_k]
        simp
      rw [hc1, hc2] at hval
      exact hk hval.symm
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra hne
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hlt
    · exact hkey s₁ hs₁ s₂ hs₂ hlt heq
    · exact hne rfl
    · exact hkey s₂ hs₂ s₁ hs₁ hlt heq.symm

/-! #### Run-length enumeration -/

private def countWordsStart (b : ZMod 2) (n w i : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else (Finset.univ.filter fun x : Fin n → ZMod 2 ↦
    x ⟨0, Nat.pos_of_ne_zero hn⟩ = b ∧ hammingNorm x = w ∧ runCount x = i).card

private theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt := ZMod.val_lt a
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left; exact (ZMod.val_eq_zero a).mp (by omega)
  · right; rw [← ZMod.natCast_zmod_val a, h1]; norm_num

private theorem countWordsStart_flip (b : ZMod 2) (n w i : ℕ) (hn : 1 ≤ n) (hw : w ≤ n) :
    countWordsStart (b + 1) n w i = countWordsStart b n (n - w) i := by
  have hn0 : n ≠ 0 := by omega
  simp only [countWordsStart, dite_eq_right hn0]
  have hnorm_flip : ∀ y : Fin n → ZMod 2,
      hammingNorm y + hammingNorm (fun j : Fin n ↦ y j + 1) = n := by
    intro y
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ y j ≠ 0)
        (Finset.univ.filter fun j : Fin n ↦ y j + 1 ≠ 0) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      rcases zmod_two_eq_zero_or_one (y j) with h | h <;> rw [h] at h1 h2
      · exact h1 rfl
      · exact h2 (by decide)
    have hunion : (Finset.univ.filter fun j : Fin n ↦ y j ≠ 0) ∪
        (Finset.univ.filter fun j : Fin n ↦ y j + 1 ≠ 0) = Finset.univ := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      rcases zmod_two_eq_zero_or_one (y j) with h | h <;> rw [h] <;> decide
    simp only [hammingNorm]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hrun_flip : ∀ y : Fin n → ZMod 2, runCount (fun j ↦ y j + 1) = runCount y := by
    intro y
    cases n with
    | zero => omega
    | succ m =>
      rw [runCount_succ, runCount_succ]; congr 2; ext k
      simp only [mem_filter, mem_univ, true_and, ne_eq, add_left_inj]
  refine Finset.card_bij (fun x _ j ↦ x j + 1) ?_ ?_ ?_
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨?_, by have := hnorm_flip x; omega, by rw [hrun_flip]; exact hx.2.2⟩
    rw [hx.1, add_assoc]
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide
  · intro x _ y _ hxy; ext j; exact add_right_cancel (congrFun hxy j)
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
    refine ⟨fun j ↦ y j + 1, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, by have := hnorm_flip y; omega, by rw [hrun_flip]; exact hy.2.2⟩
      rw [hy.1]
    · ext j; dsimp only; rcases zmod_two_eq_zero_or_one (y j) with h | h <;> rw [h] <;> decide

private theorem countWordsStart_one_rec (m w i : ℕ) (hm : 1 ≤ m) :
    countWordsStart 1 (m + 1) w i =
      (if 1 ≤ w then countWordsStart 1 m (w - 1) i else 0) +
      (if 1 ≤ w ∧ 1 ≤ i then countWordsStart 0 m (w - 1) (i - 1) else 0) := by
  have hm10 : m + 1 ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  simp only [countWordsStart, dite_eq_right hm10, dite_eq_right hm0]
  let S := Finset.univ.filter fun x : Fin (m + 1) → ZMod 2 ↦
    x ⟨0, by omega⟩ = 1 ∧ hammingNorm x = w ∧ runCount x = i
  let S_same := S.filter fun x ↦ x ⟨1, by omega⟩ = 1
  let S_diff := S.filter fun x ↦ x ⟨1, by omega⟩ = 0
  have h1_idx : (1 : Fin (m + 1)) = ⟨1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1)])
  have h0_succ : (⟨0, by omega⟩ : Fin m).succ = ⟨1, by omega⟩ := rfl
  have hpart : S.card = S_same.card + S_diff.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [S_same, S_diff, mem_union, mem_filter]
      constructor
      · intro hx
        rcases zmod_two_eq_zero_or_one (x ⟨1, by omega⟩) with h | h <;> simp [hx, h]
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [S_same, S_diff, mem_filter] at h1 h2
      rw [h1.2] at h2; exact absurd h2.2 (by decide)
  have htail_norm : ∀ x : Fin (m + 1) → ZMod 2, x 0 = 1 →
      hammingNorm x = 1 + hammingNorm (fun j : Fin m ↦ x j.succ) := by
    intro x hx0
    have heq : hammingNorm x = (Finset.univ.filter fun j : Fin (m + 1) ↦ x j = 1).card := by
      simp only [hammingNorm]; congr 1; ext j
      rcases zmod_two_eq_zero_or_one (x j) with h | h <;> simp [h]
    have heq2 : hammingNorm (fun j : Fin m ↦ x j.succ) =
        (Finset.univ.filter fun j : Fin m ↦ x j.succ = 1).card := by
      simp only [hammingNorm]; congr 1; ext j
      rcases zmod_two_eq_zero_or_one (x j.succ) with h | h <;> simp [h]
    rw [heq, heq2, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, hx0]
    simp
  have htail_run : ∀ x : Fin (m + 1) → ZMod 2,
      runCount x = (if x 0 ≠ x 1 then 1 else 0) + runCount (fun j : Fin m ↦ x j.succ) := by
    intro x
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [runCount_succ, runCount_succ, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    have h0 : (0 : Fin (m' + 1)).castSucc = (0 : Fin (m' + 1 + 1)) := rfl
    have h1 : (0 : Fin (m' + 1)).succ = (1 : Fin (m' + 1 + 1)) := rfl
    have hcs : ∀ j : Fin m', (j.succ : Fin (m' + 1)).castSucc = j.castSucc.succ := fun _ ↦ rfl
    simp only [h0, h1, hcs]
    omega
  have hsame : S_same.card = if 1 ≤ w then
      (Finset.univ.filter fun y : Fin m → ZMod 2 ↦
        y ⟨0, by omega⟩ = 1 ∧ hammingNorm y = w - 1 ∧ runCount y = i).card else 0 := by
    split_ifs with hw
    · refine Finset.card_bij (fun x _ j ↦ x j.succ) ?_ ?_ ?_
      · intro x hx
        simp only [S_same, S, mem_filter, mem_univ, true_and] at hx ⊢
        have hx0 : x 0 = 1 := hx.1.1
        have hx1 : x 1 = 1 := by rw [h1_idx]; exact hx.2
        have hn := htail_norm x hx0
        have hr := htail_run x
        rw [hx0, hx1] at hr
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at hr
        refine ⟨?_, by omega, by omega⟩
        rw [h0_succ]; exact hx.2
      · intro x hx y hy hxy
        simp only [S_same, S, mem_filter, mem_univ, true_and] at hx hy
        ext j; refine Fin.cases ?_ (fun j' ↦ congrFun hxy j') j
        exact hx.1.1.trans hy.1.1.symm
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        let x : Fin (m + 1) → ZMod 2 := Fin.cons 1 y
        refine ⟨x, ?_, by ext j; simp [x]⟩
        simp only [S_same, S, mem_filter, mem_univ, true_and]
        have h0 : x ⟨0, by omega⟩ = 1 := by simp [x]
        have h1 : x ⟨1, by omega⟩ = y ⟨0, by omega⟩ := by
          dsimp only [x]; rw [← h0_succ, Fin.cons_succ]
        have hx0' : x 0 = 1 := by simp [x]
        have hn := htail_norm x hx0'
        have hr := htail_run x
        have hsub : (fun j : Fin m ↦ x j.succ) = y := by ext j; simp [x]
        rw [hsub] at hn hr
        have h1' : x 1 = 1 := by rw [h1_idx, h1]; exact hy.1
        rw [hx0', h1'] at hr
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at hr
        exact ⟨⟨h0, by omega, by omega⟩, by rw [h1]; exact hy.1⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx _
      have hx' := (mem_filter.mp hx).2
      have := htail_norm x hx'.1; omega
  have hdiff : S_diff.card = if 1 ≤ w ∧ 1 ≤ i then
      (Finset.univ.filter fun y : Fin m → ZMod 2 ↦
        y ⟨0, by omega⟩ = 0 ∧ hammingNorm y = w - 1 ∧ runCount y = i - 1).card else 0 := by
    split_ifs with hwi
    · refine Finset.card_bij (fun x _ j ↦ x j.succ) ?_ ?_ ?_
      · intro x hx
        simp only [S_diff, S, mem_filter, mem_univ, true_and] at hx ⊢
        have hx0 : x 0 = 1 := hx.1.1
        have hx1 : x 1 = 0 := by rw [h1_idx]; exact hx.2
        have hn := htail_norm x hx0
        have hr := htail_run x
        rw [hx0, hx1] at hr
        have hne10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [hne10, ne_eq, not_false_eq_true, ↓reduceIte] at hr
        refine ⟨?_, by omega, by omega⟩
        rw [h0_succ]; exact hx.2
      · intro x hx y hy hxy
        simp only [S_diff, S, mem_filter, mem_univ, true_and] at hx hy
        ext j; refine Fin.cases ?_ (fun j' ↦ congrFun hxy j') j
        exact hx.1.1.trans hy.1.1.symm
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        let x : Fin (m + 1) → ZMod 2 := Fin.cons 1 y
        refine ⟨x, ?_, by ext j; simp [x]⟩
        simp only [S_diff, S, mem_filter, mem_univ, true_and]
        have h0 : x ⟨0, by omega⟩ = 1 := by simp [x]
        have h1 : x ⟨1, by omega⟩ = y ⟨0, by omega⟩ := by
          dsimp only [x]; rw [← h0_succ, Fin.cons_succ]
        have hx0' : x 0 = 1 := by simp [x]
        have hn := htail_norm x hx0'
        have hr := htail_run x
        have hsub : (fun j : Fin m ↦ x j.succ) = y := by ext j; simp [x]
        rw [hsub] at hn hr
        have h1' : x 1 = 0 := by rw [h1_idx, h1]; exact hy.1
        have hne10 : (1 : ZMod 2) ≠ 0 := by decide
        rw [hx0', h1'] at hr
        simp only [hne10, ne_eq, not_false_eq_true, ↓reduceIte] at hr
        exact ⟨⟨h0, by omega, by omega⟩, by rw [h1]; exact hy.1⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx _
      have hx' := (mem_filter.mp hx).2
      have hn := htail_norm x hx'.1
      have hr := one_le_runCount (by omega : 1 ≤ m + 1) x
      omega
  change S.card = _
  rw [hpart, hsame, hdiff]

private theorem countWordsStart_run_zero (b : ZMod 2) (n w : ℕ) (hn : 1 ≤ n) :
    countWordsStart b n w 0 = 0 := by
  have hn0 : n ≠ 0 := by omega
  simp only [countWordsStart, dite_eq_right hn0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ ⟨_, _, hrx⟩
  have := one_le_runCount hn x
  omega

private theorem countWordsStart_one_eq (n w i : ℕ) (hn : 1 ≤ n) (hw : w ≤ n) (hi : 1 ≤ i) :
    countWordsStart 1 n w i =
      if w = 0 then 0
      else if w = n then (if i = 1 then 1 else 0)
      else if i = 1 then 0
      else (w - 1).choose ((i + 1) / 2 - 1) * (n - w - 1).choose (i / 2 - 1) := by
  induction n using Nat.strong_induction_on generalizing w i with
  | _ n ih =>
    have hnorm_count : ∀ {k : ℕ} (x : Fin k → ZMod 2),
        hammingNorm x = (Finset.univ.filter fun j : Fin k ↦ x j = 1).card := by
      intro k x; simp only [hammingNorm]; congr 1; ext j
      rcases zmod_two_eq_zero_or_one (x j) with h | h <;> simp [h]
    by_cases hw0 : w = 0
    · subst hw0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hn0 : n ≠ 0 := by omega
      simp only [countWordsStart, dite_eq_right hn0, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro x _ ⟨hx0, hnorm, _⟩
      have hpos : 0 < hammingNorm x := by
        rw [hnorm_count]
        exact Finset.card_pos.mpr ⟨⟨0, hn⟩, by simp [hx0]⟩
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw0)]
    by_cases hwn : w = n
    · subst hwn
      have hn0 : w ≠ 0 := by omega
      simp only [countWordsStart, dite_eq_right hn0, ↓reduceIte]
      have hall : ∀ x : Fin w → ZMod 2, hammingNorm x = w → ∀ j : Fin w, x j = 1 := by
        intro x hx j
        rw [hnorm_count] at hx
        have huniv : (Finset.univ.filter fun k : Fin w ↦ x k = 1) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hx)
        have hj : j ∈ Finset.univ.filter fun k : Fin w ↦ x k = 1 := by
          rw [huniv]; exact mem_univ j
        exact (mem_filter.mp hj).2
      have hrun_all : runCount (fun _ : Fin w ↦ (1 : ZMod 2)) = 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
        rw [runCount_succ]
        simp
      by_cases hi1 : i = 1
      · subst hi1
        simp only [↓reduceIte]
        have huniq : (Finset.univ.filter fun x : Fin w → ZMod 2 ↦
            x ⟨0, hn⟩ = 1 ∧ hammingNorm x = w ∧ runCount x = 1) =
            {fun _ : Fin w ↦ (1 : ZMod 2)} := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro ⟨_, hnorm, _⟩; ext j; exact hall x hnorm j
          · rintro rfl; refine ⟨rfl, ?_, hrun_all⟩
            rw [hnorm_count]; simp [Fintype.card_fin]
        rw [huniq, Finset.card_singleton]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1), Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro x _ ⟨_, hnorm, hrun⟩
        have hconst : x = fun _ ↦ 1 := by ext j; exact hall x hnorm j
        rw [hconst, hrun_all] at hrun
        omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwn)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    rw [countWordsStart_one_rec m w i hm, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 ≤ w) h)]
    have hflip_sub : countWordsStart 0 m (w - 1) (i - 1) =
        countWordsStart 1 m (m - (w - 1)) (i - 1) := by
      simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
        countWordsStart_flip 1 m (w - 1) (i - 1) hm (by omega)
    have ih1 := ih m (by omega) (w - 1) i hm (by omega) hi
    by_cases hi1 : i = 1
    · subst hi1
      rw [show (1 : ℕ) - 1 = 0 from rfl, countWordsStart_run_zero 0 m (w - 1) hm, ih1]
      split_ifs <;> omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1)]
      have ih2 := ih m (by omega) (m - (w - 1)) (i - 1) hm (by omega) (by omega)
      have hwi : 1 ≤ w ∧ 1 ≤ i := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwi h), hflip_sub, ih1, ih2]
      by_cases hw1 : w - 1 = 0
      · have hw_eq : w = 1 := by omega
        subst hw_eq
        simp only [tsub_self, ↓reduceIte, zero_add]
        have hm0 : m - 0 ≠ 0 := by omega
        have hmm : m - 0 = m := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0),
          ite_eq_left_iff.mpr (fun h ↦ absurd hmm h)]
        by_cases hi2 : i = 2
        · subst hi2; simp
        · have hi1' : i - 1 ≠ 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1')]
          have hch : (0 : ℕ).choose ((i + 1) / 2 - 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          rw [hch, zero_mul]
      · by_cases hwm' : w = m
        · subst hwm'
          have hm10 : w - 1 ≠ 0 := hw1
          have hm1w : w - 1 ≠ w := by omega
          have hw_sub : w - (w - 1) = 1 := by omega
          rw [hw_sub,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm10),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm1w),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : (1 : ℕ) ≠ 0)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : (1 : ℕ) ≠ w))]
          by_cases hi2 : i = 2
          · subst hi2; simp
          · have hi1' : i - 1 ≠ 1 := by omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1')]
            by_cases hi3 : i = 3
            · subst hi3
              simp only [show (3 + 1) / 2 - 1 = 1 from rfl, show 3 / 2 - 1 = 0 from rfl,
                show w + 1 - w - 1 = 0 by omega,
                Nat.choose_zero_right, mul_one, Nat.choose_one_right]
              omega
            · rw [show (1 : ℕ) - 1 = 0 from rfl, show w + 1 - w - 1 = 0 by omega]
              rw [Nat.choose_eq_zero_of_lt (by omega : 0 < i / 2 - 1),
                Nat.choose_eq_zero_of_lt (by omega : 0 < (i - 1 + 1) / 2 - 1),
                mul_zero, zero_mul, add_zero, mul_zero]
        · have hwm : w - 1 ≠ m := by omega
          have hmw0 : m - (w - 1) ≠ 0 := by omega
          have hmwm : m - (w - 1) ≠ m := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hwm),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hmw0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hmwm)]
          by_cases hi2 : i = 2
          · subst hi2; simp
          · have hi1' : i - 1 ≠ 1 := by omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1')]
            have hm1_eq : m - (w - 1) - 1 = m + 1 - w - 1 := by omega
            have hm2_eq : m - (m - (w - 1)) - 1 = w - 2 := by omega
            rw [hm1_eq, hm2_eq]
            rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
            · subst ht
              have ht2 : 2 ≤ t := by omega
              have h1 : (t + t + 1) / 2 - 1 = t - 1 := by omega
              have h2 : (t + t) / 2 - 1 = t - 1 := by omega
              have h3 : (t + t - 1 + 1) / 2 - 1 = t - 1 := by omega
              have h4 : (t + t - 1) / 2 - 1 = t - 2 := by omega
              rw [h1, h2, h3, h4]
              have hpas : (w - 1).choose (t - 1) =
                  (w - 2).choose (t - 2) + (w - 2).choose (t - 1) := by
                rw [show w - 1 = (w - 2).succ by omega, show t - 1 = (t - 2).succ by omega]
                exact Nat.choose_succ_succ (w - 2) (t - 2)
              rw [hpas, show w - 1 - 1 = w - 2 by omega]
              ring
            · subst ht
              have ht1 : 1 ≤ t := by omega
              have h1 : (2 * t + 1 + 1) / 2 - 1 = t := by omega
              have h2 : (2 * t + 1) / 2 - 1 = t - 1 := by omega
              have h3 : (2 * t + 1 - 1 + 1) / 2 - 1 = t - 1 := by omega
              have h4 : (2 * t + 1 - 1) / 2 - 1 = t - 1 := by omega
              rw [h1, h2, h3, h4]
              have hpas : (w - 1).choose t = (w - 2).choose (t - 1) + (w - 2).choose t := by
                rw [show w - 1 = (w - 2).succ by omega, show t = (t - 1).succ by omega]
                exact Nat.choose_succ_succ (w - 2) (t - 1)
              rw [hpas, show w - 1 - 1 = w - 2 by omega]
              ring

private theorem card_filter_hammingNorm_runCount (n w i : ℕ) (hn : 1 ≤ n)
    (hw1 : 1 ≤ w) (hw2 : w < n) (hi : 2 ≤ i) :
    (Finset.univ.filter fun x : Fin n → ZMod 2 ↦
      hammingNorm x = w ∧ runCount x = i).card =
      (w - 1).choose ((i + 1) / 2 - 1) * (n - w - 1).choose (i / 2 - 1) +
        (n - w - 1).choose ((i + 1) / 2 - 1) * (w - 1).choose (i / 2 - 1) := by
  let S := Finset.univ.filter fun x : Fin n → ZMod 2 ↦ hammingNorm x = w ∧ runCount x = i
  let S₁ := Finset.univ.filter fun x : Fin n → ZMod 2 ↦
    x ⟨0, hn⟩ = 1 ∧ hammingNorm x = w ∧ runCount x = i
  let S₀ := Finset.univ.filter fun x : Fin n → ZMod 2 ↦
    x ⟨0, hn⟩ = 0 ∧ hammingNorm x = w ∧ runCount x = i
  have hpart : S.card = S₁.card + S₀.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [S, S₁, S₀, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        rcases zmod_two_eq_zero_or_one (x ⟨0, hn⟩) with hx0 | hx0 <;> simp [hx0, h]
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · rw [Finset.disjoint_left]; intro x hx1 hx0
      simp only [S₁, S₀, mem_filter, mem_univ, true_and] at hx1 hx0
      rw [hx1.1] at hx0; exact absurd hx0.1 (by decide)
  have hn0 : n ≠ 0 := by omega
  have hS1 : S₁.card = countWordsStart 1 n w i := by
    simp [countWordsStart, dite_eq_right hn0, S₁]
  have hS0 : S₀.card = countWordsStart 0 n w i := by
    simp [countWordsStart, dite_eq_right hn0, S₀]
  have hflip0 : countWordsStart 0 n w i = countWordsStart 1 n (n - w) i := by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using countWordsStart_flip 1 n w i hn (by omega)
  change S.card = _
  have hw0 : w ≠ 0 := by omega
  have hwn : w ≠ n := by omega
  have hnw0 : n - w ≠ 0 := by omega
  have hnwn : n - w ≠ n := by omega
  have hi1 : i ≠ 1 := by omega
  rw [hpart, hS1, hS0, hflip0,
    countWordsStart_one_eq n w i hn (by omega) (by omega),
    countWordsStart_one_eq n (n - w) i hn (by omega) (by omega),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hw0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hwn),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnw0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnwn),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
    show n - (n - w) = w by omega]

/-- **Lemma `Vruns` (`main.tex:424-429`)**: For even $n \ge 2$ and $i \ge 2$, the number of balanced
words in $U_n$ with exactly $i$ runs is
$2\binom{n/2-1}{\lceil i/2\rceil-1}\binom{n/2-1}{\lfloor i/2\rfloor-1}$ (which vanishes when
$i > n$). -/
theorem card_balancedWords_runCount_eq (n i : ℕ) (heven : Even n) (hn : 2 ≤ n) (hi1 : 2 ≤ i) :
    ((balancedWords n).filter fun x ↦ runCount x = i).card =
      2 * ((n / 2 - 1).choose ((i + 1) / 2 - 1) * (n / 2 - 1).choose (i / 2 - 1)) := by
  obtain ⟨k, rfl⟩ := heven
  have hdiv : (k + k) / 2 = k := by omega
  have heq : ((balancedWords (k + k)).filter fun x ↦ runCount x = i) =
      Finset.univ.filter fun x : Fin (k + k) → ZMod 2 ↦ hammingNorm x = k ∧ runCount x = i := by
    ext x; simp [mem_balancedWords, hdiv]
  rw [heq, card_filter_hammingNorm_runCount (k + k) k i (by omega) (by omega) (by omega) hi1,
    hdiv, show k + k - k = k by omega, two_mul]

/-- **Lemma `Vruns` (`main.tex:424-429`, second part)**: For even $n \ge 4$ and $i \ge 2$,
the number of words in $V_{n-1} = \{\mathbf{x} \in \mathbb{F}_2^{n-1} : \mathrm{wt_H}(\mathbf{x})
\in \{n/2, n/2 - 1\}\}$ with exactly $i$ runs is
$2\left[\binom{n/2-1}{\lceil i/2\rceil-1}\binom{n/2-2}{\lfloor i/2\rfloor-1} +
\binom{n/2-1}{\lfloor i/2\rfloor-1}\binom{n/2-2}{\lceil i/2\rceil-1}\right]$ (vanishing when
$i > n - 1$). -/
theorem card_delBallAmbient_runCount_eq (n i : ℕ) (heven : Even n) (hn : 4 ≤ n) (hi1 : 2 ≤ i) :
    (Finset.univ.filter fun x : Fin (n - 1) → ZMod 2 ↦
      (hammingNorm x = n / 2 ∨ hammingNorm x = n / 2 - 1) ∧ runCount x = i).card =
      2 * ((n / 2 - 1).choose ((i + 1) / 2 - 1) * (n / 2 - 2).choose (i / 2 - 1) +
        (n / 2 - 1).choose (i / 2 - 1) * (n / 2 - 2).choose ((i + 1) / 2 - 1)) := by
  obtain ⟨k, rfl⟩ := heven
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  let A := Finset.univ.filter fun x : Fin (k + k - 1) → ZMod 2 ↦
    hammingNorm x = k ∧ runCount x = i
  let B := Finset.univ.filter fun x : Fin (k + k - 1) → ZMod 2 ↦
    hammingNorm x = k - 1 ∧ runCount x = i
  have hpart : (Finset.univ.filter fun x : Fin (k + k - 1) → ZMod 2 ↦
      (hammingNorm x = k ∨ hammingNorm x = k - 1) ∧ runCount x = i).card = A.card + B.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [A, B, mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro x hxA hxB
      simp only [A, B, mem_filter, mem_univ, true_and] at hxA hxB; omega
  rw [hpart,
    card_filter_hammingNorm_runCount (k + k - 1) k i (by omega) (by omega) (by omega) hi1,
    card_filter_hammingNorm_runCount (k + k - 1) (k - 1) i (by omega) (by omega) (by omega) hi1,
    show k + k - 1 - k = k - 1 by omega, show k + k - 1 - (k - 1) = k by omega,
    show k - 1 - 1 = k - 2 by omega]
  ring

end Papers.arxiv_2207_00832
