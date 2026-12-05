module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Sándor Kisfaludi-Bak,
   Marvin Künnemann, Dániel Marx, André Nusser, "Dynamic Time Warping Under Translation:
   Approximation Guided by Space-Filling Curves", arXiv:2203.07898,
   https://arxiv.org/abs/2203.07898. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07898.Defs

/-!
# Lower Bound Reduction from Fixed-Translation DTW

This module formalizes Appendix C (`sec:LBfixedtranslation`, Proposition `prop:LB`,
`main.tex:597-625`) of Bringmann–Kisfaludi-Bak–Künnemann–Marx–Nusser (`arXiv:2203.07898`).

## Main definitions

* `Papers.arxiv_2203_07898.constCurve`, `Papers.arxiv_2203_07898.concatCurve`:
  the constant curve `r^k` and curve concatenation `ρ ∘ ρ'` (`main.tex:612`).
* `Papers.arxiv_2203_07898.prependGadget`:
  the prepended curve `r^{2n} ∘ ρ` with `r = (5 n b) • e` (`main.tex:615`).

## Main results

* `Papers.arxiv_2203_07898.dtwt_prependGadget_eq_dtw` (`prop:LB`, `main.tex:615-621`):
  for curves `π, σ` of lengths `≤ n` in the ball `B_b(0)`, `d_DTW^T(r^{2n} ∘ π, r^{2n} ∘ σ) =
  d_DTW(π, σ)` in any normed space with a unit vector `e`, and in particular in `(ℝ^d, L_p)`.
* `Papers.arxiv_2203_07898.approx_dtw_of_approx_dtwt` (`prop:LB`, `main.tex:603-605, 624`):
  any `c`-approximation algorithm for DTW under translation in time `T(N)` yields a
  `c`-approximation algorithm for fixed-translation DTW in time `T(3n) + O(n)`.
-/

public section

namespace Papers.arxiv_2203_07898

open Cslib.Algorithms.Lean (TimeM)
open scoped ENNReal

/-! ### Curve concatenation and gadget construction -/

/-- The `k`-vertex constant curve `r^k` (`main.tex:612`). -/
@[expose] def constCurve {E : Type*} (k : ℕ) (r : E) : Curve E k := fun _ => r

/-- Concatenation `ρ₁ ∘ ρ₂` of two curves (`main.tex:612`). -/
@[expose] def concatCurve {E : Type*} {k n : ℕ} (ρ₁ : Curve E k) (ρ₂ : Curve E n) :
    Curve E (k + n) :=
  Fin.addCases ρ₁ ρ₂

theorem concatCurve_left {E : Type*} {k n : ℕ} (ρ₁ : Curve E k) (ρ₂ : Curve E n) (i : Fin k) :
    concatCurve ρ₁ ρ₂ (Fin.castAdd n i) = ρ₁ i :=
  Fin.addCases_left i

theorem concatCurve_right {E : Type*} {k n : ℕ} (ρ₁ : Curve E k) (ρ₂ : Curve E n) (i : Fin n) :
    concatCurve ρ₁ ρ₂ (Fin.natAdd k i) = ρ₂ i :=
  Fin.addCases_right i

/-- The reduction gadget `r^{2n} ∘ ρ` with `r = (5 n b) • e` (`main.tex:615`). -/
@[expose] def prependGadget {E : Type*} [SMul ℝ E] {m : ℕ}
    (n : ℕ) (b : ℝ) (e : E) (ρ : Curve E m) : Curve E (2 * n + m) :=
  concatCurve (constCurve (2 * n) ((5 * (n : ℝ) * b) • e)) ρ

/-! ### Structural traversal lemmas for concatenated curves -/

/-- Upper bound `d_DTW(π, σ) ≤ 2 * n * b` when `π, σ` have length `≤ n` and lie in `B_b(0)`
(`main.tex:617`). -/
theorem dtw_le_two_mul_n_mul_b {E : Type*} [SeminormedAddCommGroup E] {n n₁ n₂ : ℕ}
    (h1 : 0 < n₁) (h2 : 0 < n₂) (hn1 : n₁ ≤ n) (hn2 : n₂ ≤ n)
    {b : ℝ} (hb : 0 ≤ b) (π : Curve E n₁) (σ : Curve E n₂)
    (hπ : ∀ i, ‖π i‖ ≤ b) (hσ : ∀ j, ‖σ j‖ ≤ b) :
    dtw π σ ≤ 2 * (n : ℝ) * b := by
  let T := canonicalTraversal h1 h2
  have hle : dtw π σ ≤ traversalCost π σ T := dtw_le_traversalCost π σ T
  have hcost : traversalCost π σ T ≤ (T.cells.length : ℝ) * (2 * b) := by
    rw [traversalCost_eq_sum]
    have hpt : ∀ p : Fin n₁ × Fin n₂, ‖π p.1 - σ p.2‖ ≤ 2 * b := fun p =>
      (norm_sub_le (π p.1) (σ p.2)).trans (by linarith [hπ p.1, hσ p.2])
    induction T.cells with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [hpt p]
  have hlen : (T.cells.length : ℝ) ≤ (n : ℝ) := by
    have : T.cells.length ≤ n := by
      rw [canonicalTraversal_length h1 h2]
      exact max_le hn1 hn2
    exact_mod_cast this
  calc
    dtw π σ ≤ traversalCost π σ T := hle
    _ ≤ (T.cells.length : ℝ) * (2 * b) := hcost
    _ ≤ (n : ℝ) * (2 * b) := mul_le_mul_of_nonneg_right hlen (by linarith)
    _ = 2 * (n : ℝ) * b := by ring

/-- Prepending `k` diagonal steps `(0,0), ..., (k-1, k-1)` to a traversal `T` of `(n₁, n₂)` yields
a valid traversal of `(k + n₁, k + n₂)`. -/
private def prependDiagTraversal {k n₁ n₂ : ℕ} (hk : 0 < k) (T : Traversal n₁ n₂) :
    Traversal (k + n₁) (k + n₂) :=
  let diag : List (Fin (k + n₁) × Fin (k + n₂)) :=
    (List.finRange k).map fun t => (Fin.castAdd n₁ t, Fin.castAdd n₂ t)
  let tail : List (Fin (k + n₁) × Fin (k + n₂)) :=
    T.cells.map fun p => (Fin.natAdd k p.1, Fin.natAdd k p.2)
  { cells := diag ++ tail
    valid := {
      nonempty := by
        have hd : diag ≠ [] := by
          simp [diag, List.finRange_eq_nil_iff]; omega
        exact List.append_ne_nil_of_left_ne_nil hd tail
      head_eq := by
        have hd : diag ≠ [] := by
          simp [diag, List.finRange_eq_nil_iff]; omega
        rw [List.head_append_of_ne_nil hd]
        cases k with
        | zero => omega
        | succ k' =>
          simp only [diag, List.finRange_succ, List.map_cons, List.head_cons]
          ext <;> rfl
      last_eq := by
        have ht : tail ≠ [] := by simp [tail, T.valid.nonempty]
        have hgl_opt : (diag ++ tail).getLast? = tail.getLast? :=
          List.getLast?_append_of_ne_nil diag ht
        rw [List.getLast?_eq_some_getLast (by simp [ht]),
          List.getLast?_eq_some_getLast ht] at hgl_opt
        rw [Option.some.inj hgl_opt]
        simp only [tail, List.getLast_map (by simpa [tail] using ht), T.valid.last_eq]
        have h1 := T.pos_left
        have h2 := T.pos_right
        ext <;> simp <;> omega
      chain := by
        rw [List.isChain_append]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.isChain_iff_getElem]
          intro i hi
          simp only [diag, List.length_map, List.length_finRange] at hi
          simp only [diag, List.getElem_map, List.getElem_finRange]
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · have hmap : ∀ {l : List (Fin n₁ × Fin n₂)}, l.IsChain IsDTWStep →
              (l.map fun p : Fin n₁ × Fin n₂ => (Fin.natAdd k p.1, Fin.natAdd k p.2)).IsChain
                IsDTWStep := by
            intro l hc
            induction l with
            | nil => simp
            | cons a t ih =>
              cases t with
              | nil => simp
              | cons b t' =>
                rw [List.isChain_cons_cons] at hc
                rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
                refine ⟨?_, ih hc.2⟩
                rcases hc.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨by simp [h1]; omega, by simp [h2]⟩
                · exact Or.inr (Or.inl ⟨by simp [h1], by simp [h2]; omega⟩)
                · exact Or.inr (Or.inr ⟨by simp [h1]; omega, by simp [h2]; omega⟩)
          exact hmap T.valid.chain
        · intro x hx y hy
          have hd_ne : diag ≠ [] := by simp [diag, List.finRange_eq_nil_iff]; omega
          have hlast : diag.getLast? =
              some (Fin.castAdd n₁ ⟨k - 1, by omega⟩, Fin.castAdd n₂ ⟨k - 1, by omega⟩) := by
            rw [List.getLast?_eq_some_getLast hd_ne, List.getLast_eq_getElem hd_ne]
            have hlen : diag.length = k := by simp [diag]
            have hget : diag[diag.length - 1]'(by omega) =
                (Fin.castAdd n₁ ⟨k - 1, by omega⟩, Fin.castAdd n₂ ⟨k - 1, by omega⟩) := by
              simp only [diag, List.getElem_map, List.getElem_finRange, hlen]
              ext <;> simp
            rw [hget]
          rw [hlast] at hx
          have hx' := Option.some.inj hx.symm
          have ht_ne : tail ≠ [] := by simp [tail, T.valid.nonempty]
          have hhead : tail.head? =
              some (Fin.natAdd k ⟨0, T.pos_left⟩, Fin.natAdd k ⟨0, T.pos_right⟩) := by
            rw [List.head?_eq_some_head ht_ne]
            simp only [tail, List.head_map, T.valid.head_eq]
          rw [hhead] at hy
          have hy' := Option.some.inj hy.symm
          subst hx'; subst hy'
          exact Or.inr (Or.inr ⟨by simp; omega, by simp; omega⟩)
    } }

/-- Upper bound `d_DTW^T(r^{2n} ∘ π, r^{2n} ∘ σ) ≤ d_DTW(π, σ)` (`main.tex:617`). -/
theorem dtwt_prependGadget_le {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E]
    {n n₁ n₂ : ℕ} (hn : 0 < n) (h1 : 0 < n₁) (h2 : 0 < n₂)
    (b : ℝ) (e : E) (π : Curve E n₁) (σ : Curve E n₂) :
    dtwt (prependGadget n b e π) (prependGadget n b e σ) ≤ dtw π σ := by
  have hk : 0 < 2 * n := by omega
  obtain ⟨T, hT⟩ := exists_optimal_traversal h1 h2 π σ
  let T' := prependDiagTraversal hk T
  have hle1 : dtwt (prependGadget n b e π) (prependGadget n b e σ) ≤
      dtw (prependGadget n b e π) (translateCurve (prependGadget n b e σ) 0) :=
    dtwt_le_dtw (by omega) (by omega) _ _ 0
  rw [translateCurve_zero] at hle1
  have hcost : traversalCost (prependGadget n b e π) (prependGadget n b e σ) T' =
      traversalCost π σ T := by
    rw [traversalCost_eq_sum, traversalCost_eq_sum]
    dsimp only [T', prependDiagTraversal]
    simp only [List.map_append, List.sum_append, List.map_map]
    have hdiag0 : ((List.finRange (2 * n)).map fun t =>
        ‖prependGadget n b e π (Fin.castAdd n₁ t) -
          prependGadget n b e σ (Fin.castAdd n₂ t)‖).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
      simp [prependGadget, concatCurve_left, constCurve]
    have htail : (T.cells.map fun p =>
        ‖prependGadget n b e π (Fin.natAdd (2 * n) p.1) -
          prependGadget n b e σ (Fin.natAdd (2 * n) p.2)‖).sum =
        (T.cells.map fun p => ‖π p.1 - σ p.2‖).sum := by
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp [prependGadget, concatCurve_right]
    change ((List.finRange (2 * n)).map fun t =>
        ‖prependGadget n b e π (Fin.castAdd n₁ t) -
          prependGadget n b e σ (Fin.castAdd n₂ t)‖).sum +
        (T.cells.map fun p =>
          ‖prependGadget n b e π (Fin.natAdd (2 * n) p.1) -
            prependGadget n b e σ (Fin.natAdd (2 * n) p.2)‖).sum =
        (T.cells.map fun p => ‖π p.1 - σ p.2‖).sum
    rw [hdiag0, zero_add, htail]
  calc
    dtwt (prependGadget n b e π) (prependGadget n b e σ) ≤
        dtw (prependGadget n b e π) (prependGadget n b e σ) := hle1
    _ ≤ traversalCost (prependGadget n b e π) (prependGadget n b e σ) T' :=
      dtw_le_traversalCost _ _ T'
    _ = traversalCost π σ T := hcost
    _ = dtw π σ := hT

/-- Along any `IsDTWStep` chain starting at `(0, 0)`, the `idx`-th element has both coordinates
bounded by `idx`. -/
private theorem chain_getElem_le_index {n m : ℕ} :
    ∀ (l : List (Fin n × Fin m)) (hne : l ≠ []), l.IsChain IsDTWStep →
      (l.head hne).1.val = 0 → (l.head hne).2.val = 0 →
      ∀ (idx : ℕ) (hidx : idx < l.length),
        (l[idx]).1.val ≤ idx ∧ (l[idx]).2.val ≤ idx := by
  intro l hne hch h01 h02 idx
  induction idx with
  | zero =>
    intro hidx
    have h0 : l[0] = l.head hne := (List.head_eq_getElem_zero hne).symm
    rw [h0]
    exact ⟨by omega, by omega⟩
  | succ k ih =>
    intro hidx
    have hk : k < l.length := by omega
    obtain ⟨h1, h2⟩ := ih hk
    have hstep : IsDTWStep l[k] l[k + 1] := List.isChain_iff_getElem.mp hch k hidx
    have hs1 := hstep.fst_le
    have hs2 := hstep.snd_le
    omega

/-- In any traversal `T` of `(k + n₁, k + n₂)`, the first `k` pairs satisfy both coordinates `< k`.
(`main.tex:619`). -/
private theorem first_k_lt {k n₁ n₂ : ℕ} (T : Traversal (k + n₁) (k + n₂))
    (idx : ℕ) (hidx : idx < k) (hidx_len : idx < T.cells.length) :
    (T.cells[idx]).1.val < k ∧ (T.cells[idx]).2.val < k := by
  have hhead := T.valid.head_eq
  have h01 : (T.cells.head T.valid.nonempty).1.val = 0 := congrArg (fun p => p.1.val) hhead
  have h02 : (T.cells.head T.valid.nonempty).2.val = 0 := congrArg (fun p => p.2.val) hhead
  obtain ⟨h1, h2⟩ :=
    chain_getElem_le_index T.cells T.valid.nonempty T.valid.chain h01 h02 idx hidx_len
  omega

/-- If a traversal `T` of `(k + n₁, k + n₂)` contains no cross-pair (one coordinate `< k` and the
other `≥ k`), then `T.cells` splits into a prefix of length `≥ k` inside `[0, k) × [0, k)` and a
suffix that shifts to a valid traversal of `(n₁, n₂)`. -/
private theorem split_traversal_of_no_cross {k n₁ n₂ : ℕ} (hk : 0 < k) (h1 : 0 < n₁) (h2 : 0 < n₂)
    (T : Traversal (k + n₁) (k + n₂))
    (hno : ∀ p ∈ T.cells, (p.1.val < k ∧ p.2.val < k) ∨ (k ≤ p.1.val ∧ k ≤ p.2.val)) :
    ∃ (pre : List (Fin (k + n₁) × Fin (k + n₂))) (T₂ : Traversal n₁ n₂),
      T.cells = pre ++ T₂.cells.map (fun p => (Fin.natAdd k p.1, Fin.natAdd k p.2)) ∧
      k ≤ pre.length ∧
      ∀ p ∈ pre, p.1.val < k ∧ p.2.val < k := by
  let pred : Fin (k + n₁) × Fin (k + n₂) → Bool := fun p => decide (p.1.val < k)
  let pre := T.cells.takeWhile pred
  let suf := T.cells.dropWhile pred
  have hsplit : T.cells = pre ++ suf := (List.takeWhile_append_dropWhile (p := pred) (l :=
    T.cells)).symm
  have hmem_takeWhile_pred : ∀ (l : List (Fin (k + n₁) × Fin (k + n₂))) (p : _),
      p ∈ l.takeWhile pred → pred p = true ∧ p ∈ l := by
    intro l p
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.takeWhile_cons]
      cases hpa : pred a with
      | false => simp
      | true =>
        simp only [↓reduceIte, List.mem_cons]
        rintro (rfl | hpt)
        · exact ⟨hpa, Or.inl rfl⟩
        · exact ⟨(ih hpt).1, Or.inr (ih hpt).2⟩
  have hmem_dropWhile : ∀ p ∈ suf, p ∈ T.cells := fun p hp => by
    rw [hsplit]; exact List.mem_append_right pre hp
  have hpre_lt : ∀ p ∈ pre, p.1.val < k ∧ p.2.val < k := fun p hp => by
    obtain ⟨hp_true, hp_mem⟩ := hmem_takeWhile_pred T.cells p hp
    have hlt1 : p.1.val < k := of_decide_eq_true hp_true
    rcases hno p hp_mem with h | h
    · exact h
    · omega
  have hpre_ne : pre ≠ [] := by
    cases hcells : T.cells with
    | nil => exact absurd hcells T.valid.nonempty
    | cons a t =>
      have ha : a = T.cells.head T.valid.nonempty := by simp [hcells]
      have ha0 : a.1.val = 0 := by rw [ha, T.valid.head_eq]
      have hpred : pred a = true := decide_eq_true (by omega)
      simp [pre, hcells, hpred]
  have hsuf_ne : suf ≠ [] := by
    intro hemp
    have hlast_in : (⟨k + n₁ - 1, by omega⟩, ⟨k + n₂ - 1, by omega⟩) ∈ T.cells :=
      T.mem_end (by omega) (by omega)
    rw [hsplit, hemp, List.append_nil] at hlast_in
    have hlt := (hpre_lt _ hlast_in).1
    simp only at hlt
    omega
  have hsuf_head_ge : k ≤ (suf.head hsuf_ne).1.val ∧ k ≤ (suf.head hsuf_ne).2.val := by
    have hnot : pred (suf.head hsuf_ne) = false := by
      have hdrop := List.head_dropWhile_not (p := pred) (l := T.cells) hsuf_ne
      exact Bool.eq_false_iff.mpr (by simpa [suf] using hdrop)
    have hge1 : k ≤ (suf.head hsuf_ne).1.val := by
      have : ¬ (suf.head hsuf_ne).1.val < k := of_decide_eq_false hnot
      omega
    rcases hno (suf.head hsuf_ne) (hmem_dropWhile _ (List.head_mem hsuf_ne)) with h | h
    · omega
    · exact h
  have hchain_split := List.isChain_append.mp (hsplit ▸ T.valid.chain)
  have hstep_bridge : IsDTWStep (pre.getLast hpre_ne) (suf.head hsuf_ne) :=
    hchain_split.2.2 _ (List.getLast?_eq_some_getLast hpre_ne) _ (List.head?_eq_some_head hsuf_ne)
  have hpre_last_lt := hpre_lt _ (List.getLast_mem hpre_ne)
  have hbridge1 : (pre.getLast hpre_ne).1.val = k - 1 ∧ (suf.head hsuf_ne).1.val = k := by
    have := hstep_bridge.fst_le; omega
  have hbridge2 : (pre.getLast hpre_ne).2.val = k - 1 ∧ (suf.head hsuf_ne).2.val = k := by
    have := hstep_bridge.snd_le; omega
  have hsuf_ge : ∀ p ∈ suf, k ≤ p.1.val ∧ k ≤ p.2.val := by
    have hmono : ∀ (l : List (Fin (k + n₁) × Fin (k + n₂))) (hne : l ≠ []),
        l.IsChain IsDTWStep → k ≤ (l.head hne).1.val → k ≤ (l.head hne).2.val →
        ∀ p ∈ l, k ≤ p.1.val ∧ k ≤ p.2.val := by
      intro l
      induction l with
      | nil => intro hne; exact absurd rfl hne
      | cons a t ih =>
        intro _ hc ha1 ha2 p hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · exact ⟨ha1, ha2⟩
        · cases t with
          | nil => simp at hpt
          | cons b t' =>
            rw [List.isChain_cons_cons] at hc
            exact ih (List.cons_ne_nil _ _) hc.2 (ha1.trans hc.1.fst_le.1)
              (ha2.trans hc.1.snd_le.1) p hpt
    exact hmono suf hsuf_ne hchain_split.2.1 hsuf_head_ge.1 hsuf_head_ge.2
  have hpre_len : k ≤ pre.length := by
    have hchain_pre := hchain_split.1
    have hhead_pre : pre.head hpre_ne = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
      have h1 : T.cells.head? = some (⟨0, by omega⟩, ⟨0, by omega⟩) := by
        rw [List.head?_eq_some_head T.valid.nonempty, T.valid.head_eq]
      have h2 : T.cells.head? = some (pre.head hpre_ne) := by
        rw [hsplit, List.head?_append_of_ne_nil _ hpre_ne, List.head?_eq_some_head hpre_ne]
      exact Option.some.inj (h2.symm.trans h1)
    have hb : (pre.getLast hpre_ne).1.val - (pre.head hpre_ne).1.val + 1 ≤ pre.length := by
      have hidx : pre.length - 1 < pre.length := by
        have := List.length_pos_of_ne_nil hpre_ne; omega
      have hgl : pre.getLast hpre_ne = pre[pre.length - 1] := List.getLast_eq_getElem hpre_ne
      have h01 : (pre.head hpre_ne).1.val = 0 := congrArg (fun p => p.1.val) hhead_pre
      have h02 : (pre.head hpre_ne).2.val = 0 := congrArg (fun p => p.2.val) hhead_pre
      have hc := (chain_getElem_le_index pre hpre_ne hchain_pre h01 h02 (pre.length - 1) hidx).1
      rw [← hgl] at hc
      omega
    rw [hbridge1.1, hhead_pre] at hb
    simp only at hb
    omega
  -- Shift `suf` down by `k` to obtain a valid traversal `T₂` of `(n₁, n₂)`.
  let cells2 : List (Fin n₁ × Fin n₂) :=
    suf.map fun p => (⟨p.1.val - k, by omega⟩, ⟨p.2.val - k, by omega⟩)
  have hcells2_map : cells2.map (fun p => (Fin.natAdd k p.1, Fin.natAdd k p.2)) = suf := by
    unfold cells2
    rw [List.map_map]
    conv_rhs => rw [← List.map_id suf]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := hsuf_ge p hp
    ext <;> simp <;> omega
  have hcells2_ne : cells2 ≠ [] := by simp [cells2, hsuf_ne]
  have hT2_valid : IsTraversal n₁ n₂ cells2 := {
    nonempty := hcells2_ne
    head_eq := by
      simp only [cells2, List.head_map]
      ext <;> simp [hbridge1.2, hbridge2.2]
    last_eq := by
      have hlast_suf : suf.getLast hsuf_ne =
          (⟨k + n₁ - 1, by omega⟩, ⟨k + n₂ - 1, by omega⟩) := by
        have h1 : T.cells.getLast? = some (⟨k + n₁ - 1, by omega⟩, ⟨k + n₂ - 1, by omega⟩) := by
          rw [List.getLast?_eq_some_getLast T.valid.nonempty, T.valid.last_eq]
        have h2 : T.cells.getLast? = some (suf.getLast hsuf_ne) := by
          rw [hsplit, List.getLast?_append_of_ne_nil _ hsuf_ne,
            List.getLast?_eq_some_getLast hsuf_ne]
        exact Option.some.inj (h2.symm.trans h1)
      have hgl : cells2.getLast hcells2_ne =
          (⟨(suf.getLast hsuf_ne).1.val - k, by omega⟩,
           ⟨(suf.getLast hsuf_ne).2.val - k, by omega⟩) := by
        simp only [cells2, List.getLast_map (by simpa [cells2] using hcells2_ne)]
      rw [hgl]
      ext
      · simp [hlast_suf]; omega
      · simp [hlast_suf]; omega
    chain := by
      have hmap_chain : ∀ (l : List (Fin (k + n₁) × Fin (k + n₂))),
          l.IsChain IsDTWStep → (∀ p ∈ l, k ≤ p.1.val ∧ k ≤ p.2.val) →
          (l.map fun p : Fin (k + n₁) × Fin (k + n₂) =>
            ((⟨p.1.val - k, by omega⟩ : Fin n₁), (⟨p.2.val - k, by omega⟩ : Fin n₂))).IsChain
            IsDTWStep := by
        intro l hc hge
        induction l with
        | nil => simp
        | cons a t ih =>
          cases t with
          | nil => simp
          | cons b t' =>
            rw [List.isChain_cons_cons] at hc
            rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
            refine ⟨?_, ih hc.2 fun p hp => hge p (List.mem_cons_of_mem _ hp)⟩
            have ha := hge a (List.mem_cons_self ..)
            have hb := hge b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rcases hc.1 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inl ⟨by simp; omega, by simp; omega⟩
            · exact Or.inr (Or.inl ⟨by simp; omega, by simp; omega⟩)
            · exact Or.inr (Or.inr ⟨by simp; omega, by simp; omega⟩)
      exact hmap_chain suf hchain_split.2.1 hsuf_ge
  }
  exact ⟨pre, ⟨cells2, hT2_valid⟩, by rw [hcells2_map]; exact hsplit, hpre_len, hpre_lt⟩

/-! ### Main lower-bound reduction identity (`prop:LB`, `main.tex:603-625`) -/

/-- **Proposition `prop:LB` (core identity, `main.tex:615-621`)**:
for any curves `π, σ` of complexities `n₁, n₂ ≤ n` contained in the closed ball `B_b(0)` (`b > 0`),
prepending `2n` copies of `r = (5 n b) • e` (with `‖e‖ = 1`) satisfies
`d_DTW^T(r^{2n} ∘ π, r^{2n} ∘ σ) = d_DTW(π, σ)`. -/
theorem dtwt_prependGadget_eq_dtw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n n₁ n₂ : ℕ} (hn : 0 < n) (h1 : 0 < n₁) (h2 : 0 < n₂) (hn1 : n₁ ≤ n) (hn2 : n₂ ≤ n)
    {b : ℝ} (hb : 0 < b) {e : E} (he : ‖e‖ = 1)
    (π : Curve E n₁) (σ : Curve E n₂)
    (hπ : ∀ i, ‖π i‖ ≤ b) (hσ : ∀ j, ‖σ j‖ ≤ b) :
    dtwt (prependGadget n b e π) (prependGadget n b e σ) = dtw π σ := by
  have hup := dtwt_prependGadget_le hn h1 h2 b e π σ
  have h2nb : dtw π σ ≤ 2 * (n : ℝ) * b :=
    dtw_le_two_mul_n_mul_b h1 h2 hn1 hn2 hb.le π σ hπ hσ
  apply le_antisymm hup
  let π' := prependGadget n b e π
  let σ' := prependGadget n b e σ
  have hforall : ∀ τ : E, dtw π σ ≤ dtw π' (translateCurve σ' τ) := fun τ => by
    let r : E := (5 * (n : ℝ) * b) • e
    have hr_norm : ‖r‖ = 5 * (n : ℝ) * b := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    obtain ⟨T, hT⟩ := exists_optimal_traversal (by omega : 0 < 2 * n + n₁)
      (by omega : 0 < 2 * n + n₂) π' (translateCurve σ' τ)
    rw [← hT]
    -- Case 1: `‖τ‖ > b` — the first `2n` pairs each cost `‖τ‖ > b`, giving cost `> 2nb ≥ dtw π σ`.
    by_cases hτ : b < ‖τ‖
    · have hlen_ge : 2 * n ≤ T.cells.length := by
        have hm := T.max_le_length; omega
      have htake : ((T.cells.take (2 * n)).map fun p => ‖π' p.1 - (σ' p.2 + τ)‖).sum ≤
          traversalCost π' (translateCurve σ' τ) T := by
        rw [traversalCost_eq_sum]
        simp only [translateCurve_apply]
        have hsp := List.take_append_drop (2 * n) T.cells
        conv_rhs => rw [← hsp, List.map_append, List.sum_append]
        have hdrop_nonneg : 0 ≤ ((T.cells.drop (2 * n)).map fun p =>
            ‖π' p.1 - (σ' p.2 + τ)‖).sum :=
          List.sum_nonneg fun _ hx => by
            rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact norm_nonneg _
        linarith
      have htake_eq : ((T.cells.take (2 * n)).map fun p => ‖π' p.1 - (σ' p.2 + τ)‖).sum =
          (2 * n : ℕ) * ‖τ‖ := by
        have hall : ∀ x ∈ (T.cells.take (2 * n)).map fun p => ‖π' p.1 - (σ' p.2 + τ)‖,
            x = ‖τ‖ := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          rw [List.mem_iff_getElem] at hp
          rcases hp with ⟨idx, hidx, rfl⟩
          have hidx_k : idx < 2 * n := by
            rw [List.length_take] at hidx; omega
          have hidx_len : idx < T.cells.length := by omega
          have helem : (T.cells.take (2 * n))[idx] = T.cells[idx] := List.getElem_take
          rw [helem]
          obtain ⟨hp1, hp2⟩ := first_k_lt T idx hidx_k hidx_len
          have hπp : π' (T.cells[idx]).1 = r := by
            have : (T.cells[idx]).1 = Fin.castAdd n₁ ⟨(T.cells[idx]).1.val, hp1⟩ := by ext; rfl
            rw [this]; exact concatCurve_left _ _ _
          have hσp : σ' (T.cells[idx]).2 = r := by
            have : (T.cells[idx]).2 = Fin.castAdd n₂ ⟨(T.cells[idx]).2.val, hp2⟩ := by ext; rfl
            rw [this]; exact concatCurve_left _ _ _
          rw [hπp, hσp]
          have : r - (r + τ) = -τ := by abel
          rw [this, norm_neg]
        have hsum := List.sum_eq_length_nsmul _ ‖τ‖ hall
        rw [hsum, List.length_map, List.length_take, Nat.min_eq_left hlen_ge, nsmul_eq_mul]
      have hgt : 2 * (n : ℝ) * b < (2 * n : ℕ) * ‖τ‖ := by
        push_cast
        nlinarith [show (0 : ℝ) < (n : ℝ) by positivity]
      linarith
    -- Case 2: `‖τ‖ ≤ b`.
    · push Not at hτ
      by_cases hcross : ∃ p ∈ T.cells,
          ¬((p.1.val < 2 * n ∧ p.2.val < 2 * n) ∨ (2 * n ≤ p.1.val ∧ 2 * n ≤ p.2.val))
      · -- A cross-pair incurs cost `≥ 5nb - 2b > 2nb ≥ dtw π σ`.
        obtain ⟨p, hp_mem, hp_cross⟩ := hcross
        have hsingle := norm_le_traversalCost_of_mem π' (translateCurve σ' τ) T hp_mem
        have hpair_ge : 2 * (n : ℝ) * b ≤ ‖π' p.1 - (σ' p.2 + τ)‖ := by
          have hcases : (p.1.val < 2 * n ∧ 2 * n ≤ p.2.val) ∨
              (2 * n ≤ p.1.val ∧ p.2.val < 2 * n) := by omega
          rcases hcases with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
          · have hπp : π' p.1 = r := by
              have : p.1 = Fin.castAdd n₁ ⟨p.1.val, hp1⟩ := by ext; rfl
              rw [this]; exact concatCurve_left _ _ _
            let j : Fin n₂ := ⟨p.2.val - 2 * n, by omega⟩
            have hσp : σ' p.2 = σ j := by
              have hj : p.2 = Fin.natAdd (2 * n) j := by ext; simp [j]; omega
              rw [hj]; exact concatCurve_right _ _ j
            rw [hπp, hσp]
            have htri := norm_sub_norm_le r (σ j + τ)
            have hadd := norm_add_le (σ j) τ
            have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith [hσ j]
          · let i : Fin n₁ := ⟨p.1.val - 2 * n, by omega⟩
            have hπp : π' p.1 = π i := by
              have hi : p.1 = Fin.natAdd (2 * n) i := by ext; simp [i]; omega
              rw [hi]; exact concatCurve_right _ _ i
            have hσp : σ' p.2 = r := by
              have : p.2 = Fin.castAdd n₂ ⟨p.2.val, hp2⟩ := by ext; rfl
              rw [this]; exact concatCurve_left _ _ _
            rw [hπp, hσp]
            have heq : ‖π i - (r + τ)‖ = ‖r - (π i - τ)‖ := by
              rw [← norm_neg]
              congr 1; abel
            rw [heq]
            have htri := norm_sub_norm_le r (π i - τ)
            have hsub := norm_sub_le (π i) τ
            have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith [hπ i]
        exact h2nb.trans (hpair_ge.trans hsingle)
      · -- No cross-pair: `T` splits into a prefix of length `≥ 2n` on `(r^{2n}, r^{2n})` and a
        -- valid traversal `T₂` of `(π, σ)`.
        push Not at hcross
        obtain ⟨pre, T₂, hsplit, hpre_len, hpre_lt⟩ :=
          split_traversal_of_no_cross (by omega : 0 < 2 * n) h1 h2 T hcross
        have hcost_split : traversalCost π' (translateCurve σ' τ) T =
            (pre.length : ℝ) * ‖τ‖ + traversalCost π (translateCurve σ τ) T₂ := by
          rw [traversalCost_eq_sum, traversalCost_eq_sum]
          simp only [translateCurve_apply]
          rw [hsplit, List.map_append, List.sum_append, List.map_map]
          have hpre_eq : (pre.map fun p => ‖π' p.1 - (σ' p.2 + τ)‖).sum =
              (pre.length : ℝ) * ‖τ‖ := by
            have hall : ∀ x ∈ pre.map fun p => ‖π' p.1 - (σ' p.2 + τ)‖, x = ‖τ‖ := by
              intro x hx
              rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
              obtain ⟨hp1, hp2⟩ := hpre_lt p hp
              have hπp : π' p.1 = r := by
                have : p.1 = Fin.castAdd n₁ ⟨p.1.val, hp1⟩ := by ext; rfl
                rw [this]; exact concatCurve_left _ _ _
              have hσp : σ' p.2 = r := by
                have : p.2 = Fin.castAdd n₂ ⟨p.2.val, hp2⟩ := by ext; rfl
                rw [this]; exact concatCurve_left _ _ _
              rw [hπp, hσp]
              have : r - (r + τ) = -τ := by abel
              rw [this, norm_neg]
            rw [List.sum_eq_length_nsmul _ ‖τ‖ hall, List.length_map, nsmul_eq_mul]
          have hsuf_eq : (T₂.cells.map fun p =>
              ‖π' (Fin.natAdd (2 * n) p.1) - (σ' (Fin.natAdd (2 * n) p.2) + τ)‖).sum =
              (T₂.cells.map fun p => ‖π p.1 - (σ p.2 + τ)‖).sum := by
            congr 1
            refine List.map_congr_left fun p _ => ?_
            simp [π', σ', prependGadget, concatCurve_right]
          change (pre.map fun p => ‖π' p.1 - (σ' p.2 + τ)‖).sum +
              (T₂.cells.map fun p =>
                ‖π' (Fin.natAdd (2 * n) p.1) - (σ' (Fin.natAdd (2 * n) p.2) + τ)‖).sum = _
          rw [hpre_eq, hsuf_eq]
        have hlip := abs_dtw_translate_sub_le h1 h2 π σ 0 τ
        rw [translateCurve_zero, zero_sub, norm_neg] at hlip
        have hlip_le : dtw π σ - dtw π (translateCurve σ τ) ≤
            ((n₁ + n₂ - 1 : ℕ) : ℝ) * ‖τ‖ := (abs_le.mp hlip).2
        have hcoeff : ((n₁ + n₂ - 1 : ℕ) : ℝ) ≤ (pre.length : ℝ) := by
          exact_mod_cast (show n₁ + n₂ - 1 ≤ pre.length by omega)
        have hmul : ((n₁ + n₂ - 1 : ℕ) : ℝ) * ‖τ‖ ≤ (pre.length : ℝ) * ‖τ‖ :=
          mul_le_mul_of_nonneg_right hcoeff (norm_nonneg τ)
        have hT2 : dtw π (translateCurve σ τ) ≤ traversalCost π (translateCurve σ τ) T₂ :=
          dtw_le_traversalCost _ _ T₂
        linarith
  exact le_dtwt_of_forall π' σ' hforall

/-- Specialization of `dtwt_prependGadget_eq_dtw` to `(ℝ^d, L_p)` for `d ≥ 1` and `1 ≤ p ≤ ∞`. -/
theorem dtwt_prependGadget_eq_dtw_lp {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {n n₁ n₂ : ℕ} (hn : 0 < n) (h1 : 0 < n₁) (h2 : 0 < n₂) (hn1 : n₁ ≤ n) (hn2 : n₂ ≤ n)
    {b : ℝ} (hb : 0 < b) (π : Curve (LpPoint d p) n₁) (σ : Curve (LpPoint d p) n₂)
    (hπ : ∀ i, ‖π i‖ ≤ b) (hσ : ∀ j, ‖σ j‖ ≤ b) :
    dtwt (prependGadget n b (PiLp.single p ⟨0, hd⟩ (1 : ℝ)) π)
      (prependGadget n b (PiLp.single p ⟨0, hd⟩ (1 : ℝ)) σ) = dtw π σ := by
  have he : ‖(PiLp.single p ⟨0, hd⟩ (1 : ℝ) : LpPoint d p)‖ = 1 := by
    simp [PiLp.norm_single]
  exact dtwt_prependGadget_eq_dtw hn h1 h2 hn1 hn2 hb he π σ hπ hσ

/-- **Proposition `prop:LB` (`main.tex:603-605, 624`)**:
given any `c`-approximation algorithm (`c ≥ 1`) for DTW under translation in `(ℝ^d, L_p)` running
in time `T(N)` on curves of length at most `N`, we obtain a `c`-approximation algorithm for
fixed-translation DTW in `(ℝ^d, L_p)` running in time `T(3 * n) + 6 * n`. -/
theorem approx_dtw_of_approx_dtwt {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : ℝ} {T : ℕ → ℕ}
    (alg : ∀ {n₁ n₂ : ℕ}, 0 < n₁ → 0 < n₂ →
      Curve (LpPoint d p) n₁ → Curve (LpPoint d p) n₂ → TimeM ℕ ℝ)
    (hcorr : ∀ {n₁ n₂ : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂)
      (π : Curve (LpPoint d p) n₁) (σ : Curve (LpPoint d p) n₂),
      dtwt π σ ≤ (alg h1 h2 π σ).ret ∧ (alg h1 h2 π σ).ret ≤ c * dtwt π σ)
    (htime : ∀ {N n₁ n₂ : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂), n₁ ≤ N → n₂ ≤ N →
      ∀ (π : Curve (LpPoint d p) n₁) (σ : Curve (LpPoint d p) n₂),
        (alg h1 h2 π σ).time ≤ T N) :
    ∃ (algDTW : ∀ {n₁ n₂ : ℕ}, 0 < n₁ → 0 < n₂ →
        Curve (LpPoint d p) n₁ → Curve (LpPoint d p) n₂ → TimeM ℕ ℝ),
      (∀ {n₁ n₂ : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂)
        (π : Curve (LpPoint d p) n₁) (σ : Curve (LpPoint d p) n₂),
        dtw π σ ≤ (algDTW h1 h2 π σ).ret ∧ (algDTW h1 h2 π σ).ret ≤ c * dtw π σ) ∧
      (∀ {n n₁ n₂ : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂), n₁ ≤ n → n₂ ≤ n →
        ∀ (π : Curve (LpPoint d p) n₁) (σ : Curve (LpPoint d p) n₂),
          (algDTW h1 h2 π σ).time ≤ T (3 * n) + 6 * n) := by
  let e : LpPoint d p := PiLp.single p ⟨0, hd⟩ (1 : ℝ)
  let rad : ∀ {n₁ n₂ : ℕ}, Curve (LpPoint d p) n₁ → Curve (LpPoint d p) n₂ → ℝ :=
    fun {n₁ n₂} π σ => 1 + (∑ i : Fin n₁, ‖π i‖) + (∑ j : Fin n₂, ‖σ j‖)
  refine ⟨fun {n₁ n₂} h1 h2 π σ =>
    let n := max n₁ n₂
    let b := rad π σ
    let res := alg (by omega : 0 < 2 * n + n₁) (by omega : 0 < 2 * n + n₂)
      (prependGadget n b e π) (prependGadget n b e σ)
    ⟨res.ret, res.time + 6 * n⟩, ?_, ?_⟩
  · intro n₁ n₂ h1 h2 π σ
    dsimp only
    let n := max n₁ n₂
    let b := rad π σ
    have hb : 0 < b := by
      dsimp [b, rad]
      have h1' : 0 ≤ ∑ i : Fin n₁, ‖π i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h2' : 0 ≤ ∑ j : Fin n₂, ‖σ j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have hπ : ∀ i : Fin n₁, ‖π i‖ ≤ b := fun i => by
      have hi : ‖π i‖ ≤ ∑ k : Fin n₁, ‖π k‖ :=
        Finset.single_le_sum (fun k _ => norm_nonneg (π k)) (Finset.mem_univ i)
      have h2' : 0 ≤ ∑ j : Fin n₂, ‖σ j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      dsimp [b, rad]; linarith
    have hσ : ∀ j : Fin n₂, ‖σ j‖ ≤ b := fun j => by
      have hj : ‖σ j‖ ≤ ∑ k : Fin n₂, ‖σ k‖ :=
        Finset.single_le_sum (fun k _ => norm_nonneg (σ k)) (Finset.mem_univ j)
      have h1' : 0 ≤ ∑ i : Fin n₁, ‖π i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      dsimp [b, rad]; linarith
    have heq := dtwt_prependGadget_eq_dtw_lp hd (by omega : 0 < n) h1 h2 (le_max_left n₁ n₂)
      (le_max_right n₁ n₂) hb π σ hπ hσ
    have hres := hcorr (by omega : 0 < 2 * n + n₁) (by omega : 0 < 2 * n + n₂)
      (prependGadget n b e π) (prependGadget n b e σ)
    simpa [e, heq] using hres
  · intro n n₁ n₂ h1 h2 hn1 hn2 π σ
    dsimp only
    have hn0 : max n₁ n₂ ≤ n := max_le hn1 hn2
    have ht := htime (N := 3 * n) (by omega : 0 < 2 * max n₁ n₂ + n₁)
      (by omega : 0 < 2 * max n₁ n₂ + n₂) (by omega) (by omega)
      (prependGadget (max n₁ n₂) (rad π σ) e π) (prependGadget (max n₁ n₂) (rad π σ) e σ)
    omega

end Papers.arxiv_2203_07898
