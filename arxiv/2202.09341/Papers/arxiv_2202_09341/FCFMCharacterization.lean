module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Masanet, Pascal Moyal, "Perfect
   sampling of stochastic matching models with reneging", arXiv:2202.09341 (v2),
   https://arxiv.org/abs/2202.09341, DOI: https://doi.org/10.1017/apr.2023.62. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09341.DeterministicWords

import Mathlib.Tactic.FinCases

/-!
# Characterization of Synchronizing Words under FCFM (`thm:fcfm`)

This module formalizes the second half of Section 4.3.2 of Masanet and Moyal (`arXiv:2202.09341v2`):
the admissibility and compatible-only properties of the First Come First Matched (`FCFM`) policy,
the one-letter perturbation invariant (`one letter`), the bridge buffer family and compatibility
count (`buffer`), and the exact characterization of synchronizing words of length `2 * p` under
`FCFM` (`thm:fcfm`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_09341.isValidWordPolicy_fcfm`,
  `Papers.arxiv_2202_09341.isCompatibleOnlyPolicy_fcfm`: `fcfmWordPolicy` is a valid,
  compatible-only admissible matching policy.
* `Papers.arxiv_2202_09341.xWord`, `Papers.arxiv_2202_09341.DiffAtMostOne`,
  `Papers.arxiv_2202_09341.diffAtMostOne_wordStep_fcfm`,
  `Papers.arxiv_2202_09341.lemma_one_letter`: single-slot perturbation invariant and Lemma 1.
* `Papers.arxiv_2202_09341.compatCount`, `Papers.arxiv_2202_09341.compatCountFrom`,
  `Papers.arxiv_2202_09341.bridgeBuffer`, `Papers.arxiv_2202_09341.uWord`: compatibility
  counts and the `2 * p + 1` bridge family of initial buffers.
* `Papers.arxiv_2202_09341.not_two_le_compatCount_u0`: concrete counterexample on
  `(K_2, p = 1, w = [0, 1])` refuting the intermediate proof claim `2 ≤ T(u(0), w_j)`.
* `Papers.arxiv_2202_09341.one_le_compatCountFrom_u0`,
  `Papers.arxiv_2202_09341.compatCount_u2p_eq_zero`,
  `Papers.arxiv_2202_09341.exists_bridge_step_from`,
  `Papers.arxiv_2202_09341.cor_buffer`: repaired proof of Corollary 1 and its suffix-restricted
  strengthening.
* `Papers.arxiv_2202_09341.thm_fcfm`: Theorem 4 (`IsStronglySynchronizing G p w ↔
  IsSynchronizingWord (fcfmWordPolicy G p) w` for `w.length = 2 * p`).

## Source correspondence

* `Perfect_Sample_Matching_R2_2.tex`:
  * Prefix buffers `x^a(k)` (L797-798): `xWord`.
  * Lemma 1  (L800-835): `DiffAtMostOne`, `diffAtMostOne_wordStep_fcfm`,
    `lemma_one_letter`.
  * Compatibility count `T(\tilde x, a)` and Corollary 1  (L836-866):
    `compatCount`, `compatCountFrom`, `bridgeBuffer`, `uWord`, `not_two_le_compatCount_u0`,
    `one_le_compatCountFrom_u0`, `compatCount_u2p_eq_zero`, `exists_bridge_step_from`,
    `cor_buffer`.
  * Theorem 4  (L868-923): `thm_fcfm`.

## Formalization notes

* In Corollary 1 (L843), the middle buffer `x^{i,j}(p)` is written `0_{2p}` instead of the
  `p`-slot empty buffer `0_p` (`emptyBuffer`).
* In the proof of Corollary 1 (L861), the claim `2 ≤ T(u(0), w_j)` is false in general
  (`not_two_le_compatCount_u0` on `K_2`, `p = 1`, `w = [0, 1]`, where `T(u(0), w_1) = 1`). The
  true lower bound `1 ≤ T(u(0), w_j)` (and `1 ≤ compatCountFrom (j - p) (u(0)) w_j`) holds by
  the `FCFM` prefix invariant and still yields Corollary 1.
* In the proof of Theorem 4 (L883, L907), the index range `i ∈ ⟦2p - j, p⟧` is a typo for
  `i ≥ j - p` (in 0-indexed coordinates), and ensuring that the unique differing compatible slot
  `l` survives until arrival `j*` requires applying the discrete intermediate value argument to
  the suffix count `compatCountFrom (j* - p)` (`exists_bridge_step_from`).
-/

public section

namespace Papers.arxiv_2202_09341

section FCFMPolicy

variable {V : Type*}

private lemma fcfmWordPolicy_eq (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (x : Fin p → Option V) (v : V) :
    fcfmWordPolicy G p x v =
      (List.finRange p).find? fun i : Fin p ↦
        match x i with
        | some u => decide (G.Adj u v)
        | none => false :=
  rfl

private lemma fcfmWordPolicy_eq_none_iff (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (x : Fin p → Option V) (v : V) :
    fcfmWordPolicy G p x v = none ↔
      ∀ (i : Fin p) (u : V), x i = some u → ¬ G.Adj u v := by
  rw [fcfmWordPolicy_eq]
  simp only [List.find?_eq_none, List.mem_finRange, true_implies]
  constructor
  · intro h i u hxi hadj
    have hi := h i
    simp [hxi, hadj] at hi
  · intro h i
    cases hxi : x i with
    | none => simp
    | some u => simp [h i u hxi]

private lemma fcfmWordPolicy_eq_some_iff (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (x : Fin p → Option V) (v : V) (idx : Fin p) :
    fcfmWordPolicy G p x v = some idx ↔
      (∃ u : V, x idx = some u ∧ G.Adj u v) ∧
        ∀ (j : Fin p), j.1 < idx.1 → ∀ u : V, x j = some u → ¬ G.Adj u v := by
  rw [fcfmWordPolicy_eq]
  simp only [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hpred, i, hi, hget, hbefore⟩
    have hi_lt : i < p := by simpa using hi
    have hidx_eq : (⟨i, hi_lt⟩ : Fin p) = idx := by simpa using hget
    subst hidx_eq
    constructor
    · cases hxi : x ⟨i, hi_lt⟩ with
      | none => simp [hxi] at hpred
      | some u => exact ⟨u, rfl, by simpa [hxi] using hpred⟩
    · intro j hj u hxj hadj
      have hb := hbefore j.1 hj
      simp only [List.getElem_finRange] at hb
      simp [hxj, hadj] at hb
  · rintro ⟨⟨u, hxu, hadj⟩, hmin⟩
    refine ⟨by simp [hxu, hadj], idx.1, by simp, by simp, fun j hj ↦ ?_⟩
    let j' : Fin p := ⟨j, Nat.lt_trans hj idx.2⟩
    simp only [List.getElem_finRange, Fin.cast_mk, Bool.not_eq_true']
    change (match x j' with | some u => decide (G.Adj u v) | none => false) = false
    cases hxj : x j' with
    | none => rfl
    | some w =>
      have hn := hmin j' hj w hxj
      simp [hn]

/-- The `FCFM` word-profile matching policy is a valid admissible matching policy. -/
theorem isValidWordPolicy_fcfm (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    IsValidWordPolicy G p (fcfmWordPolicy G p) := by
  rw [isValidWordPolicy_def]
  intro x v
  refine ⟨fun idx hidx ↦ ((fcfmWordPolicy_eq_some_iff G x v idx).mp hidx).1, fun hnone ↦ ?_⟩
  exact (fcfmWordPolicy_eq_none_iff G x v).mp hnone

/-- The `FCFM` word-profile matching policy depends only on compatible buffer entries. -/
theorem isCompatibleOnlyPolicy_fcfm (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) :
    IsCompatibleOnlyPolicy G p (fcfmWordPolicy G p) := by
  rw [isCompatibleOnlyPolicy_def]
  intro x y v hview
  rw [compatibleViewEq_def] at hview
  rw [fcfmWordPolicy_eq, fcfmWordPolicy_eq]
  congr 1
  funext i
  cases hxi : x i with
  | none =>
    cases hyi : y i with
    | none => rfl
    | some u =>
      by_cases hadj : G.Adj u v
      · have heq := hview i (Or.inr ⟨u, hyi, hadj⟩)
        rw [hxi, hyi] at heq
        cases heq
      · simp [hadj]
  | some u =>
    by_cases hadj : G.Adj u v
    · have heq := hview i (Or.inl ⟨u, hxi, hadj⟩)
      rw [← heq, hxi]
    · cases hyi : y i with
      | none => simp [hadj]
      | some w =>
        by_cases hadjw : G.Adj w v
        · have heq := hview i (Or.inr ⟨w, hyi, hadjw⟩)
          rw [hxi, hyi, Option.some.injEq] at heq
          subst heq
          exact absurd hadjw hadj
        · simp [hadj, hadjw]

end FCFMPolicy

section OneLetter

variable {V : Type*}

/-- Prefix-empty constant buffer `x^a(k)`: `none` on slots `< k` and `a` on slots `≥ k`. -/
@[expose] def xWord (a : Option V) (p k : ℕ) : Fin p → Option V :=
  fun i ↦ if i.1 < k then none else a

/-- Definitional unfolding of `xWord`. -/
theorem xWord_def (a : Option V) (p k : ℕ) :
    xWord a p k = fun i : Fin p ↦ if i.1 < k then none else a := by
  rfl

/-- Evaluation of `xWord` at a slot. -/
@[simp]
theorem xWord_apply (a : Option V) (p k : ℕ) (i : Fin p) :
    xWord a p k i = if i.1 < k then none else a := by
  rfl

/-- Two `p`-slot buffers `x` and `y` differ at most at one position, where one holds `some b`
and the other holds `none`. -/
def DiffAtMostOne {p : ℕ} (x y : Fin p → Option V) : Prop :=
  x = y ∨ ∃ (k : Fin p) (b : V),
    (∀ j : Fin p, j ≠ k → x j = y j) ∧
    ((x k = some b ∧ y k = none) ∨ (x k = none ∧ y k = some b))

/-- Definitional unfolding of `DiffAtMostOne`. -/
theorem diffAtMostOne_def {p : ℕ} (x y : Fin p → Option V) :
    DiffAtMostOne x y =
      (x = y ∨ ∃ (k : Fin p) (b : V),
        (∀ j : Fin p, j ≠ k → x j = y j) ∧
        ((x k = some b ∧ y k = none) ∨ (x k = none ∧ y k = some b))) := by
  rfl

/-- Reflexivity of `DiffAtMostOne`. -/
theorem diffAtMostOne_refl {p : ℕ} (x : Fin p → Option V) : DiffAtMostOne x x :=
  Or.inl rfl

/-- Symmetry of `DiffAtMostOne`. -/
theorem diffAtMostOne_symm {p : ℕ} {x y : Fin p → Option V} (h : DiffAtMostOne x y) :
    DiffAtMostOne y x := by
  rcases h with rfl | ⟨k, b, hne, hdir⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨k, b, fun j hj ↦ (hne j hj).symm, ?_⟩
    rcases hdir with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
    · exact Or.inl ⟨hy, hx⟩

private lemma diffAtMostOne_shift_left {p : ℕ} (x' y' : Fin p → Option V) (tail : Option V)
    (k : Fin p) (b : V) (hne : ∀ j : Fin p, j ≠ k → x' j = y' j)
    (hxk : x' k = some b) (hyk : y' k = none) :
    DiffAtMostOne
      (fun i : Fin p ↦ if h : i.1 + 1 < p then x' ⟨i.1 + 1, h⟩ else tail)
      (fun i : Fin p ↦ if h : i.1 + 1 < p then y' ⟨i.1 + 1, h⟩ else tail) := by
  by_cases hk0 : k.1 = 0
  · left
    funext i
    split_ifs with hlt
    · refine hne ⟨i.1 + 1, hlt⟩ fun heq ↦ ?_
      have hv := congrArg Fin.val heq
      dsimp at hv
      omega
    · rfl
  · right
    refine ⟨⟨k.1 - 1, by omega⟩, b, fun j hj ↦ ?_, Or.inl ?_⟩
    · dsimp only
      split_ifs with hlt
      · refine hne ⟨j.1 + 1, hlt⟩ fun heq ↦ hj ?_
        ext
        have hv := congrArg Fin.val heq
        dsimp at hv ⊢
        omega
      · rfl
    · have hklt : (k.1 - 1) + 1 < p := by omega
      have hkeq : (⟨(k.1 - 1) + 1, hklt⟩ : Fin p) = k := by ext; dsimp; omega
      simp [hklt, hkeq, hxk, hyk]

private lemma diffAtMostOne_wordStep_fcfm_dir (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    {x y : Fin p → Option V} {k : Fin p} {b : V}
    (hne : ∀ j : Fin p, j ≠ k → x j = y j) (hxk : x k = some b) (hyk : y k = none) (v : V) :
    DiffAtMostOne (wordStep (fcfmWordPolicy G p) x v) (wordStep (fcfmWordPolicy G p) y v) := by
  set Φ := fcfmWordPolicy G p
  by_cases hphi : Φ x v = Φ y v
  · rw [wordStep_def, wordStep_def]
    dsimp only
    rw [hphi]
    cases hyphi : Φ y v with
    | none =>
      exact diffAtMostOne_shift_left x y (some v) k b hne hxk hyk
    | some m =>
      have hmk : m ≠ k := by
        intro heq
        subst heq
        obtain ⟨u, hyu, _⟩ := ((fcfmWordPolicy_eq_some_iff G y v m).mp hyphi).1
        rw [hyk] at hyu
        cases hyu
      refine diffAtMostOne_shift_left
        (fun i ↦ if i = m then none else x i)
        (fun i ↦ if i = m then none else y i)
        none k b ?_ ?_ ?_
      · intro j hj
        by_cases hjm : j = m <;> simp [hjm, hne j hj]
      · simp [hmk.symm, hxk]
      · simp [hyk]
  · have hxk_phi : Φ x v = some k := by
      cases hxphi : Φ x v with
      | none =>
        exfalso
        apply hphi
        rw [hxphi]
        symm
        rw [fcfmWordPolicy_eq_none_iff]
        intro j u hyj hadj
        by_cases hjk : j = k
        · subst hjk; rw [hyk] at hyj; cases hyj
        · rw [← hne j hjk] at hyj
          exact (fcfmWordPolicy_eq_none_iff G x v).mp hxphi j u hyj hadj
      | some m =>
        by_cases hmk : m = k
        · subst hmk; rfl
        · exfalso
          apply hphi
          rw [hxphi]
          symm
          rw [fcfmWordPolicy_eq_some_iff]
          obtain ⟨⟨u, hxm, hadj⟩, hmin⟩ := (fcfmWordPolicy_eq_some_iff G x v m).mp hxphi
          refine ⟨⟨u, by rw [← hne m hmk]; exact hxm, hadj⟩, fun j hj w hyj ↦ ?_⟩
          by_cases hjk : j = k
          · subst hjk; rw [hyk] at hyj; cases hyj
          · rw [← hne j hjk] at hyj
            exact hmin j hj w hyj
    have hxeq : (fun i : Fin p ↦ if i = k then none else x i) = y := by
      funext i
      by_cases hik : i = k
      · subst hik; simp [hyk]
      · simp [hik, hne i hik]
    rw [wordStep_def, wordStep_def]
    dsimp only
    rw [hxk_phi]
    cases hyphi : Φ y v with
    | none =>
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · left; funext i; exact Fin.elim0 i
      · right
        refine ⟨⟨p - 1, by omega⟩, v, fun j hj ↦ ?_, Or.inr ?_⟩
        · have hjlt : j.1 + 1 < p := by
            have : j.1 ≠ p - 1 := fun h ↦ hj (Fin.ext h)
            omega
          simp only [hjlt, ↓reduceDIte]
          exact congrFun hxeq ⟨j.1 + 1, hjlt⟩
        · have hnot : ¬ ((p - 1) + 1 < p) := by omega
          simp [hnot]
    | some m =>
      obtain ⟨u, hym, _⟩ := ((fcfmWordPolicy_eq_some_iff G y v m).mp hyphi).1
      dsimp only
      have hxeq' : ∀ i : Fin p, (if i = k then none else x i) = y i := congrFun hxeq
      simp_rw [hxeq']
      exact diffAtMostOne_shift_left y (fun i ↦ if i = m then none else y i) none m u
        (fun j hj ↦ by simp [hj]) hym (by simp)

/-- One `FCFM` transition step preserves `DiffAtMostOne`. -/
theorem diffAtMostOne_wordStep_fcfm (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    {x y : Fin p → Option V} (h : DiffAtMostOne x y) (v : V) :
    DiffAtMostOne (wordStep (fcfmWordPolicy G p) x v) (wordStep (fcfmWordPolicy G p) y v) := by
  rcases h with rfl | ⟨k, b, hne, ⟨hxk, hyk⟩ | ⟨hxk, hyk⟩⟩
  · exact Or.inl rfl
  · exact diffAtMostOne_wordStep_fcfm_dir G hne hxk hyk v
  · exact diffAtMostOne_symm (diffAtMostOne_wordStep_fcfm_dir G (fun j hj ↦ (hne j hj).symm)
      hyk hxk v)

/-- Iterated `FCFM` evaluation preserves `DiffAtMostOne` for every arrival word. -/
theorem diffAtMostOne_wordEval_fcfm (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    {x y : Fin p → Option V} (h : DiffAtMostOne x y) (w : List V) :
    DiffAtMostOne (wordEval (fcfmWordPolicy G p) x w) (wordEval (fcfmWordPolicy G p) y w) := by
  induction w generalizing x y with
  | nil => exact h
  | cons v ws ih =>
    simpa [wordEval_cons] using ih (diffAtMostOne_wordStep_fcfm G h v)

/-- **Lemma 1 (`one letter`)**: for `k < p` and any arrival word `w`, evaluating `w` under
`FCFM` from `xWord (some a) p k` and from `xWord (some a) p (k + 1)` yields buffers that differ
in at most one slot, where one holds `some b` and the other holds `none`. -/
theorem lemma_one_letter (G : SimpleGraph V) [DecidableRel G.Adj] {p k : ℕ} (hk : k < p)
    (a : V) (w : List V) :
    DiffAtMostOne
      (wordEval (fcfmWordPolicy G p) (xWord (some a) p k) w)
      (wordEval (fcfmWordPolicy G p) (xWord (some a) p (k + 1)) w) := by
  apply diffAtMostOne_wordEval_fcfm G _ w
  right
  refine ⟨⟨k, hk⟩, a, fun j hj ↦ ?_, Or.inl ⟨by simp [xWord], by simp [xWord]⟩⟩
  have hjne : j.1 ≠ k := fun heq ↦ hj (by ext; simpa using heq)
  simp only [xWord_apply]
  split_ifs <;> first | rfl | omega

end OneLetter

section BridgeAndCorollary1

variable {V : Type*}

/-- Number of buffer slots `i : Fin p` with `s ≤ i.1` holding an item compatible with `a`. -/
@[expose] def compatCountFrom (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (s : ℕ) (x : Fin p → Option V) (a : V) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦
    s ≤ i.1 ∧ (match x i with | some u => decide (G.Adj u a) | none => false) = true).card

/-- Number `T(\tilde x, a)` of buffer slots holding an item compatible with `a`. -/
@[expose] def compatCount (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (x : Fin p → Option V) (a : V) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦
    (match x i with | some u => decide (G.Adj u a) | none => false) = true).card

/-- Definitional unfolding of `compatCountFrom`. -/
theorem compatCountFrom_def (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (s : ℕ) (x : Fin p → Option V) (a : V) :
    compatCountFrom G s x a =
      (Finset.univ.filter fun i : Fin p ↦
        s ≤ i.1 ∧ (match x i with | some u => decide (G.Adj u a) | none => false) = true).card :=
  rfl

/-- Definitional unfolding of `compatCount`. -/
theorem compatCount_def (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (x : Fin p → Option V) (a : V) :
    compatCount G x a =
      (Finset.univ.filter fun i : Fin p ↦
        (match x i with | some u => decide (G.Adj u a) | none => false) = true).card :=
  rfl

/-- Suffix count from `0` equals the full compatibility count `compatCount`. -/
@[simp]
theorem compatCountFrom_zero (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (x : Fin p → Option V) (a : V) :
    compatCountFrom G 0 x a = compatCount G x a := by
  simp [compatCountFrom, compatCount]

/-- Suffix compatibility count is bounded above by the full compatibility count. -/
theorem compatCountFrom_le_compatCount (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (s : ℕ) (x : Fin p → Option V) (a : V) :
    compatCountFrom G s x a ≤ compatCount G x a := by
  rw [compatCountFrom_def, compatCount_def]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.2

/-- Bridge buffer family `x^{i,j}(k)` interpolating from `x^{w[i]}(0)` through `emptyBuffer`
(at `k = p`) to `x^{w[j]}(0)` (at `k = 2 * p`). -/
@[expose] def bridgeBuffer (w : List V) (p i j k : ℕ) : Fin p → Option V :=
  if k < p then xWord w[i]? p k
  else if k = p then emptyBuffer V p
  else xWord w[j]? p (2 * p - k)

/-- Definitional unfolding of `bridgeBuffer`. -/
theorem bridgeBuffer_def (w : List V) (p i j k : ℕ) :
    bridgeBuffer w p i j k =
      if k < p then xWord w[i]? p k
      else if k = p then emptyBuffer V p
      else xWord w[j]? p (2 * p - k) := by
  rfl

/-- Buffer `u(k) = W^{FCFM}(x^{i,j}(k), w.take p)` along the bridge family. -/
@[expose] def uWord (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : List V) (p i j k : ℕ) : Fin p → Option V :=
  wordEval (fcfmWordPolicy G p) (bridgeBuffer w p i j k) (w.take p)

/-- Definitional unfolding of `uWord`. -/
theorem uWord_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : List V) (p i j k : ℕ) :
    uWord G w p i j k =
      wordEval (fcfmWordPolicy G p) (bridgeBuffer w p i j k) (w.take p) := by
  rfl

private lemma xWord_eq_emptyBuffer_of_le (a : Option V) {p k : ℕ} (hk : p ≤ k) :
    xWord a p k = emptyBuffer V p := by
  funext i
  simp only [xWord_apply, emptyBuffer_apply]
  have : i.1 < k := Nat.lt_of_lt_of_le i.2 hk
  simp [this]

private lemma diffAtMostOne_xWord_succ (a : Option V) {p k : ℕ} (hk : k < p) :
    DiffAtMostOne (xWord a p k) (xWord a p (k + 1)) := by
  cases a with
  | none =>
    left
    funext i
    simp [xWord_apply]
  | some v =>
    right
    refine ⟨⟨k, hk⟩, v, fun j hj ↦ ?_, Or.inl ⟨by simp [xWord], by simp [xWord]⟩⟩
    have hjne : j.1 ≠ k := fun heq ↦ hj (by ext; simpa using heq)
    simp only [xWord_apply]
    split_ifs <;> first | rfl | omega

private lemma diffAtMostOne_bridgeBuffer_succ (w : List V) {p i j k : ℕ} (hk : k < 2 * p) :
    DiffAtMostOne (bridgeBuffer w p i j k) (bridgeBuffer w p i j (k + 1)) := by
  by_cases hkp : k < p
  · have h1 : bridgeBuffer w p i j k = xWord w[i]? p k := by simp [bridgeBuffer, hkp]
    have h2 : bridgeBuffer w p i j (k + 1) = xWord w[i]? p (k + 1) := by
      by_cases hkp1 : k + 1 < p
      · simp [bridgeBuffer, hkp1]
      · have heq : k + 1 = p := by omega
        simp [bridgeBuffer, heq, xWord_eq_emptyBuffer_of_le _ le_rfl]
    rw [h1, h2]
    exact diffAtMostOne_xWord_succ w[i]? hkp
  · have hm : 2 * p - (k + 1) < p := by omega
    have h1 : bridgeBuffer w p i j k = xWord w[j]? p (2 * p - (k + 1) + 1) := by
      by_cases heq : k = p
      · have hsub : 2 * p - (k + 1) + 1 = p := by omega
        rw [hsub, xWord_eq_emptyBuffer_of_le _ le_rfl]
        simp [bridgeBuffer, heq]
      · have hsub : 2 * p - k = 2 * p - (k + 1) + 1 := by omega
        simp [bridgeBuffer, hkp, heq, hsub]
    have h2 : bridgeBuffer w p i j (k + 1) = xWord w[j]? p (2 * p - (k + 1)) := by
      have h1' : ¬ k + 1 < p := by omega
      have h2' : k + 1 ≠ p := by omega
      simp [bridgeBuffer, h1', h2']
    rw [h1, h2]
    exact diffAtMostOne_symm (diffAtMostOne_xWord_succ w[j]? hm)

private lemma diffAtMostOne_uWord_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : List V) {p i j k : ℕ} (hk : k < 2 * p) :
    DiffAtMostOne (uWord G w p i j k) (uWord G w p i j (k + 1)) :=
  diffAtMostOne_wordEval_fcfm G (diffAtMostOne_bridgeBuffer_succ w hk) (w.take p)

private lemma wordEval_take_prefix_entries {p : ℕ}
    (Φ : (Fin p → Option V) → V → Option (Fin p))
    (x : Fin p → Option V) (u : List V) (hu : u.length = p) :
    ∀ k : ℕ, k ≤ p →
      ∀ m : Fin p, p ≤ m.1 + k →
        ∀ hm_len : m.1 + k - p < u.length,
          wordEval Φ x (u.take k) m = some (u[m.1 + k - p]'hm_len) ∨
            wordEval Φ x (u.take k) m = none := by
  intro k hk
  induction k with
  | zero =>
    intro m hm _
    exact (by omega : False).elim
  | succ k ih =>
    intro m hm hm_len
    have hk_lt : k < u.length := by omega
    have htake : u.take (k + 1) = u.take k ++ [u[k]] := List.take_succ_eq_append_getElem hk_lt
    rw [htake, wordEval_append, wordEval_cons, wordEval_nil]
    set y := wordEval Φ x (u.take k)
    rw [wordStep_def]
    dsimp only
    split_ifs with hlt
    · have hm' : p ≤ (m.1 + 1) + k := by omega
      have hm'_len : (m.1 + 1) + k - p < u.length := by omega
      have hidx_eq : m.1 + (k + 1) - p = (m.1 + 1) + k - p := by omega
      rcases ih (by omega) ⟨m.1 + 1, hlt⟩ hm' hm'_len with hsome | hnone
      · cases Φ y u[k] with
        | none => left; simpa [hidx_eq] using hsome
        | some idx =>
          by_cases hmi : (⟨m.1 + 1, hlt⟩ : Fin p) = idx
          · right; simp [hmi]
          · left; simpa [hmi, hidx_eq] using hsome
      · cases Φ y u[k] with
        | none => right; simpa using hnone
        | some idx =>
          right
          by_cases hmi : (⟨m.1 + 1, hlt⟩ : Fin p) = idx <;> simp [hmi, hnone]
    · have hmk : m.1 + (k + 1) - p = k := by omega
      simp_rw [hmk]
      cases Φ y u[k] with
      | none => left; simp
      | some _ => right; simp

private lemma wordEval_entries_of_length_eq {p : ℕ}
    (Φ : (Fin p → Option V) → V → Option (Fin p))
    (x : Fin p → Option V) (w : List V) (hw : p ≤ w.length) (m : Fin p) :
    wordEval Φ x (w.take p) m = some (w[m.1]'(Nat.lt_of_lt_of_le m.2 hw)) ∨
      wordEval Φ x (w.take p) m = none := by
  have hu_len : (w.take p).length = p := by simp [List.length_take, hw]
  have hinv := wordEval_take_prefix_entries Φ x (w.take p) hu_len p le_rfl m (by omega)
    (by omega)
  rw [List.take_take, min_self] at hinv
  simpa [List.getElem_take] using hinv

private lemma fcfm_const_prefix_invariant (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (a : V) (u : List V) :
    ∀ t : ℕ, t ≤ p → t ≤ u.length →
      (∀ m : Fin p, m.1 < p - t →
        wordEval (fcfmWordPolicy G p) (xWord (some a) p 0) (u.take t) m = some a) ∧
      (∀ m : Fin p, p - t ≤ m.1 → ∀ c : V,
        wordEval (fcfmWordPolicy G p) (xWord (some a) p 0) (u.take t) m = some c →
        ¬ G.Adj c a) := by
  intro t ht htu
  induction t with
  | zero =>
    refine ⟨fun m _ ↦ by simp [xWord], fun m hm ↦ (by omega : False).elim⟩
  | succ t ih =>
    obtain ⟨ih_left, ih_right⟩ := ih (by omega) (by omega)
    have ht_lt : t < u.length := by omega
    have htake : u.take (t + 1) = u.take t ++ [u[t]] := List.take_succ_eq_append_getElem ht_lt
    set y := wordEval (fcfmWordPolicy G p) (xWord (some a) p 0) (u.take t)
    have hp0 : 0 < p := by omega
    have hy0 : y ⟨0, hp0⟩ = some a := ih_left ⟨0, hp0⟩ (by dsimp; omega)
    rw [htake, wordEval_append, wordEval_cons, wordEval_nil]
    by_cases hadj : G.Adj a u[t]
    · have hphi0 : fcfmWordPolicy G p y u[t] = some ⟨0, hp0⟩ := by
        rw [fcfmWordPolicy_eq_some_iff]
        exact ⟨⟨a, hy0, hadj⟩, fun j hj ↦ by dsimp at hj; omega⟩
      constructor
      · intro m hm
        have hlt : m.1 + 1 < p := by omega
        have hne0 : (⟨m.1 + 1, hlt⟩ : Fin p) ≠ ⟨0, hp0⟩ := fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp at hv; omega
        rw [wordStep_def]
        dsimp only
        rw [hphi0]
        simp only [hlt, ↓reduceDIte, hne0, ↓reduceIte]
        exact ih_left ⟨m.1 + 1, hlt⟩ (by dsimp; omega)
      · intro m hm c hc
        rw [wordStep_def] at hc
        dsimp only at hc
        rw [hphi0] at hc
        split_ifs at hc with hlt
        · have hne0 : (⟨m.1 + 1, hlt⟩ : Fin p) ≠ ⟨0, hp0⟩ := fun heq ↦ by
            have hv := congrArg Fin.val heq; dsimp at hv; omega
          simp only [hne0, ↓reduceIte] at hc
          exact ih_right ⟨m.1 + 1, hlt⟩ (by dsimp; omega) c hc
    · have hphi_ge : ∀ idx : Fin p, fcfmWordPolicy G p y u[t] = some idx → p - t ≤ idx.1 := by
        intro idx hidx
        obtain ⟨u', hyu', hadju'⟩ := ((fcfmWordPolicy_eq_some_iff G y u[t] idx).mp hidx).1
        by_contra hlt
        push Not at hlt
        rw [ih_left idx hlt, Option.some.injEq] at hyu'
        subst hyu'
        exact hadj hadju'
      constructor
      · intro m hm
        have hlt : m.1 + 1 < p := by omega
        rw [wordStep_def]
        dsimp only
        simp only [hlt, ↓reduceDIte]
        cases hphi : fcfmWordPolicy G p y u[t] with
        | none => exact ih_left ⟨m.1 + 1, hlt⟩ (by dsimp; omega)
        | some idx =>
          have hge := hphi_ge idx hphi
          have hne : (⟨m.1 + 1, hlt⟩ : Fin p) ≠ idx := fun heq ↦ by
            have hv := congrArg Fin.val heq; dsimp at hv; omega
          simp only [hne, ↓reduceIte]
          exact ih_left ⟨m.1 + 1, hlt⟩ (by dsimp; omega)
      · intro m hm c hc
        change wordStep (fcfmWordPolicy G p) y u[t] m = some c at hc
        rw [wordStep_def] at hc
        dsimp only at hc
        split_ifs at hc with hlt
        · cases hphi : fcfmWordPolicy G p y u[t] with
          | none =>
            simp only [hphi] at hc
            exact ih_right ⟨m.1 + 1, hlt⟩ (by dsimp; omega) c hc
          | some idx =>
            simp only [hphi] at hc
            split_ifs at hc with hme
            · exact ih_right ⟨m.1 + 1, hlt⟩ (by dsimp; omega) c hc
        · cases hphi : fcfmWordPolicy G p y u[t] with
          | none =>
            simp only [hphi, Option.some.injEq] at hc
            subst hc
            exact fun hca ↦ hadj ((G.adj_comm _ _).mp hca)
          | some idx =>
            simp [hphi] at hc

private lemma fcfm_const_preserves_self_slot (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (w : List V) (hw : p ≤ w.length) (i : Fin p) :
    ∀ (t : ℕ) (_ : i.1 + 1 ≤ t) (_ : t ≤ p),
      wordEval (fcfmWordPolicy G p) (xWord (some (w[i.1]'(Nat.lt_of_lt_of_le i.2 hw))) p 0)
        (w.take t) ⟨p - t + i.1, by omega⟩ =
          some (w[i.1]'(Nat.lt_of_lt_of_le i.2 hw)) := by
  set a := w[i.1]'(Nat.lt_of_lt_of_le i.2 hw)
  intro t hit htp
  induction t with
  | zero => omega
  | succ t ih =>
    have ht_lt : t < w.length := by omega
    have htake : w.take (t + 1) = w.take t ++ [w[t]] := List.take_succ_eq_append_getElem ht_lt
    set y := wordEval (fcfmWordPolicy G p) (xWord (some a) p 0) (w.take t)
    obtain ⟨hleft, hright⟩ :=
      fcfm_const_prefix_invariant (p := p) G a w t (by omega) (by omega)
    rw [htake, wordEval_append, wordEval_cons, wordEval_nil]
    by_cases hti : t = i.1
    · subst hti
      have hphi_none : fcfmWordPolicy G p y a = none := by
        rw [fcfmWordPolicy_eq_none_iff]
        intro m c hmc hadj
        by_cases hm : m.1 < p - i.1
        · have hy_eq : y m = some a := hleft m hm
          rw [hy_eq, Option.some.injEq] at hmc
          subst hmc
          exact G.loopless.irrefl a hadj
        · exact hright m (by omega) c hmc hadj
      rw [wordStep_def]
      dsimp only
      have hwa : w[i.1]'ht_lt = a := rfl
      rw [hwa, hphi_none]
      have hnot : ¬ ((p - (i.1 + 1) + i.1) + 1 < p) := by omega
      simp [hnot]
    · have ih' := ih (by omega) (by omega)
      have hlt : (p - (t + 1) + i.1) + 1 < p := by omega
      have hidx_eq : (⟨(p - (t + 1) + i.1) + 1, hlt⟩ : Fin p) = ⟨p - t + i.1, by omega⟩ := by
        ext; dsimp; omega
      rw [wordStep_def]
      dsimp only
      simp only [hlt, ↓reduceDIte, hidx_eq]
      cases hphi : fcfmWordPolicy G p y w[t] with
      | none => exact ih'
      | some idx =>
        have hne : (⟨p - t + i.1, by omega⟩ : Fin p) ≠ idx := by
          intro heq
          subst heq
          obtain ⟨⟨u, hyu, hadju⟩, hmin⟩ := (fcfmWordPolicy_eq_some_iff G y w[t] _).mp hphi
          rw [ih', Option.some.injEq] at hyu
          subst hyu
          have hp0 : 0 < p := by omega
          have h0lt : (0 : ℕ) < p - t + i.1 := by omega
          have hy0 : y ⟨0, hp0⟩ = some a := hleft ⟨0, hp0⟩ (by dsimp; omega)
          exact hmin ⟨0, hp0⟩ h0lt a hy0 hadju
        simp only [hne, ↓reduceIte]
        exact ih'

/-- **Counterexample to the proof claim `2 ≤ T(u(0), w_j)`**: on the complete graph `K_2`
(`⊤ : SimpleGraph (Fin 2)`), `p = 1`, `w = [0, 1]`, `i = 0`, `j = 1`, we have `G.Adj w[0] w[1]`,
yet `compatCount (⊤ : SimpleGraph (Fin 2)) (uWord (⊤ : SimpleGraph (Fin 2)) [0, 1] 1 0 1 0) 1 = 1`,
so `¬ (2 ≤ compatCount ...)`. -/
theorem not_two_le_compatCount_u0 :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : List (Fin 2) := [0, 1]
    w.length = 2 * 1 ∧ G.Adj (w[0]'(by decide)) (w[1]'(by decide)) ∧
      compatCount G (uWord G w 1 0 1 0) (w[1]'(by decide)) = 1 ∧
      ¬ (2 ≤ compatCount G (uWord G w 1 0 1 0) (w[1]'(by decide))) := by
  decide

/-- True lower bound at `k = 0`: slot `i` of `u(0)` still contains `some w[i]`, so when
`j ≤ p + i` and `G.Adj w[i] w[j]`, at least one slot at index `≥ j - p` is compatible with
`w[j]`. -/
theorem one_le_compatCountFrom_u0 (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    {w : List V} (hw : w.length = 2 * p) {i : Fin p} {j : ℕ}
    (hji : j ≤ p + i.1) (hj : j < w.length)
    (hadj : G.Adj (w[i.1]'(by omega)) (w[j]'hj)) :
    1 ≤ compatCountFrom G (j - p) (uWord G w p i.1 j 0) (w[j]'hj) := by
  have hi_len : i.1 < w.length := by omega
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hbridge0 : bridgeBuffer w p i.1 j 0 = xWord (some (w[i.1]'hi_len)) p 0 := by
    simp [bridgeBuffer, hp0, List.getElem?_eq_getElem hi_len]
  have hu_slot : uWord G w p i.1 j 0 i = some (w[i.1]'hi_len) := by
    rw [uWord_def, hbridge0]
    have hpres := fcfm_const_preserves_self_slot G w (by omega) i p (by omega) le_rfl
    have hidx : (⟨p - p + i.1, by omega⟩ : Fin p) = i := by ext; dsimp; omega
    rw [hidx] at hpres
    exact hpres
  have hmem : i ∈ Finset.univ.filter (fun m : Fin p ↦
      j - p ≤ m.1 ∧
        (match uWord G w p i.1 j 0 m with
          | some u => decide (G.Adj u (w[j]'hj))
          | none => false) = true) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu_slot, decide_eq_true_eq]
    exact ⟨by omega, hadj⟩
  exact Finset.one_le_card.mpr ⟨i, hmem⟩

/-- At `k = 2 * p`, no item remaining in `u(2 * p)` is compatible with `w[j]`. -/
theorem compatCount_u2p_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    {w : List V} (hw : w.length = 2 * p) {i j : ℕ} (hj : j < w.length) :
    compatCount G (uWord G w p i j (2 * p)) (w[j]'hj) = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · omega
  · have hbridge : bridgeBuffer w p i j (2 * p) = xWord (some (w[j]'hj)) p 0 := by
      have h1 : ¬ 2 * p < p := by omega
      have h2 : 2 * p ≠ p := by omega
      have hsub : 2 * p - 2 * p = 0 := by omega
      simp [bridgeBuffer, h1, h2, hsub, List.getElem?_eq_getElem hj]
    rw [compatCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _
    rw [uWord_def, hbridge]
    have hinv := (fcfm_const_prefix_invariant (p := p) G (w[j]'hj) w p le_rfl
      (by omega)).2 m (by omega)
    cases hm : wordEval (fcfmWordPolicy G p) (xWord (some (w[j]'hj)) p 0) (w.take p) m with
    | none => simp
    | some c =>
      simp only [decide_eq_true_eq]
      exact hinv c hm

private lemma compatCountFrom_step_le_succ (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (s : ℕ) {x y : Fin p → Option V} (h : DiffAtMostOne x y) (a : V) :
    compatCountFrom G s x a ≤ compatCountFrom G s y a + 1 := by
  rcases h with rfl | ⟨k, b, hne, hdir⟩
  · omega
  · set Sx : Finset (Fin p) := Finset.univ.filter fun m : Fin p ↦
      s ≤ m.1 ∧ (match x m with | some u => decide (G.Adj u a) | none => false) = true
    set Sy : Finset (Fin p) := Finset.univ.filter fun m : Fin p ↦
      s ≤ m.1 ∧ (match y m with | some u => decide (G.Adj u a) | none => false) = true
    have hsub : Sx ⊆ insert k Sy := by
      intro m hm
      by_cases hmk : m = k
      · subst hmk; exact Finset.mem_insert_self m Sy
      · refine Finset.mem_insert_of_mem ?_
        simp only [Sy, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rw [← hne m hmk]
        exact hm
    calc
      compatCountFrom G s x a = Sx.card := rfl
      _ ≤ (insert k Sy).card := Finset.card_le_card hsub
      _ ≤ Sy.card + 1 := Finset.card_insert_le k Sy

private lemma exists_step_one_zero (g : ℕ → ℕ) :
    ∀ n : ℕ, 1 ≤ g 0 → g n = 0 → (∀ k < n, g k ≤ g (k + 1) + 1) →
      ∃ k < n, g k = 1 ∧ g (k + 1) = 0 := by
  intro n
  induction n with
  | zero => intro h0 hz _; omega
  | succ n ih =>
    intro h0 hz hstep
    by_cases hgn : g n = 0
    · obtain ⟨k, hk, hk1, hk0⟩ := ih h0 hgn (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
      exact ⟨k, Nat.lt_succ_of_lt hk, hk1, hk0⟩
    · refine ⟨n, Nat.lt_succ_self n, ?_, hz⟩
      have hle := hstep n (Nat.lt_succ_self n)
      omega

/-- Suffix-restricted bridge crossing lemma: for any `s ≤ i.1` and compatible pair `(i, j)` with
`j ≤ p + i.1`, there exists `k < 2 * p` where `compatCountFrom G s (u(k)) w[j] = 1` and
`compatCountFrom G s (u(k + 1)) w[j] = 0`, so `u(k)` and `u(k + 1)` differ at a unique slot
`l ≥ s` carrying `some w[l]` in `u(k)` (adjacent to `w[j]`) and `none` in `u(k + 1)`. -/
theorem exists_bridge_step_from (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    {w : List V} (hw : w.length = 2 * p) {i : Fin p} {j s : ℕ}
    (hsi : s ≤ i.1) (hji : j ≤ p + i.1)
    (hadj : G.Adj (w[i.1]'(by omega)) (w[j]'(by omega))) :
    ∃ k < 2 * p,
      compatCountFrom G s (uWord G w p i.1 j k) (w[j]'(by omega)) = 1 ∧
      compatCountFrom G s (uWord G w p i.1 j (k + 1)) (w[j]'(by omega)) = 0 ∧
      ∃ (l : Fin p) (z : V),
        s ≤ l.1 ∧
        (∀ h : Fin p, h ≠ l → uWord G w p i.1 j k h = uWord G w p i.1 j (k + 1) h) ∧
        uWord G w p i.1 j k l = some z ∧
        G.Adj z (w[j]'(by omega)) ∧
        uWord G w p i.1 j (k + 1) l = none ∧
        (∀ h : Fin p,
          uWord G w p i.1 j (k + 1) h = some (w[h.1]'(by omega)) ∨
            uWord G w p i.1 j (k + 1) h = none) := by
  have hj : j < w.length := by omega
  have hi_len : i.1 < w.length := by omega
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hg0 : 1 ≤ compatCountFrom G s (uWord G w p i.1 j 0) (w[j]'hj) := by
    have hbridge0 : bridgeBuffer w p i.1 j 0 = xWord (some (w[i.1]'hi_len)) p 0 := by
      simp [bridgeBuffer, hp0, List.getElem?_eq_getElem hi_len]
    have hu_slot : uWord G w p i.1 j 0 i = some (w[i.1]'hi_len) := by
      rw [uWord_def, hbridge0]
      have hpres := fcfm_const_preserves_self_slot G w (by omega) i p (by omega) le_rfl
      have hidx : (⟨p - p + i.1, by omega⟩ : Fin p) = i := by ext; dsimp; omega
      rw [hidx] at hpres
      exact hpres
    have hmem : i ∈ Finset.univ.filter (fun m : Fin p ↦
        s ≤ m.1 ∧
          (match uWord G w p i.1 j 0 m with
            | some u => decide (G.Adj u (w[j]'hj))
            | none => false) = true) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu_slot, decide_eq_true_eq]
      exact ⟨hsi, hadj⟩
    exact Finset.one_le_card.mpr ⟨i, hmem⟩
  have hg2p : compatCountFrom G s (uWord G w p i.1 j (2 * p)) (w[j]'hj) = 0 := by
    have hle := compatCountFrom_le_compatCount G s (uWord G w p i.1 j (2 * p)) (w[j]'hj)
    have h0 := compatCount_u2p_eq_zero G hw (i := i.1) hj
    omega
  have hstep : ∀ k < 2 * p,
      compatCountFrom G s (uWord G w p i.1 j k) (w[j]'hj) ≤
        compatCountFrom G s (uWord G w p i.1 j (k + 1)) (w[j]'hj) + 1 :=
    fun k hk ↦ compatCountFrom_step_le_succ G s (diffAtMostOne_uWord_succ G w hk) (w[j]'hj)
  obtain ⟨k, hk, hk1, hk0⟩ := exists_step_one_zero
    (fun m ↦ compatCountFrom G s (uWord G w p i.1 j m) (w[j]'hj)) (2 * p) hg0 hg2p hstep
  have hdiff := diffAtMostOne_uWord_succ G w (i := i.1) (j := j) hk
  have hentries : ∀ h : Fin p,
      uWord G w p i.1 j (k + 1) h = some (w[h.1]'(by omega)) ∨
        uWord G w p i.1 j (k + 1) h = none :=
    fun h ↦ wordEval_entries_of_length_eq (fcfmWordPolicy G p) _ w (by omega) h
  rcases hdiff with heq | ⟨l, z, hne, ⟨hkl, hk1l⟩ | ⟨hkl, hk1l⟩⟩
  · rw [heq] at hk1; omega
  · have hmem : l ∈ Finset.univ.filter (fun m : Fin p ↦
        s ≤ m.1 ∧
          (match uWord G w p i.1 j k m with
            | some u => decide (G.Adj u (w[j]'hj))
            | none => false) = true) := by
      have hne_empty : (Finset.univ.filter (fun m : Fin p ↦
          s ≤ m.1 ∧
            (match uWord G w p i.1 j k m with
              | some u => decide (G.Adj u (w[j]'hj))
              | none => false) = true)).Nonempty :=
        Finset.card_pos.mp <| by
          change 0 < compatCountFrom G s (uWord G w p i.1 j k) (w[j]'hj)
          omega
      obtain ⟨m, hm⟩ := hne_empty
      by_cases hml : m = l
      · subst hml; exact hm
      · exfalso
        have hm' : m ∈ Finset.univ.filter (fun m : Fin p ↦
            s ≤ m.1 ∧
              (match uWord G w p i.1 j (k + 1) m with
                | some u => decide (G.Adj u (w[j]'hj))
                | none => false) = true) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          rw [← hne m hml]
          exact hm
        have hpos : 0 < compatCountFrom G s (uWord G w p i.1 j (k + 1)) (w[j]'hj) :=
          Finset.card_pos.mpr ⟨m, hm'⟩
        omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hkl, decide_eq_true_eq] at hmem
    exact ⟨k, hk, hk1, hk0, l, z, hmem.1, hne, hkl, hmem.2, hk1l, hentries⟩
  · exfalso
    have hsub : (Finset.univ.filter fun m : Fin p ↦
        s ≤ m.1 ∧
          (match uWord G w p i.1 j k m with
            | some u => decide (G.Adj u (w[j]'hj))
            | none => false) = true) ⊆
        (Finset.univ.filter fun m : Fin p ↦
          s ≤ m.1 ∧
            (match uWord G w p i.1 j (k + 1) m with
              | some u => decide (G.Adj u (w[j]'hj))
              | none => false) = true) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      by_cases hml : m = l
      · subst hml; simp [hkl] at hm
      · rw [← hne m hml]; exact hm
    have hle : compatCountFrom G s (uWord G w p i.1 j k) (w[j]'hj) ≤
        compatCountFrom G s (uWord G w p i.1 j (k + 1)) (w[j]'hj) :=
      Finset.card_le_card hsub
    omega

/-- **Corollary 1 (`buffer`)**: for any word `w` of length `2 * p` with `G.Adj w[i] w[j]` where
`i < p` and `j ≤ p + i`, there exists `k < 2 * p` such that `u(k)` and `u(k + 1)` differ at a
unique slot `l`, with `u(k) l = some z`, `G.Adj z w[j]`, `u(k + 1) l = none`, every slot `h` of
`u(k + 1)` equal to `some w[h]` or `none`, `compatCount G (u(k)) w[j] = 1`, and
`compatCount G (u(k + 1)) w[j] = 0`. -/
theorem cor_buffer (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    {w : List V} (hw : w.length = 2 * p) {i : Fin p} {j : ℕ}
    (hji : j ≤ p + i.1)
    (hadj : G.Adj (w[i.1]'(by omega)) (w[j]'(by omega))) :
    ∃ k < 2 * p,
      compatCount G (uWord G w p i.1 j k) (w[j]'(by omega)) = 1 ∧
      compatCount G (uWord G w p i.1 j (k + 1)) (w[j]'(by omega)) = 0 ∧
      ∃ (l : Fin p) (z : V),
        (∀ h : Fin p, h ≠ l → uWord G w p i.1 j k h = uWord G w p i.1 j (k + 1) h) ∧
        uWord G w p i.1 j k l = some z ∧
        G.Adj z (w[j]'(by omega)) ∧
        uWord G w p i.1 j (k + 1) l = none ∧
        (∀ h : Fin p,
          uWord G w p i.1 j (k + 1) h = some (w[h.1]'(by omega)) ∨
            uWord G w p i.1 j (k + 1) h = none) := by
  obtain ⟨k, hk, hk1, hk0, l, z, _, hne, hkl, hadjz, hk1l, hentries⟩ :=
    exists_bridge_step_from G hw (Nat.zero_le i.1) hji hadj
  rw [compatCountFrom_zero] at hk1 hk0
  exact ⟨k, hk, hk1, hk0, l, z, hne, hkl, hadjz, hk1l, hentries⟩

end BridgeAndCorollary1

section Theorem4FCFM

variable {V : Type*}

private def countV {p : ℕ} (t : ℕ) (x : Fin p → Option V) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦ p - t ≤ i.1 ∧ (x i).isSome).card

private lemma countV_shift {p t : ℕ} (ht : t < p) (y' : Fin p → Option V) (tail : Option V) :
    countV (t + 1) (fun i : Fin p ↦ if h : i.1 + 1 < p then y' ⟨i.1 + 1, h⟩ else tail) =
      countV t y' + if tail.isSome then 1 else 0 := by
  set z : Fin p → Option V := fun i ↦ if h : i.1 + 1 < p then y' ⟨i.1 + 1, h⟩ else tail
  set Sz := Finset.univ.filter fun i : Fin p ↦ p - (t + 1) ≤ i.1 ∧ (z i).isSome
  set Sy := Finset.univ.filter fun i : Fin p ↦ p - t ≤ i.1 ∧ (y' i).isSome
  set last : Fin p := ⟨p - 1, by omega⟩
  have hcard_erase : (Sz.erase last).card = Sy.card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1 + 1, by
      have hne : i ≠ last := (Finset.mem_erase.mp hi).1
      have : i.1 ≠ p - 1 := fun h ↦ hne (Fin.ext h)
      omega⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
      have hlt : i.1 + 1 < p := by
        have : i.1 ≠ p - 1 := fun h ↦ hne (Fin.ext h)
        omega
      simp only [Sz, Finset.mem_filter, Finset.mem_univ, true_and, z, hlt, ↓reduceDIte] at hmem
      simp only [Sy, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, hmem.2⟩
    · intro i₁ _ i₂ _ heq
      ext
      have hv := congrArg Fin.val heq
      dsimp at hv
      omega
    · intro j hj
      simp only [Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj1 : 1 ≤ j.1 := by omega
      refine ⟨⟨j.1 - 1, by omega⟩, ?_, by ext; dsimp; omega⟩
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, ?_⟩
      · have hv := congrArg Fin.val heq; dsimp [last] at hv; omega
      · have hlt : (j.1 - 1) + 1 < p := by omega
        have hjeq : (⟨(j.1 - 1) + 1, hlt⟩ : Fin p) = j := by ext; dsimp; omega
        simp only [Sz, Finset.mem_filter, Finset.mem_univ, true_and, z, hlt, ↓reduceDIte, hjeq]
        exact ⟨by omega, hj.2⟩
  have hlast_mem : last ∈ Sz ↔ tail.isSome := by
    have hnot : ¬ (p - 1 + 1 < p) := by omega
    simp only [Sz, Finset.mem_filter, Finset.mem_univ, true_and, z, last, hnot, ↓reduceDIte]
    exact and_iff_right (by omega)
  change Sz.card = Sy.card + if tail.isSome then 1 else 0
  by_cases ht_some : tail.isSome
  · have hmem : last ∈ Sz := hlast_mem.mpr ht_some
    simp only [ht_some, ↓reduceIte]
    rw [← hcard_erase, Finset.card_erase_add_one hmem]
  · have hnmem : last ∉ Sz := mt hlast_mem.mp ht_some
    simp [ht_some, ← hcard_erase, Finset.erase_eq_of_notMem hnmem]

private lemma countV_wordStep_of_none (G : SimpleGraph V) [DecidableRel G.Adj] {p t : ℕ}
    (ht : t < p) (x : Fin p → Option V) (a : V) (hphi : fcfmWordPolicy G p x a = none) :
    countV (t + 1) (wordStep (fcfmWordPolicy G p) x a) = countV t x + 1 := by
  rw [wordStep_def]
  dsimp only
  rw [hphi]
  simpa using countV_shift ht x (some a)

private lemma countV_wordStep_of_some_lt (G : SimpleGraph V) [DecidableRel G.Adj] {p t : ℕ}
    (ht : t < p) (x : Fin p → Option V) (a : V) {idx : Fin p}
    (hphi : fcfmWordPolicy G p x a = some idx) (hidx : idx.1 < p - t) :
    countV (t + 1) (wordStep (fcfmWordPolicy G p) x a) = countV t x := by
  rw [wordStep_def]
  dsimp only
  rw [hphi]
  rw [countV_shift ht (fun i ↦ if i = idx then none else x i) none]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, countV]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hge, hsome⟩
    have hne : i ≠ idx := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte] at hsome
    exact ⟨hge, hsome⟩
  · rintro ⟨hge, hsome⟩
    have hne : i ≠ idx := fun h ↦ by subst h; omega
    simp only [hne, ↓reduceIte]
    exact ⟨hge, hsome⟩

private lemma countV_wordStep_of_some_ge (G : SimpleGraph V) [DecidableRel G.Adj] {p t : ℕ}
    (ht : t < p) (x : Fin p → Option V) (a : V) {idx : Fin p}
    (hphi : fcfmWordPolicy G p x a = some idx) (hidx : p - t ≤ idx.1) :
    1 ≤ countV t x ∧ countV (t + 1) (wordStep (fcfmWordPolicy G p) x a) = countV t x - 1 := by
  obtain ⟨u, hxu, _⟩ := ((fcfmWordPolicy_eq_some_iff G x a idx).mp hphi).1
  set Sx := Finset.univ.filter fun i : Fin p ↦ p - t ≤ i.1 ∧ (x i).isSome
  have hmem : idx ∈ Sx := by
    simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and, hxu, Option.isSome_some]
    exact ⟨hidx, trivial⟩
  have h1 : 1 ≤ countV t x := Finset.one_le_card.mpr ⟨idx, hmem⟩
  refine ⟨h1, ?_⟩
  rw [wordStep_def]
  dsimp only
  rw [hphi]
  rw [countV_shift ht (fun i ↦ if i = idx then none else x i) none]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have hset : (Finset.univ.filter fun i : Fin p ↦
      p - t ≤ i.1 ∧ (if i = idx then (none : Option V) else x i).isSome) = Sx.erase idx := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Sx]
    by_cases hi : i = idx
    · subst hi; simp
    · simp [hi]
  change (Finset.univ.filter fun i : Fin p ↦
      p - t ≤ i.1 ∧ (if i = idx then (none : Option V) else x i).isSome).card = Sx.card - 1
  rw [hset, Finset.card_erase_of_mem hmem]

private lemma phase1_invariant (G : SimpleGraph V) [DecidableRel G.Adj] {p tStar : ℕ}
    {w : List V} (hw : w.length = 2 * p) (htStar : tStar < p)
    (hmin : ∀ (t : ℕ) (_ : t < tStar) (m : Fin p), t ≤ m.1 →
      ¬ G.Adj (w[m.1]'(by omega)) (w[p + t]'(by omega)))
    {d e : Fin p → Option V} {l : Fin p} (hl : tStar ≤ l.1)
    (hne : ∀ h : Fin p, h ≠ l → d h = e h)
    (hdl : d l = some (w[l.1]'(by omega))) (hel : e l = none) :
    ∀ (t : ℕ) (_ : t ≤ tStar),
      let dt := wordEval (fcfmWordPolicy G p) d ((w.drop p).take t)
      let et := wordEval (fcfmWordPolicy G p) e ((w.drop p).take t)
      (∀ h : Fin p, h.1 ≠ l.1 - t → dt h = et h) ∧
      dt ⟨l.1 - t, by omega⟩ = some (w[l.1]'(by omega)) ∧
      et ⟨l.1 - t, by omega⟩ = none ∧
      (∀ (h : Fin p) (hh : h.1 + t < p), et h = e ⟨h.1 + t, hh⟩ ∨ et h = none) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨fun h hh ↦ hne h (fun heq ↦ hh (by rw [heq]; omega)), ?_, ?_, ?_⟩
    · simpa using hdl
    · simpa using hel
    · intro h _; left; simp
  | succ t ih =>
    obtain ⟨ih_eq, ih_dl, ih_el, ih_e⟩ := ih (by omega)
    have ht_lt : t < (w.drop p).length := by simp [hw]; omega
    have htake : (w.drop p).take (t + 1) = (w.drop p).take t ++ [(w.drop p)[t]] :=
      List.take_succ_eq_append_getElem ht_lt
    have hv_eq : (w.drop p)[t] = w[p + t]'(by omega) := by simp
    set dt := wordEval (fcfmWordPolicy G p) d ((w.drop p).take t)
    set et := wordEval (fcfmWordPolicy G p) e ((w.drop p).take t)
    set a := w[p + t]'(by omega)
    have hstep_d : wordEval (fcfmWordPolicy G p) d ((w.drop p).take (t + 1)) =
        wordStep (fcfmWordPolicy G p) dt a := by
      rw [htake, wordEval_append, wordEval_cons, wordEval_nil, hv_eq]
    have hstep_e : wordEval (fcfmWordPolicy G p) e ((w.drop p).take (t + 1)) =
        wordStep (fcfmWordPolicy G p) et a := by
      rw [htake, wordEval_append, wordEval_cons, wordEval_nil, hv_eq]
    rw [hstep_d, hstep_e]
    have hnoadj : ¬ G.Adj (w[l.1]'(by omega)) a := hmin t (by omega) l (by omega)
    have hview : CompatibleViewEq G a dt et := by
      rw [compatibleViewEq_def]
      intro h hh
      by_cases hhl : h.1 = l.1 - t
      · exfalso
        have hheq : h = ⟨l.1 - t, by omega⟩ := Fin.ext hhl
        rw [hheq] at hh
        rcases hh with ⟨u, hdu, hadju⟩ | ⟨u, heu, _⟩
        · rw [ih_dl, Option.some.injEq] at hdu
          subst hdu
          exact hnoadj hadju
        · rw [ih_el] at heu
          cases heu
      · exact ih_eq h hhl
    have hphi_eq : fcfmWordPolicy G p dt a = fcfmWordPolicy G p et a := by
      have hc := isCompatibleOnlyPolicy_fcfm G p
      rw [isCompatibleOnlyPolicy_def] at hc
      exact hc dt et a hview
    have hphi_ne : fcfmWordPolicy G p dt a ≠ some ⟨l.1 - t, by omega⟩ := by
      rw [hphi_eq]
      intro hsome
      obtain ⟨u, heu, _⟩ := ((fcfmWordPolicy_eq_some_iff G et a _).mp hsome).1
      rw [ih_el] at heu
      cases heu
    have hshift_lt : l.1 - (t + 1) + 1 < p := by omega
    have hshift_eq : (⟨l.1 - (t + 1) + 1, hshift_lt⟩ : Fin p) = ⟨l.1 - t, by omega⟩ := by
      ext; dsimp; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h hh
      rw [wordStep_def, wordStep_def]
      dsimp only
      rw [hphi_eq]
      split_ifs with hlt
      · have hne' : (⟨h.1 + 1, hlt⟩ : Fin p).1 ≠ l.1 - t := by dsimp; omega
        have heq_sub := ih_eq ⟨h.1 + 1, hlt⟩ hne'
        cases fcfmWordPolicy G p et a with
        | none => exact heq_sub
        | some idx =>
          by_cases hmi : (⟨h.1 + 1, hlt⟩ : Fin p) = idx <;> simp [hmi, heq_sub]
      · rfl
    · rw [wordStep_def]
      dsimp only
      simp only [hshift_lt, ↓reduceDIte, hshift_eq]
      cases hphi : fcfmWordPolicy G p dt a with
      | none => exact ih_dl
      | some idx =>
        have hne_idx : (⟨l.1 - t, by omega⟩ : Fin p) ≠ idx := fun heq ↦
          hphi_ne (by rw [hphi, heq])
        simp [hne_idx, ih_dl]
    · rw [wordStep_def]
      dsimp only
      simp only [hshift_lt, ↓reduceDIte, hshift_eq]
      cases hphi : fcfmWordPolicy G p et a with
      | none => exact ih_el
      | some idx =>
        by_cases hmi : (⟨l.1 - t, by omega⟩ : Fin p) = idx <;> simp [hmi, ih_el]
    · intro h hh
      have hlt : h.1 + 1 < p := by omega
      have hsub := ih_e ⟨h.1 + 1, hlt⟩ (by dsimp; omega)
      have hidx_eq : (⟨(⟨h.1 + 1, hlt⟩ : Fin p).1 + t, by dsimp; omega⟩ : Fin p) =
          ⟨h.1 + (t + 1), hh⟩ := by
        ext; dsimp; omega
      rw [hidx_eq] at hsub
      rw [wordStep_def]
      dsimp only
      simp only [hlt, ↓reduceDIte]
      cases fcfmWordPolicy G p et a with
      | none => exact hsub
      | some idx =>
        by_cases hmi : (⟨h.1 + 1, hlt⟩ : Fin p) = idx
        · right; simp [hmi]
        · simpa [hmi] using hsub

private lemma phase2_step (G : SimpleGraph V) [DecidableRel G.Adj] {p t : ℕ} (ht : t < p)
    {x y : Fin p → Option V}
    (hagree : ∀ i : Fin p, i.1 < p - t → x i = y i)
    (hpar : (countV t x + countV t y) % 2 = 1) (a : V) :
    (∀ i : Fin p, i.1 < p - (t + 1) →
      wordStep (fcfmWordPolicy G p) x a i = wordStep (fcfmWordPolicy G p) y a i) ∧
    (countV (t + 1) (wordStep (fcfmWordPolicy G p) x a) +
      countV (t + 1) (wordStep (fcfmWordPolicy G p) y a)) % 2 = 1 := by
  by_cases hex : ∃ i : Fin p, i.1 < p - t ∧ ∃ u : V, x i = some u ∧ G.Adj u a
  · have hx_some : ∃ idx : Fin p, fcfmWordPolicy G p x a = some idx ∧ idx.1 < p - t := by
      cases hphi : fcfmWordPolicy G p x a with
      | none =>
        exfalso
        obtain ⟨i, _, u, hxi, hadj⟩ := hex
        exact (fcfmWordPolicy_eq_none_iff G x a).mp hphi i u hxi hadj
      | some idx =>
        refine ⟨idx, rfl, ?_⟩
        obtain ⟨i, hi, u, hxi, hadj⟩ := hex
        by_contra hge
        push Not at hge
        have hil : i.1 < idx.1 := by omega
        exact ((fcfmWordPolicy_eq_some_iff G x a idx).mp hphi).2 i hil u hxi hadj
    obtain ⟨idx, hxphi, hidx_lt⟩ := hx_some
    have hyphi : fcfmWordPolicy G p y a = some idx := by
      rw [fcfmWordPolicy_eq_some_iff]
      obtain ⟨⟨u, hxu, hadj⟩, hmin⟩ := (fcfmWordPolicy_eq_some_iff G x a idx).mp hxphi
      refine ⟨⟨u, by rw [← hagree idx hidx_lt]; exact hxu, hadj⟩, fun j hj w hyj ↦ ?_⟩
      rw [← hagree j (by omega)] at hyj
      exact hmin j hj w hyj
    constructor
    · intro i hi
      have hlt : i.1 + 1 < p := by omega
      rw [wordStep_def, wordStep_def]
      dsimp only
      rw [hxphi, hyphi]
      simp only [hlt, ↓reduceDIte]
      by_cases hmi : (⟨i.1 + 1, hlt⟩ : Fin p) = idx
      · simp [hmi]
      · simp only [hmi, ↓reduceIte]
        exact hagree ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
    · rw [countV_wordStep_of_some_lt G ht x a hxphi hidx_lt,
        countV_wordStep_of_some_lt G ht y a hyphi hidx_lt]
      exact hpar
  · push Not at hex
    have hno_x : ∀ i : Fin p, i.1 < p - t → ∀ u : V, x i = some u → ¬ G.Adj u a :=
      fun i hi u hxi ↦ hex i hi u hxi
    have hno_y : ∀ i : Fin p, i.1 < p - t → ∀ u : V, y i = some u → ¬ G.Adj u a := by
      intro i hi u hyi
      rw [← hagree i hi] at hyi
      exact hno_x i hi u hyi
    have hagree' : ∀ i : Fin p, i.1 < p - (t + 1) →
        wordStep (fcfmWordPolicy G p) x a i = wordStep (fcfmWordPolicy G p) y a i := by
      intro i hi
      have hlt : i.1 + 1 < p := by omega
      have hstep_eq : ∀ z : Fin p → Option V,
          (∀ j : Fin p, j.1 < p - t → ∀ u : V, z j = some u → ¬ G.Adj u a) →
          wordStep (fcfmWordPolicy G p) z a i = z ⟨i.1 + 1, hlt⟩ := by
        intro z hnoz
        rw [wordStep_def]
        dsimp only
        simp only [hlt, ↓reduceDIte]
        cases hphi : fcfmWordPolicy G p z a with
        | none => rfl
        | some idx =>
          have hge : p - t ≤ idx.1 := by
            by_contra hlt'
            push Not at hlt'
            obtain ⟨u, hzu, hadj⟩ := ((fcfmWordPolicy_eq_some_iff G z a idx).mp hphi).1
            exact hnoz idx hlt' u hzu hadj
          have hne : (⟨i.1 + 1, hlt⟩ : Fin p) ≠ idx := fun heq ↦ by
            have hv := congrArg Fin.val heq; dsimp at hv; omega
          simp [hne]
      rw [hstep_eq x hno_x, hstep_eq y hno_y]
      exact hagree ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
    have hflip : ∀ z : Fin p → Option V,
        (∀ j : Fin p, j.1 < p - t → ∀ u : V, z j = some u → ¬ G.Adj u a) →
        countV (t + 1) (wordStep (fcfmWordPolicy G p) z a) % 2 = (countV t z + 1) % 2 := by
      intro z hnoz
      cases hphi : fcfmWordPolicy G p z a with
      | none =>
        rw [countV_wordStep_of_none G ht z a hphi]
      | some idx =>
        have hge : p - t ≤ idx.1 := by
          by_contra hlt'
          push Not at hlt'
          obtain ⟨u, hzu, hadj⟩ := ((fcfmWordPolicy_eq_some_iff G z a idx).mp hphi).1
          exact hnoz idx hlt' u hzu hadj
        obtain ⟨h1, hsub⟩ := countV_wordStep_of_some_ge G ht z a hphi hge
        omega
    refine ⟨hagree', ?_⟩
    have hfx := hflip x hno_x
    have hfy := hflip y hno_y
    omega

/-- **Theorem 4 (`thm:fcfm`)**: under `FCFM`, a word `w` of length `2 * p` is synchronizing if
and only if it is strongly synchronizing. -/
theorem thm_fcfm (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    {w : List V} (hw : w.length = 2 * p) :
    IsStronglySynchronizing G p w ↔ IsSynchronizingWord (fcfmWordPolicy G p) w := by
  constructor
  · exact thm_sufficient (isCompatibleOnlyPolicy_fcfm G p)
  · intro hsync
    by_contra hns
    have hex : ∃ t : ℕ, ∃ (ht : t < p),
        ∃ i : Fin p, t ≤ i.1 ∧ G.Adj (w[i.1]'(by omega)) (w[p + t]'(by omega)) := by
      by_contra hall
      push Not at hall
      apply hns
      rw [isStronglySynchronizing_iff]
      refine ⟨hw, fun i j hi hj ↦ ?_⟩
      exact hall j.1 (by omega) i (by omega)
    classical
    set tStar := Nat.find hex
    obtain ⟨htStar, iStar, hiStar_ge, hadjStar⟩ := Nat.find_spec hex
    change tStar < p at htStar
    change tStar ≤ iStar.1 at hiStar_ge
    change G.Adj (w[iStar.1]'(by omega)) (w[p + tStar]'(by omega)) at hadjStar
    have hmin : ∀ (t : ℕ) (_ : t < tStar) (m : Fin p), t ≤ m.1 →
        ¬ G.Adj (w[m.1]'(by omega)) (w[p + t]'(by omega)) := by
      intro t ht m hm
      have hnot := Nat.find_min hex ht
      push Not at hnot
      exact hnot (by omega) m hm
    set jStar := p + tStar
    have hjStar_lt : jStar < w.length := by omega
    obtain ⟨kStar, _, _, hk0, l, z, hl_ge, hne, hdl_z, hadj_z, hel, _⟩ :=
      exists_bridge_step_from G hw hiStar_ge (j := jStar) (by omega) hadjStar
    set d := uWord G w p iStar.1 jStar kStar
    set e := uWord G w p iStar.1 jStar (kStar + 1)
    have hdl : d l = some (w[l.1]'(by omega)) := by
      rcases wordEval_entries_of_length_eq (fcfmWordPolicy G p)
          (bridgeBuffer w p iStar.1 jStar kStar) w (by omega) l with hsome | hnone
      · exact hsome
      · change d l = none at hnone
        rw [hdl_z] at hnone; cases hnone
    have hadj_l : G.Adj (w[l.1]'(by omega)) (w[jStar]'hjStar_lt) := by
      rw [hdl, Option.some.injEq] at hdl_z
      simpa [hdl_z] using hadj_z
    obtain ⟨h1_eq, h1_dl, h1_el, h1_e⟩ :=
      phase1_invariant G hw htStar hmin hl_ge hne hdl hel tStar le_rfl
    set dT := wordEval (fcfmWordPolicy G p) d ((w.drop p).take tStar)
    set eT := wordEval (fcfmWordPolicy G p) e ((w.drop p).take tStar)
    set aStar := w[jStar]'hjStar_lt
    have hno_u_eT : ∀ h : Fin p, h.1 < p - tStar → ∀ c : V, eT h = some c → ¬ G.Adj c aStar := by
      intro h hh c hc hadjc
      rcases h1_e h (by omega) with he_eq | he_none
      · rw [he_eq] at hc
        have hmem : (⟨h.1 + tStar, by omega⟩ : Fin p) ∈ Finset.univ.filter (fun m : Fin p ↦
            tStar ≤ m.1 ∧
              (match e m with | some u => decide (G.Adj u aStar) | none => false) = true) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc, decide_eq_true_eq]
          exact ⟨by omega, hadjc⟩
        have hpos : 0 < compatCountFrom G tStar e aStar := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      · rw [he_none] at hc; cases hc
    set mStar : Fin p := ⟨l.1 - tStar, by omega⟩
    have hmStar_lt : mStar.1 < p - tStar := by dsimp [mStar]; omega
    have hphi_dT : fcfmWordPolicy G p dT aStar = some mStar := by
      rw [fcfmWordPolicy_eq_some_iff]
      refine ⟨⟨w[l.1]'(by omega), h1_dl, hadj_l⟩, fun h hh c hc ↦ ?_⟩
      have hne_m : h.1 ≠ l.1 - tStar := by dsimp [mStar] at hh; omega
      rw [h1_eq h hne_m] at hc
      exact hno_u_eT h (by omega) c hc
    have hcount_eq : countV tStar dT = countV tStar eT := by
      simp only [countV]
      congr 1
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hge, hs⟩
        have hne_m : h.1 ≠ l.1 - tStar := by omega
        rw [← h1_eq h hne_m]
        exact ⟨hge, hs⟩
      · rintro ⟨hge, hs⟩
        have hne_m : h.1 ≠ l.1 - tStar := by omega
        rw [h1_eq h hne_m]
        exact ⟨hge, hs⟩
    have hstep_agree : ∀ h : Fin p, h.1 < p - (tStar + 1) →
        wordStep (fcfmWordPolicy G p) dT aStar h = wordStep (fcfmWordPolicy G p) eT aStar h := by
      intro h hh
      have hlt : h.1 + 1 < p := by omega
      have hd_val : wordStep (fcfmWordPolicy G p) dT aStar h = eT ⟨h.1 + 1, hlt⟩ := by
        rw [wordStep_def]
        dsimp only
        rw [hphi_dT]
        simp only [hlt, ↓reduceDIte]
        by_cases hm : (⟨h.1 + 1, hlt⟩ : Fin p) = mStar
        · simp [hm, h1_el]
        · have hne_m : h.1 + 1 ≠ l.1 - tStar := fun heq ↦ hm (Fin.ext heq)
          simp [hm, h1_eq ⟨h.1 + 1, hlt⟩ hne_m]
      have he_val : wordStep (fcfmWordPolicy G p) eT aStar h = eT ⟨h.1 + 1, hlt⟩ := by
        rw [wordStep_def]
        dsimp only
        simp only [hlt, ↓reduceDIte]
        cases hphi : fcfmWordPolicy G p eT aStar with
        | none => rfl
        | some idx =>
          have hge : p - tStar ≤ idx.1 := by
            by_contra hlt'
            push Not at hlt'
            obtain ⟨u, heu, hadju⟩ := ((fcfmWordPolicy_eq_some_iff G eT aStar idx).mp hphi).1
            exact hno_u_eT idx hlt' u heu hadju
          have hne_idx : (⟨h.1 + 1, hlt⟩ : Fin p) ≠ idx := fun heq ↦ by
            have hv := congrArg Fin.val heq; dsimp at hv; omega
          simp [hne_idx]
      rw [hd_val, he_val]
    have hstep_par : (countV (tStar + 1) (wordStep (fcfmWordPolicy G p) dT aStar) +
        countV (tStar + 1) (wordStep (fcfmWordPolicy G p) eT aStar)) % 2 = 1 := by
      rw [countV_wordStep_of_some_lt G htStar dT aStar hphi_dT hmStar_lt, hcount_eq]
      cases hphi : fcfmWordPolicy G p eT aStar with
      | none =>
        rw [countV_wordStep_of_none G htStar eT aStar hphi]
        omega
      | some idx =>
        have hge : p - tStar ≤ idx.1 := by
          by_contra hlt'
          push Not at hlt'
          obtain ⟨u, heu, hadju⟩ := ((fcfmWordPolicy_eq_some_iff G eT aStar idx).mp hphi).1
          exact hno_u_eT idx hlt' u heu hadju
        obtain ⟨h1, hsub⟩ := countV_wordStep_of_some_ge G htStar eT aStar hphi hge
        omega
    have hphase2 : ∀ s : ℕ, tStar + 1 + s ≤ p →
        (∀ h : Fin p, h.1 < p - (tStar + 1 + s) →
          wordEval (fcfmWordPolicy G p) d ((w.drop p).take (tStar + 1 + s)) h =
            wordEval (fcfmWordPolicy G p) e ((w.drop p).take (tStar + 1 + s)) h) ∧
        (countV (tStar + 1 + s)
            (wordEval (fcfmWordPolicy G p) d ((w.drop p).take (tStar + 1 + s))) +
          countV (tStar + 1 + s)
            (wordEval (fcfmWordPolicy G p) e ((w.drop p).take (tStar + 1 + s)))) % 2 = 1 := by
      intro s
      induction s with
      | zero =>
        intro _
        have ht_lt : tStar < (w.drop p).length := by simp [hw]; omega
        have htake : (w.drop p).take (tStar + 1) =
            (w.drop p).take tStar ++ [(w.drop p)[tStar]] :=
          List.take_succ_eq_append_getElem ht_lt
        have hv_eq : (w.drop p)[tStar] = aStar := by simp [aStar, jStar]
        have hd1 : wordEval (fcfmWordPolicy G p) d ((w.drop p).take (tStar + 1)) =
            wordStep (fcfmWordPolicy G p) dT aStar := by
          rw [htake, wordEval_append, wordEval_cons, wordEval_nil, hv_eq]
        have he1 : wordEval (fcfmWordPolicy G p) e ((w.drop p).take (tStar + 1)) =
            wordStep (fcfmWordPolicy G p) eT aStar := by
          rw [htake, wordEval_append, wordEval_cons, wordEval_nil, hv_eq]
        simpa [hd1, he1] using ⟨hstep_agree, hstep_par⟩
      | succ s ih =>
        intro hs_le
        obtain ⟨ih_ag, ih_p⟩ := ih (by omega)
        set t := tStar + 1 + s
        have ht_lt : t < (w.drop p).length := by simp [hw]; omega
        have htake : (w.drop p).take (t + 1) = (w.drop p).take t ++ [(w.drop p)[t]] :=
          List.take_succ_eq_append_getElem ht_lt
        have htsucc : tStar + 1 + (s + 1) = t + 1 := by omega
        rw [htsucc, htake, wordEval_append, wordEval_append, wordEval_cons, wordEval_cons,
          wordEval_nil, wordEval_nil]
        exact phase2_step G (by omega) ih_ag ih_p ((w.drop p)[t])
    have hp_eq : tStar + 1 + (p - (tStar + 1)) = p := by omega
    have hfinal := (hphase2 (p - (tStar + 1)) (by omega)).2
    rw [hp_eq] at hfinal
    have hdrop_take : (w.drop p).take p = w.drop p :=
      List.take_of_length_le (by simp [hw]; omega)
    rw [hdrop_take] at hfinal
    rw [isSynchronizingWord_iff] at hsync
    obtain ⟨z_sync, hz_sync⟩ := hsync
    have heq_w : wordEval (fcfmWordPolicy G p) d (w.drop p) =
        wordEval (fcfmWordPolicy G p) e (w.drop p) := by
      have hd_w : wordEval (fcfmWordPolicy G p) d (w.drop p) =
          wordEval (fcfmWordPolicy G p) (bridgeBuffer w p iStar.1 jStar kStar) w := by
        dsimp only [d]
        rw [uWord_def, ← wordEval_append, List.take_append_drop]
      have he_w : wordEval (fcfmWordPolicy G p) e (w.drop p) =
          wordEval (fcfmWordPolicy G p) (bridgeBuffer w p iStar.1 jStar (kStar + 1)) w := by
        dsimp only [e]
        rw [uWord_def, ← wordEval_append, List.take_append_drop]
      rw [hd_w, he_w, hz_sync, hz_sync]
    rw [heq_w] at hfinal
    omega

end Theorem4FCFM

end Papers.arxiv_2202_09341
