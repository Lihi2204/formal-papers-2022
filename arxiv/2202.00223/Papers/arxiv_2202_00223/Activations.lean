module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00223.Model

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Left-to-Right and Right-to-Left Activation Sequences

This module formalizes Subsection 4.1 of `arXiv:2202.00223v2`
(`arXiv:2202.00223`) under standard Lean axioms: the coordinating and anticoordinating
left-to-right and right-to-left activation operators $\overleftarrow{\mathbf{c}},
\overrightarrow{\mathbf{c}}, \overleftarrow{\mathbf{a}}, \overrightarrow{\mathbf{a}},
\overrightarrow{\mathbf{a}}^i$, their prefix $\mathtt{A}$-player counts $\overleftarrow{A}^i$ and
$\overrightarrow{A}^i$, structural properties of $\overleftarrow{\mathbf{c}}$ and
$\overrightarrow{\mathbf{c}}$, Lemmas 1 and 2, and explicit
asynchronous trajectory realizations (`IsTrajectory`) for each activation sequence.

## Main declarations

* `Papers.arxiv_2202_00223.coordRTL`, `Papers.arxiv_2202_00223.coordLTR`:
  $\overleftarrow{\mathbf{c}}$ and $\overrightarrow{\mathbf{c}}$.
* `Papers.arxiv_2202_00223.antiRTL`, `Papers.arxiv_2202_00223.antiRTLCount`:
  $\overleftarrow{\mathbf{a}}$ and $\overleftarrow{A}^i$.
* `Papers.arxiv_2202_00223.antiLTRFrom`, `Papers.arxiv_2202_00223.antiLTR`,
  `Papers.arxiv_2202_00223.antiLTRCount`: $\overrightarrow{\mathbf{a}}^i$,
  $\overrightarrow{\mathbf{a}}$, and $\overrightarrow{A}^i$.
* `Papers.arxiv_2202_00223.lem01`, `Papers.arxiv_2202_00223.lem02`:
  Lemmas  and .
* `Papers.arxiv_2202_00223.exists_isTrajectory_coordRTL`,
  `Papers.arxiv_2202_00223.exists_isTrajectory_coordLTR`,
  `Papers.arxiv_2202_00223.exists_isTrajectory_antiRTL`,
  `Papers.arxiv_2202_00223.exists_isTrajectory_antiLTR`,
  `Papers.arxiv_2202_00223.exists_isTrajectory_antiLTRFrom`: asynchronous trajectory
  realizations of all five Subsection 4.1 activation operators.
-/

@[expose] public section

namespace Papers.arxiv_2202_00223

section Activations

variable {P : Population}

/-- Update all `n_i` agents of anticoordinator type `i` (first `.A`-players `x_i` times, then
`.B`-players `n_i - x_i` times). -/
noncomputable def updateAllAnti (i : Fin P.b) (x : State P) : State P :=
  let s1 := Nat.rec (motive := fun _ ↦ State P) x (fun _ cur ↦
    if hA : 0 < cur.xAnti i then
      if Activation.nextStrategy cur ⟨.anti i, .A⟩ = .B then cur.subAnti i hA else cur
    else cur) (x.xAnti i)
  Nat.rec (motive := fun _ ↦ State P) s1 (fun _ cur ↦
    if hB : cur.xAnti i < P.nAnti i then
      if Activation.nextStrategy cur ⟨.anti i, .B⟩ = .A then cur.addAnti i hB else cur
    else cur) (P.nAnti i - x.xAnti i)

/-- Update all `n'_j` agents of coordinator type `j` (first `.A`-players `x'_j` times, then
`.B`-players `n'_j - x'_j` times). -/
noncomputable def updateAllCoord (j : Fin P.b') (x : State P) : State P :=
  let s1 := Nat.rec (motive := fun _ ↦ State P) x (fun _ cur ↦
    if hA : 0 < cur.xCoord j then
      if Activation.nextStrategy cur ⟨.coord j, .A⟩ = .B then cur.subCoord j hA else cur
    else cur) (x.xCoord j)
  Nat.rec (motive := fun _ ↦ State P) s1 (fun _ cur ↦
    if hB : cur.xCoord j < P.nCoord j then
      if Activation.nextStrategy cur ⟨.coord j, .B⟩ = .A then cur.addCoord j hB else cur
    else cur) (P.nCoord j - x.xCoord j)

private noncomputable abbrev iterS (x : State P) (f : State P → State P) (k : ℕ) : State P :=
  Nat.rec (motive := fun _ ↦ State P) x (fun _ ↦ f) k

private noncomputable def decStep (get : State P → ℕ) (dec : ∀ s, 0 < get s → State P)
    (cond : State P → Prop) [DecidablePred cond] (s : State P) : State P :=
  if h : 0 < get s then if cond s then dec s h else s else s

private noncomputable def incStep (get : State P → ℕ) (cap : ℕ)
    (inc : ∀ s, get s < cap → State P) (cond : State P → Prop) [DecidablePred cond]
    (s : State P) : State P :=
  if h : get s < cap then if cond s then inc s h else s else s

private lemma iterS_const {x : State P} {f : State P → State P} (hf : f x = x) (k : ℕ) :
    iterS x f k = x := by
  induction k with | zero => rfl | succ k ih => change f (iterS x f k) = x; rw [ih, hf]

private lemma iterS_congr (x : State P) {f g : State P → State P} (h : ∀ s, f s = g s) (k : ℕ) :
    iterS x f k = iterS x g k := by
  induction k with | zero => rfl | succ k ih => change f (iterS x f k) = g _; rw [ih, h]

private lemma decStep_congr {get : State P → ℕ} {dec : ∀ s, 0 < get s → State P}
    {c₁ : ∀ s, 0 < get s → Prop} {c₂ : State P → Prop}
    [∀ s h, Decidable (c₁ s h)] [DecidablePred c₂] (hc : ∀ s h, c₁ s h ↔ c₂ s) (s : State P) :
    (if h : 0 < get s then if c₁ s h then dec s h else s else s) = decStep get dec c₂ s := by
  unfold decStep; by_cases h : 0 < get s
  · by_cases h2 : c₂ s <;> simp [h, h2, (hc s h).mpr, mt (hc s h).mp]
  · simp [h]

private lemma incStep_congr {get : State P → ℕ} {cap : ℕ} {inc : ∀ s, get s < cap → State P}
    {c₁ : ∀ s, get s < cap → Prop} {c₂ : State P → Prop}
    [∀ s h, Decidable (c₁ s h)] [DecidablePred c₂] (hc : ∀ s h, c₁ s h ↔ c₂ s) (s : State P) :
    (if h : get s < cap then if c₁ s h then inc s h else s else s) =
      incStep get cap inc c₂ s := by
  unfold incStep; by_cases h : get s < cap
  · by_cases h2 : c₂ s <;> simp [h, h2, (hc s h).mpr, mt (hc s h).mp]
  · simp [h]

private lemma decStep_inv (get : State P → ℕ) (dec : ∀ s, 0 < get s → State P)
    (cond : State P → Prop) [DecidablePred cond] (Q : State P → Prop) (x : State P)
    (hstep : ∀ s (h : 0 < get s), Q s →
      Q (dec s h) ∧ get (dec s h) + 1 = get s ∧ (dec s h).numA + 1 = s.numA)
    (hx : Q x) (k : ℕ) : let s := iterS x (decStep get dec cond) k
    Q s ∧ get s ≤ get x ∧ s.numA + get x = x.numA + get s := by
  induction k with | zero => exact ⟨hx, le_rfl, rfl⟩ | succ k ih =>
    rcases ih with ⟨hq, hle, hsum⟩; set s := iterS x (decStep get dec cond) k
    rw [show iterS x (decStep get dec cond) (k + 1) = decStep get dec cond s from rfl]
    by_cases h : 0 < get s <;> by_cases hc : cond s <;>
      simp only [decStep, h, hc, ↓reduceDIte, ↓reduceIte]
    · obtain ⟨hq', _, _⟩ := hstep s h hq; exact ⟨hq', by omega, by omega⟩
    all_goals exact ⟨hq, hle, hsum⟩

private lemma incStep_inv (get : State P → ℕ) (cap : ℕ) (inc : ∀ s, get s < cap → State P)
    (cond : State P → Prop) [DecidablePred cond] (Q : State P → Prop) (y : State P)
    (hstep : ∀ s (h : get s < cap), Q s →
      Q (inc s h) ∧ get (inc s h) = get s + 1 ∧ (inc s h).numA = s.numA + 1)
    (hy : Q y) (k : ℕ) : let t := iterS y (incStep get cap inc cond) k
    Q t ∧ get y ≤ get t ∧ t.numA + get y = y.numA + get t := by
  induction k with | zero => exact ⟨hy, le_rfl, rfl⟩ | succ k ih =>
    rcases ih with ⟨hq, hle, hsum⟩; set t := iterS y (incStep get cap inc cond) k
    rw [show iterS y (incStep get cap inc cond) (k + 1) = incStep get cap inc cond t from rfl]
    by_cases h : get t < cap <;> by_cases hc : cond t <;>
      simp only [incStep, h, hc, ↓reduceDIte, ↓reduceIte]
    · obtain ⟨hq', _, _⟩ := hstep t h hq; exact ⟨hq', by omega, by omega⟩
    all_goals exact ⟨hq, hle, hsum⟩

private lemma decStep_prog (get : State P → ℕ) (dec : ∀ s, 0 < get s → State P)
    (cond : State P → Prop) [DecidablePred cond] (x : State P)
    (hstep : ∀ s (h : 0 < get s), get (dec s h) + 1 = get s ∧ (dec s h).numA + 1 = s.numA)
    (hcond : ∀ s, s.numA ≤ x.numA → cond s) (k : ℕ) (hk : k ≤ get x) :
    get (iterS x (decStep get dec cond) k) = get x - k := by
  induction k with | zero => rfl | succ k ih =>
    set s := iterS x (decStep get dec cond) k
    have hinv := decStep_inv get dec cond (fun _ ↦ True) x (fun s h _ ↦ ⟨trivial, hstep s h⟩)
      trivial k
    have hpos : 0 < get s := by have := ih (Nat.le_of_succ_le hk); dsimp [s] at this ⊢; omega
    have hc := hcond s (by dsimp [s] at hinv ⊢; omega)
    rw [show iterS x (decStep get dec cond) (k + 1) = decStep get dec cond s from rfl]
    simp only [decStep, hpos, ↓reduceDIte, hc, ↓reduceIte]; have := (hstep s hpos).1; omega

private lemma incStep_prog (get : State P → ℕ) (cap : ℕ) (inc : ∀ s, get s < cap → State P)
    (cond : State P → Prop) [DecidablePred cond] (y : State P)
    (hstep : ∀ s (h : get s < cap), get (inc s h) = get s + 1 ∧ (inc s h).numA = s.numA + 1)
    (hcond : ∀ s, y.numA ≤ s.numA → cond s) (k : ℕ) (hk : k ≤ cap - get y) :
    get (iterS y (incStep get cap inc cond) k) = get y + k := by
  induction k with | zero => rfl | succ k ih =>
    set t := iterS y (incStep get cap inc cond) k
    have hinv := incStep_inv get cap inc cond (fun _ ↦ True) y (fun s h _ ↦ ⟨trivial, hstep s h⟩)
      trivial k
    have hlt : get t < cap := by have := ih (Nat.le_of_succ_le hk); dsimp [t] at this ⊢; omega
    have hc := hcond t (by dsimp [t] at hinv ⊢; omega)
    rw [show iterS y (incStep get cap inc cond) (k + 1) = incStep get cap inc cond t from rfl]
    simp only [incStep, hlt, ↓reduceDIte, hc, ↓reduceIte]; have := (hstep t hlt).1; omega

private lemma xAnti_le_numA (x : State P) (i : Fin P.b) : x.xAnti i ≤ x.numA :=
  x.numA_def ▸ Nat.le_add_right_of_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp))

private lemma xCoord_le_numA (x : State P) (j : Fin P.b') : x.xCoord j ≤ x.numA :=
  x.numA_def ▸ Nat.le_add_left_of_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp))

private noncomputable def subAntiStep (i : Fin P.b) : State P → State P :=
  decStep (fun s ↦ s.xAnti i) (fun s h ↦ s.subAnti i h) (fun s ↦ P.tauAnti i + 1 < (s.numA : ℝ))

private noncomputable def addAntiStep (i : Fin P.b) : State P → State P :=
  incStep (fun s ↦ s.xAnti i) (P.nAnti i) (fun s h ↦ s.addAnti i h)
    (fun s ↦ (s.numA : ℝ) ≤ P.tauAnti i)

private lemma updateAllAnti_eq_recs (i : Fin P.b) (x : State P) : updateAllAnti i x =
    iterS (iterS x (subAntiStep i) (x.xAnti i)) (addAntiStep i) (P.nAnti i - x.xAnti i) :=
  (congrArg (fun s ↦ iterS s _ (P.nAnti i - x.xAnti i))
    (iterS_congr x (decStep_congr fun s h ↦ ((lem_updateRule s).1 i h).2) (x.xAnti i))).trans
    (iterS_congr _ (incStep_congr fun s _ ↦ ((lem_updateRule s).2.1 i).2) _)

private lemma rec_subAnti_inv (i : Fin P.b) (x : State P) (k : ℕ) :
    let s := iterS x (subAntiStep i) k
    (s.xCoord = x.xCoord ∧ ∀ r ≠ i, s.xAnti r = x.xAnti r) ∧
      s.xAnti i ≤ x.xAnti i ∧ s.numA + x.xAnti i = x.numA + s.xAnti i :=
  decStep_inv _ _ _ (fun s ↦ s.xCoord = x.xCoord ∧ ∀ r ≠ i, s.xAnti r = x.xAnti r) x
    (fun s h ⟨hc, hr⟩ ↦ by have := xAnti_le_numA s i; exact ⟨⟨by simp [hc],
      fun r hri ↦ by simp [hri, hr r hri]⟩, by simp; omega, by simp [State.numA_subAnti]; omega⟩)
    ⟨rfl, fun _ _ ↦ rfl⟩ k

private lemma rec_addAnti_inv (i : Fin P.b) (y : State P) (k : ℕ) :
    let t := iterS y (addAntiStep i) k
    (t.xCoord = y.xCoord ∧ ∀ r ≠ i, t.xAnti r = y.xAnti r) ∧
      y.xAnti i ≤ t.xAnti i ∧ t.numA + y.xAnti i = y.numA + t.xAnti i :=
  incStep_inv _ _ _ _ (fun t ↦ t.xCoord = y.xCoord ∧ ∀ r ≠ i, t.xAnti r = y.xAnti r) y
    (fun t _ ⟨hc, hr⟩ ↦ ⟨⟨by simp [hc], fun r hri ↦ by simp [hri, hr r hri]⟩, by simp,
      by simp [State.numA_addAnti]⟩) ⟨rfl, fun _ _ ↦ rfl⟩ k

private lemma rec_subAnti_prog (i : Fin P.b) (x : State P) (h : P.tauAnti i + 1 < (x.numA : ℝ))
    (k : ℕ) : let s := iterS x (subAntiStep i) k
    ⌊P.tauAnti i⌋ + 1 ≤ (s.numA : ℤ) ∧
      (k ≤ x.xAnti i → s.xAnti i = x.xAnti i - k ∨ (s.numA : ℤ) = ⌊P.tauAnti i⌋ + 1) := by
  induction k with
  | zero =>
    have : (⌊P.tauAnti i⌋ : ℝ) + 1 ≤ P.tauAnti i + 1 := by linarith [Int.floor_le (P.tauAnti i)]
    have : ⌊P.tauAnti i⌋ + 1 < (x.numA : ℤ) := by exact_mod_cast lt_of_le_of_lt this h
    change ⌊P.tauAnti i⌋ + 1 ≤ (x.numA : ℤ) ∧ _; exact ⟨by omega, fun _ ↦ Or.inl rfl⟩
  | succ k ih =>
    rcases ih with ⟨hs_ge, hdisj⟩; set s := iterS x (subAntiStep i) k
    rw [show iterS x (subAntiStep i) (k + 1) = subAntiStep i s from rfl]
    by_cases hA : 0 < s.xAnti i
    · by_cases hlt : P.tauAnti i + 1 < (s.numA : ℝ)
      · simp only [subAntiStep, decStep, hA, ↓reduceDIte, hlt, ↓reduceIte, State.numA_subAnti]
        have : ((⌊P.tauAnti i⌋ + 1 : ℤ) : ℝ) ≤ P.tauAnti i + 1 := by
          push_cast; linarith [Int.floor_le (P.tauAnti i)]
        have : ⌊P.tauAnti i⌋ + 1 < (s.numA : ℤ) := by exact_mod_cast lt_of_le_of_lt this hlt
        exact ⟨by omega, fun hk ↦ (hdisj (Nat.le_of_succ_le hk)).elim
          (fun _ ↦ Or.inl (by simp [State.subAnti_xAnti_same]; omega)) fun _ ↦ by omega⟩
      · simp only [subAntiStep, decStep, hA, ↓reduceDIte, hlt, ↓reduceIte]
        have h1s : 1 ≤ s.numA := by have := xAnti_le_numA s i; omega
        have := Int.le_floor.mpr (by rw [Nat.cast_sub h1s, Nat.cast_one]; linarith [not_lt.mp hlt] :
          ((s.numA - 1 : ℕ) : ℝ) ≤ P.tauAnti i)
        exact ⟨hs_ge, fun _ ↦ Or.inr (by omega)⟩
    · simp only [subAntiStep, decStep, hA, ↓reduceDIte]
      exact ⟨hs_ge, fun hk ↦ Or.inr ((hdisj (Nat.le_of_succ_le hk)).elim (fun _ ↦ by omega) id)⟩

private lemma rec_addAnti_prog (i : Fin P.b) (y : State P) (h : (y.numA : ℝ) ≤ P.tauAnti i)
    (k : ℕ) : let t := iterS y (addAntiStep i) k
    (t.numA : ℤ) ≤ ⌊P.tauAnti i⌋ + 1 ∧ (k ≤ P.nAnti i - y.xAnti i →
      t.xAnti i = y.xAnti i + k ∨ (t.numA : ℤ) = ⌊P.tauAnti i⌋ + 1) := by
  induction k with
  | zero =>
    have := Int.le_floor.mpr h; change (y.numA : ℤ) ≤ ⌊P.tauAnti i⌋ + 1 ∧ _
    exact ⟨by omega, fun _ ↦ Or.inl rfl⟩
  | succ k ih =>
    rcases ih with ⟨ht_le, hdisj⟩; set t := iterS y (addAntiStep i) k
    rw [show iterS y (addAntiStep i) (k + 1) = addAntiStep i t from rfl]
    by_cases hB : t.xAnti i < P.nAnti i
    · by_cases hle_t : (t.numA : ℝ) ≤ P.tauAnti i
      · simp only [addAntiStep, incStep, hB, ↓reduceDIte, hle_t, ↓reduceIte, State.numA_addAnti]
        have := Int.le_floor.mpr hle_t
        exact ⟨by omega, fun hk ↦ (hdisj (Nat.le_of_succ_le hk)).elim
          (fun _ ↦ Or.inl (by simp [State.addAnti_xAnti_same]; omega)) fun _ ↦ by omega⟩
      · simp only [addAntiStep, incStep, hB, ↓reduceDIte, hle_t, ↓reduceIte]
        have := Int.floor_lt.mpr (not_le.mp hle_t); exact ⟨ht_le, fun _ ↦ Or.inr (by omega)⟩
    · simp only [addAntiStep, incStep, hB, ↓reduceDIte]
      exact ⟨ht_le, fun hk ↦ Or.inr ((hdisj (Nat.le_of_succ_le hk)).elim
        (fun _ ↦ by have := t.hxAnti i; omega) id)⟩

private lemma subAnti_const (i : Fin P.b) {x : State P} (h : (x.numA : ℝ) ≤ P.tauAnti i + 1)
    (k : ℕ) : iterS x (subAntiStep i) k = x :=
  iterS_const (by
    unfold subAntiStep decStep; by_cases hA : 0 < x.xAnti i <;> simp [hA, not_lt.mpr h]) k

private lemma addAnti_const (i : Fin P.b) {y : State P} (h : P.tauAnti i < (y.numA : ℝ))
    (k : ℕ) : iterS y (addAntiStep i) k = y :=
  iterS_const (by
    unfold addAntiStep incStep; by_cases hB : y.xAnti i < P.nAnti i <;> simp [hB, not_le.mpr h]) k

@[simp] theorem updateAllAnti_xCoord (i : Fin P.b) (x : State P) :
    (updateAllAnti i x).xCoord = x.xCoord := by
  rw [updateAllAnti_eq_recs]; exact (rec_addAnti_inv i _ _).1.1.trans (rec_subAnti_inv i x _).1.1

@[simp] theorem updateAllAnti_xAnti_ne (i : Fin P.b) (x : State P) {r : Fin P.b} (hr : r ≠ i) :
    (updateAllAnti i x).xAnti r = x.xAnti r := by
  rw [updateAllAnti_eq_recs]
  exact ((rec_addAnti_inv i _ _).1.2 r hr).trans ((rec_subAnti_inv i x _).1.2 r hr)

theorem updateAllAnti_le (i : Fin P.b) (x : State P) (h : (x.numA : ℝ) ≤ P.tauAnti i) :
    x.xAnti i ≤ (updateAllAnti i x).xAnti i ∧ ((updateAllAnti i x).numA : ℤ) ≤ ⌊P.tauAnti i⌋ + 1 ∧
      ((updateAllAnti i x).xAnti i = P.nAnti i ∨
        ((updateAllAnti i x).numA : ℤ) = ⌊P.tauAnti i⌋ + 1) ∧
      (updateAllAnti i x).numA + x.xAnti i = x.numA + (updateAllAnti i x).xAnti i := by
  rw [updateAllAnti_eq_recs, subAnti_const i (by linarith)]
  have hi := rec_addAnti_inv i x (P.nAnti i - x.xAnti i)
  have hp := rec_addAnti_prog i x h (P.nAnti i - x.xAnti i)
  exact ⟨hi.2.1, hp.1, (hp.2 le_rfl).elim (fun _ ↦ Or.inl (by have := x.hxAnti i; omega)) Or.inr,
    hi.2.2⟩

theorem updateAllAnti_eq_self (i : Fin P.b) (x : State P)
    (h1 : P.tauAnti i < (x.numA : ℝ)) (h2 : (x.numA : ℝ) ≤ P.tauAnti i + 1) :
    updateAllAnti i x = x ∧ ((updateAllAnti i x).numA : ℤ) = ⌊P.tauAnti i⌋ + 1 := by
  rw [updateAllAnti_eq_recs, subAnti_const i h2, addAnti_const i h1]; have := Int.floor_lt.mpr h1
  have h0 : 0 < x.numA := by exact_mod_cast lt_of_le_of_lt (P.tauAnti_mem_Icc i).1 h1
  have := Int.le_floor.mpr (by rw [Nat.cast_sub h0, Nat.cast_one]; linarith :
    ((x.numA - 1 : ℕ) : ℝ) ≤ P.tauAnti i)
  exact ⟨rfl, by omega⟩

theorem updateAllAnti_gt (i : Fin P.b) (x : State P) (h : P.tauAnti i + 1 < (x.numA : ℝ)) :
    (updateAllAnti i x).xAnti i ≤ x.xAnti i ∧ P.tauAnti i < ((updateAllAnti i x).numA : ℝ) ∧
      ((updateAllAnti i x).xAnti i = 0 ∨ ((updateAllAnti i x).numA : ℤ) = ⌊P.tauAnti i⌋ + 1) ∧
      (updateAllAnti i x).numA + x.xAnti i = x.numA + (updateAllAnti i x).xAnti i := by
  rw [updateAllAnti_eq_recs]; set s := iterS x (subAntiStep i) (x.xAnti i)
  have hi := rec_subAnti_inv i x (x.xAnti i); have hp := rec_subAnti_prog i x h (x.xAnti i)
  have hs_gt : P.tauAnti i < (s.numA : ℝ) := by
    have : (⌊P.tauAnti i⌋ : ℝ) + 1 ≤ (s.numA : ℝ) := by exact_mod_cast hp.1
    linarith [Int.lt_floor_add_one (P.tauAnti i)]
  rw [addAnti_const i hs_gt]
  exact ⟨hi.2.1, hs_gt, (hp.2 le_rfl).elim (fun hs ↦ Or.inl (by dsimp [s] at hs ⊢; omega)) Or.inr,
    hi.2.2⟩

theorem updateAllAnti_numA_le_of_le (i : Fin P.b) (x : State P)
    (h : (x.numA : ℤ) ≤ ⌊P.tauAnti i⌋ + 1) :
    x.numA ≤ (updateAllAnti i x).numA ∧ ((updateAllAnti i x).numA : ℤ) ≤ ⌊P.tauAnti i⌋ + 1 := by
  by_cases hle : (x.numA : ℝ) ≤ P.tauAnti i
  · obtain ⟨_, hfl, _, _⟩ := updateAllAnti_le i x hle; exact ⟨by omega, hfl⟩
  · have : (x.numA : ℝ) ≤ (⌊P.tauAnti i⌋ : ℝ) + 1 := by exact_mod_cast h
    have ⟨e, _⟩ := updateAllAnti_eq_self i x (not_le.mp hle)
      (by linarith [Int.floor_le (P.tauAnti i)])
    rw [e]; exact ⟨le_rfl, by omega⟩

theorem updateAllAnti_numA_ge_of_ge (i : Fin P.b) (x : State P)
    (h : ⌊P.tauAnti i⌋ + 1 ≤ (x.numA : ℤ)) :
    (updateAllAnti i x).numA ≤ x.numA ∧ ⌊P.tauAnti i⌋ + 1 ≤ ((updateAllAnti i x).numA : ℤ) := by
  by_cases hgt : P.tauAnti i + 1 < (x.numA : ℝ)
  · obtain ⟨_, hnum, _, _⟩ := updateAllAnti_gt i x hgt
    have := Int.floor_lt.mpr hnum; exact ⟨by omega, by omega⟩
  · have : (⌊P.tauAnti i⌋ : ℝ) + 1 ≤ (x.numA : ℝ) := by exact_mod_cast h
    have ⟨e, _⟩ := updateAllAnti_eq_self i x
      (by linarith [Int.lt_floor_add_one (P.tauAnti i)]) (not_lt.mp hgt)
    rw [e]; exact ⟨le_rfl, by omega⟩

theorem updateAllAnti_min_le_numA_le_max (i : Fin P.b) (x : State P) :
    min (x.numA : ℤ) (⌊P.tauAnti i⌋ + 1) ≤ ((updateAllAnti i x).numA : ℤ) ∧
      ((updateAllAnti i x).numA : ℤ) ≤ max (x.numA : ℤ) (⌊P.tauAnti i⌋ + 1) :=
  if h : (x.numA : ℤ) ≤ ⌊P.tauAnti i⌋ + 1 then
    let ⟨h1, h2⟩ := updateAllAnti_numA_le_of_le i x h
    ⟨le_trans (min_le_left _ _) (by exact_mod_cast h1), le_trans h2 (le_max_right _ _)⟩
  else
    let ⟨h1, h2⟩ := updateAllAnti_numA_ge_of_ge i x (by omega)
    ⟨le_trans (min_le_right _ _) h2, le_trans (by exact_mod_cast h1) (le_max_left _ _)⟩

theorem updateAllAnti_numA_mono (i : Fin P.b) {x y : State P}
    (hAnti : ∀ r, x.xAnti r ≤ y.xAnti r) (hCoord : ∀ j, x.xCoord j ≤ y.xCoord j) :
    (updateAllAnti i x).numA ≤ (updateAllAnti i y).numA := by
  have hxy : x.numA ≤ y.numA := State.numA_def x ▸ State.numA_def y ▸
    Nat.add_le_add (Finset.sum_le_sum fun r _ ↦ hAnti r) (Finset.sum_le_sum fun j _ ↦ hCoord j)
  have hother : x.numA - x.xAnti i ≤ y.numA - y.xAnti i := by
    have := Finset.sum_le_sum (s := Finset.univ.erase i) fun r _ ↦ hAnti r
    have := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hCoord j
    have := (Finset.add_sum_erase _ x.xAnti (Finset.mem_univ i)).symm
    have := (Finset.add_sum_erase _ y.xAnti (Finset.mem_univ i)).symm
    rw [State.numA_def, State.numA_def]; omega
  by_cases hx : (x.numA : ℤ) ≤ ⌊P.tauAnti i⌋ + 1
  · have := (updateAllAnti_numA_le_of_le i x hx).2
    by_cases hy : (y.numA : ℤ) ≤ ⌊P.tauAnti i⌋
    · have hy_r : (y.numA : ℝ) ≤ P.tauAnti i := by
        have : (y.numA : ℝ) ≤ (⌊P.tauAnti i⌋ : ℝ) := by exact_mod_cast hy
        linarith [Int.floor_le (P.tauAnti i)]
      have hx_r := le_trans (by exact_mod_cast hxy : (x.numA : ℝ) ≤ y.numA) hy_r
      rcases (updateAllAnti_le i y hy_r).2.2 with ⟨_ | _, _⟩
      · have := (updateAllAnti_le i x hx_r).2.2.2; have := State.hxAnti (updateAllAnti i x) i
        have := xAnti_le_numA x i; have := xAnti_le_numA y i; omega
      · omega
    · have := (updateAllAnti_numA_ge_of_ge i y (by omega)).2; omega
  · have hx_gt : P.tauAnti i + 1 < (x.numA : ℝ) := by
      have : (⌊P.tauAnti i⌋ : ℝ) + 2 ≤ (x.numA : ℝ) :=
        by exact_mod_cast (by omega : ⌊P.tauAnti i⌋ + 2 ≤ (x.numA : ℤ))
      linarith [Int.lt_floor_add_one (P.tauAnti i)]
    rcases (updateAllAnti_gt i x hx_gt).2.2 with ⟨_ | _, _⟩
    · have := (updateAllAnti_gt i y (lt_of_lt_of_le hx_gt (by exact_mod_cast hxy))).2.2.2
      have := xAnti_le_numA x i; have := xAnti_le_numA y i; omega
    · have := (updateAllAnti_numA_ge_of_ge i y (by omega)).2; omega

theorem updateAllAnti_eq_self_of_xAnti_eq_nAnti (i : Fin P.b) (x : State P)
    (hx : x.xAnti i = P.nAnti i) (hnum : (x.numA : ℝ) ≤ P.tauAnti i + 1) :
    updateAllAnti i x = x := by
  rw [updateAllAnti_eq_recs, subAnti_const i hnum, hx, Nat.sub_self]; rfl

theorem updateAllAnti_eq_self_of_xAnti_eq_zero (i : Fin P.b) (x : State P)
    (hx : x.xAnti i = 0) (hnum : P.tauAnti i < (x.numA : ℝ)) : updateAllAnti i x = x := by
  rw [updateAllAnti_eq_recs, hx]; exact addAnti_const i hnum (P.nAnti i - 0)

private noncomputable def subCoordStep (j : Fin P.b') : State P → State P :=
  decStep (fun s ↦ s.xCoord j) (fun s h ↦ s.subCoord j h) (fun s ↦ (s.numA : ℝ) < P.tauCoord j + 1)

private noncomputable def addCoordStep (j : Fin P.b') : State P → State P :=
  incStep (fun s ↦ s.xCoord j) (P.nCoord j) (fun s h ↦ s.addCoord j h)
    (fun s ↦ P.tauCoord j ≤ (s.numA : ℝ))

private lemma updateAllCoord_eq_recs (j : Fin P.b') (x : State P) : updateAllCoord j x =
    iterS (iterS x (subCoordStep j) (x.xCoord j)) (addCoordStep j) (P.nCoord j - x.xCoord j) :=
  (congrArg (fun s ↦ iterS s _ (P.nCoord j - x.xCoord j))
    (iterS_congr x (decStep_congr fun s h ↦ ((lem_updateRule s).2.2.1 j h).2) (x.xCoord j))).trans
    (iterS_congr _ (incStep_congr fun s _ ↦ ((lem_updateRule s).2.2.2 j).1) _)

private lemma rec_subCoord_inv (j : Fin P.b') (x : State P) (k : ℕ) :
    let s := iterS x (subCoordStep j) k
    (s.xAnti = x.xAnti ∧ ∀ l ≠ j, s.xCoord l = x.xCoord l) ∧
      s.xCoord j ≤ x.xCoord j ∧ s.numA + x.xCoord j = x.numA + s.xCoord j :=
  decStep_inv _ _ _ (fun s ↦ s.xAnti = x.xAnti ∧ ∀ l ≠ j, s.xCoord l = x.xCoord l) x
    (fun s h ⟨ha, hl⟩ ↦ by have := xCoord_le_numA s j; exact ⟨⟨by simp [ha],
      fun l hlj ↦ by simp [hlj, hl l hlj]⟩, by simp; omega, by simp [State.numA_subCoord]; omega⟩)
    ⟨rfl, fun _ _ ↦ rfl⟩ k

private lemma rec_addCoord_inv (j : Fin P.b') (y : State P) (k : ℕ) :
    let t := iterS y (addCoordStep j) k
    (t.xAnti = y.xAnti ∧ ∀ l ≠ j, t.xCoord l = y.xCoord l) ∧
      y.xCoord j ≤ t.xCoord j ∧ t.numA + y.xCoord j = y.numA + t.xCoord j :=
  incStep_inv _ _ _ _ (fun t ↦ t.xAnti = y.xAnti ∧ ∀ l ≠ j, t.xCoord l = y.xCoord l) y
    (fun t _ ⟨ha, hl⟩ ↦ ⟨⟨by simp [ha], fun l hlj ↦ by simp [hlj, hl l hlj]⟩, by simp,
      by simp [State.numA_addCoord]⟩) ⟨rfl, fun _ _ ↦ rfl⟩ k

private lemma subCoord_const (j : Fin P.b') {x : State P} (h : P.tauCoord j + 1 ≤ (x.numA : ℝ))
    (k : ℕ) : iterS x (subCoordStep j) k = x :=
  iterS_const (by
    unfold subCoordStep decStep; by_cases hA : 0 < x.xCoord j <;> simp [hA, not_lt.mpr h]) k

private lemma addCoord_const (j : Fin P.b') {y : State P} (h : (y.numA : ℝ) < P.tauCoord j)
    (k : ℕ) : iterS y (addCoordStep j) k = y :=
  iterS_const (by
    unfold addCoordStep incStep
    by_cases hB : y.xCoord j < P.nCoord j <;> simp [hB, not_le.mpr h]) k

private lemma rec_subCoord_prog (j : Fin P.b') (x : State P) (h : (x.numA : ℝ) < P.tauCoord j + 1)
    (k : ℕ) (hk : k ≤ x.xCoord j) : (iterS x (subCoordStep j) k).xCoord j = x.xCoord j - k :=
  decStep_prog (fun s ↦ s.xCoord j) (fun s h ↦ s.subCoord j h) _ x
    (fun s _ ↦ by have := xCoord_le_numA s j; simp [State.numA_subCoord]; omega)
    (fun s hs ↦ lt_of_le_of_lt (by exact_mod_cast hs) h) k hk

private lemma rec_addCoord_prog (j : Fin P.b') (y : State P) (h : P.tauCoord j ≤ (y.numA : ℝ))
    (k : ℕ) (hk : k ≤ P.nCoord j - y.xCoord j) :
    (iterS y (addCoordStep j) k).xCoord j = y.xCoord j + k :=
  incStep_prog (fun s ↦ s.xCoord j) (P.nCoord j) (fun s h ↦ s.addCoord j h) _ y
    (fun s _ ↦ by simp [State.numA_addCoord])
    (fun s hs ↦ le_trans h (by exact_mod_cast hs)) k hk

@[simp] theorem updateAllCoord_xAnti (j : Fin P.b') (x : State P) :
    (updateAllCoord j x).xAnti = x.xAnti := by
  rw [updateAllCoord_eq_recs]; exact (rec_addCoord_inv j _ _).1.1.trans (rec_subCoord_inv j x _).1.1

@[simp] theorem updateAllCoord_xCoord_ne (j : Fin P.b') (x : State P) {l : Fin P.b'} (hl : l ≠ j) :
    (updateAllCoord j x).xCoord l = x.xCoord l := by
  rw [updateAllCoord_eq_recs]
  exact ((rec_addCoord_inv j _ _).1.2 l hl).trans ((rec_subCoord_inv j x _).1.2 l hl)

theorem updateAllCoord_numA_add_xCoord (j : Fin P.b') (x : State P) :
    (updateAllCoord j x).numA + x.xCoord j = x.numA + (updateAllCoord j x).xCoord j := by
  rw [updateAllCoord_eq_recs]; have := (rec_subCoord_inv j x (x.xCoord j)).2.2
  have := (rec_addCoord_inv j (iterS x (subCoordStep j) (x.xCoord j))
    (P.nCoord j - x.xCoord j)).2.2; omega

theorem updateAllCoord_eq_nCoord (j : Fin P.b') (x : State P)
    (h : P.tauCoord j + 1 ≤ (x.numA : ℝ) ∨ (x.xCoord j = 0 ∧ P.tauCoord j ≤ (x.numA : ℝ))) :
    (updateAllCoord j x).xCoord j = P.nCoord j ∧
      P.tauCoord j + 1 ≤ ((updateAllCoord j x).numA : ℝ) ∧ x.numA ≤ (updateAllCoord j x).numA := by
  have hsum := updateAllCoord_numA_add_xCoord j x; rw [updateAllCoord_eq_recs] at hsum ⊢
  rcases h with hge | ⟨hx0, hge⟩
  · rw [subCoord_const j hge] at hsum ⊢
    have := rec_addCoord_prog j x (by linarith) (P.nCoord j - x.xCoord j) le_rfl
    have := x.hxCoord j
    have hxc : (iterS x (addCoordStep j) (P.nCoord j - x.xCoord j)).xCoord j = P.nCoord j := by
      omega
    refine ⟨hxc, ?_, by omega⟩
    have : (x.numA : ℝ) ≤ ((iterS x (addCoordStep j) (P.nCoord j - x.xCoord j)).numA : ℝ) :=
      by exact_mod_cast (by omega : x.numA ≤ _)
    linarith
  · have h2 := rec_addCoord_prog j x hge (P.nCoord j) (by omega)
    have hxc : (iterS (iterS x (subCoordStep j) (x.xCoord j))
        (addCoordStep j) (P.nCoord j - x.xCoord j)).xCoord j = P.nCoord j := by
      simp only [hx0, Nat.sub_zero]
      change (iterS x (addCoordStep j) (P.nCoord j)).xCoord j = P.nCoord j; rw [h2, hx0, zero_add]
    have := P.hnCoord j; refine ⟨hxc, ?_, by omega⟩
    have : (x.numA : ℝ) + 1 ≤ ((iterS (iterS x (subCoordStep j) (x.xCoord j))
        (addCoordStep j) (P.nCoord j - x.xCoord j)).numA : ℝ) :=
      by exact_mod_cast (by omega : x.numA + 1 ≤ _)
    linarith

theorem updateAllCoord_eq_zero (j : Fin P.b') (x : State P)
    (h : (x.numA : ℝ) < P.tauCoord j ∨ (0 < x.xCoord j ∧ (x.numA : ℝ) < P.tauCoord j + 1)) :
    (updateAllCoord j x).xCoord j = 0 ∧
      ((updateAllCoord j x).numA : ℝ) < P.tauCoord j ∧ (updateAllCoord j x).numA ≤ x.numA := by
  have hsum := updateAllCoord_numA_add_xCoord j x; rw [updateAllCoord_eq_recs] at hsum ⊢
  let s := iterS x (subCoordStep j) (x.xCoord j); have := rec_subCoord_inv j x (x.xCoord j)
  have hsx : s.xCoord j = 0 := by
    simpa [s] using rec_subCoord_prog j x (h.elim (fun h1 ↦ by linarith) (·.2)) (x.xCoord j) le_rfl
  have hlt' : (s.numA : ℝ) < P.tauCoord j := by
    rcases h with hlt | ⟨_, hlt⟩
    · exact lt_of_le_of_lt (by exact_mod_cast (by dsimp [s] at *; omega : s.numA ≤ x.numA)) hlt
    · have : (s.numA : ℝ) + 1 ≤ (x.numA : ℝ) :=
        by exact_mod_cast (by dsimp [s] at *; omega : s.numA + 1 ≤ x.numA)
      linarith
  rw [addCoord_const j hlt'] at hsum ⊢; dsimp [s] at *; exact ⟨hsx, hlt', by omega⟩

private lemma updateAllCoord_dichotomy (j : Fin P.b') (x : State P) :
    (P.tauCoord j + 1 ≤ (x.numA : ℝ) ∨ (x.xCoord j = 0 ∧ P.tauCoord j ≤ (x.numA : ℝ))) ∨
      ((x.numA : ℝ) < P.tauCoord j ∨ (0 < x.xCoord j ∧ (x.numA : ℝ) < P.tauCoord j + 1)) := by
  by_cases hx0 : x.xCoord j = 0
  · exact (lt_or_ge (x.numA : ℝ) (P.tauCoord j)).elim (Or.inr ∘ Or.inl)
      (fun h ↦ Or.inl (Or.inr ⟨hx0, h⟩))
  · exact (lt_or_ge (x.numA : ℝ) (P.tauCoord j + 1)).elim
      (fun h ↦ Or.inr (Or.inr ⟨Nat.pos_of_ne_zero hx0, h⟩)) (Or.inl ∘ Or.inl)

theorem updateAllCoord_xCoord_mem (j : Fin P.b') (x : State P) :
    (updateAllCoord j x).xCoord j = 0 ∨ (updateAllCoord j x).xCoord j = P.nCoord j :=
  (updateAllCoord_dichotomy j x).elim (fun h ↦ Or.inr (updateAllCoord_eq_nCoord j x h).1)
    fun h ↦ Or.inl (updateAllCoord_eq_zero j x h).1

theorem updateAllCoord_xCoord_eq_nCoord_iff (j : Fin P.b') (x : State P) :
    (updateAllCoord j x).xCoord j = P.nCoord j ↔
      P.tauCoord j + 1 ≤ (x.numA : ℝ) ∨ (x.xCoord j = 0 ∧ P.tauCoord j ≤ (x.numA : ℝ)) :=
  ⟨fun h ↦ (updateAllCoord_dichotomy j x).elim id fun h2 ↦ by
    have := (updateAllCoord_eq_zero j x h2).1; have := P.hnCoord j; omega,
   fun h ↦ (updateAllCoord_eq_nCoord j x h).1⟩

theorem updateAllCoord_xCoord_eq_zero_iff (j : Fin P.b') (x : State P) :
    (updateAllCoord j x).xCoord j = 0 ↔
      (x.numA : ℝ) < P.tauCoord j ∨ (0 < x.xCoord j ∧ (x.numA : ℝ) < P.tauCoord j + 1) :=
  ⟨fun h ↦ (updateAllCoord_dichotomy j x).elim (fun h1 ↦ by
    have := (updateAllCoord_eq_nCoord j x h1).1; have := P.hnCoord j; omega) id,
   fun h ↦ (updateAllCoord_eq_zero j x h).1⟩

theorem updateAllCoord_eq_nCoord_numA {j : Fin P.b'} {x : State P}
    (h : (updateAllCoord j x).xCoord j = P.nCoord j) :
    P.tauCoord j + 1 ≤ ((updateAllCoord j x).numA : ℝ) ∧ x.numA ≤ (updateAllCoord j x).numA :=
  (updateAllCoord_eq_nCoord j x ((updateAllCoord_xCoord_eq_nCoord_iff j x).mp h)).2

theorem updateAllCoord_eq_zero_numA {j : Fin P.b'} {x : State P}
    (h : (updateAllCoord j x).xCoord j = 0) :
    ((updateAllCoord j x).numA : ℝ) < P.tauCoord j ∧ (updateAllCoord j x).numA ≤ x.numA :=
  (updateAllCoord_eq_zero j x ((updateAllCoord_xCoord_eq_zero_iff j x).mp h)).2

theorem updateAllCoord_eq_self_of_xCoord_eq_zero (j : Fin P.b') (x : State P)
    (hx : x.xCoord j = 0) (hnum : (x.numA : ℝ) < P.tauCoord j) : updateAllCoord j x = x := by
  rw [updateAllCoord_eq_recs, hx]; exact addCoord_const j hnum (P.nCoord j - 0)

theorem updateAllCoord_eq_self_of_xCoord_eq_nCoord (j : Fin P.b') (x : State P)
    (hx : x.xCoord j = P.nCoord j) (hnum : P.tauCoord j + 1 ≤ (x.numA : ℝ)) :
    updateAllCoord j x = x := by
  rw [updateAllCoord_eq_recs, subCoord_const j hnum, hx, Nat.sub_self]; rfl

/-! ### Subsection 4.1: Left-to-Right and Right-to-Left Activation Sequences -/

/-- Partial coordinating right-to-left activation updating 0-based types `0, ..., min m b' - 1`. -/
noncomputable def coordRTLPrefix : ℕ → State P → State P
  | 0, x => x
  | m + 1, x =>
    if h : m < P.b' then updateAllCoord ⟨m, h⟩ (coordRTLPrefix m x) else coordRTLPrefix m x

/-- Coordinating right-to-left activation $\overleftarrow{\mathbf{c}}$ (updating types
$1, 2, \dots, b'$). -/
noncomputable def coordRTL (x : State P) : State P := coordRTLPrefix P.b' x

/-- Partial coordinating left-to-right activation updating `m` types from `b' - 1` down to
`b' - m`. -/
noncomputable def coordLTRSteps : ℕ → State P → State P
  | 0, x => x
  | m + 1, x =>
    if h : m < P.b' then updateAllCoord ⟨P.b' - 1 - m, by omega⟩ (coordLTRSteps m x)
    else coordLTRSteps m x

/-- Coordinating left-to-right activation $\overrightarrow{\mathbf{c}}$ (updating types
$b', b' - 1, \dots, 1$). -/
noncomputable def coordLTR (x : State P) : State P := coordLTRSteps P.b' x

/-- Partial anticoordinating right-to-left activation updating `m` types from `b - 1` down to
`b - m`. -/
noncomputable def antiRTLSteps : ℕ → State P → State P
  | 0, x => x
  | m + 1, x =>
    if h : m < P.b then updateAllAnti ⟨P.b - 1 - m, by omega⟩ (antiRTLSteps m x)
    else antiRTLSteps m x

/-- Anticoordinating right-to-left activation $\overleftarrow{\mathbf{a}}$ (updating types
$b, b - 1, \dots, 1$). -/
noncomputable def antiRTL (x : State P) : State P := antiRTLSteps P.b x

/-- Prefix $\mathtt{A}$-player count $\overleftarrow{A}^i(\mathbf{x})$ after updating
anticoordinator types $b, \dots, i$ (and equal to `x.numA` at `i = P.b + 1`). -/
noncomputable def antiRTLCount (i : ℕ) (x : State P) : ℕ := (antiRTLSteps (P.b + 1 - i) x).numA

/-- Anticoordinating left-to-right activation over `len` 0-based types starting from `start`. -/
noncomputable def antiLTRRange (start : ℕ) : ℕ → State P → State P
  | 0, x => x
  | len + 1, x =>
    if h : start + len < P.b then updateAllAnti ⟨start + len, h⟩ (antiLTRRange start len x)
    else antiLTRRange start len x

/-- Anticoordinating left-to-right activation $\overrightarrow{\mathbf{a}}^i$ starting from
1-based type `i` (updating types $i, i + 1, \dots, b$). -/
noncomputable def antiLTRFrom (i : ℕ) (x : State P) : State P :=
  antiLTRRange (i - 1) (P.b + 1 - i) x

/-- Anticoordinating left-to-right activation $\overrightarrow{\mathbf{a}}$ (updating types
$1, 2, \dots, b$). -/
noncomputable def antiLTR (x : State P) : State P := antiLTRFrom 1 x

/-- Prefix $\mathtt{A}$-player count $\overrightarrow{A}^i(\mathbf{x})$ after updating
anticoordinator types $1, \dots, i$. -/
noncomputable def antiLTRCount (i : ℕ) (x : State P) : ℕ := (antiLTRRange 0 i x).numA

@[simp] theorem coordRTLPrefix_zero (x : State P) : coordRTLPrefix 0 x = x := rfl
theorem coordRTLPrefix_succ (x : State P) {m : ℕ} (hm : m < P.b') :
    coordRTLPrefix (m + 1) x = updateAllCoord ⟨m, hm⟩ (coordRTLPrefix m x) := by
  simp [coordRTLPrefix, hm]
theorem coordRTL_def (x : State P) : coordRTL x = coordRTLPrefix P.b' x := rfl
@[simp] theorem coordLTRSteps_zero (x : State P) : coordLTRSteps 0 x = x := rfl
theorem coordLTRSteps_succ (x : State P) {m : ℕ} (hm : m < P.b') :
    coordLTRSteps (m + 1) x = updateAllCoord ⟨P.b' - 1 - m, by omega⟩ (coordLTRSteps m x) := by
  simp [coordLTRSteps, hm]
theorem coordLTR_def (x : State P) : coordLTR x = coordLTRSteps P.b' x := rfl
@[simp] theorem antiRTLSteps_zero (x : State P) : antiRTLSteps 0 x = x := rfl
theorem antiRTL_def (x : State P) : antiRTL x = antiRTLSteps P.b x := rfl
theorem antiRTLCount_def (i : ℕ) (x : State P) :
    antiRTLCount i x = (antiRTLSteps (P.b + 1 - i) x).numA := rfl
@[simp] theorem antiLTRRange_zero (start : ℕ) (x : State P) : antiLTRRange start 0 x = x := rfl
theorem antiLTRFrom_def (i : ℕ) (x : State P) :
    antiLTRFrom i x = antiLTRRange (i - 1) (P.b + 1 - i) x := rfl

private lemma coordRTLPrefix_props (x : State P) (m : ℕ) (hm : m ≤ P.b') :
    let y := coordRTLPrefix m x
    y.xAnti = x.xAnti ∧ (∀ j : Fin P.b', m ≤ j.val → y.xCoord j = x.xCoord j) ∧
      (∀ j : Fin P.b', j.val < m → y.xCoord j = 0 ∨ y.xCoord j = P.nCoord j) ∧
      (∀ j k : Fin P.b', j.val < m → k.val < m → j ≤ k → y.xCoord j = 0 → y.xCoord k = 0) ∧
      (∀ j : Fin P.b', j.val < m → y.xCoord j = 0 → (y.numA : ℝ) < P.tauCoord j) ∧
      (∀ j : Fin P.b', j.val < m → y.xCoord j = P.nCoord j →
        (∀ k : Fin P.b', j < k → k.val < m → x.xCoord k = 0) →
        P.tauCoord j + 1 ≤ (y.numA : ℝ)) := by
  induction m with
  | zero => exact ⟨rfl, fun _ _ ↦ rfl, fun _ h ↦ by omega, fun _ _ h ↦ by omega,
      fun _ h ↦ by omega, fun _ h ↦ by omega⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨ha, hfix, hmem, hmono, hlt0, hgeN⟩; have hm_lt : m < P.b' := by omega
    set jm : Fin P.b' := ⟨m, hm_lt⟩; set prev := coordRTLPrefix m x
    rw [show coordRTLPrefix (m + 1) x = updateAllCoord jm prev by
      simp [coordRTLPrefix, hm_lt, jm, prev]]
    have hne : ∀ j : Fin P.b', j.val ≠ m → j ≠ jm := fun j h e ↦
      h (by simpa [jm] using congrArg Fin.val e)
    refine ⟨by simp [ha],
      fun j hj ↦ (updateAllCoord_xCoord_ne jm prev (hne j (by omega))).trans (hfix j (by omega)),
      fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
        (fun h ↦ by rw [updateAllCoord_xCoord_ne jm prev (hne j (by omega))]; exact hmem j h)
        fun rfl ↦ (Fin.ext rfl : j = jm) ▸ updateAllCoord_xCoord_mem jm prev,
      fun j k hj hk hjk hj0 ↦ ?_, fun j hj hj0 ↦ ?_, fun j hj hjN hz ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | hkeq
      · rw [updateAllCoord_xCoord_ne jm prev (hne j (by omega))] at hj0
        rw [updateAllCoord_xCoord_ne jm prev (hne k (by omega))]
        exact hmono j k (lt_of_le_of_lt (Fin.mk_le_mk.mp hjk) hklt) hklt hjk hj0
      · have : k = jm := Fin.ext hkeq; subst this
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
        · rw [updateAllCoord_xCoord_ne jm prev (hne j (by omega))] at hj0
          rw [updateAllCoord_xCoord_eq_zero_iff]
          exact Or.inl (lt_trans (hlt0 j hjlt hj0) (P.tauCoord_strictMono hjlt))
        · exact (Fin.ext hjeq : j = jm) ▸ hj0
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
      · rw [updateAllCoord_xCoord_ne jm prev (hne j (by omega))] at hj0
        have hjm0 : (updateAllCoord jm prev).xCoord jm = 0 :=
          (updateAllCoord_xCoord_eq_zero_iff jm prev).mpr
            (Or.inl (lt_trans (hlt0 j hjlt hj0) (P.tauCoord_strictMono hjlt)))
        exact lt_of_le_of_lt (by exact_mod_cast (updateAllCoord_eq_zero_numA hjm0).2)
          (hlt0 j hjlt hj0)
      · have : j = jm := Fin.ext hjeq; subst this; exact (updateAllCoord_eq_zero_numA hj0).1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
      · rw [updateAllCoord_xCoord_ne jm prev (hne j (by omega))] at hjN
        have hjp := hgeN j hjlt hjN fun k hjk hklt ↦ hz k hjk (Nat.lt_succ_of_lt hklt)
        have hp0 : prev.xCoord jm = 0 := (hfix jm le_rfl).trans
          (hz jm (Fin.mk_lt_mk.mpr hjlt) (by dsimp [jm]; omega))
        rcases updateAllCoord_xCoord_mem jm prev with h0 | hn
        · have := updateAllCoord_numA_add_xCoord jm prev; rw [h0, hp0] at this
          rwa [show (updateAllCoord jm prev).numA = prev.numA by omega]
        · exact le_trans hjp (by exact_mod_cast (updateAllCoord_eq_nCoord_numA hn).2)
      · have : j = jm := Fin.ext hjeq; subst this; exact (updateAllCoord_eq_nCoord_numA hjN).1

@[simp] theorem coordRTL_xAnti (x : State P) : (coordRTL x).xAnti = x.xAnti :=
  (coordRTLPrefix_props x P.b' le_rfl).1

theorem coordRTL_structure (x : State P) :
    let y := coordRTL x
    benchC y = benchD y + 1 ∧ (∀ j : Fin P.b', j.val < benchD y → y.xCoord j = P.nCoord j) ∧
      (∀ j : Fin P.b', benchD y ≤ j.val → y.xCoord j = 0) ∧ (∀ h : benchC y ≤ P.b',
        (y.numA : ℝ) < P.tauCoord ⟨benchC y - 1, by have := P.hb'; omega⟩) ∧
      (∀ (h0 : 0 < benchD y), (∀ k : Fin P.b', benchD y ≤ k.val → x.xCoord k = 0) →
        P.tauCoord ⟨benchD y - 1, by have := benchD_le y; omega⟩ + 1 ≤ (y.numA : ℝ)) := by
  intro y; have hp := coordRTLPrefix_props x P.b' le_rfl; change y.xAnti = x.xAnti ∧ _ at hp
  have := benchD_le y; have := (benchC_spec y).1
  have hzero : ∀ j : Fin P.b', benchD y + 1 ≤ j.val + 1 → y.xCoord j = 0 := fun j hj ↦
    hp.2.2.2.1 ⟨benchD y, by omega⟩ j (by omega) j.isLt (Fin.mk_le_mk.mpr (by omega)) <|
      (hp.2.2.1 ⟨benchD y, by omega⟩ (by omega)).elim id fun hN ↦ by
        have := (le_benchD_iff y (by omega)).mpr fun l hl ↦ (Nat.lt_succ_iff_lt_or_eq.mp hl).elim
          (benchD_spec y l) fun e ↦ (Fin.ext e : l = ⟨benchD y, by omega⟩) ▸ hN
        omega
  refine ⟨le_antisymm ((benchC_le_iff y (by omega) (by omega)).mpr hzero) (benchC_spec y).1,
    benchD_spec y, fun j hj ↦ hzero j (by omega), fun _ ↦
    hp.2.2.2.2.1 ⟨benchC y - 1, by have := P.hb'; omega⟩ (by dsimp; omega)
      (hzero _ (by dsimp; omega)), fun _ hx0 ↦ hp.2.2.2.2.2 ⟨benchD y - 1, by omega⟩
      (by dsimp; omega) (benchD_spec y _ (by dsimp; omega)) fun k hjk _ ↦
        hx0 k (by have := Fin.lt_def.mp hjk; dsimp at this; omega)⟩

private lemma coordLTRSteps_props (x : State P) (m : ℕ) (hm : m ≤ P.b') :
    let y := coordLTRSteps m x
    y.xAnti = x.xAnti ∧ (∀ j : Fin P.b', j.val < P.b' - m → y.xCoord j = x.xCoord j) ∧
      (∀ j : Fin P.b', P.b' - m ≤ j.val → y.xCoord j = 0 ∨ y.xCoord j = P.nCoord j) ∧
      (∀ j k : Fin P.b', P.b' - m ≤ j.val → P.b' - m ≤ k.val → j ≤ k →
        y.xCoord k = P.nCoord k → y.xCoord j = P.nCoord j) ∧
      (∀ j : Fin P.b', P.b' - m ≤ j.val → y.xCoord j = P.nCoord j →
        P.tauCoord j + 1 ≤ (y.numA : ℝ)) ∧
      (∀ j : Fin P.b', P.b' - m ≤ j.val → y.xCoord j = 0 →
        (∀ k : Fin P.b', P.b' - m ≤ k.val → k < j → x.xCoord k = P.nCoord k) →
        (y.numA : ℝ) < P.tauCoord j) := by
  induction m with
  | zero => exact ⟨rfl, fun _ _ ↦ rfl, fun j h ↦ by omega, fun j k h ↦ by omega,
      fun j h ↦ by omega, fun j h ↦ by omega⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨ha, hfix, hmem, hmono, hgeN, hlt0⟩; have hm_lt : m < P.b' := by omega
    set jm : Fin P.b' := ⟨P.b' - 1 - m, by omega⟩; set prev := coordLTRSteps m x
    rw [show coordLTRSteps (m + 1) x = updateAllCoord jm prev by
      simp [coordLTRSteps, hm_lt, jm, prev]]
    have hne : ∀ j : Fin P.b', j.val ≠ P.b' - 1 - m → j ≠ jm := fun j h e ↦
      h (by simpa [jm] using congrArg Fin.val e)
    refine ⟨by simp [ha],
      fun j hj ↦ (updateAllCoord_xCoord_ne jm prev (hne j (by omega))).trans (hfix j (by omega)),
      fun j hj ↦ if heq : j.val = P.b' - 1 - m then
        (Fin.ext heq : j = jm) ▸ updateAllCoord_xCoord_mem jm prev
      else by rw [updateAllCoord_xCoord_ne jm prev (hne j heq)]; exact hmem j (by omega),
      fun j k hj hk hjk hkN ↦ ?_, fun j hj hjN ↦ ?_, fun j hj hj0 hfull ↦ ?_⟩
    · by_cases hjeq : j.val = P.b' - 1 - m
      · have : j = jm := Fin.ext hjeq; subst this; by_cases hkeq : k = jm
        · exact hkeq ▸ hkN
        · have : k.val ≠ jm.val := fun e ↦ hkeq (Fin.ext e)
          rw [updateAllCoord_xCoord_ne jm prev (hne k (by omega))] at hkN
          have := hgeN k (by have := Fin.mk_le_mk.mp hjk; dsimp [jm] at *; omega) hkN
          have := P.tauCoord_strictMono (lt_of_le_of_ne hjk fun e ↦ hkeq e.symm)
          rw [updateAllCoord_xCoord_eq_nCoord_iff]; exact Or.inl (by linarith)
      · rw [updateAllCoord_xCoord_ne jm prev (hne k (by have := Fin.mk_le_mk.mp hjk; omega))] at hkN
        rw [updateAllCoord_xCoord_ne jm prev (hne j hjeq)]
        exact hmono j k (by omega) (by have := Fin.mk_le_mk.mp hjk; omega) hjk hkN
    · by_cases heq : j.val = P.b' - 1 - m
      · have : j = jm := Fin.ext heq; subst this; exact (updateAllCoord_eq_nCoord_numA hjN).1
      · rw [updateAllCoord_xCoord_ne jm prev (hne j heq)] at hjN
        have := P.tauCoord_strictMono (Fin.mk_lt_mk.mpr (by omega) : jm < j)
        have hjmN : (updateAllCoord jm prev).xCoord jm = P.nCoord jm :=
          (updateAllCoord_xCoord_eq_nCoord_iff jm prev).mpr
            (Or.inl (by linarith [hgeN j (by omega) hjN]))
        exact le_trans (hgeN j (by omega) hjN)
          (by exact_mod_cast (updateAllCoord_eq_nCoord_numA hjmN).2)
    · by_cases heq : j.val = P.b' - 1 - m
      · have : j = jm := Fin.ext heq; subst this; exact (updateAllCoord_eq_zero_numA hj0).1
      · rw [updateAllCoord_xCoord_ne jm prev (hne j heq)] at hj0
        have hjp := hlt0 j (by omega) hj0 fun k hk hkj ↦ hfull k (by omega) hkj
        have hpN : prev.xCoord jm = P.nCoord jm := (hfix jm (by dsimp [jm]; omega)).trans
          (hfull jm (by dsimp [jm]; omega) (Fin.mk_lt_mk.mpr (by omega)))
        rcases updateAllCoord_xCoord_mem jm prev with h0 | hn
        · exact lt_of_le_of_lt (by exact_mod_cast (updateAllCoord_eq_zero_numA h0).2) hjp
        · have := updateAllCoord_numA_add_xCoord jm prev; rw [hn, hpN] at this
          rwa [show (updateAllCoord jm prev).numA = prev.numA by omega]

@[simp] theorem coordLTR_xAnti (x : State P) : (coordLTR x).xAnti = x.xAnti :=
  (coordLTRSteps_props x P.b' le_rfl).1

theorem coordLTR_structure (x : State P) :
    let y := coordLTR x
    benchC y = benchD y + 1 ∧ (∀ j : Fin P.b', j.val < benchD y → y.xCoord j = P.nCoord j) ∧
      (∀ j : Fin P.b', benchD y ≤ j.val → y.xCoord j = 0) ∧ (∀ (h0 : 0 < benchD y),
        P.tauCoord ⟨benchD y - 1, by have := benchD_le y; omega⟩ + 1 ≤ (y.numA : ℝ)) := by
  intro y; have hp := coordLTRSteps_props x P.b' le_rfl; change y.xAnti = x.xAnti ∧ _ at hp
  simp only [Nat.sub_self, Nat.zero_le, forall_true_left] at hp
  have := benchD_le y; have := (benchC_spec y).1
  have hzero : ∀ j : Fin P.b', benchD y + 1 ≤ j.val + 1 → y.xCoord j = 0 := fun j hj ↦
    (hp.2.2.1 j).elim id fun hN ↦ by
      have := (le_benchD_iff y j.isLt).mpr fun l hl ↦
        hp.2.2.2.1 l j (Fin.mk_le_mk.mpr (by omega)) hN
      omega
  refine ⟨le_antisymm ((benchC_le_iff y (by omega) (by omega)).mpr hzero) (benchC_spec y).1,
    benchD_spec y, fun j hj ↦ hzero j (by omega), fun _ ↦ hp.2.2.2.2.1 ⟨benchD y - 1, by omega⟩
      (benchD_spec y ⟨benchD y - 1, by omega⟩ (by dsimp; omega))⟩

theorem coordLTRSteps_agree_of_ge (x : State P) {m k : ℕ} (hmk : m ≤ k)
    {j : Fin P.b'} (hj : P.b' - m ≤ j.val) :
    (coordLTRSteps k x).xCoord j = (coordLTRSteps m x).xCoord j := by
  induction k, hmk using Nat.le_induction with | base => rfl | succ k hmk ih =>
    simp only [coordLTRSteps]; split_ifs with h
    · rw [updateAllCoord_xCoord_ne _ _ fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega]
      exact ih
    · exact ih

theorem coordLTR_lt_of_zero (x : State P) (j : Fin P.b') (hj0 : (coordLTR x).xCoord j = 0)
    (hxN : ∀ k : Fin P.b', k ≤ j → x.xCoord k = P.nCoord k) :
    ((∑ i, x.xAnti i) + P.sumNCoordLt (j.val + 1) : ℝ) < P.tauCoord j + 1 := by
  let m := P.b' - 1 - j.val; have hm : m < P.b' := by omega
  set pre := coordLTRSteps m x
  have hp_m := coordLTRSteps_props x m (by omega); have hp_b := coordLTRSteps_props x P.b' le_rfl
  dsimp only [pre] at hp_m
  have hmid0 : (updateAllCoord j pre).xCoord j = 0 := by
    rw [show updateAllCoord j pre = coordLTRSteps (m + 1) x by simp [coordLTRSteps, hm,
        (Fin.ext (by dsimp [m]; omega) : (⟨P.b' - 1 - m, by omega⟩ : Fin P.b') = j), pre],
      ← coordLTRSteps_agree_of_ge x (m := m + 1) (k := P.b') (by omega) (by dsimp [m]; omega)]
    exact hj0
  have := (hp_m.2.1 j (by dsimp [m]; omega)).trans (hxN j le_rfl); have := P.hnCoord j
  have hpre_lt : (pre.numA : ℝ) < P.tauCoord j + 1 :=
    ((updateAllCoord_xCoord_eq_zero_iff j pre).mp hmid0).elim (fun h ↦ by linarith) (·.2)
  have hpre_num : pre.numA = (∑ i, x.xAnti i) + P.sumNCoordLt (j.val + 1) := by
    rw [State.numA_def, hp_m.1]; change _ = _ + ∑ k ∈ Finset.univ.filter _, P.nCoord k; congr 1
    have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin P.b' ↦ k.val < j.val + 1), pre.xCoord k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.b' ↦ k.val < j.val + 1), P.nCoord k :=
      Finset.sum_congr rfl fun k hk ↦ (hp_m.2.1 k (by
        have := (Finset.mem_filter.mp hk).2; dsimp [m]; omega)).trans
        (hxN k (Fin.mk_le_mk.mpr (by have := (Finset.mem_filter.mp hk).2; omega)))
    have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin P.b' ↦ ¬ k.val < j.val + 1), pre.xCoord k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkgt := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
        rw [← coordLTRSteps_agree_of_ge x (m := m) (k := P.b') (j := k) (by omega)
          (by dsimp [m]; omega)]
        exact (hp_b.2.2.1 k (by omega)).elim id fun hN ↦ by
          have hjN : (coordLTR x).xCoord j = P.nCoord j :=
            hp_b.2.2.2.1 j k (by omega) (by omega) (Fin.mk_le_mk.mpr (by omega)) hN
          omega
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin P.b' ↦ k.val < j.val + 1),
      h1, h2, Nat.add_zero]
  rw [← Nat.cast_add, ← hpre_num]; exact hpre_lt

private lemma tauAnti_le (P : Population) {a b : Fin P.b} (h : b.val ≤ a.val) :
    P.tauAnti a ≤ P.tauAnti b :=
  (eq_or_lt_of_le h).elim (fun e ↦ (Fin.ext e : b = a) ▸ le_rfl)
    fun hlt ↦ (P.tauAnti_strictAnti (Fin.mk_lt_mk.mpr hlt : b < a)).le

@[simp] theorem antiRTLSteps_xCoord (x : State P) (m : ℕ) :
    (antiRTLSteps m x).xCoord = x.xCoord := by
  induction m with | zero => rfl | succ m ih => simp only [antiRTLSteps]; split_ifs <;> simp [ih]

@[simp] theorem antiRTL_xCoord (x : State P) : (antiRTL x).xCoord = x.xCoord :=
  antiRTLSteps_xCoord x P.b

@[simp] theorem antiRTLCount_succ_b (x : State P) : antiRTLCount (P.b + 1) x = x.numA := by
  simp [antiRTLCount]

@[simp] theorem antiRTLCount_one (x : State P) : antiRTLCount 1 x = (antiRTL x).numA := by
  simp [antiRTLCount, antiRTL]

theorem antiRTLSteps_succ (x : State P) {m : ℕ} (hm : m < P.b) :
    antiRTLSteps (m + 1) x = updateAllAnti ⟨P.b - 1 - m, by omega⟩ (antiRTLSteps m x) := by
  simp [antiRTLSteps, hm]

theorem antiRTLSteps_one_based (x : State P) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ P.b) :
    antiRTLSteps (P.b + 1 - k) x = updateAllAnti ⟨k - 1, by omega⟩ (antiRTLSteps (P.b - k) x) := by
  conv_lhs => rw [show P.b + 1 - k = (P.b - k) + 1 by omega]
  rw [antiRTLSteps_succ x (by omega),
    (Fin.ext (by dsimp; omega) : (⟨P.b - 1 - (P.b - k), by omega⟩ : Fin P.b) = ⟨k - 1, by omega⟩)]

theorem antiLTRRange_succ (x : State P) {start len : ℕ} (h : start + len < P.b) :
    antiLTRRange start (len + 1) x = updateAllAnti ⟨start + len, h⟩ (antiLTRRange start len x) := by
  simp [antiLTRRange, h]

theorem antiRTLSteps_agree_of_ge (x : State P) {m k : ℕ} (hmk : m ≤ k) {r : Fin P.b}
    (hr : P.b - m ≤ r.val) : (antiRTLSteps k x).xAnti r = (antiRTLSteps m x).xAnti r := by
  induction k, hmk using Nat.le_induction with | base => rfl | succ k hmk ih =>
    simp only [antiRTLSteps]; split_ifs with h
    · rw [updateAllAnti_xAnti_ne _ _ (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)]
      exact ih
    · exact ih

lemma antiRTLSteps_xAnti_of_lt (x : State P) {m : ℕ} {r : Fin P.b} (hr : r.val < P.b - m) :
    (antiRTLSteps m x).xAnti r = x.xAnti r := by
  induction m with | zero => rfl | succ m ih =>
    simp only [antiRTLSteps]; split_ifs with h
    · rw [updateAllAnti_xAnti_ne _ _ (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)]
      exact ih (by omega)
    · exact ih (by omega)

private lemma updateAllAnti_le_floor_spec {i : Fin P.b} {pre : State P}
    (h : (pre.numA : ℤ) ≤ ⌊P.tauAnti i⌋ + 1 ∨ (updateAllAnti i pre).xAnti i ≠ 0) :
    ((updateAllAnti i pre).numA : ℤ) ≤ ⌊P.tauAnti i⌋ + 1 ∧ ((updateAllAnti i pre).xAnti i =
      P.nAnti i ∨ ((updateAllAnti i pre).numA : ℤ) = ⌊P.tauAnti i⌋ + 1) := by
  rcases le_or_gt (pre.numA : ℝ) (P.tauAnti i) with hle | hgt
  · exact ⟨(updateAllAnti_le i pre hle).2.1, (updateAllAnti_le i pre hle).2.2.1⟩
  · rcases le_or_gt (pre.numA : ℝ) (P.tauAnti i + 1) with hle1 | hgt1
    · have := (updateAllAnti_eq_self i pre hgt hle1).2; exact ⟨le_of_eq this, Or.inr this⟩
    · exact h.elim (fun hp ↦ by
        have : (pre.numA : ℝ) ≤ (⌊P.tauAnti i⌋ : ℝ) + 1 := by exact_mod_cast hp
        linarith [Int.floor_le (P.tauAnti i)])
        fun hne ↦ ((updateAllAnti_gt i pre hgt1).2.2.1).elim (absurd · hne)
          fun hfl ↦ ⟨le_of_eq hfl, Or.inr hfl⟩

private lemma antiRTLSteps_numA_le_step (x : State P) {m k : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hk : k ≤ P.b) (hstart : ((antiRTLSteps m x).numA : ℤ) ≤ ⌊P.tauAnti ⟨P.b - m, by omega⟩⌋ + 1) :
    ((antiRTLSteps k x).numA : ℤ) ≤ ⌊P.tauAnti ⟨P.b - k, by omega⟩⌋ + 1 := by
  induction k, hmk using Nat.le_induction with | base => exact hstart | succ k hmk ih =>
    have := ih (by omega); have hkb : k < P.b := by omega
    have := Int.floor_mono (tauAnti_le P (a := ⟨P.b - k, by omega⟩)
      (b := ⟨P.b - 1 - k, by omega⟩) (by dsimp; omega))
    have hres := (updateAllAnti_numA_le_of_le ⟨P.b - 1 - k, by omega⟩
      (antiRTLSteps k x) (by omega)).2
    rw [← antiRTLSteps_succ x hkb] at hres
    rwa [show (⟨P.b - 1 - k, by omega⟩ : Fin P.b) = ⟨P.b - (k + 1), by omega⟩ from
      Fin.ext (by dsimp; omega)] at hres

/-- Lemma 1: under anticoordinating right-to-left activation, for every
1-based $i \in \{1, \dots, \overleftarrow{a}^{\mathtt{b}}(\mathbf{x}) - 1\}$, either
$\overleftarrow{a}_i(\mathbf{x}) = n_i$ or
$\overleftarrow{A}^i(\mathbf{x}) = \lfloor \tau_i \rfloor + 1$. -/
theorem lem01 (x : State P) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < benchB (antiRTL x)) :
    (antiRTL x).xAnti ⟨i - 1, by have := (benchB_spec (antiRTL x)).2.1; omega⟩ =
        P.nAnti ⟨i - 1, by have := (benchB_spec (antiRTL x)).2.1; omega⟩ ∨
      (antiRTLCount i x : ℤ) =
        ⌊P.tauAnti ⟨i - 1, by have := (benchB_spec (antiRTL x)).2.1; omega⟩⌋ + 1 := by
  set q := benchB (antiRTL x); have hq_le := (benchB_spec (antiRTL x)).2.1
  have hq0 := (benchB_spec (antiRTL x)).2.2; have hi_b : i ≤ P.b := by omega
  have hq_nz : (antiRTL x).xAnti ⟨q - 2, by omega⟩ ≠ 0 := fun hz ↦ by
    have : q ≤ q - 1 := (benchB_le_iff (antiRTL x) (by omega) (by omega)).mpr fun r hr ↦
      (eq_or_lt_of_le hr).elim (fun e ↦ (Fin.ext (by dsimp; omega) : r = ⟨q - 2, by omega⟩) ▸ hz)
        fun _ ↦ hq0 r (by omega)
    omega
  have hq_ag : (antiRTL x).xAnti ⟨q - 2, by omega⟩ =
      (antiRTLSteps (P.b + 1 - (q - 1)) x).xAnti ⟨q - 2, by omega⟩ :=
    antiRTLSteps_agree_of_ge x (by omega) (by dsimp; omega)
  have hi_ag : (antiRTL x).xAnti ⟨i - 1, by omega⟩ =
      (antiRTLSteps (P.b + 1 - i) x).xAnti ⟨i - 1, by omega⟩ :=
    antiRTLSteps_agree_of_ge x (by omega) (by dsimp; omega)
  have hmi_step := antiRTLSteps_one_based x hi1 hi_b; rw [hi_ag, antiRTLCount, hmi_step]
  rcases eq_or_lt_of_le (by omega : i ≤ q - 1) with _ | _
  · exact (updateAllAnti_le_floor_spec (Or.inr (by
      have hid : (⟨i - 1, by omega⟩ : Fin P.b) = ⟨q - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hmi_step, ← hi_ag, hid]; exact hq_nz))).2
  · have hq_step := antiRTLSteps_one_based x (k := q - 1) (by omega) (by omega)
    rw [(Fin.ext (by dsimp; omega) : (⟨q - 1 - 1, by omega⟩ : Fin P.b) = ⟨q - 2, by omega⟩)]
      at hq_step
    have hq_fl : ((antiRTLSteps (P.b + 1 - (q - 1)) x).numA : ℤ) ≤
        ⌊P.tauAnti ⟨P.b - (P.b + 1 - (q - 1)), by omega⟩⌋ + 1 := by
      rw [(Fin.ext (by dsimp; omega) :
        (⟨P.b - (P.b + 1 - (q - 1)), by omega⟩ : Fin P.b) = ⟨q - 2, by omega⟩), hq_step]
      exact (updateAllAnti_le_floor_spec (Or.inr (by rw [← hq_step, ← hq_ag]; exact hq_nz))).1
    have hpre_fl := antiRTLSteps_numA_le_step x (m := P.b + 1 - (q - 1)) (k := P.b - i)
      (by omega) (by omega) (by omega) hq_fl
    rw [(Fin.ext (by dsimp; omega) : (⟨P.b - (P.b - i), by omega⟩ : Fin P.b) = ⟨i, by omega⟩)]
      at hpre_fl
    have := Int.floor_mono
      (tauAnti_le P (a := ⟨i, by omega⟩) (b := ⟨i - 1, by omega⟩) (by dsimp; omega))
    exact (updateAllAnti_le_floor_spec (Or.inl (by omega))).2

theorem antiRTL_preserves_prefix (x : State P) {ζ : ℕ} (hζ : ζ ≤ P.b)
    (hx : ∀ r : Fin P.b, r.val < ζ → x.xAnti r = P.nAnti r)
    (hnum : (x.numA : ℝ) ≤ P.tauAntiExt ζ + 1) :
    antiRTL x = antiRTLSteps (P.b - ζ) x ∧
      (∀ r : Fin P.b, r.val < ζ → (antiRTL x).xAnti r = P.nAnti r) ∧
      ((antiRTL x).numA : ℝ) ≤ P.tauAntiExt ζ + 1 := by
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · have : ((antiRTL x).numA : ℝ) ≤ (P.totalPop : ℝ) :=
      by exact_mod_cast (antiRTL x).numA_le_totalPop
    exact ⟨rfl, fun _ h ↦ by omega, by simpa [Population.tauAntiExt_zero] using by linarith⟩
  · have hτ : P.tauAntiExt ζ = P.tauAnti ⟨ζ - 1, by omega⟩ := by
      have h := P.tauAntiExt_succ ⟨ζ - 1, by omega⟩; rwa [show (ζ - 1) + 1 = ζ by omega] at h
    rw [hτ] at hnum ⊢
    have hnum_z : (x.numA : ℤ) ≤ ⌊P.tauAnti ⟨ζ - 1, by omega⟩⌋ + 1 := by
      by_cases hx0 : x.numA = 0
      · have := Int.floor_nonneg.mpr (P.tauAnti_mem_Icc ⟨ζ - 1, by omega⟩).1; omega
      · have := Int.le_floor.mpr (by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hx0), Nat.cast_one]; linarith :
          ((x.numA - 1 : ℕ) : ℝ) ≤ P.tauAnti ⟨ζ - 1, by omega⟩); omega
    have hbound : ∀ m ≤ P.b - ζ,
        ((antiRTLSteps m x).numA : ℤ) ≤ ⌊P.tauAnti ⟨ζ - 1, by omega⟩⌋ + 1 := fun m hm ↦ by
      induction m with | zero => simpa [antiRTLSteps] using hnum_z | succ m ih =>
        have := ih (Nat.le_of_succ_le hm); rw [antiRTLSteps_succ x (by omega)]
        have := Int.floor_mono (tauAnti_le P (a := ⟨P.b - 1 - m, by omega⟩)
          (b := ⟨ζ - 1, by omega⟩) (by dsimp; omega))
        have := (updateAllAnti_min_le_numA_le_max ⟨P.b - 1 - m, by omega⟩
          (antiRTLSteps m x)).2; omega
    have hfix : ∀ d, P.b - ζ + d ≤ P.b →
        antiRTLSteps (P.b - ζ + d) x = antiRTLSteps (P.b - ζ) x := fun d hd ↦ by
      induction d with | zero => rfl | succ d ih =>
        rw [show P.b - ζ + (d + 1) = (P.b - ζ + d) + 1 from rfl,
          antiRTLSteps_succ x (by omega), ih (by omega)]
        set s := antiRTLSteps (P.b - ζ) x; let r : Fin P.b := ⟨P.b - 1 - (P.b - ζ + d), by omega⟩
        have hs_le : (s.numA : ℤ) ≤ ⌊P.tauAnti ⟨ζ - 1, by omega⟩⌋ + 1 := hbound _ le_rfl
        have := Int.floor_mono (tauAnti_le P (a := ⟨ζ - 1, by omega⟩) (b := r)
          (by dsimp [r]; omega))
        have hs_r : (s.numA : ℝ) ≤ P.tauAnti r + 1 := by
          have : (s.numA : ℝ) ≤ (⌊P.tauAnti r⌋ : ℝ) + 1 :=
            by exact_mod_cast (by omega : (s.numA : ℤ) ≤ ⌊P.tauAnti r⌋ + 1)
          linarith [Int.floor_le (P.tauAnti r)]
        exact updateAllAnti_eq_self_of_xAnti_eq_nAnti r s
          ((antiRTLSteps_xAnti_of_lt x (by dsimp [r]; omega)).trans (hx r (by dsimp [r]; omega)))
          hs_r
    have heq : antiRTL x = antiRTLSteps (P.b - ζ) x := by
      have h := hfix ζ (by omega); rwa [show P.b - ζ + ζ = P.b by omega] at h
    refine ⟨heq, fun r hr ↦ heq ▸ (antiRTLSteps_xAnti_of_lt x (by omega)).trans (hx r hr), ?_⟩
    rw [heq]; have : ((antiRTLSteps (P.b - ζ) x).numA : ℝ) ≤
        (⌊P.tauAnti ⟨ζ - 1, by omega⟩⌋ : ℝ) + 1 := by exact_mod_cast hbound (P.b - ζ) le_rfl
    linarith [Int.floor_le (P.tauAnti ⟨ζ - 1, by omega⟩)]

@[simp] theorem antiLTRRange_xCoord (start len : ℕ) (x : State P) :
    (antiLTRRange start len x).xCoord = x.xCoord := by
  induction len with | zero => rfl | succ len ih =>
    simp only [antiLTRRange]; split_ifs <;> simp [ih]

@[simp] theorem antiLTRFrom_xCoord (i : ℕ) (x : State P) : (antiLTRFrom i x).xCoord = x.xCoord :=
  antiLTRRange_xCoord _ _ x

@[simp] theorem antiLTR_xCoord (x : State P) : (antiLTR x).xCoord = x.xCoord :=
  antiLTRFrom_xCoord 1 x

@[simp] theorem antiLTRCount_zero (x : State P) : antiLTRCount 0 x = x.numA := rfl

@[simp] theorem antiLTRCount_b (x : State P) : antiLTRCount P.b x = (antiLTR x).numA := by
  simp [antiLTRCount, antiLTR, antiLTRFrom]

theorem antiLTRRange_xAnti_of_not_mem (x : State P) {start len : ℕ} {r : Fin P.b}
    (hr : r.val < start ∨ start + len ≤ r.val) :
    (antiLTRRange start len x).xAnti r = x.xAnti r := by
  induction len with | zero => rfl | succ len ih =>
    simp only [antiLTRRange]; split_ifs with h
    · rw [updateAllAnti_xAnti_ne _ _ (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)]
      exact ih (hr.elim Or.inl fun h2 ↦ Or.inr (by omega))
    · exact ih (hr.elim Or.inl fun h2 ↦ Or.inr (by omega))

theorem antiLTRFrom_xAnti_of_lt (x : State P) {a : ℕ} {r : Fin P.b} (hr : r.val + 1 < a) :
    (antiLTRFrom a x).xAnti r = x.xAnti r := antiLTRRange_xAnti_of_not_mem x (Or.inl (by omega))

theorem antiLTRRange_agree_of_lt (x : State P) {start len1 len2 : ℕ} (hle : len1 ≤ len2)
    {r : Fin P.b} (hr : r.val < start + len1) :
    (antiLTRRange start len2 x).xAnti r = (antiLTRRange start len1 x).xAnti r := by
  induction len2, hle using Nat.le_induction with | base => rfl | succ len2 hmk ih =>
    simp only [antiLTRRange]; split_ifs with h
    · rw [updateAllAnti_xAnti_ne _ _ (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)]
      exact ih
    · exact ih

theorem antiLTRRange_one_based (x : State P) {a k : ℕ} (ha : 1 ≤ a) (hak : a ≤ k)
    (hk : k ≤ P.b) : antiLTRRange (a - 1) (k + 1 - a) x =
      updateAllAnti ⟨k - 1, by omega⟩ (antiLTRRange (a - 1) (k - a) x) := by
  have h2 : a - 1 + (k - a) < P.b := by omega
  conv_lhs => rw [show k + 1 - a = (k - a) + 1 by omega]
  rw [antiLTRRange_succ x h2,
    (Fin.ext (by dsimp; omega) : (⟨a - 1 + (k - a), h2⟩ : Fin P.b) = ⟨k - 1, by omega⟩)]

private lemma updateAllAnti_ge_floor_spec {i : Fin P.b} {pre : State P}
    (h : ⌊P.tauAnti i⌋ + 1 ≤ (pre.numA : ℤ) ∨ (updateAllAnti i pre).xAnti i ≠ P.nAnti i) :
    ⌊P.tauAnti i⌋ + 1 ≤ ((updateAllAnti i pre).numA : ℤ) ∧ ((updateAllAnti i pre).xAnti i = 0 ∨
      ((updateAllAnti i pre).numA : ℤ) = ⌊P.tauAnti i⌋ + 1) := by
  rcases lt_or_ge (P.tauAnti i + 1) (pre.numA : ℝ) with hgt | hle1
  · have := updateAllAnti_gt i pre hgt
    exact ⟨by have := Int.floor_lt.mpr this.2.1; omega, this.2.2.1⟩
  · rcases le_or_gt (pre.numA : ℝ) (P.tauAnti i) with hle | hgt0
    · exact h.elim (fun hp ↦ by
        have : (⌊P.tauAnti i⌋ : ℝ) + 1 ≤ (pre.numA : ℝ) := by exact_mod_cast hp
        linarith [Int.lt_floor_add_one (P.tauAnti i)])
        fun hne ↦ ((updateAllAnti_le i pre hle).2.2.1).elim (absurd · hne)
          fun hfl ↦ ⟨le_of_eq hfl.symm, Or.inr hfl⟩
    · have := (updateAllAnti_eq_self i pre hgt0 hle1).2; exact ⟨le_of_eq this.symm, Or.inr this⟩

private lemma antiLTRRange_numA_ge_step (x : State P) {start len1 len2 : ℕ} (h1 : 1 ≤ len1)
    (hle : len1 ≤ len2) (hbd : start + len2 ≤ P.b)
    (hstart : ⌊P.tauAnti ⟨start + len1 - 1, by omega⟩⌋ + 1 ≤
      ((antiLTRRange start len1 x).numA : ℤ)) :
    ⌊P.tauAnti ⟨start + len2 - 1, by omega⟩⌋ + 1 ≤ ((antiLTRRange start len2 x).numA : ℤ) := by
  induction len2, hle using Nat.le_induction with | base => exact hstart | succ len2 hle ih =>
    have := ih (by omega); have hbd' : start + len2 < P.b := by omega
    have := Int.floor_mono (tauAnti_le P (a := ⟨start + len2, hbd'⟩)
      (b := ⟨start + len2 - 1, by omega⟩) (by dsimp; omega))
    have hres := (updateAllAnti_numA_ge_of_ge ⟨start + len2, hbd'⟩
      (antiLTRRange start len2 x) (by omega)).2
    rw [← antiLTRRange_succ x hbd'] at hres
    rwa [show (⟨start + len2, hbd'⟩ : Fin P.b) = ⟨start + (len2 + 1) - 1, by omega⟩ from rfl]
      at hres

theorem lem02_from (x : State P) {a i : ℕ} (ha : 1 ≤ a) (ha_le : a ≤ benchA (antiLTRFrom a x) + 1)
    (hi1 : benchA (antiLTRFrom a x) < i) (hi2 : i ≤ P.b) :
    (antiLTRFrom a x).xAnti ⟨i - 1, by omega⟩ = 0 ∨
      ((antiLTRRange (a - 1) (i + 1 - a) x).numA : ℤ) = ⌊P.tauAnti ⟨i - 1, by omega⟩⌋ + 1 := by
  set y := antiLTRFrom a x; set p := benchA y; have hp_lt : p < P.b := by omega
  have hp_ne : y.xAnti ⟨p, hp_lt⟩ ≠ P.nAnti ⟨p, hp_lt⟩ := fun hN ↦ by
    have := (le_benchA_iff y hp_lt).mpr fun r hr ↦ (Nat.lt_succ_iff_lt_or_eq.mp hr).elim
      (benchA_spec y r) fun e ↦ (Fin.ext e : r = ⟨p, hp_lt⟩) ▸ hN
    omega
  have hp_ag : y.xAnti ⟨p, hp_lt⟩ = (antiLTRRange (a - 1) (p + 1 + 1 - a) x).xAnti ⟨p, hp_lt⟩ :=
    antiLTRRange_agree_of_lt x (by omega) (by dsimp; omega)
  have hi_ag : y.xAnti ⟨i - 1, by omega⟩ =
      (antiLTRRange (a - 1) (i + 1 - a) x).xAnti ⟨i - 1, by omega⟩ :=
    antiLTRRange_agree_of_lt x (by omega) (by dsimp; omega)
  have hi_step := antiLTRRange_one_based x ha (by omega : a ≤ i) hi2; rw [hi_ag, hi_step]
  rcases eq_or_lt_of_le (by omega : p + 1 ≤ i) with _ | _
  · exact (updateAllAnti_ge_floor_spec (Or.inr (by
      have hid : (⟨i - 1, by omega⟩ : Fin P.b) = ⟨p, hp_lt⟩ := Fin.ext (by dsimp; omega)
      rw [← hi_step, ← hi_ag, hid]; exact hp_ne))).2
  · have hp_step := antiLTRRange_one_based x ha (k := p + 1) (by omega) (by omega)
    rw [(Fin.ext (by simp) : (⟨p + 1 - 1, by omega⟩ : Fin P.b) = ⟨p, hp_lt⟩)] at hp_step
    have hp_fl : ⌊P.tauAnti ⟨p, hp_lt⟩⌋ + 1 ≤
        ((antiLTRRange (a - 1) (p + 1 + 1 - a) x).numA : ℤ) := by
      rw [hp_step]
      exact (updateAllAnti_ge_floor_spec (Or.inr (by rw [← hp_step, ← hp_ag]; exact hp_ne))).1
    have hpre_fl := antiLTRRange_numA_ge_step x (start := a - 1) (len1 := p + 1 + 1 - a)
      (len2 := i - a) (by omega) (by omega) (by omega) (by
        rwa [(Fin.ext (by dsimp; omega) :
          (⟨a - 1 + (p + 1 + 1 - a) - 1, by omega⟩ : Fin P.b) = ⟨p, hp_lt⟩)])
    rw [(Fin.ext (by dsimp; omega) :
      (⟨a - 1 + (i - a) - 1, by omega⟩ : Fin P.b) = ⟨i - 1 - 1, by omega⟩)] at hpre_fl
    have := Int.floor_mono (tauAnti_le P (a := ⟨i - 1, by omega⟩)
      (b := ⟨i - 1 - 1, by omega⟩) (by dsimp; omega))
    exact (updateAllAnti_ge_floor_spec (Or.inl (by omega))).2

/-- Lemma 2: under anticoordinating left-to-right activation, for every
1-based $i \in \{\overrightarrow{a}^{\mathtt{a}}(\mathbf{x}) + 1, \dots, b\}$, either
$\overrightarrow{a}_i(\mathbf{x}) = 0$ or
$\overrightarrow{A}^i(\mathbf{x}) = \lfloor \tau_i \rfloor + 1$. -/
theorem lem02 (x : State P) {i : ℕ} (hi1 : benchA (antiLTR x) < i) (hi2 : i ≤ P.b) :
    (antiLTR x).xAnti ⟨i - 1, by omega⟩ = 0 ∨
      (antiLTRCount i x : ℤ) = ⌊P.tauAnti ⟨i - 1, by omega⟩⌋ + 1 := by
  simpa [antiLTR, antiLTRFrom, antiLTRCount] using
    lem02_from x (a := 1) (i := i) le_rfl (by omega) hi1 hi2

theorem antiLTRFrom_preserves_suffix (x : State P) (a : ℕ) {η : ℕ} (hη1 : 1 ≤ η) (hη2 : η ≤ P.b)
    (hx : ∀ r : Fin P.b, η ≤ r.val + 1 → x.xAnti r = 0)
    (hnum : P.tauAnti ⟨η - 1, by omega⟩ < (x.numA : ℝ)) :
    (∀ r : Fin P.b, η ≤ r.val + 1 → (antiLTRFrom a x).xAnti r = 0) ∧
      P.tauAnti ⟨η - 1, by omega⟩ < ((antiLTRFrom a x).numA : ℝ) := by
  suffices ∀ start len : ℕ, (∀ r : Fin P.b, η ≤ r.val + 1 → (antiLTRRange start len x).xAnti r = 0)
      ∧ P.tauAnti ⟨η - 1, by omega⟩ < ((antiLTRRange start len x).numA : ℝ) from
    this (a - 1) (P.b + 1 - a)
  intro start len; induction len with | zero => exact ⟨hx, hnum⟩ | succ len ih =>
    rcases ih with ⟨ih0, ih_num⟩; simp only [antiLTRRange]; split_ifs with h
    · set s := antiLTRRange start len x; let k : Fin P.b := ⟨start + len, h⟩
      by_cases hk : η ≤ k.val + 1
      · have hτ := tauAnti_le P (a := k) (b := ⟨η - 1, by omega⟩) (by dsimp [k] at hk ⊢; omega)
        rw [updateAllAnti_eq_self_of_xAnti_eq_zero k s (ih0 k hk) (lt_of_le_of_lt hτ ih_num)]
        exact ⟨ih0, ih_num⟩
      · refine ⟨fun r hr ↦ ?_, lt_of_lt_of_le (lt_min ih_num (lt_trans (P.tauAnti_strictAnti
            (Fin.lt_def.mpr (by dsimp [k] at hk ⊢; omega) : k < (⟨η - 1, by omega⟩ : Fin P.b)))
            (Int.lt_floor_add_one (P.tauAnti k)))) ?_⟩
        · rw [updateAllAnti_xAnti_ne k s fun e ↦ by
            have := congrArg Fin.val e; dsimp [k] at this hk; omega]
          exact ih0 r hr
        · have hmin := (updateAllAnti_min_le_numA_le_max k s).1
          rcases le_total (s.numA : ℤ) (⌊P.tauAnti k⌋ + 1) with h1 | h2
          · rw [min_eq_left h1] at hmin; exact le_trans (min_le_left _ _) (by exact_mod_cast hmin)
          · rw [min_eq_right h2] at hmin; exact le_trans (min_le_right _ _) (by exact_mod_cast hmin)
    · exact ⟨ih0, ih_num⟩

/-! ### Trajectory Realization of Activation Operators -/

private lemma exists_traj_of_iterS {x : State P} {f : State P → State P} {N : ℕ}
    (hstep : ∀ k < N, IsStep (iterS x f k) (f (iterS x f k))) :
    ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧ traj N = iterS x f N := by
  classical
  let tail : ℕ → State P := Nat.rec (iterS x f N)
    (fun _ cur ↦ Classical.choose (exists_isStep cur))
  refine ⟨fun t ↦ if t ≤ N then iterS x f t else tail (t - N), fun t ↦ ?_, by simp, by simp⟩
  rcases lt_trichotomy t N with ht | rfl | ht
  · simp only [ht.le, show t + 1 ≤ N from ht, ↓reduceIte]; exact hstep t ht
  · simp only [le_rfl, show ¬ (t + 1 ≤ t) by omega, ↓reduceIte, show t + 1 - t = 1 by omega]
    exact Classical.choose_spec (exists_isStep (iterS x f t))
  · simp only [show ¬ (t ≤ N) by omega, show ¬ (t + 1 ≤ N) by omega, ↓reduceIte,
      show t + 1 - N = (t - N) + 1 by omega]
    exact Classical.choose_spec (exists_isStep (tail (t - N)))

private def spliceTraj (traj1 traj2 : ℕ → State P) (N t : ℕ) : State P :=
  if t ≤ N then traj1 t else traj2 (t - N)

private lemma isTrajectory_spliceTraj {traj1 traj2 : ℕ → State P} {N : ℕ}
    (h1 : IsTrajectory traj1) (h2 : IsTrajectory traj2) (hjoin : traj1 N = traj2 0) :
    IsTrajectory (spliceTraj traj1 traj2 N) := by
  intro t; rcases lt_trichotomy t N with ht | rfl | ht
  · simp only [spliceTraj, ht.le, show t + 1 ≤ N from ht, ↓reduceIte]; exact h1 t
  · simp only [spliceTraj, le_rfl, show ¬ (t + 1 ≤ t) by omega, ↓reduceIte,
      show t + 1 - t = 1 by omega, hjoin]; exact h2 0
  · simp only [spliceTraj, show ¬ (t ≤ N) by omega, show ¬ (t + 1 ≤ N) by omega, ↓reduceIte,
      show t + 1 - N = (t - N) + 1 by omega]; exact h2 (t - N)

private lemma spliceTraj_of_le {traj1 traj2 : ℕ → State P} {N t : ℕ} (ht : t ≤ N) :
    spliceTraj traj1 traj2 N t = traj1 t := by simp [spliceTraj, ht]

private lemma spliceTraj_add {traj1 traj2 : ℕ → State P} {N : ℕ} (hjoin : traj1 N = traj2 0)
    (d : ℕ) : spliceTraj traj1 traj2 N (N + d) = traj2 d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [spliceTraj, hjoin]
  · simp [spliceTraj, show ¬ (N + d ≤ N) by omega]

private lemma decStep_ge (get : State P → ℕ) (dec : ∀ s, 0 < get s → State P)
    (cond : State P → Prop) [DecidablePred cond] (x : State P)
    (hdec : ∀ s (h : 0 < get s), get s ≤ get (dec s h) + 1) (k : ℕ) :
    get x ≤ get (iterS x (decStep get dec cond) k) + k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    set s := iterS x (decStep get dec cond) k
    rw [show iterS x (decStep get dec cond) (k + 1) = decStep get dec cond s from rfl]
    by_cases h : 0 < get s <;> by_cases hc : cond s <;>
      simp only [decStep, h, hc, ↓reduceDIte, ↓reduceIte]
    · have := hdec s h; omega
    all_goals omega

private lemma incStep_le (get : State P → ℕ) (cap : ℕ) (inc : ∀ s, get s < cap → State P)
    (cond : State P → Prop) [DecidablePred cond] (y : State P)
    (hinc : ∀ s (h : get s < cap), get (inc s h) ≤ get s + 1) (k : ℕ) :
    get (iterS y (incStep get cap inc cond) k) ≤ get y + k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    set t := iterS y (incStep get cap inc cond) k
    rw [show iterS y (incStep get cap inc cond) (k + 1) = incStep get cap inc cond t from rfl]
    by_cases h : get t < cap <;> by_cases hc : cond t <;>
      simp only [incStep, h, hc, ↓reduceDIte, ↓reduceIte]
    · have := hinc t h; omega
    all_goals omega

/-- Updating all `n_i` agents of anticoordinator type `i` is realized by an asynchronous
trajectory of length `P.nAnti i`. -/
theorem exists_isTrajectory_updateAllAnti (i : Fin P.b) (x : State P) :
    ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧
      traj (P.nAnti i) = updateAllAnti i x := by
  set s1 := iterS x (subAntiStep i) (x.xAnti i)
  obtain ⟨t1, ht1, h10, h1end⟩ := exists_traj_of_iterS (x := x) (f := subAntiStep i)
    (N := x.xAnti i) fun k hk ↦ by
      set cur := iterS x (subAntiStep i) k
      have hge := decStep_ge (fun s ↦ s.xAnti i) (fun s h ↦ s.subAnti i h)
        (fun s ↦ P.tauAnti i + 1 < (s.numA : ℝ)) x (fun s h ↦ by simp; omega) k
      have hA : 0 < cur.xAnti i := by dsimp [cur, subAntiStep] at hge ⊢; omega
      refine ⟨⟨.anti i, .A⟩, hA, ?_⟩; have hiff := ((lem_updateRule cur).1 i hA).2
      change (if Activation.nextStrategy cur ⟨.anti i, .A⟩ = .B then cur.subAnti i hA else cur) = _
      simp only [subAntiStep, decStep, hA, ↓reduceDIte]
      by_cases hc : P.tauAnti i + 1 < (cur.numA : ℝ) <;> simp [hc, hiff.mpr, mt hiff.mp]
  obtain ⟨t2, ht2, h20, h2end⟩ := exists_traj_of_iterS (x := s1) (f := addAntiStep i)
    (N := P.nAnti i - x.xAnti i) fun k hk ↦ by
      set cur := iterS s1 (addAntiStep i) k
      have hs1 : s1.xAnti i ≤ x.xAnti i := (rec_subAnti_inv i x (x.xAnti i)).2.1
      have hle := incStep_le (fun s ↦ s.xAnti i) (P.nAnti i) (fun s h ↦ s.addAnti i h)
        (fun s ↦ (s.numA : ℝ) ≤ P.tauAnti i) s1 (fun s h ↦ by simp) k
      have hB : cur.xAnti i < P.nAnti i := by
        have := x.hxAnti i; dsimp [cur, addAntiStep] at hle ⊢; omega
      refine ⟨⟨.anti i, .B⟩, hB, ?_⟩; have hiff := ((lem_updateRule cur).2.1 i).2
      change (if Activation.nextStrategy cur ⟨.anti i, .B⟩ = .A then cur.addAnti i hB else cur) = _
      simp only [addAntiStep, incStep, hB, ↓reduceDIte]
      by_cases hc : (cur.numA : ℝ) ≤ P.tauAnti i <;> simp [hc, hiff.mpr, mt hiff.mp]
  have hjoin : t1 (x.xAnti i) = t2 0 := h1end.trans h20.symm
  refine ⟨spliceTraj t1 t2 (x.xAnti i), isTrajectory_spliceTraj ht1 ht2 hjoin,
    by rw [spliceTraj_of_le (Nat.zero_le _), h10], ?_⟩
  rw [← Nat.add_sub_of_le (x.hxAnti i), spliceTraj_add hjoin, h2end, ← updateAllAnti_eq_recs]

/-- Updating all `n'_j` agents of coordinator type `j` is realized by an asynchronous
trajectory of length `P.nCoord j`. -/
theorem exists_isTrajectory_updateAllCoord (j : Fin P.b') (x : State P) :
    ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧
      traj (P.nCoord j) = updateAllCoord j x := by
  set s1 := iterS x (subCoordStep j) (x.xCoord j)
  obtain ⟨t1, ht1, h10, h1end⟩ := exists_traj_of_iterS (x := x) (f := subCoordStep j)
    (N := x.xCoord j) fun k hk ↦ by
      set cur := iterS x (subCoordStep j) k
      have hge := decStep_ge (fun s ↦ s.xCoord j) (fun s h ↦ s.subCoord j h)
        (fun s ↦ (s.numA : ℝ) < P.tauCoord j + 1) x (fun s h ↦ by simp; omega) k
      have hA : 0 < cur.xCoord j := by dsimp [cur, subCoordStep] at hge ⊢; omega
      refine ⟨⟨.coord j, .A⟩, hA, ?_⟩; have hiff := ((lem_updateRule cur).2.2.1 j hA).2
      change (if Activation.nextStrategy cur ⟨.coord j, .A⟩ = .B then
        cur.subCoord j hA else cur) = _
      simp only [subCoordStep, decStep, hA, ↓reduceDIte]
      by_cases hc : (cur.numA : ℝ) < P.tauCoord j + 1 <;> simp [hc, hiff.mpr, mt hiff.mp]
  obtain ⟨t2, ht2, h20, h2end⟩ := exists_traj_of_iterS (x := s1) (f := addCoordStep j)
    (N := P.nCoord j - x.xCoord j) fun k hk ↦ by
      set cur := iterS s1 (addCoordStep j) k
      have hs1 : s1.xCoord j ≤ x.xCoord j := (rec_subCoord_inv j x (x.xCoord j)).2.1
      have hle := incStep_le (fun s ↦ s.xCoord j) (P.nCoord j) (fun s h ↦ s.addCoord j h)
        (fun s ↦ P.tauCoord j ≤ (s.numA : ℝ)) s1 (fun s h ↦ by simp) k
      have hB : cur.xCoord j < P.nCoord j := by
        have := x.hxCoord j; dsimp [cur, addCoordStep] at hle ⊢; omega
      refine ⟨⟨.coord j, .B⟩, hB, ?_⟩; have hiff := ((lem_updateRule cur).2.2.2 j).1
      change (if Activation.nextStrategy cur ⟨.coord j, .B⟩ = .A then
        cur.addCoord j hB else cur) = _
      simp only [addCoordStep, incStep, hB, ↓reduceDIte]
      by_cases hc : P.tauCoord j ≤ (cur.numA : ℝ) <;> simp [hc, hiff.mpr, mt hiff.mp]
  have hjoin : t1 (x.xCoord j) = t2 0 := h1end.trans h20.symm
  refine ⟨spliceTraj t1 t2 (x.xCoord j), isTrajectory_spliceTraj ht1 ht2 hjoin,
    by rw [spliceTraj_of_le (Nat.zero_le _), h10], ?_⟩
  rw [← Nat.add_sub_of_le (x.hxCoord j), spliceTraj_add hjoin, h2end, ← updateAllCoord_eq_recs]

/-- Coordinating right-to-left activation $\overleftarrow{\mathbf{c}}$ is realized by an
asynchronous trajectory of length $\sum_{j=1}^{b'} n'_j$. -/
theorem exists_isTrajectory_coordRTL (x : State P) :
    ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧
      traj (∑ j, P.nCoord j) = coordRTL x := by
  suffices ∀ m ≤ P.b', ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧
      traj (P.sumNCoordLt m) = coordRTLPrefix m x by
    obtain ⟨traj, htraj, h0, hend⟩ := this P.b' le_rfl
    have hb : P.sumNCoordLt P.b' = ∑ j, P.nCoord j := by
      change ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < P.b'), P.nCoord j = _
      congr 1; ext j; simp
    exact ⟨traj, htraj, h0, by rwa [← hb]⟩
  intro m hm; induction m with
  | zero =>
    obtain ⟨traj, htraj, h0, _⟩ := exists_traj_of_iterS (x := x) (f := id) (N := 0)
      fun _ hk ↦ by omega
    have hz : P.sumNCoordLt 0 = 0 := by
      change ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < 0), P.nCoord j = 0; simp
    exact ⟨traj, htraj, h0, by rw [hz, h0]; rfl⟩
  | succ m ih =>
    have hm_lt : m < P.b' := by omega
    obtain ⟨t1, ht1, h10, h1end⟩ := ih (by omega)
    obtain ⟨t2, ht2, h20, h2end⟩ := exists_isTrajectory_updateAllCoord ⟨m, hm_lt⟩
      (coordRTLPrefix m x)
    have hjoin : t1 (P.sumNCoordLt m) = t2 0 := h1end.trans h20.symm
    have hsum : P.sumNCoordLt (m + 1) = P.sumNCoordLt m + P.nCoord ⟨m, hm_lt⟩ := by
      change ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < m + 1), P.nCoord j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < m), P.nCoord j) + _
      have hset : Finset.univ.filter (fun j : Fin P.b' ↦ j.val < m + 1) =
          insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun j : Fin P.b' ↦ j.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
    exact ⟨spliceTraj t1 t2 (P.sumNCoordLt m), isTrajectory_spliceTraj ht1 ht2 hjoin,
      by rw [spliceTraj_of_le (Nat.zero_le _), h10],
      by rw [hsum, spliceTraj_add hjoin, h2end]; simp [coordRTLPrefix, hm_lt]⟩

/-- Coordinating left-to-right activation $\overrightarrow{\mathbf{c}}$ is realized by an
asynchronous trajectory of length $\sum_{j=1}^{b'} n'_j$. -/
theorem exists_isTrajectory_coordLTR (x : State P) :
    ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧
      traj (∑ j, P.nCoord j) = coordLTR x := by
  let sumGe (d : ℕ) : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ d ≤ j.val), P.nCoord j
  suffices ∀ m ≤ P.b', ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧
      traj (sumGe (P.b' - m)) = coordLTRSteps m x by
    obtain ⟨traj, htraj, h0, hend⟩ := this P.b' le_rfl
    have hall : sumGe (P.b' - P.b') = ∑ j, P.nCoord j := by
      dsimp [sumGe]; congr 1; ext j; simp
    exact ⟨traj, htraj, h0, by rwa [← hall]⟩
  intro m hm; induction m with
  | zero =>
    obtain ⟨traj, htraj, h0, _⟩ := exists_traj_of_iterS (x := x) (f := id) (N := 0)
      fun _ hk ↦ by omega
    have h0sum : sumGe (P.b' - 0) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega
    exact ⟨traj, htraj, h0, by rw [h0sum, h0]; rfl⟩
  | succ m ih =>
    have hm_lt : m < P.b' := by omega
    obtain ⟨t1, ht1, h10, h1end⟩ := ih (by omega)
    let jm : Fin P.b' := ⟨P.b' - 1 - m, by omega⟩
    obtain ⟨t2, ht2, h20, h2end⟩ := exists_isTrajectory_updateAllCoord jm (coordLTRSteps m x)
    have hjoin : t1 (sumGe (P.b' - m)) = t2 0 := h1end.trans h20.symm
    have hsum : sumGe (P.b' - (m + 1)) = sumGe (P.b' - m) + P.nCoord jm := by
      dsimp [sumGe]
      have hset : Finset.univ.filter (fun j : Fin P.b' ↦ P.b' - (m + 1) ≤ j.val) =
          insert jm (Finset.univ.filter (fun j : Fin P.b' ↦ P.b' - m ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jm]; omega
      rw [hset, Finset.sum_insert (by simp [jm]; omega), add_comm]
    exact ⟨spliceTraj t1 t2 (sumGe (P.b' - m)), isTrajectory_spliceTraj ht1 ht2 hjoin,
      by rw [spliceTraj_of_le (Nat.zero_le _), h10],
      by rw [hsum, spliceTraj_add hjoin, h2end]; simp [coordLTRSteps, hm_lt, jm]⟩

private lemma sumNAntiIcc_eq_zero_of_gt {a b : ℕ} (h : b < a) : P.sumNAntiIcc a b = 0 :=
  Finset.sum_eq_zero fun r hr ↦ by have := (Finset.mem_filter.mp hr).2; omega

private lemma sumNAntiIcc_one_b_eq : P.sumNAntiIcc 1 P.b = ∑ r, P.nAnti r := by
  change ∑ r ∈ Finset.univ.filter (fun r : Fin P.b ↦ 1 ≤ r.val + 1 ∧ r.val + 1 ≤ P.b),
    P.nAnti r = _
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have := r.isLt; omega

/-- Anticoordinating right-to-left activation $\overleftarrow{\mathbf{a}}$ is realized by an
asynchronous trajectory of length $\sum_{i=1}^b n_i$ whose intermediate counts match
$\overleftarrow{A}^i$. -/
theorem exists_isTrajectory_antiRTL (x : State P) :
    ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧
      traj (∑ i, P.nAnti i) = antiRTL x ∧
      ∀ i, 1 ≤ i → i ≤ P.b → (traj (P.sumNAntiIcc i P.b)).numA = antiRTLCount i x := by
  suffices ∀ m ≤ P.b, ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧
      ∀ k ≤ m, traj (P.sumNAntiIcc (P.b + 1 - k) P.b) = antiRTLSteps k x by
    obtain ⟨traj, htraj, h0, hsnap⟩ := this P.b le_rfl
    refine ⟨traj, htraj, h0, ?_, fun i hi1 hi2 ↦ ?_⟩
    · have hb := hsnap P.b le_rfl
      rwa [show P.b + 1 - P.b = 1 by omega, sumNAntiIcc_one_b_eq] at hb
    · have hi := hsnap (P.b + 1 - i) (by omega)
      rw [show P.b + 1 - (P.b + 1 - i) = i by omega] at hi; rw [hi]; rfl
  intro m hm; induction m with
  | zero =>
    obtain ⟨traj, htraj, h0, _⟩ := exists_traj_of_iterS (x := x) (f := id) (N := 0)
      fun _ hk ↦ by omega
    refine ⟨traj, htraj, h0, fun k hk ↦ ?_⟩; obtain rfl : k = 0 := by omega
    rw [Nat.sub_zero, sumNAntiIcc_eq_zero_of_gt (by omega), h0]; rfl
  | succ m ih =>
    have hm_lt : m < P.b := by omega
    obtain ⟨t1, ht1, h10, h1snap⟩ := ih (by omega)
    let rm : Fin P.b := ⟨P.b - 1 - m, by omega⟩
    let N := P.sumNAntiIcc (P.b + 1 - m) P.b
    obtain ⟨t2, ht2, h20, h2end⟩ := exists_isTrajectory_updateAllAnti rm (antiRTLSteps m x)
    have hjoin : t1 N = t2 0 := (h1snap m le_rfl).trans h20.symm
    refine ⟨spliceTraj t1 t2 N, isTrajectory_spliceTraj ht1 ht2 hjoin,
      by rw [spliceTraj_of_le (Nat.zero_le _), h10], fun k hk ↦ ?_⟩
    rcases Nat.le_succ_iff.mp hk with hkle | rfl
    · have hmono : P.sumNAntiIcc (P.b + 1 - k) P.b ≤ N :=
        Finset.sum_le_sum_of_subset fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
      rw [spliceTraj_of_le hmono]; exact h1snap k hkle
    · have hsum : P.sumNAntiIcc (P.b + 1 - (m + 1)) P.b = N + P.nAnti rm := by
        dsimp [N]
        change ∑ r ∈ Finset.univ.filter _, P.nAnti r =
          (∑ r ∈ Finset.univ.filter _, P.nAnti r) + P.nAnti rm
        have hset : Finset.univ.filter
            (fun r : Fin P.b ↦ P.b + 1 - (m + 1) ≤ r.val + 1 ∧ r.val + 1 ≤ P.b) =
            insert rm (Finset.univ.filter
              (fun r : Fin P.b ↦ P.b + 1 - m ≤ r.val + 1 ∧ r.val + 1 ≤ P.b)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rm]; have := r.isLt; omega
        rw [hset, Finset.sum_insert (by simp [rm]; omega), add_comm]
      rw [hsum, spliceTraj_add hjoin, h2end, antiRTLSteps_succ x hm_lt]

private lemma exists_isTrajectory_antiLTRRange (x : State P) {start len : ℕ}
    (hbd : start + len ≤ P.b) :
    ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧
      ∀ k ≤ len, traj (P.sumNAntiIcc (start + 1) (start + k)) = antiLTRRange start k x := by
  induction len with
  | zero =>
    obtain ⟨traj, htraj, h0, _⟩ := exists_traj_of_iterS (x := x) (f := id) (N := 0)
      fun _ hk ↦ by omega
    refine ⟨traj, htraj, h0, fun k hk ↦ ?_⟩; obtain rfl : k = 0 := by omega
    rw [Nat.add_zero, sumNAntiIcc_eq_zero_of_gt (by omega), h0]; rfl
  | succ len ih =>
    have hlt : start + len < P.b := by omega
    obtain ⟨t1, ht1, h10, h1snap⟩ := ih (by omega)
    let rl : Fin P.b := ⟨start + len, hlt⟩
    let N := P.sumNAntiIcc (start + 1) (start + len)
    obtain ⟨t2, ht2, h20, h2end⟩ := exists_isTrajectory_updateAllAnti rl
      (antiLTRRange start len x)
    have hjoin : t1 N = t2 0 := (h1snap len le_rfl).trans h20.symm
    refine ⟨spliceTraj t1 t2 N, isTrajectory_spliceTraj ht1 ht2 hjoin,
      by rw [spliceTraj_of_le (Nat.zero_le _), h10], fun k hk ↦ ?_⟩
    rcases Nat.le_succ_iff.mp hk with hkle | rfl
    · have hmono : P.sumNAntiIcc (start + 1) (start + k) ≤ N :=
        Finset.sum_le_sum_of_subset fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
      rw [spliceTraj_of_le hmono]; exact h1snap k hkle
    · have hsum : P.sumNAntiIcc (start + 1) (start + (len + 1)) = N + P.nAnti rl := by
        dsimp [N]
        change ∑ r ∈ Finset.univ.filter _, P.nAnti r =
          (∑ r ∈ Finset.univ.filter _, P.nAnti r) + P.nAnti rl
        have hset : Finset.univ.filter
            (fun r : Fin P.b ↦ start + 1 ≤ r.val + 1 ∧ r.val + 1 ≤ start + (len + 1)) =
            insert rl (Finset.univ.filter
              (fun r : Fin P.b ↦ start + 1 ≤ r.val + 1 ∧ r.val + 1 ≤ start + len)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rl]; omega
        rw [hset, Finset.sum_insert (by simp [rl]), add_comm]
      rw [hsum, spliceTraj_add hjoin, h2end, antiLTRRange_succ x hlt]

/-- Anticoordinating left-to-right activation $\overrightarrow{\mathbf{a}}$ is realized by an
asynchronous trajectory of length $\sum_{i=1}^b n_i$ whose intermediate counts match
$\overrightarrow{A}^i$. -/
theorem exists_isTrajectory_antiLTR (x : State P) :
    ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧
      traj (∑ i, P.nAnti i) = antiLTR x ∧
      ∀ i, 1 ≤ i → i ≤ P.b → (traj (P.sumNAntiLt i)).numA = antiLTRCount i x := by
  obtain ⟨traj, htraj, h0, hsnap⟩ :=
    exists_isTrajectory_antiLTRRange x (start := 0) (len := P.b) (by omega)
  refine ⟨traj, htraj, h0, ?_, fun i _ hi2 ↦ ?_⟩
  · simpa [sumNAntiIcc_one_b_eq, antiLTR, antiLTRFrom] using hsnap P.b le_rfl
  · have hi := hsnap i hi2
    have hlt_eq : P.sumNAntiLt i = P.sumNAntiIcc 1 (0 + i) := by
      change ∑ r ∈ Finset.univ.filter _, P.nAnti r = ∑ r ∈ Finset.univ.filter _, P.nAnti r
      congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hlt_eq, hi]; rfl

/-- Anticoordinating left-to-right activation $\overrightarrow{\mathbf{a}}^i$ starting from
1-based type `i` is realized by an asynchronous trajectory of length $\sum_{k=i}^b n_k$. -/
theorem exists_isTrajectory_antiLTRFrom (x : State P) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ P.b) :
    ∃ traj : ℕ → State P, IsTrajectory traj ∧ traj 0 = x ∧
      traj (P.sumNAntiIcc i P.b) = antiLTRFrom i x := by
  obtain ⟨traj, htraj, h0, hsnap⟩ :=
    exists_isTrajectory_antiLTRRange x (start := i - 1) (len := P.b + 1 - i) (by omega)
  have hend := hsnap (P.b + 1 - i) le_rfl
  rw [show i - 1 + 1 = i by omega, show i - 1 + (P.b + 1 - i) = P.b by omega] at hend
  exact ⟨traj, htraj, h0, hend⟩

end Activations

end Papers.arxiv_2202_00223
