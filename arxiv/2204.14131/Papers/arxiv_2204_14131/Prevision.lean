module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Angelo Gilio, Lluis Godo,
   Giuseppe Sanfilippo, "Compound conditionals as random quantities and Boolean algebras",
   arXiv:2204.14131, https://arxiv.org/abs/2204.14131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14131.Reducts

/-!
# Conditional Previsions and Associated Conditional Random Quantities

This module formalizes Section 2 and the probabilistic semantics of Section 3 of
Tommaso Flaminio, Angelo Gilio, Lluis Godo, and Giuseppe Sanfilippo,
*"Compound conditionals as random quantities and Boolean algebras"* (`arXiv:2204.14131`):

1. **Conditional previsions (`condPrev`, `eventIndicator`, Definition 3.4 & Section 2.1)**:
   conditional prevision `\mathbb{P}(X \mid b)` of a random quantity `X : Atom A → ℝ`, de Finetti's
   fixed-point formulation `\mathbb{P}(Z X_H + z X_{\overline{H}}) = \mathbb{P}(Z \mid H) = z`
   (Eqs. `(1)`–`(4)`), and linearity/monotonicity properties.
2. **Compound conditional random quantities (`condPrevTerm`, `randQty`, Definition 3.5)**:
   well-founded recursive definition of `X_t` and `\mathbb{P}^c(X_t) = \mathbb{P}(X_t \mid
   \mathbf{b}(t))`, the identity `\mathbb{P}(X_t) = \mathbb{P}^c(X_t)` (Eq. `(7)`), the
   partition decomposition over proper reducts, the zero-prevision betting balance remark,
   and closed-form evaluations from Section 2.2 and Examples 3.6–3.9.

## Main declarations

- `Papers.«arxiv-2204.14131».condPrev`, `Papers.«arxiv-2204.14131».eventIndicator`
- `Papers.«arxiv-2204.14131».deFinetti_condPrev_eq`,
  `Papers.«arxiv-2204.14131».deFinetti_coherence_iff`,
  `Papers.«arxiv-2204.14131».condPrevTerm`, `Papers.«arxiv-2204.14131».randQty`
- `Papers.«arxiv-2204.14131».condPrev_randQty_of_antecedentJoin_le`,
  `Papers.«arxiv-2204.14131».uncondPrev_randQty_eq_condPrevTerm`,
  `Papers.«arxiv-2204.14131».bettingBalance_prevision_eq_zero`
- `Papers.«arxiv-2204.14131».randQty_basicTerm`,
  `Papers.«arxiv-2204.14131».randQty_compl_basicTerm`,
  `Papers.«arxiv-2204.14131».condPrevTerm_inf_basicTerm`,
  `Papers.«arxiv-2204.14131».randQty_inf_basicTerm`,
  `Papers.«arxiv-2204.14131».randQty_inf_chain`,
  `Papers.«arxiv-2204.14131».randQty_inf_same_antecedent`,
  `Papers.«arxiv-2204.14131».ex3_9_randQty`

## Source correspondence

- `main.tex` (`arXiv:2204.14131`):
  - Section 2.1 (`\label{SEC:DEFIN}`, Eqs. `(1)`–`(4)`, lines 199–266):
    `deFinetti_condPrev_eq`, `deFinetti_uncondPrev_eq`, `deFinetti_coherence_iff`.
  - Section 3, Definition 3.4 (lines 530–534): `condPrev`, `eventIndicator`.
  - Section 3, Definition 3.5 and Eq. `(7)` (lines 541–615, 815–855): `condPrevTerm`, `randQty`,
    `randQty_apply`, `uncondPrev_randQty_eq_condPrevTerm`, `bettingBalance_prevision_eq_zero`,
    `randQty_partition_sum`.
  - Section 2.2 and Examples 3.6–3.9 (lines 345–451, 619–808): `randQty_basicTerm`,
    `randQty_compl_basicTerm`, `condPrevTerm_inf_basicTerm`, `condPrevTerm_inf_basicTerm_div`,
    `randQty_inf_basicTerm`, `randQty_inf_chain`, `randQty_inf_same_antecedent`, `ex3_9_randQty`
    (in Example 3.9, `main.tex` line 795 prints `\bar{e}b` in place of `\bar{e}f`;
    `ex3_9_randQty` formalizes the corrected condition `w \models ab(cd \lor \bar{e}f)`).
-/

public section

namespace Papers.arxiv_2204_14131

section Prevision

variable {A : Type*} [BooleanAlgebra A]

/-- Conditional prevision `\mathbb{P}(X \mid b) = \sum_{w \in \Omega} X(w) P(w \mid b)` of a
random quantity `X : Atom A → ℝ` given an event `b \in A'`. -/
noncomputable def condPrev [Finite A] (P : CondProb A) (X : Atom A → ℝ) (b : NonBot A) : ℝ :=
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  ∑ w : Atom A, X w * P.eval w.1 b

/-- Definitional unfolding of `condPrev`. -/
lemma condPrev_def [Finite A] (P : CondProb A) (X : Atom A → ℝ) (b : NonBot A) :
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    condPrev P X b = ∑ w : Atom A, X w * P.eval w.1 b := by
  rfl

theorem condPrev_eq_sum_models [Finite A] (P : CondProb A) (X : Atom A → ℝ) (b : NonBot A) :
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    let _ := Classical.propDecidable
    condPrev P X b = ∑ w : Atom A, if Models w b.1 then X w * P.eval w.1 b else 0 := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  rw [condPrev_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : Models w b.1
  · simp [hw]
  · simp [hw, P.eval_eq_zero_of_not_models hw]

theorem condPrev_congr_on_models [Finite A] (P : CondProb A) {X Y : Atom A → ℝ} {b : NonBot A}
    (h : ∀ w : Atom A, Models w b.1 → X w = Y w) : condPrev P X b = condPrev P Y b := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  rw [condPrev_eq_sum_models, condPrev_eq_sum_models]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · rw [h w hw]
  · rfl

@[simp] theorem condPrev_const [Finite A] (P : CondProb A) (c : ℝ) (b : NonBot A) :
    condPrev P (fun _ ↦ c) b = c := by
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  rw [condPrev_def, ← Finset.mul_sum, P.sum_atoms_eq_one b, mul_one]

@[grind =] theorem condPrev_zero [Finite A] (P : CondProb A) (b : NonBot A) :
    condPrev P (fun _ ↦ 0) b = 0 := condPrev_const P 0 b

@[grind =] theorem condPrev_one [Finite A] (P : CondProb A) (b : NonBot A) :
    condPrev P (fun _ ↦ 1) b = 1 := condPrev_const P 1 b

theorem condPrev_add [Finite A] (P : CondProb A) (X Y : Atom A → ℝ) (b : NonBot A) :
    condPrev P (fun w ↦ X w + Y w) b = condPrev P X b + condPrev P Y b := by
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  simp [condPrev_def, add_mul, Finset.sum_add_distrib]

theorem condPrev_sub [Finite A] (P : CondProb A) (X Y : Atom A → ℝ) (b : NonBot A) :
    condPrev P (fun w ↦ X w - Y w) b = condPrev P X b - condPrev P Y b := by
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  simp [condPrev_def, sub_mul, Finset.sum_sub_distrib]

theorem condPrev_smul [Finite A] (P : CondProb A) (c : ℝ) (X : Atom A → ℝ) (b : NonBot A) :
    condPrev P (fun w ↦ c * X w) b = c * condPrev P X b := by
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  simp [condPrev_def, mul_assoc, Finset.mul_sum]

theorem condPrev_one_sub [Finite A] (P : CondProb A) (X : Atom A → ℝ) (b : NonBot A) :
    condPrev P (fun w ↦ 1 - X w) b = 1 - condPrev P X b := by
  rw [condPrev_sub, condPrev_one]

theorem condPrev_mono [Finite A] (P : CondProb A) {X Y : Atom A → ℝ} {b : NonBot A}
    (h : ∀ w : Atom A, Models w b.1 → X w ≤ Y w) : condPrev P X b ≤ condPrev P Y b := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  rw [condPrev_eq_sum_models, condPrev_eq_sum_models]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  split_ifs with hw
  · exact mul_le_mul_of_nonneg_right (h w hw) (P.eval_nonneg w.1 b)
  · exact le_rfl

theorem condPrev_nonneg [Finite A] (P : CondProb A) {X : Atom A → ℝ} {b : NonBot A}
    (h : ∀ w : Atom A, Models w b.1 → 0 ≤ X w) : 0 ≤ condPrev P X b := by
  simpa using condPrev_mono P h

theorem condPrev_le_one [Finite A] (P : CondProb A) {X : Atom A → ℝ} {b : NonBot A}
    (h : ∀ w : Atom A, Models w b.1 → X w ≤ 1) : condPrev P X b ≤ 1 := by
  simpa using condPrev_mono P h

/-- Indicator function `X_a : Atom A → ℝ` of an event `a : A`. -/
noncomputable def eventIndicator (a : A) (w : Atom A) : ℝ :=
  let _ := Classical.propDecidable (Models w a)
  if Models w a then 1 else 0

/-- Definitional unfolding of `eventIndicator`. -/
lemma eventIndicator_def (a : A) (w : Atom A) :
    let _ := Classical.propDecidable (Models w a)
    eventIndicator a w = if Models w a then 1 else 0 := by
  rfl

theorem eventIndicator_of_models {a : A} {w : Atom A} (h : Models w a) :
    eventIndicator a w = 1 := by
  simp [eventIndicator_def, h]

theorem eventIndicator_of_not_models {a : A} {w : Atom A} (h : ¬ Models w a) :
    eventIndicator a w = 0 := by
  simp [eventIndicator_def, h]

theorem condPrev_eventIndicator [Finite A] (P : CondProb A) (a : A) (b : NonBot A) :
    condPrev P (eventIndicator a) b = P.eval a b := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  rw [condPrev_def, P.eval_eq_sum_atoms a b]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : Models w a
  · simp [eventIndicator_of_models hw, hw]
  · simp [eventIndicator_of_not_models hw, hw]

/-- For every `y : ℝ`, the conditional prevision
`\mathbb{P}(Z \cdot X_H + y X_{\overline{H}} \mid H)` equals `\mathbb{P}(Z \mid H)`. -/
theorem deFinetti_condPrev_eq [Finite A] (P : CondProb A) (Z : Atom A → ℝ) (H : NonBot A)
    (y : ℝ) :
    condPrev P (fun w ↦ Z w * eventIndicator H.1 w + y * eventIndicator H.1ᶜ w) H =
      condPrev P Z H := by
  refine condPrev_congr_on_models P fun w hw ↦ ?_
  have hnc : ¬ Models w H.1ᶜ := fun hc ↦ (models_compl_iff.mp hc) hw
  rw [eventIndicator_of_models hw, eventIndicator_of_not_models hnc]
  ring

/-- Fixed-point property of de Finetti's conditional prevision: with `z = \mathbb{P}(Z \mid H)`,
both the unconditional and `H`-conditional previsions of `Z \cdot X_H + z X_{\overline{H}}`
equal `z`. -/
theorem deFinetti_uncondPrev_eq [Finite A] [Nontrivial A] (P : CondProb A)
    (Z : Atom A → ℝ) (H : NonBot A) :
    let z := condPrev P Z H
    let ZH : Atom A → ℝ := fun w ↦ Z w * eventIndicator H.1 w + z * eventIndicator H.1ᶜ w
    condPrev P ZH ⟨⊤, top_ne_bot⟩ = z ∧ condPrev P ZH H = z := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  intro z ZH
  refine ⟨?_, deFinetti_condPrev_eq P Z H z⟩
  have h1 : ∑ w : Atom A, (Z w * eventIndicator H.1 w) * P.eval w.1 ⟨⊤, top_ne_bot⟩ =
      z * P.eval H.1 ⟨⊤, top_ne_bot⟩ := by
    calc
      ∑ w : Atom A, (Z w * eventIndicator H.1 w) * P.eval w.1 ⟨⊤, top_ne_bot⟩
        = ∑ w : Atom A, (if Models w H.1 then Z w * P.eval w.1 ⟨⊤, top_ne_bot⟩ else 0) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : Models w H.1
          · simp [eventIndicator_of_models hw, hw]
          · simp [eventIndicator_of_not_models hw, hw]
      _ = ∑ w : Atom A, (if Models w H.1 then Z w * (P.eval w.1 H * P.eval H.1 ⟨⊤, top_ne_bot⟩)
            else 0) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs with hw
          · rw [P.eval_mul_of_le (models_iff.mp hw) le_top]
          · rfl
      _ = (∑ w : Atom A, if Models w H.1 then Z w * P.eval w.1 H else 0) *
            P.eval H.1 ⟨⊤, top_ne_bot⟩ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs <;> ring
      _ = z * P.eval H.1 ⟨⊤, top_ne_bot⟩ := by rw [← condPrev_eq_sum_models]
  have h2 : ∑ w : Atom A, (z * eventIndicator H.1ᶜ w) * P.eval w.1 ⟨⊤, top_ne_bot⟩ =
      z * P.eval H.1ᶜ ⟨⊤, top_ne_bot⟩ := by
    calc
      ∑ w : Atom A, (z * eventIndicator H.1ᶜ w) * P.eval w.1 ⟨⊤, top_ne_bot⟩
        = z * ∑ w : Atom A, eventIndicator H.1ᶜ w * P.eval w.1 ⟨⊤, top_ne_bot⟩ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
      _ = z * condPrev P (eventIndicator H.1ᶜ) ⟨⊤, top_ne_bot⟩ := rfl
      _ = z * P.eval H.1ᶜ ⟨⊤, top_ne_bot⟩ := by rw [condPrev_eventIndicator]
  rw [condPrev_def]
  calc
    ∑ w : Atom A, ZH w * P.eval w.1 ⟨⊤, top_ne_bot⟩
      = (∑ w : Atom A, (Z w * eventIndicator H.1 w) * P.eval w.1 ⟨⊤, top_ne_bot⟩) +
          ∑ w : Atom A, (z * eventIndicator H.1ᶜ w) * P.eval w.1 ⟨⊤, top_ne_bot⟩ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ by dsimp only [ZH]; ring
    _ = z * P.eval H.1 ⟨⊤, top_ne_bot⟩ + z * P.eval H.1ᶜ ⟨⊤, top_ne_bot⟩ := by rw [h1, h2]
    _ = z := by rw [P.eval_compl]; ring

/-- Uniqueness of de Finetti's conditional prevision `z = \mathbb{P}(Z \mid H)` from the
called-off bet coherence condition given `H`. -/
theorem deFinetti_coherence_iff [Finite A] (P : CondProb A) (Z : Atom A → ℝ) (H : NonBot A)
    (y : ℝ) :
    condPrev P (fun w ↦ Z w * eventIndicator H.1 w + y * eventIndicator H.1ᶜ w) H = y ↔
      y = condPrev P Z H := by
  rw [deFinetti_condPrev_eq, eq_comm]

end Prevision

section RandQty

variable {A : Type*} [BooleanAlgebra A]

private noncomputable def condPrevTermAux [Finite A] [Nontrivial A] (P : CondProb A) :
    (n : ℕ) → (t : CondTerm A) → (condSet t).card ≤ n → ℝ
  | 0, t, _ =>
    let _ := Classical.propDecidable (t.eval (fun _ ↦ false) = true)
    if t.eval (fun _ ↦ false) = true then 1 else 0
  | n + 1, t, h =>
    let _ := Classical.propDecidable (condSet t = ∅)
    if h0 : condSet t = ∅ then
      let _ := Classical.propDecidable (t.eval (fun _ ↦ false) = true)
      if t.eval (fun _ ↦ false) = true then 1 else 0
    else
      let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
      let _ := Classical.propDecidable
      ∑ w : Atom A,
        (if hw : Models w (antecedentJoin t) then
          condPrevTermAux P n (reduct w t)
            (Nat.le_of_lt_succ
              ((card_condSet_reduct_lt (Finset.nonempty_iff_ne_empty.mpr h0) hw).trans_le h))
        else 0) * P.eval w.1 (antecedentJoinNonBot t)

private lemma condPrevTermAux_eq_of_le [Finite A] [Nontrivial A] (P : CondProb A) :
    ∀ {n₁ n₂ : ℕ} {t : CondTerm A} (h₁ : (condSet t).card ≤ n₁) (h₂ : (condSet t).card ≤ n₂),
      condPrevTermAux P n₁ t h₁ = condPrevTermAux P n₂ t h₂
  | 0, 0, _, _, _ => rfl
  | 0, n₂ + 1, t, h₁, h₂ => by
    have h0 : condSet t = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h₁)
    simp [condPrevTermAux, h0]
  | n₁ + 1, 0, t, h₁, h₂ => by
    have h0 : condSet t = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h₂)
    simp [condPrevTermAux, h0]
  | n₁ + 1, n₂ + 1, t, h₁, h₂ => by
    classical
    by_cases h0 : condSet t = ∅
    · simp [condPrevTermAux, h0]
    · simp only [condPrevTermAux, h0, ↓reduceDIte]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs with hw
      · congr 1
        exact condPrevTermAux_eq_of_le P _ _
      · rfl

/-- Conditional prevision `\mathbb{P}^c(X_t) = \mathbb{P}(X_t \mid \mathbf{b}(t))` of a compound
conditional term `t : CondTerm A` under `P : CondProb A`. -/
noncomputable def condPrevTerm [Finite A] [Nontrivial A]
    (P : CondProb A) (t : CondTerm A) : ℝ :=
  condPrevTermAux P (condSet t).card t le_rfl

/-- Random quantity `X_t : Atom A → ℝ` associated with a compound conditional `t : CondTerm A`
and conditional probability `P : CondProb A`, given by `X_t(w) = \mathbb{P}(X_{t^w} \mid
\mathbf{b}(t^w))`. -/
noncomputable def randQty [Finite A] [Nontrivial A]
    (P : CondProb A) (t : CondTerm A) (w : Atom A) : ℝ :=
  condPrevTerm P (reduct w t)

/-- Definitional unfolding of `randQty`. -/
lemma randQty_def [Finite A] [Nontrivial A] (P : CondProb A) (t : CondTerm A) (w : Atom A) :
    randQty P t w = condPrevTerm P (reduct w t) := by rfl

section RandQtyAPI

variable [Finite A] [Nontrivial A]

theorem condPrevTerm_of_condSet_empty (P : CondProb A) {t : CondTerm A} (h : condSet t = ∅) :
    let _ := Classical.propDecidable (t.eval (fun _ ↦ false) = true)
    condPrevTerm P t = if t.eval (fun _ ↦ false) = true then 1 else 0 := by
  classical
  have hcard : (condSet t).card ≤ 0 := by simp [h]
  rw [condPrevTerm, condPrevTermAux_eq_of_le P le_rfl hcard]
  rfl

@[simp, grind =] theorem condPrevTerm_top (P : CondProb A) :
    condPrevTerm P (.top : CondTerm A) = 1 := by
  rw [condPrevTerm_of_condSet_empty P condSet_top]; simp

@[simp, grind =] theorem condPrevTerm_bot (P : CondProb A) :
    condPrevTerm P (.bot : CondTerm A) = 0 := by
  rw [condPrevTerm_of_condSet_empty P condSet_bot]; simp

@[simp, grind =] theorem randQty_top (P : CondProb A) (w : Atom A) :
    randQty P (.top : CondTerm A) w = 1 := by
  rw [randQty_def, reduct_top, condPrevTerm_top]

@[simp, grind =] theorem randQty_bot (P : CondProb A) (w : Atom A) :
    randQty P (.bot : CondTerm A) w = 0 := by
  rw [randQty_def, reduct_bot, condPrevTerm_bot]

theorem condPrevTerm_eq_sum_models (P : CondProb A) {t : CondTerm A}
    (ht : (condSet t).Nonempty) :
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    let _ := Classical.propDecidable
    condPrevTerm P t =
      ∑ w : Atom A,
        (if Models w (antecedentJoin t) then condPrevTerm P (reduct w t) else 0) *
          P.eval w.1 (antecedentJoinNonBot t) := by
  classical
  have hpos : 0 < (condSet t).card := Finset.card_pos.mpr ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [condPrevTerm, condPrevTermAux_eq_of_le P le_rfl hk.le]
  simp only [condPrevTermAux, ht.ne_empty, ↓reduceDIte]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · rw [condPrevTerm, condPrevTermAux_eq_of_le P _ le_rfl]
  · rfl

theorem condPrevTerm_mem_Icc (P : CondProb A) (t : CondTerm A) :
    condPrevTerm P t ∈ Set.Icc 0 1 := by
  classical
  suffices h : ∀ (n : ℕ) (s : CondTerm A), (condSet s).card ≤ n →
      condPrevTerm P s ∈ Set.Icc 0 1 from h (condSet t).card t le_rfl
  intro n
  induction n with
  | zero =>
    intro s hs
    have h0 : condSet s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    rw [condPrevTerm_of_condSet_empty P h0]
    split_ifs <;> simp
  | succ n ih =>
    intro s hs
    by_cases h0 : condSet s = ∅
    · rw [condPrevTerm_of_condSet_empty P h0]
      split_ifs <;> simp
    · have hne : (condSet s).Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      rw [condPrevTerm_eq_sum_models P hne]
      have hterm : ∀ w : Atom A,
          (if Models w (antecedentJoin s) then condPrevTerm P (reduct w s) else 0) *
            P.eval w.1 (antecedentJoinNonBot s) ∈
            Set.Icc 0 (P.eval w.1 (antecedentJoinNonBot s)) := by
        intro w
        by_cases hw : Models w (antecedentJoin s)
        · have hmem := ih (reduct w s)
            (Nat.le_of_lt_succ ((card_condSet_reduct_lt hne hw).trans_le hs))
          simp only [hw, ↓reduceIte, Set.mem_Icc]
          refine ⟨mul_nonneg hmem.1 (P.eval_nonneg _ _), ?_⟩
          simpa using mul_le_mul_of_nonneg_right hmem.2 (P.eval_nonneg _ _)
        · simp [hw, P.eval_nonneg _ _]
      let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
      refine ⟨Finset.sum_nonneg fun w _ ↦ (hterm w).1, ?_⟩
      calc
        ∑ w : Atom A, (if Models w (antecedentJoin s) then condPrevTerm P (reduct w s) else 0) *
            P.eval w.1 (antecedentJoinNonBot s)
          ≤ ∑ w : Atom A, P.eval w.1 (antecedentJoinNonBot s) :=
            Finset.sum_le_sum fun w _ ↦ (hterm w).2
        _ = 1 := P.sum_atoms_eq_one _

theorem condPrevTerm_nonneg (P : CondProb A) (t : CondTerm A) : 0 ≤ condPrevTerm P t :=
  (condPrevTerm_mem_Icc P t).1

theorem condPrevTerm_le_one (P : CondProb A) (t : CondTerm A) : condPrevTerm P t ≤ 1 :=
  (condPrevTerm_mem_Icc P t).2

theorem randQty_mem_Icc (P : CondProb A) (t : CondTerm A) (w : Atom A) :
    randQty P t w ∈ Set.Icc 0 1 :=
  condPrevTerm_mem_Icc P (reduct w t)

theorem randQty_nonneg (P : CondProb A) (t : CondTerm A) (w : Atom A) : 0 ≤ randQty P t w :=
  (randQty_mem_Icc P t w).1

theorem randQty_le_one (P : CondProb A) (t : CondTerm A) (w : Atom A) : randQty P t w ≤ 1 :=
  (randQty_mem_Icc P t w).2

/-- `condPrevTerm P t` equals the conditional prevision `\mathbb{P}(X_t \mid \mathbf{b}(t))`. -/
theorem condPrev_randQty_antecedentJoin (P : CondProb A) (t : CondTerm A) :
    condPrev P (randQty P t) (antecedentJoinNonBot t) = condPrevTerm P t := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  by_cases h0 : condSet t = ∅
  · have hrw : ∀ w : Atom A, randQty P t w = condPrevTerm P t := fun w ↦ by
      rw [randQty_def, reduct_eq_normTerm_of_condSet_empty h0]
      have h0' : condSet (normTerm t) = ∅ :=
        Finset.subset_empty.mp ((condSet_normTerm_subset t).trans h0.le)
      rw [condPrevTerm_of_condSet_empty P h0', condPrevTerm_of_condSet_empty P h0, eval_normTerm]
    rw [show randQty P t = fun _ ↦ condPrevTerm P t from funext hrw, condPrev_const]
  · have hne : (condSet t).Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    rw [condPrevTerm_eq_sum_models P hne, condPrev_eq_sum_models]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [coe_antecedentJoinNonBot]
    split_ifs with hw
    · rw [randQty_def]
    · simp

/-- Normalization `normTerm` preserves `condPrevTerm`. -/
@[simp, grind =] theorem condPrevTerm_normTerm (P : CondProb A) (t : CondTerm A) :
    condPrevTerm P (normTerm t) = condPrevTerm P t := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  let u := normTerm t
  by_cases h0 : condSet t = ∅
  · have h0u : condSet u = ∅ :=
      Finset.subset_empty.mp ((condSet_normTerm_subset t).trans h0.le)
    rw [condPrevTerm_of_condSet_empty P h0u, condPrevTerm_of_condSet_empty P h0, eval_normTerm]
  · have hnet : (condSet t).Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    rw [condPrevTerm_eq_sum_models P hnet]
    by_cases h0u : condSet u = ∅
    · have hu_red : ∀ w : Atom A, reduct w t = u := fun w ↦ by
        rw [← reduct_normTerm, reduct_eq_normTerm_of_condSet_empty h0u,
          normTerm_eq_self_of_isReduced (isReduced_normTerm t)]
      have hsum : ∑ w : Atom A, (if Models w (antecedentJoin t) then
          condPrevTerm P (reduct w t) else 0) * P.eval w.1 (antecedentJoinNonBot t) =
          ∑ w : Atom A, condPrevTerm P u * P.eval w.1 (antecedentJoinNonBot t) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : Models w (antecedentJoin t)
        · simp [hw, hu_red w]
        · have hwnb : ¬ Models w (antecedentJoinNonBot t).1 := by
            rwa [coe_antecedentJoinNonBot]
          simp [hw, P.eval_eq_zero_of_not_models hwnb]
      rw [hsum, ← Finset.mul_sum, P.sum_atoms_eq_one, mul_one]
    · have hneu : (condSet u).Nonempty := Finset.nonempty_iff_ne_empty.mpr h0u
      have hle_raw : antecedentJoin u ≤ antecedentJoin t :=
        antecedentJoin_le_of_condSet_subset hneu (condSet_normTerm_subset t)
      have hle : (antecedentJoinNonBot u).1 ≤ (antecedentJoinNonBot t).1 := by
        rwa [coe_antecedentJoinNonBot, coe_antecedentJoinNonBot]
      have hsplit : ∑ w : Atom A, (if Models w (antecedentJoin t) then
          condPrevTerm P (reduct w t) else 0) * P.eval w.1 (antecedentJoinNonBot t) =
          ∑ w : Atom A,
            ((if Models w (antecedentJoin u) then
              condPrevTerm P (reduct w u) * P.eval w.1 (antecedentJoinNonBot t) else 0) +
            (if ¬ Models w (antecedentJoin u) then
              condPrevTerm P u * P.eval w.1 (antecedentJoinNonBot t) else 0)) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hwt : Models w (antecedentJoin t)
        · by_cases hwu : Models w (antecedentJoin u)
          · simp [hwt, hwu, u, reduct_normTerm]
          · have hr : reduct w t = u := by
              rw [← reduct_normTerm, reduct_eq_self_of_not_models (isReduced_normTerm t) hwu]
            simp [hwt, hwu, hr]
        · have hwu : ¬ Models w (antecedentJoin u) := fun h ↦ hwt (Models.mono hle_raw h)
          have hwnb : ¬ Models w (antecedentJoinNonBot t).1 := by
            rwa [coe_antecedentJoinNonBot]
          simp [hwt, hwu, P.eval_eq_zero_of_not_models hwnb]
      rw [hsplit, Finset.sum_add_distrib]
      have h1 : ∑ w : Atom A, (if Models w (antecedentJoin u) then
          condPrevTerm P (reduct w u) * P.eval w.1 (antecedentJoinNonBot t) else 0) =
          condPrevTerm P u * P.eval (antecedentJoinNonBot u).1 (antecedentJoinNonBot t) := by
        rw [condPrevTerm_eq_sum_models P hneu, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hwu : Models w (antecedentJoin u)
        · have hwnb : Models w (antecedentJoinNonBot u).1 := by
            rwa [coe_antecedentJoinNonBot]
          have hle_w : w.1 ≤ (antecedentJoinNonBot u).1 := models_iff.mp hwnb
          rw [P.eval_mul_of_le hle_w hle]
          simp [hwu, mul_assoc]
        · simp [hwu]
      have h2 : ∑ w : Atom A, (if ¬ Models w (antecedentJoin u) then
          condPrevTerm P u * P.eval w.1 (antecedentJoinNonBot t) else 0) =
          condPrevTerm P u * (1 - P.eval (antecedentJoinNonBot u).1 (antecedentJoinNonBot t)) := by
        have hcompl : ∑ w : Atom A, (if ¬ Models w (antecedentJoin u) then
            P.eval w.1 (antecedentJoinNonBot t) else 0) =
            P.eval (antecedentJoin u)ᶜ (antecedentJoinNonBot t) := by
          rw [P.eval_eq_sum_atoms (antecedentJoin u)ᶜ (antecedentJoinNonBot t)]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp [models_compl_iff]
        calc
          ∑ w : Atom A, (if ¬ Models w (antecedentJoin u) then
              condPrevTerm P u * P.eval w.1 (antecedentJoinNonBot t) else 0)
            = ∑ w : Atom A, condPrevTerm P u * (if ¬ Models w (antecedentJoin u) then
                P.eval w.1 (antecedentJoinNonBot t) else 0) :=
              Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
          _ = condPrevTerm P u * ∑ w : Atom A, (if ¬ Models w (antecedentJoin u) then
                P.eval w.1 (antecedentJoinNonBot t) else 0) := (Finset.mul_sum _ _ _).symm
          _ = condPrevTerm P u * P.eval (antecedentJoin u)ᶜ (antecedentJoinNonBot t) := by
              rw [hcompl]
          _ = condPrevTerm P u * (1 - P.eval (antecedentJoinNonBot u).1 (antecedentJoinNonBot t)) :=
              by rw [P.eval_compl, coe_antecedentJoinNonBot]
      rw [h1, h2]
      ring

/-- Normalization `normTerm` preserves `randQty`. -/
@[simp, grind =] theorem randQty_normTerm (P : CondProb A) (t : CondTerm A) :
    randQty P (normTerm t) = randQty P t := by
  ext w; rw [randQty_def, randQty_def, reduct_normTerm]

/-- When `w \not\models \mathbf{b}(t)`, `X_t(w) = \mathbb{P}^c(X_t)`. -/
theorem randQty_of_not_models (P : CondProb A) {t : CondTerm A} {w : Atom A}
    (hw : ¬ Models w (antecedentJoin t)) : randQty P t w = condPrevTerm P t := by
  rw [randQty_def, reduct_eq_normTerm_of_not_models hw, condPrevTerm_normTerm]

/-- Conditional prevision of `X_t` given `\overline{\mathbf{b}}(t)` equals `\mathbb{P}^c(X_t)`
whenever `\overline{\mathbf{b}}(t) \neq \bot`. -/
theorem condPrev_randQty_compl_antecedentJoin (P : CondProb A) (t : CondTerm A)
    (hc : (antecedentJoin t)ᶜ ≠ ⊥) :
    condPrev P (randQty P t) ⟨(antecedentJoin t)ᶜ, hc⟩ = condPrevTerm P t := by
  have hcongr : ∀ w : Atom A, Models w (antecedentJoin t)ᶜ →
      randQty P t w = condPrevTerm P t := fun w hw ↦
    randQty_of_not_models P (models_compl_iff.mp hw)
  rw [condPrev_congr_on_models P hcongr, condPrev_const]

/-- Defining fixed-point equation for `X_t(w)` as the conditional prevision of `X_{t^w}` given
`\mathbf{b}(t^w)`. -/
theorem randQty_apply (P : CondProb A) (t : CondTerm A) (w : Atom A) :
    randQty P t w = condPrev P (randQty P (reduct w t)) (antecedentJoinNonBot (reduct w t)) := by
  rw [randQty_def, condPrev_randQty_antecedentJoin]

/-- For any event `c \ge \mathbf{b}(t)` (or `Cond(t) = \emptyset`),
`\mathbb{P}(X_t \mid c) = \mathbb{P}^c(X_t)`. -/
theorem condPrev_randQty_of_antecedentJoin_le (P : CondProb A) (t : CondTerm A) (c : NonBot A)
    (hle : condSet t = ∅ ∨ antecedentJoin t ≤ c.1) :
    condPrev P (randQty P t) c = condPrevTerm P t := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  rcases hle with h0 | hle
  · have hrw : ∀ w : Atom A, randQty P t w = condPrevTerm P t := fun w ↦ by
      rw [randQty_def, reduct_eq_normTerm_of_condSet_empty h0, condPrevTerm_normTerm]
    rw [show randQty P t = fun _ ↦ condPrevTerm P t from funext hrw, condPrev_const]
  · have hle_nb : (antecedentJoinNonBot t).1 ≤ c.1 := by rwa [coe_antecedentJoinNonBot]
    have hsplit : condPrev P (randQty P t) c =
        ∑ w : Atom A,
          ((if Models w (antecedentJoin t) then randQty P t w * P.eval w.1 c else 0) +
           (if ¬ Models w (antecedentJoin t) then condPrevTerm P t * P.eval w.1 c else 0)) := by
      rw [condPrev_def]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : Models w (antecedentJoin t)
      · simp [hw]
      · simp [hw, randQty_of_not_models P hw]
    rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ w : Atom A,
        (if Models w (antecedentJoin t) then randQty P t w * P.eval w.1 c else 0) =
        condPrevTerm P t * P.eval (antecedentJoinNonBot t).1 c := by
      rw [← condPrev_randQty_antecedentJoin P t, condPrev_eq_sum_models, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : Models w (antecedentJoin t)
      · have hwnb : Models w (antecedentJoinNonBot t).1 := by rwa [coe_antecedentJoinNonBot]
        rw [P.eval_mul_of_le (models_iff.mp hwnb) hle_nb]
        simp [hw, mul_assoc]
      · simp [hw]
    have h2 : ∑ w : Atom A, (if ¬ Models w (antecedentJoin t) then
        condPrevTerm P t * P.eval w.1 c else 0) =
        condPrevTerm P t * (1 - P.eval (antecedentJoinNonBot t).1 c) := by
      have hcompl : ∑ w : Atom A, (if ¬ Models w (antecedentJoin t) then P.eval w.1 c else 0) =
          P.eval (antecedentJoin t)ᶜ c := by
        rw [P.eval_eq_sum_atoms (antecedentJoin t)ᶜ c]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp [models_compl_iff]
      calc
        ∑ w : Atom A, (if ¬ Models w (antecedentJoin t) then condPrevTerm P t * P.eval w.1 c else 0)
          = ∑ w : Atom A, condPrevTerm P t *
              (if ¬ Models w (antecedentJoin t) then P.eval w.1 c else 0) :=
            Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
        _ = condPrevTerm P t *
              ∑ w : Atom A, (if ¬ Models w (antecedentJoin t) then P.eval w.1 c else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ = condPrevTerm P t * P.eval (antecedentJoin t)ᶜ c := by rw [hcompl]
        _ = condPrevTerm P t * (1 - P.eval (antecedentJoinNonBot t).1 c) := by
            rw [P.eval_compl, coe_antecedentJoinNonBot]
    rw [h1, h2]
    ring

/-- Coincidence of the unconditional prevision `\mathbb{P}(X_t)` with the conditional prevision
`\mathbb{P}^c(X_t) = \mathbb{P}(X_t \mid \mathbf{b}(t))`. -/
theorem uncondPrev_randQty_eq_condPrevTerm (P : CondProb A) (t : CondTerm A) :
    condPrev P (randQty P t) ⟨⊤, top_ne_bot⟩ = condPrevTerm P t :=
  condPrev_randQty_of_antecedentJoin_le P t ⟨⊤, top_ne_bot⟩ (Or.inr le_top)

/-- In a bet on `X_t` where the bookmaker's balance is `G(w) = \mathbb{P}(X_t) - X_t(w)`, the
conditional prevision `\mathbb{P}(G \mid \mathbf{b}(t))` (and unconditional prevision
`\mathbb{P}(G)`) equals `0`. -/
theorem bettingBalance_prevision_eq_zero (P : CondProb A) (t : CondTerm A) :
    let G : Atom A → ℝ := fun w ↦ condPrev P (randQty P t) ⟨⊤, top_ne_bot⟩ - randQty P t w
    condPrev P G (antecedentJoinNonBot t) = 0 ∧ condPrev P G ⟨⊤, top_ne_bot⟩ = 0 := by
  intro G
  refine ⟨?_, ?_⟩
  · change condPrev P (fun w ↦ condPrev P (randQty P t) ⟨⊤, top_ne_bot⟩ - randQty P t w)
      (antecedentJoinNonBot t) = 0
    rw [condPrev_sub, condPrev_const, uncondPrev_randQty_eq_condPrevTerm,
      condPrev_randQty_antecedentJoin, sub_self]
  · change condPrev P (fun w ↦ condPrev P (randQty P t) ⟨⊤, top_ne_bot⟩ - randQty P t w)
      ⟨⊤, top_ne_bot⟩ = 0
    rw [condPrev_sub, condPrev_const, sub_self]

/-- Partition decomposition of `X_t` and `\mathbb{P}^c(X_t)` over the proper-reduct partition
`\{E_s\}_{s \in Red^0(t)}` together with `\overline{\mathbf{b}}(t)`. -/
theorem randQty_partition_sum (P : CondProb A) {t : CondTerm A}
    (ht : IsReduced t) (hne : (condSet t).Nonempty) :
    let _ : DecidableEq (CondTerm A) := Classical.decEq (CondTerm A)
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    let properFin : Finset (CondTerm A) :=
      (Finset.univ.image fun u : Atom A ↦ reduct u t).filter (· ≠ t)
    let fiber (s : CondTerm A) : A :=
      (Finset.univ.filter fun u : Atom A ↦ reduct u t = s).sup Subtype.val
    (∀ w : Atom A,
      randQty P t w =
        (∑ s ∈ properFin, condPrevTerm P s * eventIndicator (fiber s) w) +
          condPrevTerm P t * eventIndicator (antecedentJoin t)ᶜ w) ∧
    condPrevTerm P t =
      ∑ s ∈ properFin, condPrevTerm P s * P.eval (fiber s) (antecedentJoinNonBot t) := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  intro _ _ properFin fiber
  have hmem_fiber : ∀ s (w : Atom A), Models w (fiber s) ↔ reduct w t = s := by
    intro s w
    rw [models_iff, BooleanAlgebra.isAtom_le_finset_sup_iff w.2]
    refine ⟨?_, fun h ↦ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩, le_rfl⟩⟩
    rintro ⟨u, hu, hwu⟩
    have hwu_eq : w = u := Subtype.ext ((u.2.le_iff_eq w.2.ne_bot).mp hwu)
    subst hwu_eq
    exact (Finset.mem_filter.mp hu).2
  have hreduct_ne : ∀ w : Atom A, Models w (antecedentJoin t) → reduct w t ≠ t := by
    intro w hw heq
    have hlt := card_condSet_reduct_lt hne hw
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hreduct_mem : ∀ w : Atom A, Models w (antecedentJoin t) → reduct w t ∈ properFin :=
    fun w hw ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, hreduct_ne w hw⟩
  have hpt : ∀ w : Atom A,
      randQty P t w =
        (∑ s ∈ properFin, condPrevTerm P s * eventIndicator (fiber s) w) +
          condPrevTerm P t * eventIndicator (antecedentJoin t)ᶜ w := by
    intro w
    by_cases hwb : Models w (antecedentJoin t)
    · have hnc : ¬ Models w (antecedentJoin t)ᶜ := by simp [models_compl_iff, hwb]
      rw [eventIndicator_of_not_models hnc, mul_zero, add_zero]
      rw [Finset.sum_eq_single (reduct w t)]
      · rw [eventIndicator_of_models ((hmem_fiber (reduct w t) w).mpr rfl), mul_one, randQty_def]
      · intro s _ hsne
        have hnm : ¬ Models w (fiber s) := fun hm ↦ hsne ((hmem_fiber s w).mp hm).symm
        rw [eventIndicator_of_not_models hnm, mul_zero]
      · intro hnot
        exact absurd (hreduct_mem w hwb) hnot
    · have hcw : Models w (antecedentJoin t)ᶜ := models_compl_iff.mpr hwb
      have hrw : reduct w t = t := reduct_eq_self_of_not_models ht hwb
      have hzero : ∀ s ∈ properFin, condPrevTerm P s * eventIndicator (fiber s) w = 0 := by
        intro s hs
        have hsne : s ≠ t := (Finset.mem_filter.mp hs).2
        have hnm : ¬ Models w (fiber s) := fun hm ↦ hsne (((hmem_fiber s w).mp hm).symm.trans hrw)
        rw [eventIndicator_of_not_models hnm, mul_zero]
      rw [Finset.sum_eq_zero hzero, zero_add, eventIndicator_of_models hcw, mul_one,
        randQty_of_not_models P hwb]
  refine ⟨hpt, ?_⟩
  rw [← condPrev_randQty_antecedentJoin P t]
  have hcongr : condPrev P (randQty P t) (antecedentJoinNonBot t) =
      condPrev P (fun w ↦ ∑ s ∈ properFin, condPrevTerm P s * eventIndicator (fiber s) w)
        (antecedentJoinNonBot t) := by
    refine condPrev_congr_on_models P fun w hw ↦ ?_
    rw [coe_antecedentJoinNonBot] at hw
    have hnc : ¬ Models w (antecedentJoin t)ᶜ := by simp [models_compl_iff, hw]
    rw [hpt w, eventIndicator_of_not_models hnc, mul_zero, add_zero]
  rw [hcongr]
  clear hcongr hpt
  induction properFin using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    simp only [Finset.sum_insert hs]
    rw [condPrev_add, condPrev_smul, condPrev_eventIndicator, ih]

theorem randQty_normCompl (P : CondProb A) (t : CondTerm A) :
    randQty P (normCompl t) = randQty P (.compl t) := by
  ext w; rw [randQty_def, randQty_def, reduct_normCompl, ← reduct_compl]

theorem randQty_normInf (P : CondProb A) (t s : CondTerm A) :
    randQty P (normInf t s) = randQty P (.inf t s) := by
  ext w; rw [randQty_def, randQty_def, reduct_normInf, ← reduct_inf]

theorem randQty_normSup (P : CondProb A) (t s : CondTerm A) :
    randQty P (normSup t s) = randQty P (.sup t s) := by
  ext w; rw [randQty_def, randQty_def, reduct_normSup, ← reduct_sup]

/-! ### Examples 3.6–3.9 and Section 2 closed-form evaluations -/

/-- Conditional prevision of a basic conditional: `\mathbb{P}^c(X_{(a \mid b)}) = P(a \mid b)`. -/
@[simp, grind =] theorem condPrevTerm_basicTerm (P : CondProb A) (a : A) (b : NonBot A) :
    condPrevTerm P (basicTerm a b) = P.eval a b := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  have hne : (condSet (basicTerm a b)).Nonempty := by simp
  rw [condPrevTerm_eq_sum_models P hne]
  have hsum : ∑ w : Atom A, (if Models w (antecedentJoin (basicTerm a b)) then
      condPrevTerm P (reduct w (basicTerm a b)) else 0) *
      P.eval w.1 (antecedentJoinNonBot (basicTerm a b)) =
      ∑ w : Atom A, (if Models w (a ⊓ b.1) then P.eval w.1 b else 0) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [antecedentJoin_basicTerm]
    have hnb : antecedentJoinNonBot (basicTerm a b) = b :=
      Subtype.ext ((coe_antecedentJoinNonBot (basicTerm a b)).trans (antecedentJoin_basicTerm a b))
    rw [hnb]
    by_cases hwb : Models w b.1
    · by_cases hwa : Models w a
      · have hwab : Models w (a ⊓ b.1) := models_inf_iff.mpr ⟨hwa, hwb⟩
        rw [reduct_var_of_models hwb hwa, condPrevTerm_top]
        simp [hwb, hwab]
      · have hwab : ¬ Models w (a ⊓ b.1) := fun h ↦ hwa (models_inf_iff.mp h).1
        rw [reduct_var_of_models_compl hwb hwa, condPrevTerm_bot]
        simp [hwb, hwab]
    · have hwab : ¬ Models w (a ⊓ b.1) := fun h ↦ hwb (models_inf_iff.mp h).2
      simp [hwb, hwab]
  rw [hsum, ← P.eval_eq_sum_atoms (a ⊓ b.1) b, P.eval_inf_right]

theorem randQty_basicTerm (P : CondProb A) (a : A) (b : NonBot A) (w : Atom A) :
    let _ := Classical.propDecidable
    randQty P (basicTerm a b) w =
      if Models w b.1 then (if Models w a then 1 else 0) else P.eval a b := by
  classical
  by_cases hwb : Models w b.1
  · by_cases hwa : Models w a
    · simp [randQty_def, reduct_var_of_models hwb hwa, hwb, hwa]
    · simp [randQty_def, reduct_var_of_models_compl hwb hwa, hwb, hwa]
  · simp [randQty_def, reduct_var_of_not_models hwb, hwb]

theorem randQty_basicTerm_eq_indicator (P : CondProb A) (a : A) (b : NonBot A) (w : Atom A) :
    randQty P (basicTerm a b) w =
      eventIndicator (a ⊓ b.1) w + P.eval a b * eventIndicator b.1ᶜ w := by
  classical
  rw [randQty_basicTerm, eventIndicator_def, eventIndicator_def]
  by_cases hwb : Models w b.1 <;> by_cases hwa : Models w a <;>
    simp [hwb, hwa, models_compl_iff]

/-- Identification of `(a \mid \top)` with the event indicator `X_a`. -/
theorem randQty_basicTerm_top (P : CondProb A) (a : A) (w : Atom A) :
    randQty P (basicTerm a ⟨⊤, top_ne_bot⟩) w = eventIndicator a w := by
  classical
  rw [randQty_basicTerm, eventIndicator_def]
  simp

/-- Random quantity of a negated basic conditional:
`X_{\neg(a \mid b)} = 1 - X_{(a \mid b)} = X_{(\bar{a} \mid b)}`. -/
theorem randQty_compl_basicTerm (P : CondProb A) (a : A) (b : NonBot A) :
    randQty P (.compl (basicTerm a b)) = (fun w ↦ 1 - randQty P (basicTerm a b) w) ∧
      randQty P (.compl (basicTerm a b)) = randQty P (basicTerm aᶜ b) := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  have hpc : condPrevTerm P (.compl (basicTerm a b)) = 1 - P.eval a b := by
    have hne : (condSet (.compl (basicTerm a b))).Nonempty := by simp
    rw [condPrevTerm_eq_sum_models P hne]
    have hnb : antecedentJoinNonBot (.compl (basicTerm a b)) = b :=
      Subtype.ext (by rw [coe_antecedentJoinNonBot]; simp)
    have hj : antecedentJoin (.compl (basicTerm a b)) = b.1 := by simp
    rw [hj, hnb]
    have hsum : ∑ u : Atom A, (if Models u b.1 then
        condPrevTerm P (reduct u (.compl (basicTerm a b))) else 0) * P.eval u.1 b =
        ∑ u : Atom A, (if Models u (aᶜ ⊓ b.1) then P.eval u.1 b else 0) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hub : Models u b.1
      · by_cases hua : Models u a
        · have huc : ¬ Models u (aᶜ ⊓ b.1) := by simp [hua]
          simp [reduct_compl, reduct_var_of_models hub hua, hub, huc]
        · have huc : Models u (aᶜ ⊓ b.1) := by simp [hua, hub]
          simp [reduct_compl, reduct_var_of_models_compl hub hua, hub, huc]
      · have huc : ¬ Models u (aᶜ ⊓ b.1) := fun h ↦ hub (models_inf_iff.mp h).2
        simp [hub, huc]
    rw [hsum, ← P.eval_eq_sum_atoms (aᶜ ⊓ b.1) b, P.eval_inf_right, P.eval_compl]
  have h1 : randQty P (.compl (basicTerm a b)) = fun w ↦ 1 - randQty P (basicTerm a b) w := by
    ext w
    rw [randQty_def, reduct_compl, randQty_basicTerm]
    by_cases hwb : Models w b.1
    · by_cases hwa : Models w a
      · simp [reduct_var_of_models hwb hwa, hwb, hwa]
      · simp [reduct_var_of_models_compl hwb hwa, hwb, hwa]
    · have hnot : ¬ Models w (antecedentJoin (.compl (basicTerm a b))) := by simp [hwb]
      have hsub := randQty_of_not_models P hnot
      rw [randQty_def] at hsub
      rw [← reduct_compl, hsub, hpc]
      simp [hwb]
  refine ⟨h1, ?_⟩
  ext w
  rw [h1]
  simp only [randQty_basicTerm]
  by_cases hwb : Models w b.1
  · by_cases hwa : Models w a <;> simp [hwb, hwa, models_compl_iff]
  · simp [hwb, P.eval_compl]

/-- Closed-form conditional prevision `\mathbb{P}^c((a \mid b) \land (c \mid d))` of a
conjunction of two basic conditionals. -/
theorem condPrevTerm_inf_basicTerm (P : CondProb A) (a c : A) (b d : NonBot A)
    (hbd : b.1 ⊔ d.1 ≠ ⊥ := fun h ↦ b.2 (le_bot_iff.mp (le_sup_left.trans h.le))) :
    condPrevTerm P (.inf (basicTerm a b) (basicTerm c d)) =
      P.eval (a ⊓ b.1 ⊓ c ⊓ d.1) ⟨b.1 ⊔ d.1, hbd⟩ +
      P.eval a b * P.eval (b.1ᶜ ⊓ c ⊓ d.1) ⟨b.1 ⊔ d.1, hbd⟩ +
      P.eval c d * P.eval (a ⊓ b.1 ⊓ d.1ᶜ) ⟨b.1 ⊔ d.1, hbd⟩ := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  let t : CondTerm A := .inf (basicTerm a b) (basicTerm c d)
  have hne : (condSet t).Nonempty := ⟨(a, b), mem_condSet_inf.mpr (Or.inl (by simp))⟩
  have hbt : antecedentJoin t = b.1 ⊔ d.1 :=
    (antecedentJoin_inf_of_nonempty
      ⟨(a, b), condSet_basicTerm a b ▸ Finset.mem_singleton_self (a, b)⟩
      ⟨(c, d), condSet_basicTerm c d ▸ Finset.mem_singleton_self (c, d)⟩).trans
      (by rw [antecedentJoin_basicTerm, antecedentJoin_basicTerm])
  have hnb : antecedentJoinNonBot t = ⟨b.1 ⊔ d.1, hbd⟩ :=
    Subtype.ext (by rw [coe_antecedentJoinNonBot, hbt])
  rw [condPrevTerm_eq_sum_models P hne, hbt, hnb]
  have hsum : ∀ w : Atom A, (if Models w (b.1 ⊔ d.1) then condPrevTerm P (reduct w t) else 0) *
      P.eval w.1 ⟨b.1 ⊔ d.1, hbd⟩ =
      (if Models w (a ⊓ b.1 ⊓ c ⊓ d.1) then P.eval w.1 ⟨b.1 ⊔ d.1, hbd⟩ else 0) +
      P.eval a b * (if Models w (b.1ᶜ ⊓ c ⊓ d.1) then P.eval w.1 ⟨b.1 ⊔ d.1, hbd⟩ else 0) +
      P.eval c d * (if Models w (a ⊓ b.1 ⊓ d.1ᶜ) then P.eval w.1 ⟨b.1 ⊔ d.1, hbd⟩ else 0) := by
    intro w
    by_cases hwb : Models w b.1 <;> by_cases hwd : Models w d.1 <;>
      by_cases hwa : Models w a <;> by_cases hwc : Models w c <;>
      simp [t, reduct_var_of_models, reduct_var_of_models_compl, reduct_var_of_not_models,
        hwb, hwd, hwa, hwc, models_sup_iff, models_inf_iff, models_compl_iff]
  simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← P.eval_eq_sum_atoms (a ⊓ b.1 ⊓ c ⊓ d.1) ⟨b.1 ⊔ d.1, hbd⟩,
    ← P.eval_eq_sum_atoms (b.1ᶜ ⊓ c ⊓ d.1) ⟨b.1 ⊔ d.1, hbd⟩,
    ← P.eval_eq_sum_atoms (a ⊓ b.1 ⊓ d.1ᶜ) ⟨b.1 ⊔ d.1, hbd⟩]

/-- Kaufmann–McGee ratio formula for `\mathbb{P}^c((a \mid b) \land (c \mid d))` when
`P(b \lor d) > 0`. -/
theorem condPrevTerm_inf_basicTerm_div (P : CondProb A) (a c : A) (b d : NonBot A)
    (hpos : 0 < P.uncondMeasure (b.1 ⊔ d.1)) :
    condPrevTerm P (.inf (basicTerm a b) (basicTerm c d)) =
      (P.uncondMeasure (a ⊓ b.1 ⊓ c ⊓ d.1) +
        P.eval a b * P.uncondMeasure (b.1ᶜ ⊓ c ⊓ d.1) +
        P.eval c d * P.uncondMeasure (a ⊓ b.1 ⊓ d.1ᶜ)) / P.uncondMeasure (b.1 ⊔ d.1) := by
  have hbd : b.1 ⊔ d.1 ≠ ⊥ := fun h ↦ b.2 (le_bot_iff.mp (le_sup_left.trans h.le))
  let bd : NonBot A := ⟨b.1 ⊔ d.1, hbd⟩
  have hm := fun (x : A) (hx : x ≤ bd.1) ↦
    P.eval_mul_of_le (a := x) (b := bd) (c := ⟨⊤, top_ne_bot⟩) hx le_top
  have h1 : a ⊓ b.1 ⊓ c ⊓ d.1 ≤ bd.1 := inf_le_right.trans le_sup_right
  have h2 : b.1ᶜ ⊓ c ⊓ d.1 ≤ bd.1 := inf_le_right.trans le_sup_right
  have h3 : a ⊓ b.1 ⊓ d.1ᶜ ≤ bd.1 := inf_le_left.trans (inf_le_right.trans le_sup_left)
  have hm1 := hm _ h1
  have hm2 := hm _ h2
  have hm3 := hm _ h3
  simp_rw [← P.uncondMeasure_apply] at hm1 hm2 hm3
  have hp : P.uncondMeasure bd.1 ≠ 0 := hpos.ne'
  rw [condPrevTerm_inf_basicTerm P a c b d hbd]
  change P.eval (a ⊓ b.1 ⊓ c ⊓ d.1) bd + P.eval a b * P.eval (b.1ᶜ ⊓ c ⊓ d.1) bd +
      P.eval c d * P.eval (a ⊓ b.1 ⊓ d.1ᶜ) bd = _
  rw [eq_div_iff hp]
  calc
    (P.eval (a ⊓ b.1 ⊓ c ⊓ d.1) bd + P.eval a b * P.eval (b.1ᶜ ⊓ c ⊓ d.1) bd +
        P.eval c d * P.eval (a ⊓ b.1 ⊓ d.1ᶜ) bd) * P.uncondMeasure bd.1
      = P.eval (a ⊓ b.1 ⊓ c ⊓ d.1) bd * P.uncondMeasure bd.1 +
          P.eval a b * (P.eval (b.1ᶜ ⊓ c ⊓ d.1) bd * P.uncondMeasure bd.1) +
          P.eval c d * (P.eval (a ⊓ b.1 ⊓ d.1ᶜ) bd * P.uncondMeasure bd.1) := by ring
    _ = P.uncondMeasure (a ⊓ b.1 ⊓ c ⊓ d.1) + P.eval a b * P.uncondMeasure (b.1ᶜ ⊓ c ⊓ d.1) +
          P.eval c d * P.uncondMeasure (a ⊓ b.1 ⊓ d.1ᶜ) := by rw [← hm1, ← hm2, ← hm3]

theorem randQty_inf_basicTerm (P : CondProb A) (a c : A) (b d : NonBot A) (w : Atom A) :
    let _ := Classical.propDecidable
    let t : CondTerm A := .inf (basicTerm a b) (basicTerm c d)
    randQty P t w =
      if Models w (a ⊓ b.1 ⊓ c ⊓ d.1) then 1
      else if Models w ((aᶜ ⊓ b.1) ⊔ (cᶜ ⊓ d.1)) then 0
      else if Models w (b.1ᶜ ⊓ c ⊓ d.1) then P.eval a b
      else if Models w (a ⊓ b.1 ⊓ d.1ᶜ) then P.eval c d
      else condPrevTerm P t := by
  classical
  intro _ t
  have hab_top : basicTerm a b ≠ .top := by rw [basicTerm_def]; simp
  have hab_bot : basicTerm a b ≠ .bot := by rw [basicTerm_def]; simp
  have hcd_top : basicTerm c d ≠ .top := by rw [basicTerm_def]; simp
  have hcd_bot : basicTerm c d ≠ .bot := by rw [basicTerm_def]; simp
  have hnorm : normInf (basicTerm a b) (basicTerm c d) = t := by
    dsimp only [t]; exact normInf_eq_inf hab_bot hab_top hcd_bot hcd_top
  by_cases hwb : Models w b.1 <;> by_cases hwd : Models w d.1 <;>
    by_cases hwa : Models w a <;> by_cases hwc : Models w c <;>
    simp [t, randQty_def, reduct_var_of_models, reduct_var_of_models_compl,
      reduct_var_of_not_models, hnorm, hwb, hwd, hwa, hwc, models_sup_iff, models_inf_iff,
      models_compl_iff]

/-- Indicator decomposition of `X_{(a \mid b) \land (c \mid d)}` over the partition
`\{abcd, \bar{b}cd, ab\bar{d}, \bar{b}\bar{d}\}`. -/
theorem randQty_inf_basicTerm_eq_indicator (P : CondProb A) (a c : A) (b d : NonBot A)
    (w : Atom A) :
    let t : CondTerm A := .inf (basicTerm a b) (basicTerm c d)
    randQty P t w =
      eventIndicator (a ⊓ b.1 ⊓ c ⊓ d.1) w +
        P.eval a b * eventIndicator (b.1ᶜ ⊓ c ⊓ d.1) w +
        P.eval c d * eventIndicator (a ⊓ b.1 ⊓ d.1ᶜ) w +
        condPrevTerm P t * eventIndicator (b.1ᶜ ⊓ d.1ᶜ) w := by
  classical
  intro t
  dsimp only [t]
  rw [randQty_inf_basicTerm]
  by_cases hwb : Models w b.1 <;> by_cases hwd : Models w d.1 <;>
    by_cases hwa : Models w a <;> by_cases hwc : Models w c <;>
    simp [eventIndicator_def, hwb, hwd, hwa, hwc, models_inf_iff, models_sup_iff,
      models_compl_iff]

/-- Decomposition of `X_{(a \mid b) \land (c \mid d)}` as a weighted sum of basic conditionals
conditioned on `b \lor d`:
`X_{(a \mid b) \land (c \mid d)} = X_{(abcd \mid b \lor d)} + P(a \mid b) X_{(\bar{b}cd \mid`
`b \lor d)} + P(c \mid d) X_{(ab\bar{d} \mid b \lor d)}`. -/
theorem randQty_inf_basicTerm_eq_cond_sum (P : CondProb A) (a c : A) (b d : NonBot A)
    (hbd : b.1 ⊔ d.1 ≠ ⊥ := fun h ↦ b.2 (le_bot_iff.mp (le_sup_left.trans h.le)))
    (w : Atom A) :
    let bd : NonBot A := ⟨b.1 ⊔ d.1, hbd⟩
    randQty P (.inf (basicTerm a b) (basicTerm c d)) w =
      randQty P (basicTerm (a ⊓ b.1 ⊓ c ⊓ d.1) bd) w +
        P.eval a b * randQty P (basicTerm (b.1ᶜ ⊓ c ⊓ d.1) bd) w +
        P.eval c d * randQty P (basicTerm (a ⊓ b.1 ⊓ d.1ᶜ) bd) w := by
  intro bd
  rw [randQty_inf_basicTerm_eq_indicator, randQty_basicTerm_eq_indicator,
    randQty_basicTerm_eq_indicator, randQty_basicTerm_eq_indicator,
    condPrevTerm_inf_basicTerm P a c b d hbd]
  have h1 : (a ⊓ b.1 ⊓ c ⊓ d.1) ⊓ bd.1 = a ⊓ b.1 ⊓ c ⊓ d.1 :=
    inf_eq_left.mpr (inf_le_right.trans le_sup_right)
  have h2 : (b.1ᶜ ⊓ c ⊓ d.1) ⊓ bd.1 = b.1ᶜ ⊓ c ⊓ d.1 :=
    inf_eq_left.mpr (inf_le_right.trans le_sup_right)
  have h3 : (a ⊓ b.1 ⊓ d.1ᶜ) ⊓ bd.1 = a ⊓ b.1 ⊓ d.1ᶜ :=
    inf_eq_left.mpr (inf_le_left.trans (inf_le_right.trans le_sup_left))
  have hc : bd.1ᶜ = b.1ᶜ ⊓ d.1ᶜ := compl_sup
  rw [h1, h2, h3, hc]
  change _ = _
  ring

/-- Special case of conjoined basic conditionals when `a \le b = c \le d`:
`X_{(a \mid b) \land (b \mid d)} = X_{(a \mid d)}`. -/
theorem randQty_inf_chain (P : CondProb A) {a : A} {b d : NonBot A}
    (hab : a ≤ b.1) (hbd : b.1 ≤ d.1) :
    randQty P (.inf (basicTerm a b) (basicTerm b.1 d)) = randQty P (basicTerm a d) := by
  classical
  have hsup : b.1 ⊔ d.1 = d.1 := sup_eq_right.mpr hbd
  have hne : b.1 ⊔ d.1 ≠ ⊥ := hsup.symm ▸ d.2
  have hpc : condPrevTerm P (.inf (basicTerm a b) (basicTerm b.1 d)) = P.eval a d := by
    rw [condPrevTerm_inf_basicTerm P a b.1 b d hne]
    have he1 : a ⊓ b.1 ⊓ b.1 ⊓ d.1 = a := by
      rw [inf_eq_left.mpr hab, inf_eq_left.mpr hab, inf_eq_left.mpr (hab.trans hbd)]
    have he2 : b.1ᶜ ⊓ b.1 ⊓ d.1 = ⊥ := by
      rw [compl_inf_self, bot_inf_eq]
    have he3 : a ⊓ b.1 ⊓ d.1ᶜ = ⊥ := by
      rw [inf_eq_left.mpr hab]
      exact (disjoint_compl_right.mono_left (hab.trans hbd)).eq_bot
    have hsub : (⟨b.1 ⊔ d.1, hne⟩ : NonBot A) = d := Subtype.ext hsup
    rw [he1, he2, he3, hsub]
    simp
  ext w
  rw [randQty_inf_basicTerm, randQty_basicTerm, hpc]
  by_cases hwd : Models w d.1 <;> by_cases hwb : Models w b.1 <;> by_cases hwa : Models w a
  · simp [hwd, hwb, hwa]
  · simp [hwd, hwb, hwa, models_inf_iff, models_sup_iff, models_compl_iff]
  · exact absurd (Models.mono hab hwa) hwb
  · simp [hwd, hwb, hwa, models_inf_iff, models_sup_iff, models_compl_iff]
  · exact absurd (Models.mono hbd hwb) hwd
  · exact absurd (Models.mono hbd hwb) hwd
  · exact absurd (Models.mono (hab.trans hbd) hwa) hwd
  · simp [hwd, hwb, hwa, models_inf_iff, models_sup_iff, models_compl_iff]

/-- Special case of conjoined basic conditionals with shared antecedent `b`:
`X_{(a \mid b) \land (c \mid b)} = X_{(a \land c \mid b)}`. -/
theorem randQty_inf_same_antecedent (P : CondProb A) (a c : A) (b : NonBot A) :
    randQty P (.inf (basicTerm a b) (basicTerm c b)) = randQty P (basicTerm (a ⊓ c) b) := by
  classical
  have hsup : b.1 ⊔ b.1 = b.1 := sup_idem b.1
  have hne : b.1 ⊔ b.1 ≠ ⊥ := hsup.symm ▸ b.2
  have hpc : condPrevTerm P (.inf (basicTerm a b) (basicTerm c b)) = P.eval (a ⊓ c) b := by
    rw [condPrevTerm_inf_basicTerm P a c b b hne]
    have he1 : a ⊓ b.1 ⊓ c ⊓ b.1 = (a ⊓ c) ⊓ b.1 := by ac_rfl
    have he2 : b.1ᶜ ⊓ c ⊓ b.1 = ⊥ := by
      rw [inf_comm b.1ᶜ c, inf_assoc, compl_inf_self, inf_bot_eq]
    have he3 : a ⊓ b.1 ⊓ b.1ᶜ = ⊥ := by rw [inf_assoc, inf_compl_self, inf_bot_eq]
    have hsub : (⟨b.1 ⊔ b.1, hne⟩ : NonBot A) = b := Subtype.ext hsup
    rw [he1, he2, he3, hsub]
    simp [P.eval_inf_right]
  ext w
  rw [randQty_inf_basicTerm, randQty_basicTerm, hpc]
  by_cases hwb : Models w b.1 <;> by_cases hwa : Models w a <;> by_cases hwc : Models w c <;>
    simp [hwb, hwa, hwc, models_inf_iff, models_sup_iff, models_compl_iff]

/-- Explicit piecewise evaluation of `X_t` for
`t = (a \mid b) \land ((c \mid d) \lor \neg (e \mid f))` (using the true first-branch condition
`w \models ab(cd \lor \bar{e}f)`). -/
theorem ex3_9_randQty (P : CondProb A) (a c e : A) (b d f : NonBot A) (w : Atom A) :
    let _ := Classical.propDecidable
    let t : CondTerm A :=
      .inf (basicTerm a b) (.sup (basicTerm c d) (.compl (basicTerm e f)))
    randQty P t w =
      if Models w ((a ⊓ b.1) ⊓ ((c ⊓ d.1) ⊔ (eᶜ ⊓ f.1))) then 1
      else if Models w ((aᶜ ⊓ b.1) ⊔ (cᶜ ⊓ d.1 ⊓ e ⊓ f.1)) then 0
      else if Models w (b.1ᶜ ⊓ ((c ⊓ d.1) ⊔ (eᶜ ⊓ f.1))) then
        condPrevTerm P (basicTerm a b)
      else if Models w (b.1ᶜ ⊓ d.1ᶜ ⊓ e ⊓ f.1) then
        condPrevTerm P (.inf (basicTerm a b) (basicTerm c d))
      else if Models w (b.1ᶜ ⊓ cᶜ ⊓ d.1 ⊓ f.1ᶜ) then
        condPrevTerm P (.inf (basicTerm a b) (.compl (basicTerm e f)))
      else if Models w (a ⊓ b.1 ⊓ d.1ᶜ ⊓ e ⊓ f.1) then
        condPrevTerm P (basicTerm c d)
      else if Models w (a ⊓ b.1 ⊓ cᶜ ⊓ d.1) then
        condPrevTerm P (.compl (basicTerm e f))
      else if Models w (a ⊓ b.1 ⊓ d.1ᶜ ⊓ f.1ᶜ) then
        condPrevTerm P (.sup (basicTerm c d) (.compl (basicTerm e f)))
      else condPrevTerm P t := by
  classical
  intro _ t
  have hab_top : basicTerm a b ≠ .top := by rw [basicTerm_def]; simp
  have hab_bot : basicTerm a b ≠ .bot := by rw [basicTerm_def]; simp
  have hcd_top : basicTerm c d ≠ .top := by rw [basicTerm_def]; simp
  have hcd_bot : basicTerm c d ≠ .bot := by rw [basicTerm_def]; simp
  have hef_top : basicTerm e f ≠ .top := by rw [basicTerm_def]; simp
  have hef_bot : basicTerm e f ≠ .bot := by rw [basicTerm_def]; simp
  have hcef : normCompl (basicTerm e f) = .compl (basicTerm e f) :=
    normCompl_eq_compl hef_top hef_bot
  have hsup : normSup (basicTerm c d) (.compl (basicTerm e f)) =
      .sup (basicTerm c d) (.compl (basicTerm e f)) :=
    normSup_eq_sup hcd_top hcd_bot (by simp) (by simp)
  have hinf1 : normInf (basicTerm a b) (basicTerm c d) =
      .inf (basicTerm a b) (basicTerm c d) :=
    normInf_eq_inf hab_bot hab_top hcd_bot hcd_top
  have hinf2 : normInf (basicTerm a b) (.compl (basicTerm e f)) =
      .inf (basicTerm a b) (.compl (basicTerm e f)) :=
    normInf_eq_inf hab_bot hab_top (by simp) (by simp)
  have hinf3 : normInf (basicTerm a b) (.sup (basicTerm c d) (.compl (basicTerm e f))) = t :=
    normInf_eq_inf hab_bot hab_top (by simp) (by simp)
  rw [randQty_def]
  simp only [t, reduct_inf, reduct_sup, reduct_compl]
  by_cases hwb : Models w b.1
  · by_cases hwa : Models w a
    · rw [reduct_var_of_models hwb hwa, normInf_top_left]
      by_cases hwd : Models w d.1
      · by_cases hwc : Models w c
        · rw [reduct_var_of_models hwd hwc, normSup_top_left, condPrevTerm_top]
          simp [hwb, hwa, hwd, hwc, models_sup_iff, models_inf_iff]
        · rw [reduct_var_of_models_compl hwd hwc, normSup_bot_left]
          by_cases hwf : Models w f.1
          · by_cases hwe : Models w e
            · rw [reduct_var_of_models hwf hwe, normCompl_top, condPrevTerm_bot]
              simp [hwb, hwa, hwd, hwc, hwf, hwe, models_sup_iff, models_inf_iff, models_compl_iff]
            · rw [reduct_var_of_models_compl hwf hwe, normCompl_bot, condPrevTerm_top]
              simp [hwb, hwa, hwd, hwc, hwf, hwe, models_sup_iff, models_inf_iff, models_compl_iff]
          · rw [reduct_var_of_not_models hwf, hcef]
            simp [hwb, hwa, hwd, hwc, hwf, models_sup_iff, models_inf_iff, models_compl_iff]
      · rw [reduct_var_of_not_models hwd]
        by_cases hwf : Models w f.1
        · by_cases hwe : Models w e
          · rw [reduct_var_of_models hwf hwe, normCompl_top, normSup_bot_right]
            simp [hwb, hwa, hwd, hwf, hwe, models_sup_iff, models_inf_iff, models_compl_iff]
          · rw [reduct_var_of_models_compl hwf hwe, normCompl_bot, normSup_top_right,
              condPrevTerm_top]
            simp [hwb, hwa, hwd, hwf, hwe, models_sup_iff, models_inf_iff, models_compl_iff]
        · rw [reduct_var_of_not_models hwf, hcef, hsup]
          simp [hwb, hwa, hwd, hwf, models_sup_iff, models_inf_iff, models_compl_iff]
    · rw [reduct_var_of_models_compl hwb hwa, normInf_bot_left, condPrevTerm_bot]
      simp [hwb, hwa, models_sup_iff, models_inf_iff, models_compl_iff]
  · rw [reduct_var_of_not_models hwb]
    by_cases hwd : Models w d.1
    · by_cases hwc : Models w c
      · rw [reduct_var_of_models hwd hwc, normSup_top_left, normInf_top_right]
        simp [hwb, hwd, hwc, models_sup_iff, models_inf_iff, models_compl_iff]
      · rw [reduct_var_of_models_compl hwd hwc, normSup_bot_left]
        by_cases hwf : Models w f.1
        · by_cases hwe : Models w e
          · rw [reduct_var_of_models hwf hwe, normCompl_top, normInf_bot_right, condPrevTerm_bot]
            simp [hwb, hwd, hwc, hwf, hwe, models_sup_iff, models_inf_iff, models_compl_iff]
          · rw [reduct_var_of_models_compl hwf hwe, normCompl_bot, normInf_top_right]
            simp [hwb, hwd, hwc, hwf, hwe, models_sup_iff, models_inf_iff, models_compl_iff]
        · rw [reduct_var_of_not_models hwf, hcef, hinf2]
          simp [hwb, hwd, hwc, hwf, models_sup_iff, models_inf_iff, models_compl_iff]
    · rw [reduct_var_of_not_models hwd]
      by_cases hwf : Models w f.1
      · by_cases hwe : Models w e
        · rw [reduct_var_of_models hwf hwe, normCompl_top, normSup_bot_right, hinf1]
          simp [hwb, hwd, hwf, hwe, models_sup_iff, models_inf_iff, models_compl_iff]
        · rw [reduct_var_of_models_compl hwf hwe, normCompl_bot, normSup_top_right,
            normInf_top_right]
          simp [hwb, hwd, hwf, hwe, models_sup_iff, models_inf_iff, models_compl_iff]
      · rw [reduct_var_of_not_models hwf, hcef, hsup, hinf3]
        dsimp only [t]
        simp [hwb, hwd, hwf, models_sup_iff, models_inf_iff, models_compl_iff]

end RandQtyAPI

end RandQty

end Papers.arxiv_2204_14131
