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

public import Papers.arxiv_2204_14131.Properties

/-!
# Probability of Compound Conditionals on `T(A)`

This module formalizes Section 5 (`\label{secProb}`) of Tommaso Flaminio, Angelo Gilio, Lluis
Godo, and Giuseppe Sanfilippo, *"Compound conditionals as random quantities and Boolean algebras"*
(`arXiv:2204.14131`):

1. **Probability valuation `P^*` on terms (Definition 5.1, Proposition 5.2)**: `termProb P t`
   defined as the prevision `\mathbb{P}(X_t)`, its coincidence with `\mathbb{P}^c(X_t)` and
   `\mathbb{P}(X_t \mid \mathbf{b}(t))`, invariance under semantic equivalence `t \equiv t'`,
   recursive expansion over reducts, explicit `permWeight` polynomial dependence on `P`
   (`termProb_determined_by_eval`), and Stalnaker's equation `P^*((a \mid b)) = P(a \mid b)`.
2. **Probabilistic identities and measure on `\mathcal{T}(\mathbf{A})` (Corollaries 5.3–5.4)**:
   all ten Boolean probability identities of Corollary 5.3 (`(1)–(10)`), and the induced finitely
   additive `BooleanAlgebra.ProbMeasure (CondRandAlgebra A)` (`condRandProbMeasure`).
3. **Example 5.5 (`ex5_5_termProb`)**: explicit seven-term expansion of
   `P^*((a \mid b) \land ((c \mid d) \lor \neg (e \mid f)))`, repairing the printed missing outer
   parentheses and missing `\bar{f}` factor documented in `Errata.lean`.

## Main declarations

- `Papers.«arxiv-2204.14131».termProb`
- `Papers.«arxiv-2204.14131».termProb_eq_condPrevTerm`,
  `Papers.«arxiv-2204.14131».termProb_eq_sum_reduct`,
  `Papers.«arxiv-2204.14131».termProb_basicTerm`,
  `Papers.«arxiv-2204.14131».termProb_eq_sum_permWeight`,
  `Papers.«arxiv-2204.14131».termProb_determined_by_eval`
- `Papers.«arxiv-2204.14131».termProb_inf_self` through
  `Papers.«arxiv-2204.14131».termProb_compl` (Corollary 5.3 (1)–(10))
- `Papers.«arxiv-2204.14131».condRandProbMeasure`,
  `Papers.«arxiv-2204.14131».condRandProbMeasure_mk`,
  `Papers.«arxiv-2204.14131».condRandProbMeasure_basicTerm`
- `Papers.«arxiv-2204.14131».ex5_5_termProb`

## Source correspondence

- `main.tex` (`arXiv:2204.14131`):
  - Section 5, Definition 5.1 (`\label{pstar}`, lines 1016–1025): `termProb`,
    `termProb_eq_condPrevTerm`, `termProb_eq_condPrev_antecedentJoin`, `termProb_congr_mk`.
  - Section 5, Proposition 5.2 (lines 1031–1043): `termProb_basicTerm`, `termProb_eq_sum_reduct`,
    `termProb_eq_sum_permWeight`, `termProb_congr_condProb`, `termProb_determined_by_eval`.
  - Section 5, Corollary 5.3 (`\label{propprob}`, lines 1065–1078): `termProb_inf_self` through
    `termProb_compl`.
  - Section 5, Corollary 5.4 (lines 1083–1088): `condRandProbMeasure`, `condRandProbMeasure_mk`,
    `condRandProbMeasure_basicTerm`.
  - Section 5, Example 5.5 (lines 1091–1121, repaired): `ex5_5_termProb` (`main.tex` lines 1113
    and 1118 omit parentheses around `c d \lor \bar{e} f` with an unmatched `)` before `\mid`, and
    omit `\bar{f}` in the sixth summand `a b \bar{c} d \bar{f}`; `ex5_5_termProb` formalizes the
    exact formula, while `Errata.lean` (`errata_ex5_5`) disproves the printed text verbatim).
-/

public section

namespace Papers.arxiv_2204_14131

section TermProbability

variable {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A]

/-- The probability valuation `P^*(t) = \mathbb{P}(X_t)` of a compound conditional term
`t \in \mathbb{T}(A)`. -/
noncomputable def termProb (P : CondProb A) (t : CondTerm A) : ℝ :=
  condPrev P (randQty P t) ⟨⊤, top_ne_bot⟩

lemma termProb_def (P : CondProb A) (t : CondTerm A) :
    termProb P t = condPrev P (randQty P t) ⟨⊤, top_ne_bot⟩ := by
  rfl

/-- Coincidence of `P^*(t)` with the conditional prevision `\mathbb{P}^c(X_t)`. -/
@[grind =]
theorem termProb_eq_condPrevTerm (P : CondProb A) (t : CondTerm A) :
    termProb P t = condPrevTerm P t := by
  rw [termProb_def, uncondPrev_randQty_eq_condPrevTerm]

/-- Characterization of `P^*(t)` as `\mathbb{P}(X_t \mid \mathbf{b}(t))`. -/
theorem termProb_eq_condPrev_antecedentJoin (P : CondProb A) (t : CondTerm A) :
    termProb P t = condPrev P (randQty P t) (antecedentJoinNonBot t) := by
  rw [termProb_eq_condPrevTerm, condPrev_randQty_antecedentJoin]

theorem termProb_nonneg (P : CondProb A) (t : CondTerm A) : 0 ≤ termProb P t := by
  rw [termProb_eq_condPrevTerm]
  exact condPrevTerm_nonneg P t

theorem termProb_le_one (P : CondProb A) (t : CondTerm A) : termProb P t ≤ 1 := by
  rw [termProb_eq_condPrevTerm]
  exact condPrevTerm_le_one P t

theorem termProb_mem_Icc (P : CondProb A) (t : CondTerm A) : termProb P t ∈ Set.Icc 0 1 :=
  ⟨termProb_nonneg P t, termProb_le_one P t⟩

@[simp]
theorem termProb_bot (P : CondProb A) : termProb P (.bot : CondTerm A) = 0 := by
  rw [termProb_eq_condPrevTerm, condPrevTerm_bot]

@[simp]
theorem termProb_top (P : CondProb A) : termProb P (.top : CondTerm A) = 1 := by
  rw [termProb_eq_condPrevTerm, condPrevTerm_top]

/-- Congruence: if `t \equiv s` in `\mathcal{T}(\mathbf{A})`, then `P^*(t) = P^*(s)` for every
`P : CondProb A`. -/
theorem termProb_congr_mk (P : CondProb A) {t s : CondTerm A}
    (h : CondRandAlgebra.mk t = CondRandAlgebra.mk s) : termProb P t = termProb P s := by
  rw [CondRandAlgebra.mk_eq_mk_iff] at h
  rw [termProb_def, termProb_def, h P]

/-- Basic conditional valuation: `P^*((a \mid b)) = P(a \mid b)`. -/
@[simp]
theorem termProb_basicTerm (P : CondProb A) (a : A) (b : NonBot A) :
    termProb P (basicTerm a b) = P.eval a b := by
  rw [termProb_eq_condPrevTerm, condPrevTerm_basicTerm]

/-- Recursive expansion when `Cond(t) \neq \emptyset`:
`P^*(t) = \sum_{w \models \mathbf{b}(t)} P^*(t^w) \cdot P(w \mid \mathbf{b}(t))`. -/
theorem termProb_eq_sum_reduct (P : CondProb A) {t : CondTerm A} (ht : (condSet t).Nonempty) :
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    let _ := Classical.propDecidable
    termProb P t =
      ∑ w : Atom A,
        (if Models w (antecedentJoin t) then termProb P (reduct w t) else 0) *
          P.eval w.1 (antecedentJoinNonBot t) := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  rw [termProb_eq_condPrevTerm, condPrevTerm_eq_sum_models P ht]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · rw [termProb_eq_condPrevTerm]
  · rfl

/-- Unconditional recursive expansion for every `t : CondTerm A`:
`P^*(t) = \sum_{w \in \Omega} P^*(t^w) \cdot P(w \mid \mathbf{b}(t))`. -/
theorem termProb_eq_sum_reduct_univ (P : CondProb A) (t : CondTerm A) :
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    termProb P t =
      ∑ w : Atom A, termProb P (reduct w t) * P.eval w.1 (antecedentJoinNonBot t) := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  by_cases ht : (condSet t).Nonempty
  · rw [termProb_eq_sum_reduct P ht]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : Models w (antecedentJoin t)
    · simp [hw]
    · have hwnb : ¬ Models w (antecedentJoinNonBot t).1 := by
        rwa [coe_antecedentJoinNonBot]
      simp [hw, P.eval_eq_zero_of_not_models hwnb]
  · rw [Finset.not_nonempty_iff_eq_empty] at ht
    have hr : ∀ w : Atom A, termProb P (reduct w t) = termProb P t := fun w ↦ by
      rw [termProb_eq_condPrevTerm, termProb_eq_condPrevTerm,
        reduct_eq_normTerm_of_condSet_empty ht, condPrevTerm_normTerm]
    simp_rw [hr, ← Finset.mul_sum, P.sum_atoms_eq_one, mul_one]

/-- Atom-permutation expansion of `P^*(t)` in terms of `permWeight P`. -/
theorem termProb_eq_sum_permWeight (P : CondProb A) (t : CondTerm A) :
    let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
    termProb P t =
      ∑ π : AtomPerm A,
        if evalLex π t = true then permWeight P π.toAtomOrder else 0 := by
  intro _
  rw [termProb_eq_condPrevTerm, condPrevTerm_eq_sum_atomPerm]

/-- Determination uniqueness: if two conditional probabilities `P₁, P₂` assign identical values on
all pairs `(a, b)`, then `P₁^*(t) = P₂^*(t)`. -/
theorem termProb_congr_condProb {P₁ P₂ : CondProb A}
    (h : ∀ (a : A) (b : NonBot A), P₁.eval a b = P₂.eval a b) (t : CondTerm A) :
    termProb P₁ t = termProb P₂ t := by
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  rw [termProb_eq_sum_permWeight, termProb_eq_sum_permWeight]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs with hev
  · rw [permWeight_def, permWeight_def]
    refine Finset.prod_congr rfl fun i _ ↦ h _ _
  · rfl

/-- Explicit functional dependence: for every `t : CondTerm A`, there exists a polynomial function
`f : (BasicCond A → ℝ) → ℝ` independent of `P` such that `P^*(t) = f (fun c ↦ P.eval c.1 c.2)`
for every conditional probability `P`. -/
theorem termProb_determined_by_eval (t : CondTerm A) :
    ∃ f : (BasicCond A → ℝ) → ℝ,
      ∀ P : CondProb A, termProb P t = f (fun c ↦ P.eval c.1 c.2) := by
  classical
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  refine ⟨fun v ↦ ∑ π : AtomPerm A,
    if evalLex π t = true then ∏ i : Fin (Nat.card (Atom A)), v ((π i).1, remEvent π.toAtomOrder i)
    else 0, fun P ↦ ?_⟩
  rw [termProb_eq_sum_permWeight]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs with hev
  · rw [permWeight_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [AtomPerm.toAtomOrder_apply_val]
  · rfl

private theorem termProb_eq_of_randQty_eq {P : CondProb A} {t s : CondTerm A}
    (h : randQty P t = randQty P s) : termProb P t = termProb P s := by
  rw [termProb_def, termProb_def, h]

/-- Idempotence of `P^*`: `P^*(t) = P^*(t \land t)`. -/
theorem termProb_inf_self (P : CondProb A) (t : CondTerm A) :
    termProb P t = termProb P (.inf t t) :=
  termProb_eq_of_randQty_eq (randQty_inf_self P t)

/-- Commutativity of `P^*`: `P^*(t \land s) = P^*(s \land t)`. -/
theorem termProb_inf_comm (P : CondProb A) (t s : CondTerm A) :
    termProb P (.inf t s) = termProb P (.inf s t) :=
  termProb_eq_of_randQty_eq (randQty_inf_comm P t s)

/-- Associativity of `P^*`: `P^*(t \land (s \land r)) = P^*((t \land s) \land r)`. -/
theorem termProb_inf_assoc (P : CondProb A) (t s r : CondTerm A) :
    termProb P (.inf t (.inf s r)) = termProb P (.inf (.inf t s) r) :=
  termProb_eq_of_randQty_eq (randQty_inf_assoc P t s r)

/-- Contradiction probability: `P^*(t \land \neg t) = 0`. -/
theorem termProb_inf_compl_self (P : CondProb A) (t : CondTerm A) :
    termProb P (.inf t (.compl t)) = 0 := by
  have h0 : randQty P (.inf t (.compl t)) = fun _ ↦ 0 := randQty_inf_compl_self P t
  rw [termProb_def, h0, condPrev_zero]

/-- De Morgan law for `P^*`: `P^*(\neg(t \land s)) = P^*(\neg t \lor \neg s)`. -/
theorem termProb_compl_inf (P : CondProb A) (t s : CondTerm A) :
    termProb P (.compl (.inf t s)) = termProb P (.sup (.compl t) (.compl s)) :=
  termProb_eq_of_randQty_eq (randQty_compl_inf P t s)

/-- Distributivity for `P^*`: `P^*(t \land (s \lor r)) = P^*((t \land s) \lor (t \land r))`. -/
theorem termProb_inf_sup_left (P : CondProb A) (t s r : CondTerm A) :
    termProb P (.inf t (.sup s r)) = termProb P (.sup (.inf t s) (.inf t r)) :=
  termProb_eq_of_randQty_eq (randQty_inf_sup_left P t s r)

/-- Unit valuation: `P^*(t) = 1` whenever `X_t = 1`. -/
theorem termProb_eq_one_of_randQty_eq_one (P : CondProb A) {t : CondTerm A}
    (h : ∀ w : Atom A, randQty P t w = 1) : termProb P t = 1 := by
  rw [termProb_def, show randQty P t = fun _ ↦ 1 from funext h, condPrev_one]

/-- Zero valuation: `P^*(t) = 0` whenever `X_t = 0`. -/
theorem termProb_eq_zero_of_randQty_eq_zero (P : CondProb A) {t : CondTerm A}
    (h : ∀ w : Atom A, randQty P t w = 0) : termProb P t = 0 := by
  rw [termProb_def, show randQty P t = fun _ ↦ 0 from funext h, condPrev_zero]

/-- Inclusion-exclusion for `P^*`: `P^*(t \lor s) = P^*(t) + P^*(s) - P^*(t \land s)`. -/
theorem termProb_sup_eq_add_sub (P : CondProb A) (t s : CondTerm A) :
    termProb P (.sup t s) = termProb P t + termProb P s - termProb P (.inf t s) := by
  rw [termProb_def, randQty_sup_eq_add_sub, condPrev_sub, condPrev_add]
  rfl

/-- Complementation law for `P^*`: `P^*(\neg t) = 1 - P^*(t)`. -/
theorem termProb_compl (P : CondProb A) (t : CondTerm A) :
    termProb P (.compl t) = 1 - termProb P t := by
  rw [termProb_def, randQty_compl_eq_one_sub, condPrev_one_sub]
  rfl

/-- Descent of `P^*` to a finitely additive probability measure
`BooleanAlgebra.ProbMeasure (CondRandAlgebra A)` on `\mathcal{T}(\mathbf{A})`. -/
noncomputable def condRandProbMeasure (P : CondProb A) :
    BooleanAlgebra.ProbMeasure (CondRandAlgebra A) where
  toFun := Quotient.lift (termProb P) fun _ _ h ↦ termProb_congr_mk P (Quotient.sound h)
  map_bot' := by
    change Quotient.lift (termProb P) _ (CondRandAlgebra.mk (basicTerm ⊥ ⟨⊤, top_ne_bot⟩)) = 0
    change termProb P (basicTerm ⊥ ⟨⊤, top_ne_bot⟩) = 0
    rw [termProb_basicTerm, P.eval_bot]
  nonneg' x := by
    induction x using CondRandAlgebra.ind with | h t =>
    exact termProb_nonneg P t
  map_sup_disjoint' {x y} hd := by
    induction x using CondRandAlgebra.ind with | h t =>
    induction y using CondRandAlgebra.ind with | h s =>
    have hbot : CondRandAlgebra.mk (.inf t s) = ⊥ := by
      rw [CondRandAlgebra.mk_inf]
      exact hd.eq_bot
    have h0 : termProb P (.inf t s) = 0 := by
      have heq := termProb_congr_mk P (hbot.trans CondRandAlgebra.mk_bot.symm)
      rwa [termProb_bot] at heq
    change termProb P (.sup t s) = termProb P t + termProb P s
    rw [termProb_sup_eq_add_sub, h0, sub_zero]
  map_top' := by
    change termProb P (basicTerm ⊤ ⟨⊤, top_ne_bot⟩) = 1
    rw [termProb_basicTerm, P.eval_top]

@[simp, grind =]
theorem condRandProbMeasure_mk (P : CondProb A) (t : CondTerm A) :
    condRandProbMeasure P (CondRandAlgebra.mk t) = termProb P t := by
  rfl

/-- Stalnaker's hypothesis / the Equation on `\mathcal{T}(\mathbf{A})`:
`P^*([(a \mid b)]) = P(a \mid b)` for every basic conditional `(a \mid b)`. -/
@[grind =]
theorem condRandProbMeasure_basicTerm (P : CondProb A) (a : A) (b : NonBot A) :
    condRandProbMeasure P (CondRandAlgebra.mk (basicTerm a b)) = P.eval a b := by
  rw [condRandProbMeasure_mk, termProb_basicTerm]

/-- Exact seven-term formula for `P^*((a \mid b) \land ((c \mid d) \lor \neg (e \mid f)))`,
with parenthesized `c d \lor \bar{e} f` in the first summand and the `\bar{f}` factor in the
sixth summand. -/
theorem ex5_5_termProb (P : CondProb A) (a c e : A) (b d f : NonBot A)
    (hbdf : b.1 ⊔ d.1 ⊔ f.1 ≠ ⊥ := fun h ↦
      b.2 (le_bot_iff.mp ((le_sup_left.trans le_sup_left).trans h.le))) :
    let t : CondTerm A :=
      .inf (basicTerm a b) (.sup (basicTerm c d) (.compl (basicTerm e f)))
    let bdF : NonBot A := ⟨b.1 ⊔ d.1 ⊔ f.1, hbdf⟩
    termProb P t =
      P.eval ((a ⊓ b.1) ⊓ ((c ⊓ d.1) ⊔ (eᶜ ⊓ f.1))) bdF +
      P.eval a b * P.eval (b.1ᶜ ⊓ ((c ⊓ d.1) ⊔ (eᶜ ⊓ f.1))) bdF +
      termProb P (.inf (basicTerm a b) (basicTerm c d)) *
        P.eval (b.1ᶜ ⊓ d.1ᶜ ⊓ e ⊓ f.1) bdF +
      termProb P (.inf (basicTerm a b) (.compl (basicTerm e f))) *
        P.eval (b.1ᶜ ⊓ cᶜ ⊓ d.1 ⊓ f.1ᶜ) bdF +
      P.eval c d * P.eval (a ⊓ b.1 ⊓ d.1ᶜ ⊓ e ⊓ f.1) bdF +
      (1 - P.eval e f) * P.eval (a ⊓ b.1 ⊓ cᶜ ⊓ d.1 ⊓ f.1ᶜ) bdF +
      termProb P (.sup (basicTerm c d) (.compl (basicTerm e f))) *
        P.eval (a ⊓ b.1 ⊓ d.1ᶜ ⊓ f.1ᶜ) bdF := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  intro t bdF
  have hj : antecedentJoin t = bdF.1 := by
    have h1 : (condSet (basicTerm a b)).Nonempty := by simp
    have h2 : (condSet (basicTerm c d)).Nonempty := by simp
    have h3 : (condSet (.compl (basicTerm e f))).Nonempty := by simp
    have h23 : (condSet (.sup (basicTerm c d) (.compl (basicTerm e f)))).Nonempty := by
      obtain ⟨u, hu⟩ := h2
      exact ⟨u, mem_condSet_sup.mpr (Or.inl hu)⟩
    dsimp only [t, bdF]
    rw [antecedentJoin_inf_of_nonempty h1 h23, antecedentJoin_sup_of_nonempty h2 h3,
      antecedentJoin_compl, antecedentJoin_basicTerm, antecedentJoin_basicTerm,
      antecedentJoin_basicTerm, sup_assoc]
  have hnb : antecedentJoinNonBot t = bdF :=
    Subtype.ext (by rw [coe_antecedentJoinNonBot, hj])
  rw [termProb_eq_condPrev_antecedentJoin, hnb, condPrev_eq_sum_models]
  rw [P.eval_eq_sum_atoms ((a ⊓ b.1) ⊓ ((c ⊓ d.1) ⊔ (eᶜ ⊓ f.1))) bdF,
    P.eval_eq_sum_atoms (b.1ᶜ ⊓ ((c ⊓ d.1) ⊔ (eᶜ ⊓ f.1))) bdF,
    P.eval_eq_sum_atoms (b.1ᶜ ⊓ d.1ᶜ ⊓ e ⊓ f.1) bdF,
    P.eval_eq_sum_atoms (b.1ᶜ ⊓ cᶜ ⊓ d.1 ⊓ f.1ᶜ) bdF,
    P.eval_eq_sum_atoms (a ⊓ b.1 ⊓ d.1ᶜ ⊓ e ⊓ f.1) bdF,
    P.eval_eq_sum_atoms (a ⊓ b.1 ⊓ cᶜ ⊓ d.1 ⊓ f.1ᶜ) bdF,
    P.eval_eq_sum_atoms (a ⊓ b.1 ⊓ d.1ᶜ ⊓ f.1ᶜ) bdF]
  simp only [Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcmpl : condPrevTerm P (.compl (basicTerm e f)) = 1 - P.eval e f := by
    rw [← termProb_eq_condPrevTerm, termProb_compl, termProb_basicTerm]
  have hrw := ex3_9_randQty P a c e b d f w
  change randQty P t w = _ at hrw
  dsimp only [bdF]
  rw [hrw, condPrevTerm_basicTerm, condPrevTerm_basicTerm, hcmpl]
  simp only [← termProb_eq_condPrevTerm, models_sup_iff, models_inf_iff, models_compl_iff]
  by_cases hwb : Models w b.1
  · by_cases hwa : Models w a
    · by_cases hwd : Models w d.1
      · by_cases hwc : Models w c
        · simp [hwb, hwa, hwd, hwc]
        · by_cases hwf : Models w f.1
          · by_cases hwe : Models w e <;> simp [hwb, hwa, hwd, hwc, hwf, hwe]
          · simp [hwb, hwa, hwd, hwc, hwf]
      · by_cases hwf : Models w f.1
        · by_cases hwe : Models w e <;> simp [hwb, hwa, hwd, hwf, hwe]
        · simp [hwb, hwa, hwd, hwf]
    · simp [hwb, hwa]
  · by_cases hwd : Models w d.1
    · by_cases hwc : Models w c
      · simp [hwb, hwd, hwc]
      · by_cases hwf : Models w f.1
        · by_cases hwe : Models w e <;> simp [hwb, hwd, hwc, hwf, hwe]
        · simp [hwb, hwd, hwc, hwf]
    · by_cases hwf : Models w f.1
      · by_cases hwe : Models w e <;> simp [hwb, hwd, hwf, hwe]
      · simp [hwb, hwd, hwf]

end TermProbability

end Papers.arxiv_2204_14131
