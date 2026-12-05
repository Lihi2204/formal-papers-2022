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

public import Papers.arxiv_2204_14131.Defs

import Mathlib.Logic.Relation

/-!
# Syntactic Normalization and w-Reducts of Compound Conditionals

This module formalizes the syntactic reduction and `w`-reduct machinery from Section 3 of
Tommaso Flaminio, Angelo Gilio, Lluis Godo, and Giuseppe Sanfilippo,
*"Compound conditionals as random quantities and Boolean algebras"* (`arXiv:2204.14131`):

1. **Syntactic normalization (`normCompl`, `normInf`, `normSup`, `normTerm`, `IsReduced`,
   `RedStep`)**: one-step Boolean constant-elimination rules (Definition 3.1(2)) and confluence
   of multi-step reductions to normal form `normTerm`.
2. **Syntactic `w`-reducts (`substAtom`, `reduct`, `redSet`, `properRedSet`)**: Definition 3.1,
   the repaired structural commutation law for Lemma 3.2 (`reduct_compl`, `reduct_inf`,
   `reduct_sup`), strict decrease of `condSet` cardinality when `w \models \mathbf{b}(t)`,
   idempotence `reduct_idem`, and Example 3.3.

## Main declarations

- `Papers.«arxiv-2204.14131».normCompl`, `Papers.«arxiv-2204.14131».normInf`,
  `Papers.«arxiv-2204.14131».normSup`, `Papers.«arxiv-2204.14131».normTerm`,
  `Papers.«arxiv-2204.14131».HasNoConst`, `Papers.«arxiv-2204.14131».IsReduced`,
  `Papers.«arxiv-2204.14131».RedStep`
- `Papers.«arxiv-2204.14131».substAtom`, `Papers.«arxiv-2204.14131».reduct`,
  `Papers.«arxiv-2204.14131».redSet`, `Papers.«arxiv-2204.14131».properRedSet`
- `Papers.«arxiv-2204.14131».eq_normTerm_of_red_isReduced`,
  `Papers.«arxiv-2204.14131».card_condSet_reduct_lt`,
  `Papers.«arxiv-2204.14131».ex3_3_reducts`, `Papers.«arxiv-2204.14131».ex3_3_redSet_subset`

## Source correspondence

- `main.tex` (`arXiv:2204.14131`):
  - Section 3, Definition 3.1 (lines 481–495): `normCompl`, `normInf`, `normSup`, `normTerm`,
    `RedStep`, `substAtom`, `reduct`, `redSet`, `properRedSet`.
  - Section 3, Lemma 3.2 (repaired, lines 501–507): `reduct_compl`, `reduct_inf`, `reduct_sup`.
  - Section 3, Example 3.3 (lines 511–519): `ex3_3_reducts`, `ex3_3_redSet_subset`.
  - Note on Lemma 3.2: literal term equality `(\neg t)^w = \neg t^w`, `(t \land s)^w = t^w \land
    s^w`,
    `(t \lor s)^w = t^w \lor s^w` fails (disproved in `Errata.lean`) and is repaired via
    `normCompl`, `normInf`, and `normSup` in `reduct_compl`, `reduct_inf`, `reduct_sup`.
-/

public section

namespace Papers.arxiv_2204_14131

/-! ### Normalization and syntactic w-reducts (Definition 3.1, repaired Lemma 3.2) -/

section Reduction

variable {A : Type*} [BooleanAlgebra A]

/-- One-step negation reduction rule `\neg 1 := 0`, `\neg 0 := 1`. -/
def normCompl : CondTerm A → CondTerm A
  | .top => .bot
  | .bot => .top
  | t => .compl t

/-- Definitional unfolding of `normCompl`. -/
lemma normCompl_def (t : CondTerm A) :
    normCompl t = match t with | .top => .bot | .bot => .top | r => .compl r := by
  cases t <;> rfl

@[simp, grind =] theorem normCompl_top : normCompl (.top : CondTerm A) = .bot := by rfl
@[simp, grind =] theorem normCompl_bot : normCompl (.bot : CondTerm A) = .top := by rfl

theorem normCompl_eq_compl {t : CondTerm A} (ht1 : t ≠ .top) (ht2 : t ≠ .bot) :
    normCompl t = .compl t := by
  cases t with
  | top => exact absurd rfl ht1
  | bot => exact absurd rfl ht2
  | _ => rfl

@[simp, grind =] theorem normCompl_var (c : BasicCond A) :
    normCompl (.var c) = .compl (.var c) := by rfl
@[simp, grind =] theorem normCompl_compl (t : CondTerm A) :
    normCompl (.compl t) = .compl (.compl t) := by rfl
@[simp, grind =] theorem normCompl_inf (t s : CondTerm A) :
    normCompl (.inf t s) = .compl (.inf t s) := by rfl
@[simp, grind =] theorem normCompl_sup (t s : CondTerm A) :
    normCompl (.sup t s) = .compl (.sup t s) := by rfl

/-- One-step conjunction reduction rules `r \land 1 = 1 \land r := r`,
`r \land 0 = 0 \land r := 0`. -/
def normInf : CondTerm A → CondTerm A → CondTerm A
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, s => s
  | r, .top => r
  | r, s => .inf r s

/-- Definitional unfolding of `normInf`. -/
lemma normInf_def (r s : CondTerm A) :
    normInf r s = match r, s with
      | .bot, _ => .bot | _, .bot => .bot | .top, u => u | u, .top => u | u, v => .inf u v := by
  cases r <;> cases s <;> rfl

@[simp, grind =] theorem normInf_bot_left (s : CondTerm A) : normInf .bot s = .bot := by
  cases s <;> rfl

@[simp, grind =] theorem normInf_bot_right (r : CondTerm A) : normInf r .bot = .bot := by
  cases r <;> rfl

@[simp, grind =] theorem normInf_top_left (s : CondTerm A) : normInf .top s = s := by
  cases s <;> rfl

@[simp, grind =] theorem normInf_top_right (r : CondTerm A) : normInf r .top = r := by
  cases r <;> rfl

theorem normInf_eq_inf {r s : CondTerm A} (hr1 : r ≠ .bot) (hr2 : r ≠ .top)
    (hs1 : s ≠ .bot) (hs2 : s ≠ .top) : normInf r s = .inf r s := by
  cases r <;> cases s <;> simp_all [normInf_def]

/-- One-step disjunction reduction rules `r \lor 1 = 1 \lor r := 1`,
`r \lor 0 = 0 \lor r := r`. -/
def normSup : CondTerm A → CondTerm A → CondTerm A
  | .top, _ => .top
  | _, .top => .top
  | .bot, s => s
  | r, .bot => r
  | r, s => .sup r s

/-- Definitional unfolding of `normSup`. -/
lemma normSup_def (r s : CondTerm A) :
    normSup r s = match r, s with
      | .top, _ => .top | _, .top => .top | .bot, u => u | u, .bot => u | u, v => .sup u v := by
  cases r <;> cases s <;> rfl

@[simp, grind =] theorem normSup_top_left (s : CondTerm A) : normSup .top s = .top := by
  cases s <;> rfl

@[simp, grind =] theorem normSup_top_right (r : CondTerm A) : normSup r .top = .top := by
  cases r <;> rfl

@[simp, grind =] theorem normSup_bot_left (s : CondTerm A) : normSup .bot s = s := by
  cases s <;> rfl

@[simp, grind =] theorem normSup_bot_right (r : CondTerm A) : normSup r .bot = r := by
  cases r <;> rfl

theorem normSup_eq_sup {r s : CondTerm A} (hr1 : r ≠ .top) (hr2 : r ≠ .bot)
    (hs1 : s ≠ .top) (hs2 : s ≠ .bot) : normSup r s = .sup r s := by
  cases r <;> cases s <;> simp_all [normSup_def]

/-- Normalize a term `t : CondTerm A` by applying all constant-elimination reduction rules
bottom-up. -/
def normTerm : CondTerm A → CondTerm A
  | .var c => .var c
  | .bot => .bot
  | .top => .top
  | .compl t => normCompl (normTerm t)
  | .inf t s => normInf (normTerm t) (normTerm s)
  | .sup t s => normSup (normTerm t) (normTerm s)

/-- Definitional unfolding of `normTerm`. -/
lemma normTerm_def (t : CondTerm A) :
    normTerm t = match t with
      | .var c => .var c
      | .bot => .bot
      | .top => .top
      | .compl s => normCompl (normTerm s)
      | .inf s₁ s₂ => normInf (normTerm s₁) (normTerm s₂)
      | .sup s₁ s₂ => normSup (normTerm s₁) (normTerm s₂) := by
  cases t <;> rfl

@[simp, grind =] theorem normTerm_var (c : BasicCond A) : normTerm (.var c) = .var c := by rfl
@[simp, grind =] theorem normTerm_bot : normTerm (.bot : CondTerm A) = .bot := by rfl
@[simp, grind =] theorem normTerm_top : normTerm (.top : CondTerm A) = .top := by rfl
@[simp, grind =] theorem normTerm_compl (t : CondTerm A) :
    normTerm (.compl t) = normCompl (normTerm t) := by rfl
@[simp, grind =] theorem normTerm_inf (t s : CondTerm A) :
    normTerm (.inf t s) = normInf (normTerm t) (normTerm s) := by rfl
@[simp, grind =] theorem normTerm_sup (t s : CondTerm A) :
    normTerm (.sup t s) = normSup (normTerm t) (normTerm s) := by rfl

/-- Purely non-constant terms containing neither `.bot` nor `.top` as subterms. -/
inductive HasNoConst : CondTerm A → Prop where
  | var (c : BasicCond A) : HasNoConst (.var c)
  | compl {t : CondTerm A} : HasNoConst t → HasNoConst (.compl t)
  | inf {t s : CondTerm A} : HasNoConst t → HasNoConst s → HasNoConst (.inf t s)
  | sup {t s : CondTerm A} : HasNoConst t → HasNoConst s → HasNoConst (.sup t s)

/-- Normal-form predicate matching no remaining constant-elimination reductions: a term is `.top`,
`.bot`, or contains no constant subterms (`HasNoConst`). -/
def IsReduced (t : CondTerm A) : Prop := t = .top ∨ t = .bot ∨ HasNoConst t

/-- Definitional unfolding of `IsReduced`. -/
lemma isReduced_def (t : CondTerm A) :
    IsReduced t = (t = .top ∨ t = .bot ∨ HasNoConst t) := by rfl

theorem isReduced_iff {t : CondTerm A} :
    IsReduced t ↔ t = .top ∨ t = .bot ∨ HasNoConst t := by
  rw [isReduced_def]

theorem HasNoConst.ne_top {t : CondTerm A} (h : HasNoConst t) : t ≠ .top := by
  cases h <;> simp

theorem HasNoConst.ne_bot {t : CondTerm A} (h : HasNoConst t) : t ≠ .bot := by
  cases h <;> simp

theorem HasNoConst.condSet_nonempty {t : CondTerm A} (h : HasNoConst t) :
    (condSet t).Nonempty := by
  induction h with
  | var c => exact ⟨c, by simp⟩
  | compl _ ih => simpa using ih
  | inf _ _ ih _ =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, mem_condSet_inf.mpr (Or.inl hc)⟩
  | sup _ _ ih _ =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, mem_condSet_sup.mpr (Or.inl hc)⟩

theorem HasNoConst.normCompl_eq {t : CondTerm A} (h : HasNoConst t) :
    normCompl t = .compl t :=
  normCompl_eq_compl h.ne_top h.ne_bot

theorem HasNoConst.normInf_eq {t s : CondTerm A} (ht : HasNoConst t) (hs : HasNoConst s) :
    normInf t s = .inf t s :=
  normInf_eq_inf ht.ne_bot ht.ne_top hs.ne_bot hs.ne_top

theorem HasNoConst.normSup_eq {t s : CondTerm A} (ht : HasNoConst t) (hs : HasNoConst s) :
    normSup t s = .sup t s :=
  normSup_eq_sup ht.ne_top ht.ne_bot hs.ne_top hs.ne_bot

theorem isReduced_normCompl {t : CondTerm A} (ht : IsReduced t) : IsReduced (normCompl t) := by
  rw [isReduced_def] at ht ⊢
  rcases ht with rfl | rfl | ht
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (ht.normCompl_eq ▸ HasNoConst.compl ht))

theorem isReduced_normInf {t s : CondTerm A} (ht : IsReduced t) (hs : IsReduced s) :
    IsReduced (normInf t s) := by
  rw [isReduced_def] at ht hs ⊢
  rcases ht with rfl | rfl | ht <;> rcases hs with rfl | rfl | hs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rw [normInf_top_left]; exact Or.inr (Or.inr hs)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · rw [normInf_top_right]; exact Or.inr (Or.inr ht)
  · rw [normInf_bot_right]; exact Or.inr (Or.inl rfl)
  · rw [ht.normInf_eq hs]; exact Or.inr (Or.inr (HasNoConst.inf ht hs))

theorem isReduced_normSup {t s : CondTerm A} (ht : IsReduced t) (hs : IsReduced s) :
    IsReduced (normSup t s) := by
  rw [isReduced_def] at ht hs ⊢
  rcases ht with rfl | rfl | ht <;> rcases hs with rfl | rfl | hs
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rw [normSup_bot_left]; exact Or.inr (Or.inr hs)
  · rw [normSup_top_right]; exact Or.inl rfl
  · rw [normSup_bot_right]; exact Or.inr (Or.inr ht)
  · rw [ht.normSup_eq hs]; exact Or.inr (Or.inr (HasNoConst.sup ht hs))

theorem isReduced_normTerm (t : CondTerm A) : IsReduced (normTerm t) := by
  induction t with
  | var c => rw [isReduced_def]; exact Or.inr (Or.inr (HasNoConst.var c))
  | bot => rw [isReduced_def]; exact Or.inr (Or.inl rfl)
  | top => rw [isReduced_def]; exact Or.inl rfl
  | compl _ ih => exact isReduced_normCompl ih
  | inf _ _ ih₁ ih₂ => exact isReduced_normInf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact isReduced_normSup ih₁ ih₂

theorem normTerm_eq_self_of_isReduced {t : CondTerm A} (ht : IsReduced t) : normTerm t = t := by
  rw [isReduced_def] at ht
  rcases ht with rfl | rfl | ht
  · rfl
  · rfl
  · induction ht with
    | var _ => rfl
    | compl ht ih => rw [normTerm_compl, ih, ht.normCompl_eq]
    | inf ht hs ih₁ ih₂ => rw [normTerm_inf, ih₁, ih₂, ht.normInf_eq hs]
    | sup ht hs ih₁ ih₂ => rw [normTerm_sup, ih₁, ih₂, ht.normSup_eq hs]

/-- Single-step context rewrite relation formalizing the nine constant-elimination reduction
equations. -/
inductive RedStep : CondTerm A → CondTerm A → Prop where
  | compl_top : RedStep (.compl .top) .bot
  | compl_bot : RedStep (.compl .bot) .top
  | inf_top_right (r : CondTerm A) : RedStep (.inf r .top) r
  | inf_top_left (r : CondTerm A) : RedStep (.inf .top r) r
  | inf_bot_right (r : CondTerm A) : RedStep (.inf r .bot) .bot
  | inf_bot_left (r : CondTerm A) : RedStep (.inf .bot r) .bot
  | sup_top_right (r : CondTerm A) : RedStep (.sup r .top) .top
  | sup_top_left (r : CondTerm A) : RedStep (.sup .top r) .top
  | sup_bot_right (r : CondTerm A) : RedStep (.sup r .bot) r
  | sup_bot_left (r : CondTerm A) : RedStep (.sup .bot r) r
  | compl_cong {t t' : CondTerm A} : RedStep t t' → RedStep (.compl t) (.compl t')
  | inf_left {t t' s : CondTerm A} : RedStep t t' → RedStep (.inf t s) (.inf t' s)
  | inf_right {t s s' : CondTerm A} : RedStep s s' → RedStep (.inf t s) (.inf t s')
  | sup_left {t t' s : CondTerm A} : RedStep t t' → RedStep (.sup t s) (.sup t' s)
  | sup_right {t s s' : CondTerm A} : RedStep s s' → RedStep (.sup t s) (.sup t s')

theorem normTerm_eq_of_redStep {t₁ t₂ : CondTerm A} (h : RedStep t₁ t₂) :
    normTerm t₁ = normTerm t₂ := by
  induction h with
  | compl_top => rfl
  | compl_bot => rfl
  | inf_top_right r => simp
  | inf_top_left r => simp
  | inf_bot_right r => simp
  | inf_bot_left r => simp
  | sup_top_right r => simp
  | sup_top_left r => simp
  | sup_bot_right r => simp
  | sup_bot_left r => simp
  | compl_cong _ ih => simp [ih]
  | inf_left _ ih => simp [ih]
  | inf_right _ ih => simp [ih]
  | sup_left _ ih => simp [ih]
  | sup_right _ ih => simp [ih]

private theorem normCompl_red {t : CondTerm A} :
    Relation.ReflTransGen RedStep (.compl t) (normCompl t) := by
  cases t with
  | top => exact Relation.ReflTransGen.single .compl_top
  | bot => exact Relation.ReflTransGen.single .compl_bot
  | _ => exact Relation.ReflTransGen.refl

private theorem normInf_red {t s : CondTerm A} :
    Relation.ReflTransGen RedStep (.inf t s) (normInf t s) := by
  by_cases htb : t = .bot
  · subst htb; rw [normInf_bot_left]; exact Relation.ReflTransGen.single (.inf_bot_left s)
  · by_cases hsb : s = .bot
    · subst hsb; rw [normInf_bot_right]; exact Relation.ReflTransGen.single (.inf_bot_right t)
    · by_cases htt : t = .top
      · subst htt; rw [normInf_top_left]; exact Relation.ReflTransGen.single (.inf_top_left s)
      · by_cases hst : s = .top
        · subst hst; rw [normInf_top_right]; exact Relation.ReflTransGen.single (.inf_top_right t)
        · rw [normInf_eq_inf htb htt hsb hst]

private theorem normSup_red {t s : CondTerm A} :
    Relation.ReflTransGen RedStep (.sup t s) (normSup t s) := by
  by_cases htt : t = .top
  · subst htt; rw [normSup_top_left]; exact Relation.ReflTransGen.single (.sup_top_left s)
  · by_cases hst : s = .top
    · subst hst; rw [normSup_top_right]; exact Relation.ReflTransGen.single (.sup_top_right t)
    · by_cases htb : t = .bot
      · subst htb; rw [normSup_bot_left]; exact Relation.ReflTransGen.single (.sup_bot_left s)
      · by_cases hsb : s = .bot
        · subst hsb; rw [normSup_bot_right]; exact Relation.ReflTransGen.single (.sup_bot_right t)
        · rw [normSup_eq_sup htt htb hst hsb]

private theorem red_compl_cong {t t' : CondTerm A} (h : Relation.ReflTransGen RedStep t t') :
    Relation.ReflTransGen RedStep (.compl t) (.compl t') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.tail (.compl_cong step)

private theorem red_inf_cong {t t' s s' : CondTerm A}
    (ht : Relation.ReflTransGen RedStep t t') (hs : Relation.ReflTransGen RedStep s s') :
    Relation.ReflTransGen RedStep (.inf t s) (.inf t' s') := by
  refine Relation.ReflTransGen.trans (b := .inf t' s) ?_ ?_
  · induction ht with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step ih => exact ih.tail (.inf_left step)
  · induction hs with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step ih => exact ih.tail (.inf_right step)

private theorem red_sup_cong {t t' s s' : CondTerm A}
    (ht : Relation.ReflTransGen RedStep t t') (hs : Relation.ReflTransGen RedStep s s') :
    Relation.ReflTransGen RedStep (.sup t s) (.sup t' s') := by
  refine Relation.ReflTransGen.trans (b := .sup t' s) ?_ ?_
  · induction ht with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step ih => exact ih.tail (.sup_left step)
  · induction hs with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step ih => exact ih.tail (.sup_right step)

/-- Any term reduces via constant-elimination rewrite steps to `normTerm t`. -/
theorem red_to_normTerm (t : CondTerm A) :
    Relation.ReflTransGen RedStep t (normTerm t) := by
  induction t with
  | var _ | bot | top => exact Relation.ReflTransGen.refl
  | compl _ ih => exact (red_compl_cong ih).trans normCompl_red
  | inf _ _ ih₁ ih₂ => exact (red_inf_cong ih₁ ih₂).trans normInf_red
  | sup _ _ ih₁ ih₂ => exact (red_sup_cong ih₁ ih₂).trans normSup_red

/-- No `RedStep` applies to a reduced term (`IsReduced t`). -/
theorem not_redStep_of_isReduced {t u : CondTerm A} (ht : IsReduced t) : ¬ RedStep t u := by
  rw [isReduced_def] at ht
  rcases ht with rfl | rfl | ht
  · intro h; cases h
  · intro h; cases h
  · intro h
    induction ht generalizing u with
    | var _ => cases h
    | compl hnc ih =>
      cases h with
      | compl_top => exact absurd rfl hnc.ne_top
      | compl_bot => exact absurd rfl hnc.ne_bot
      | compl_cong hs => exact ih hs
    | inf hnc₁ hnc₂ ih₁ ih₂ =>
      cases h with
      | inf_top_right _ => exact absurd rfl hnc₂.ne_top
      | inf_top_left _ => exact absurd rfl hnc₁.ne_top
      | inf_bot_right _ => exact absurd rfl hnc₂.ne_bot
      | inf_bot_left _ => exact absurd rfl hnc₁.ne_bot
      | inf_left hs => exact ih₁ hs
      | inf_right hs => exact ih₂ hs
    | sup hnc₁ hnc₂ ih₁ ih₂ =>
      cases h with
      | sup_top_right _ => exact absurd rfl hnc₂.ne_top
      | sup_top_left _ => exact absurd rfl hnc₁.ne_top
      | sup_bot_right _ => exact absurd rfl hnc₂.ne_bot
      | sup_bot_left _ => exact absurd rfl hnc₁.ne_bot
      | sup_left hs => exact ih₁ hs
      | sup_right hs => exact ih₂ hs

/-- Confluence and normal-form uniqueness: any normal form reachable from `t` via
constant-elimination rewrite steps equals `normTerm t`. -/
theorem eq_normTerm_of_red_isReduced {t u : CondTerm A}
    (hred : Relation.ReflTransGen RedStep t u) (hu : IsReduced u) : u = normTerm t := by
  have heq : normTerm t = normTerm u := by
    clear hu
    induction hred with
    | refl => rfl
    | tail _ step ih => exact ih.trans (normTerm_eq_of_redStep step)
  exact (normTerm_eq_self_of_isReduced hu).symm.trans heq.symm

/-- Atomic substitution step: replace each basic conditional `(a \mid b)` in `t` by `1` if
`w \models a b` and by `0` if `w \models \bar{a} b`, leaving it unchanged when `w \not\models b`. -/
noncomputable def substAtom (w : Atom A) : CondTerm A → CondTerm A
  | .var c =>
    let _ := Classical.propDecidable (Models w c.2.1)
    let _ := Classical.propDecidable (Models w c.1)
    if Models w c.2.1 then (if Models w c.1 then .top else .bot) else .var c
  | .bot => .bot
  | .top => .top
  | .compl t => .compl (substAtom w t)
  | .inf t s => .inf (substAtom w t) (substAtom w s)
  | .sup t s => .sup (substAtom w t) (substAtom w s)

/-- The `w`-reduct `t^w` of `t \in \mathbb{T}(A)`, obtained by substituting basic conditionals
true or false under `w` and reducing Boolean constants. -/
noncomputable def reduct (w : Atom A) : CondTerm A → CondTerm A
  | .var c =>
    let _ := Classical.propDecidable (Models w c.2.1)
    let _ := Classical.propDecidable (Models w c.1)
    if Models w c.2.1 then (if Models w c.1 then .top else .bot) else .var c
  | .bot => .bot
  | .top => .top
  | .compl t => normCompl (reduct w t)
  | .inf t s => normInf (reduct w t) (reduct w s)
  | .sup t s => normSup (reduct w t) (reduct w s)

/-- Definitional unfolding of `reduct`. -/
lemma reduct_def (w : Atom A) (t : CondTerm A) : reduct w t = normTerm (substAtom w t) := by
  induction t with
  | var c =>
    by_cases hb : Models w c.2.1 <;> by_cases ha : Models w c.1 <;>
      simp [reduct, substAtom, hb, ha]
  | bot => rfl
  | top => rfl
  | compl _ ih => simp [reduct, substAtom, ih]
  | inf _ _ ih₁ ih₂ => simp [reduct, substAtom, ih₁, ih₂]
  | sup _ _ ih₁ ih₂ => simp [reduct, substAtom, ih₁, ih₂]

@[simp, grind =] theorem reduct_bot (w : Atom A) : reduct w (.bot : CondTerm A) = .bot := by rfl
@[simp, grind =] theorem reduct_top (w : Atom A) : reduct w (.top : CondTerm A) = .top := by rfl

/-- Complementation law for `w`-reducts (with top-level constant normalization):
`(\neg t)^w = normCompl (t^w)`. -/
@[simp, grind =] theorem reduct_compl (w : Atom A) (t : CondTerm A) :
    reduct w (.compl t) = normCompl (reduct w t) := by rfl

/-- Conjunction law for `w`-reducts (with top-level constant normalization):
`(t \land s)^w = normInf (t^w) (s^w)`. -/
@[simp, grind =] theorem reduct_inf (w : Atom A) (t s : CondTerm A) :
    reduct w (.inf t s) = normInf (reduct w t) (reduct w s) := by rfl

/-- Disjunction law for `w`-reducts (with top-level constant normalization):
`(t \lor s)^w = normSup (t^w) (s^w)`. -/
@[simp, grind =] theorem reduct_sup (w : Atom A) (t s : CondTerm A) :
    reduct w (.sup t s) = normSup (reduct w t) (reduct w s) := by rfl

theorem reduct_var_pos_pos {w : Atom A} {c : BasicCond A}
    (hb : Models w c.2.1) (ha : Models w c.1) : reduct w (.var c) = .top := by
  simp [reduct, hb, ha]

theorem reduct_var_pos_neg {w : Atom A} {c : BasicCond A}
    (hb : Models w c.2.1) (ha : ¬ Models w c.1) : reduct w (.var c) = .bot := by
  simp [reduct, hb, ha]

theorem reduct_var_neg {w : Atom A} {c : BasicCond A}
    (hb : ¬ Models w c.2.1) : reduct w (.var c) = .var c := by
  simp [reduct, hb]

theorem reduct_var_of_models {w : Atom A} {a : A} {b : NonBot A}
    (hb : Models w b.1) (ha : Models w a) : reduct w (basicTerm a b) = .top := by
  rw [basicTerm_def]; exact reduct_var_pos_pos hb ha

theorem reduct_var_of_models_compl {w : Atom A} {a : A} {b : NonBot A}
    (hb : Models w b.1) (ha : ¬ Models w a) : reduct w (basicTerm a b) = .bot := by
  rw [basicTerm_def]; exact reduct_var_pos_neg hb ha

theorem reduct_var_of_not_models {w : Atom A} {a : A} {b : NonBot A}
    (hb : ¬ Models w b.1) : reduct w (basicTerm a b) = basicTerm a b := by
  rw [basicTerm_def]; exact reduct_var_neg hb

theorem isReduced_reduct (w : Atom A) (t : CondTerm A) : IsReduced (reduct w t) := by
  rw [reduct_def]
  exact isReduced_normTerm _

theorem normTerm_reduct (w : Atom A) (t : CondTerm A) : normTerm (reduct w t) = reduct w t :=
  normTerm_eq_self_of_isReduced (isReduced_reduct w t)

theorem reduct_normCompl (w : Atom A) (t : CondTerm A) :
    reduct w (normCompl t) = normCompl (reduct w t) := by
  cases t <;> rfl

theorem reduct_normInf (w : Atom A) (t s : CondTerm A) :
    reduct w (normInf t s) = normInf (reduct w t) (reduct w s) := by
  by_cases htb : t = .bot
  · subst htb; simp
  · by_cases hsb : s = .bot
    · subst hsb; simp
    · by_cases htt : t = .top
      · subst htt; simp
      · by_cases hst : s = .top
        · subst hst; simp
        · rw [normInf_eq_inf htb htt hsb hst, reduct_inf]

theorem reduct_normSup (w : Atom A) (t s : CondTerm A) :
    reduct w (normSup t s) = normSup (reduct w t) (reduct w s) := by
  by_cases htt : t = .top
  · subst htt; simp
  · by_cases hst : s = .top
    · subst hst; simp
    · by_cases htb : t = .bot
      · subst htb; simp
      · by_cases hsb : s = .bot
        · subst hsb; simp
        · rw [normSup_eq_sup htt htb hst hsb, reduct_sup]

@[simp, grind =] theorem reduct_normTerm (w : Atom A) (t : CondTerm A) :
    reduct w (normTerm t) = reduct w t := by
  induction t with
  | var _ | bot | top => rfl
  | compl _ ih => rw [normTerm_compl, reduct_normCompl, reduct_compl, ih]
  | inf _ _ ih₁ ih₂ => rw [normTerm_inf, reduct_normInf, reduct_inf, ih₁, ih₂]
  | sup _ _ ih₁ ih₂ => rw [normTerm_sup, reduct_normSup, reduct_sup, ih₁, ih₂]

theorem mem_condSet_normCompl {t : CondTerm A} {c : BasicCond A} :
    c ∈ condSet (normCompl t) → c ∈ condSet t := by
  cases t <;> simp [normCompl]

theorem mem_condSet_normInf {t s : CondTerm A} {c : BasicCond A} :
    c ∈ condSet (normInf t s) → c ∈ condSet t ∨ c ∈ condSet s := by
  intro hc
  by_cases htb : t = .bot
  · subst htb; simp at hc
  · by_cases hsb : s = .bot
    · subst hsb; simp at hc
    · by_cases htt : t = .top
      · subst htt; simp only [normInf_top_left] at hc; exact Or.inr hc
      · by_cases hst : s = .top
        · subst hst; simp only [normInf_top_right] at hc; exact Or.inl hc
        · rw [normInf_eq_inf htb htt hsb hst] at hc
          exact mem_condSet_inf.mp hc

theorem mem_condSet_normSup {t s : CondTerm A} {c : BasicCond A} :
    c ∈ condSet (normSup t s) → c ∈ condSet t ∨ c ∈ condSet s := by
  intro hc
  by_cases htt : t = .top
  · subst htt; simp at hc
  · by_cases hst : s = .top
    · subst hst; simp at hc
    · by_cases htb : t = .bot
      · subst htb; simp only [normSup_bot_left] at hc; exact Or.inr hc
      · by_cases hsb : s = .bot
        · subst hsb; simp only [normSup_bot_right] at hc; exact Or.inl hc
        · rw [normSup_eq_sup htt htb hst hsb] at hc
          exact mem_condSet_sup.mp hc

theorem condSet_normTerm_subset (t : CondTerm A) : condSet (normTerm t) ⊆ condSet t := by
  intro c hc
  induction t with
  | var _ => simpa using hc
  | bot => simp at hc
  | top => simp at hc
  | compl _ ih =>
    rw [normTerm_compl] at hc
    rw [condSet_compl]
    exact ih (mem_condSet_normCompl hc)
  | inf _ _ ih₁ ih₂ =>
    rw [normTerm_inf] at hc
    rcases mem_condSet_normInf hc with h | h
    · exact mem_condSet_inf.mpr (Or.inl (ih₁ h))
    · exact mem_condSet_inf.mpr (Or.inr (ih₂ h))
  | sup _ _ ih₁ ih₂ =>
    rw [normTerm_sup] at hc
    rcases mem_condSet_normSup hc with h | h
    · exact mem_condSet_sup.mpr (Or.inl (ih₁ h))
    · exact mem_condSet_sup.mpr (Or.inr (ih₂ h))

theorem mem_condSet_reduct {w : Atom A} {t : CondTerm A} {c : BasicCond A}
    (hc : c ∈ condSet (reduct w t)) : c ∈ condSet t ∧ ¬ Models w c.2.1 := by
  induction t with
  | var d =>
    by_cases hdb : Models w d.2.1
    · by_cases hda : Models w d.1
      · rw [reduct_var_pos_pos hdb hda, condSet_top] at hc
        simp at hc
      · rw [reduct_var_pos_neg hdb hda, condSet_bot] at hc
        simp at hc
    · rw [reduct_var_neg hdb, condSet_var, Finset.mem_singleton] at hc
      subst hc
      exact ⟨by simp, hdb⟩
  | bot => rw [reduct_bot, condSet_bot] at hc; simp at hc
  | top => rw [reduct_top, condSet_top] at hc; simp at hc
  | compl _ ih =>
    rw [reduct_compl] at hc
    rw [condSet_compl]
    exact ih (mem_condSet_normCompl hc)
  | inf _ _ ih₁ ih₂ =>
    rw [reduct_inf] at hc
    rcases mem_condSet_normInf hc with h | h
    · exact ⟨mem_condSet_inf.mpr (Or.inl (ih₁ h).1), (ih₁ h).2⟩
    · exact ⟨mem_condSet_inf.mpr (Or.inr (ih₂ h).1), (ih₂ h).2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [reduct_sup] at hc
    rcases mem_condSet_normSup hc with h | h
    · exact ⟨mem_condSet_sup.mpr (Or.inl (ih₁ h).1), (ih₁ h).2⟩
    · exact ⟨mem_condSet_sup.mpr (Or.inr (ih₂ h).1), (ih₂ h).2⟩

theorem condSet_reduct_subset (w : Atom A) (t : CondTerm A) : condSet (reduct w t) ⊆ condSet t :=
  fun _ hc ↦ (mem_condSet_reduct hc).1

theorem not_models_antecedentJoin_reduct (w : Atom A) (t : CondTerm A)
    (hne : (condSet (reduct w t)).Nonempty) : ¬ Models w (antecedentJoin (reduct w t)) := by
  rw [models_iff, antecedentJoin_eq_sup_of_nonempty hne,
    BooleanAlgebra.isAtom_le_finset_sup_iff w.2]
  rintro ⟨c, hc, hwc⟩
  rw [← models_iff] at hwc
  exact (mem_condSet_reduct hc).2 hwc

theorem antecedentJoin_reduct_le {w : Atom A} {t : CondTerm A}
    (hne : (condSet (reduct w t)).Nonempty) : antecedentJoin (reduct w t) ≤ antecedentJoin t :=
  antecedentJoin_le_of_condSet_subset hne (condSet_reduct_subset w t)

theorem card_condSet_reduct_lt {w : Atom A} {t : CondTerm A}
    (ht : (condSet t).Nonempty) (hw : Models w (antecedentJoin t)) :
    (condSet (reduct w t)).card < (condSet t).card := by
  have hsub : condSet (reduct w t) ⊆ condSet t := condSet_reduct_subset w t
  rw [models_iff, antecedentJoin_eq_sup_of_nonempty ht,
    BooleanAlgebra.isAtom_le_finset_sup_iff w.2] at hw
  obtain ⟨c, hct, hwc⟩ := hw
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
  rw [← heq] at hct
  rw [← models_iff] at hwc
  exact (mem_condSet_reduct hct).2 hwc

theorem substAtom_eq_self_of_forall_not_models {w : Atom A} {t : CondTerm A}
    (h : ∀ c ∈ condSet t, ¬ Models w c.2.1) : substAtom w t = t := by
  induction t with
  | var c => simp [substAtom, h c (by simp)]
  | bot => rfl
  | top => rfl
  | compl _ ih =>
    simp [substAtom, ih (fun c hc ↦ h c (by simpa using hc))]
  | inf _ _ ih₁ ih₂ =>
    simp [substAtom, ih₁ (fun c hc ↦ h c (mem_condSet_inf.mpr (Or.inl hc))),
      ih₂ (fun c hc ↦ h c (mem_condSet_inf.mpr (Or.inr hc)))]
  | sup _ _ ih₁ ih₂ =>
    simp [substAtom, ih₁ (fun c hc ↦ h c (mem_condSet_sup.mpr (Or.inl hc))),
      ih₂ (fun c hc ↦ h c (mem_condSet_sup.mpr (Or.inr hc)))]

theorem reduct_eq_normTerm_of_condSet_empty {w : Atom A} {t : CondTerm A} (h : condSet t = ∅) :
    reduct w t = normTerm t := by
  rw [reduct_def, substAtom_eq_self_of_forall_not_models (fun c hc ↦ by simp [h] at hc)]

theorem reduct_eq_normTerm_of_not_models {w : Atom A} {t : CondTerm A}
    (hw : ¬ Models w (antecedentJoin t)) : reduct w t = normTerm t := by
  rw [reduct_def, substAtom_eq_self_of_forall_not_models]
  intro c hc hwc
  exact hw (Models.mono (le_antecedentJoin_of_mem hc) hwc)

theorem reduct_eq_self_of_not_models {w : Atom A} {t : CondTerm A}
    (ht : IsReduced t) (hw : ¬ Models w (antecedentJoin t)) : reduct w t = t :=
  (reduct_eq_normTerm_of_not_models hw).trans (normTerm_eq_self_of_isReduced ht)

@[simp, grind =] theorem reduct_idem (w : Atom A) (t : CondTerm A) :
    reduct w (reduct w t) = reduct w t := by
  by_cases hne : (condSet (reduct w t)).Nonempty
  · exact reduct_eq_self_of_not_models (isReduced_reduct w t)
      (not_models_antecedentJoin_reduct w t hne)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hred := isReduced_reduct w t
    rw [isReduced_def] at hred
    rcases hred with h | h | hnc
    · rw [h]; rfl
    · rw [h]; rfl
    · exact absurd hnc.condSet_nonempty (Finset.not_nonempty_iff_eq_empty.mpr hne)

theorem eval_normCompl (σ : BasicCond A → Bool) (t : CondTerm A) :
    (normCompl t).eval σ = !(t.eval σ) := by
  cases t <;> simp [normCompl]

theorem eval_normInf (σ : BasicCond A → Bool) (t s : CondTerm A) :
    (normInf t s).eval σ = (t.eval σ && s.eval σ) := by
  by_cases htb : t = .bot
  · subst htb; simp
  · by_cases hsb : s = .bot
    · subst hsb; simp
    · by_cases htt : t = .top
      · subst htt; simp
      · by_cases hst : s = .top
        · subst hst; simp
        · rw [normInf_eq_inf htb htt hsb hst, FreeBooleanAlgebra.Term.eval_inf]

theorem eval_normSup (σ : BasicCond A → Bool) (t s : CondTerm A) :
    (normSup t s).eval σ = (t.eval σ || s.eval σ) := by
  by_cases htt : t = .top
  · subst htt; simp
  · by_cases hst : s = .top
    · subst hst; simp
    · by_cases htb : t = .bot
      · subst htb; simp
      · by_cases hsb : s = .bot
        · subst hsb; simp
        · rw [normSup_eq_sup htt htb hst hsb, FreeBooleanAlgebra.Term.eval_sup]

theorem eval_normTerm (σ : BasicCond A → Bool) (t : CondTerm A) :
    (normTerm t).eval σ = t.eval σ := by
  induction t with
  | var _ | bot | top => rfl
  | compl _ ih => rw [normTerm_compl, eval_normCompl, ih, FreeBooleanAlgebra.Term.eval_compl]
  | inf _ _ ih₁ ih₂ =>
    rw [normTerm_inf, eval_normInf, ih₁, ih₂, FreeBooleanAlgebra.Term.eval_inf]
  | sup _ _ ih₁ ih₂ =>
    rw [normTerm_sup, eval_normSup, ih₁, ih₂, FreeBooleanAlgebra.Term.eval_sup]

theorem eval_reduct_eq_of_not_models {w : Atom A} {t : CondTerm A}
    (σ : BasicCond A → Bool) (hw : ¬ Models w (antecedentJoin t)) :
    (reduct w t).eval σ = t.eval σ := by
  rw [reduct_eq_normTerm_of_not_models hw, eval_normTerm]

/-- The set `Red(t) = \{t^w \mid w \in \Omega\}` of all `w`-reducts of `t`. -/
def redSet (t : CondTerm A) : Set (CondTerm A) :=
  {s : CondTerm A | ∃ w : Atom A, reduct w t = s}

/-- The set `Red^0(t) = Red(t) \setminus \{t\}` of proper `w`-reducts of `t`. -/
def properRedSet (t : CondTerm A) : Set (CondTerm A) :=
  redSet t \ {t}

lemma redSet_def (t : CondTerm A) :
    redSet t = {s : CondTerm A | ∃ w : Atom A, reduct w t = s} := by rfl

lemma properRedSet_def (t : CondTerm A) : properRedSet t = redSet t \ {t} := by rfl

@[simp, grind =] theorem mem_redSet_iff {t s : CondTerm A} :
    s ∈ redSet t ↔ ∃ w : Atom A, reduct w t = s := by
  rw [redSet_def]; exact Iff.rfl

@[simp, grind =] theorem mem_properRedSet_iff {t s : CondTerm A} :
    s ∈ properRedSet t ↔ s ∈ redSet t ∧ s ≠ t := by
  rw [properRedSet_def]; exact Iff.rfl

/-- Explicit `w`-reduct evaluations for `t = (a \mid b) \land ((c \mid d) \lor \neg (e \mid f))`
under three atom valuations. -/
theorem ex3_3_reducts (a c e : A) (b d f : NonBot A) :
    let t : CondTerm A :=
      .inf (basicTerm a b) (.sup (basicTerm c d) (.compl (basicTerm e f)))
    (∀ w : Atom A, Models w a → ¬ Models w b.1 → ¬ Models w c → ¬ Models w d.1 →
      Models w e → Models w f.1 →
      reduct w t = .inf (basicTerm a b) (basicTerm c d)) ∧
    (∀ w' : Atom A, Models w' a → Models w' b.1 → Models w' c → ¬ Models w' d.1 →
      Models w' e → Models w' f.1 →
      reduct w' t = basicTerm c d) ∧
    (∀ w'' : Atom A, Models w'' a → Models w'' b.1 → Models w'' c → Models w'' d.1 →
      Models w'' e → Models w'' f.1 →
      reduct w'' t = .top) := by
  intro t
  refine ⟨?_, ?_, ?_⟩
  · intro w _ hb _ hd he hf
    have h1 : reduct w (basicTerm a b) = basicTerm a b := reduct_var_of_not_models hb
    have h2 : reduct w (basicTerm c d) = basicTerm c d := reduct_var_of_not_models hd
    have h3 : reduct w (basicTerm e f) = .top := reduct_var_of_models hf he
    have h5 : normInf (basicTerm a b) (basicTerm c d) = .inf (basicTerm a b) (basicTerm c d) := by
      rw [basicTerm_def, basicTerm_def]
      exact normInf_eq_inf (by simp) (by simp) (by simp) (by simp)
    simp [t, h1, h2, h3, h5]
  · intro w' ha hb _ hd he hf
    have h1 : reduct w' (basicTerm a b) = .top := reduct_var_of_models hb ha
    have h2 : reduct w' (basicTerm c d) = basicTerm c d := reduct_var_of_not_models hd
    have h3 : reduct w' (basicTerm e f) = .top := reduct_var_of_models hf he
    simp [t, h1, h2, h3]
  · intro w'' ha hb hc hd he hf
    have h1 : reduct w'' (basicTerm a b) = .top := reduct_var_of_models hb ha
    have h2 : reduct w'' (basicTerm c d) = .top := reduct_var_of_models hd hc
    have h3 : reduct w'' (basicTerm e f) = .top := reduct_var_of_models hf he
    simp [t, h1, h2, h3]

/-- Inclusion of the proper `w`-reducts of
`t = (a \mid b) \land ((c \mid d) \lor \neg (e \mid f))` in the 8-element set
`{1, 0, (a \mid b), (c \mid d), \neg(e \mid f), (a \mid b) \land (c \mid d),`
`(a \mid b) \land \neg(e \mid f), (c \mid d) \lor \neg(e \mid f)}`. -/
theorem ex3_3_redSet_subset (a c e : A) (b d f : NonBot A) :
    let ab := basicTerm a b
    let cd := basicTerm c d
    let ef := basicTerm e f
    let t : CondTerm A := .inf ab (.sup cd (.compl ef))
    properRedSet t ⊆
      ({.top, .bot, ab, cd, .compl ef, .inf ab cd, .inf ab (.compl ef), .sup cd (.compl ef)} :
        Set (CondTerm A)) := by
  intro ab cd ef t s hs
  rw [mem_properRedSet_iff, mem_redSet_iff] at hs
  obtain ⟨⟨w, rfl⟩, hne⟩ := hs
  have hr1 : reduct w ab = .top ∨ reduct w ab = .bot ∨ reduct w ab = ab := by
    by_cases hwb : Models w b.1
    · by_cases hwa : Models w a
      · exact Or.inl (reduct_var_of_models hwb hwa)
      · exact Or.inr (Or.inl (reduct_var_of_models_compl hwb hwa))
    · exact Or.inr (Or.inr (reduct_var_of_not_models hwb))
  have hr2 : reduct w cd = .top ∨ reduct w cd = .bot ∨ reduct w cd = cd := by
    by_cases hwd : Models w d.1
    · by_cases hwc : Models w c
      · exact Or.inl (reduct_var_of_models hwd hwc)
      · exact Or.inr (Or.inl (reduct_var_of_models_compl hwd hwc))
    · exact Or.inr (Or.inr (reduct_var_of_not_models hwd))
  have hr3 : reduct w ef = .top ∨ reduct w ef = .bot ∨ reduct w ef = ef := by
    by_cases hwf : Models w f.1
    · by_cases hwe : Models w e
      · exact Or.inl (reduct_var_of_models hwf hwe)
      · exact Or.inr (Or.inl (reduct_var_of_models_compl hwf hwe))
    · exact Or.inr (Or.inr (reduct_var_of_not_models hwf))
  have hab_top : ab ≠ .top := by dsimp only [ab]; rw [basicTerm_def]; simp
  have hab_bot : ab ≠ .bot := by dsimp only [ab]; rw [basicTerm_def]; simp
  have hcd_top : cd ≠ .top := by dsimp only [cd]; rw [basicTerm_def]; simp
  have hcd_bot : cd ≠ .bot := by dsimp only [cd]; rw [basicTerm_def]; simp
  have hef_top : ef ≠ .top := by dsimp only [ef]; rw [basicTerm_def]; simp
  have hef_bot : ef ≠ .bot := by dsimp only [ef]; rw [basicTerm_def]; simp
  have hcef : normCompl ef = .compl ef := normCompl_eq_compl hef_top hef_bot
  have hsup : normSup cd (.compl ef) = .sup cd (.compl ef) :=
    normSup_eq_sup hcd_top hcd_bot (by simp) (by simp)
  have hinf1 : normInf ab cd = .inf ab cd := normInf_eq_inf hab_bot hab_top hcd_bot hcd_top
  have hinf2 : normInf ab (.compl ef) = .inf ab (.compl ef) :=
    normInf_eq_inf hab_bot hab_top (by simp) (by simp)
  have hinf3 : normInf ab (.sup cd (.compl ef)) = t :=
    normInf_eq_inf hab_bot hab_top (by simp) (by simp)
  simp only [t, reduct_inf, reduct_sup, reduct_compl] at hne ⊢
  rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2 <;>
    rcases hr3 with h3 | h3 | h3
  all_goals
    simp only [h1, h2, h3, normCompl_top, normCompl_bot, hcef,
      normSup_top_left, normSup_top_right, normSup_bot_left, normSup_bot_right, hsup,
      normInf_top_left, normInf_top_right, normInf_bot_left, normInf_bot_right,
      hinf1, hinf2, hinf3] at hne ⊢
    first | exact absurd rfl hne | simp

end Reduction

end Papers.arxiv_2204_14131
