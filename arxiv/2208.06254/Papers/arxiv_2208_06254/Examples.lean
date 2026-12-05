module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Yu Xiu and Yu-Xiu Jiang, "New
   structures for uninorms on bounded lattices", arXiv:2208.06254 (2022-08-07),
   https://arxiv.org/abs/2208.06254. Original paper copyright (c) 2022 Zhen-Yu Xiu and
   Yu-Xiu Jiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06254.ModifiedUninorms
public import Papers.arxiv_2208_06254.NewUninorms
public import Papers.arxiv_2208_06254.BoundedComplUninorms
public import Mathlib.Order.Fin.Basic

/-!
# Worked Lattice Examples, Errata Counterexamples, and Non-Vacuity Witnesses

Formalization of Examples `ex3.1`, `ex3.2`, and `ex3.6` (lattices $L_1$, $L_2$ and multiplication
tables `Tab:01`–`Tab:06`) from Zhen-Yu Xiu and Yu-Xiu Jiang, *New structures for uninorms on
bounded lattices* (`arXiv:2208.06254v1`, `main.tex`), together
with executable counterexamples documenting statement discrepancies (`th2.0`, `th2.5`, `th3.2`,
`th3.3`, `th3.4`) and positive intended-domain non-vacuity witnesses for the main characterizations.

## Main declarations

- `Papers.arxiv_2208_06254.L1`, `tab01`–`tab04`, `u1_L1_eq_tab01`–`u4_L1_not_isUninorm`:
  7-element bounded lattice $L_1$ (`Fig. 1`) and failure of associativity in `ex3.1` and `ex3.2`.
- `Papers.arxiv_2208_06254.L2`, `tab05`, `tab06`, `u5_L2_eq_tab05`–`u6_L2_not_isUninorm`:
  8-element bounded lattice $L_2$ (`Fig. 2`) and failure of associativity in `ex3.6`.
- `Papers.arxiv_2208_06254.erratum_th32_empty_incomp`, `erratum_th32_dual_empty_incomp`,
  `erratum_th34_join_counterexample`, `erratum_th34_dual`, `erratum_th33_join_counterexample`,
  `erratum_th33_dual`, `erratum_th20_tnorm_se`, `erratum_th25_param_a_ne_e`,
  `erratum_th25_global_tnorm`: counterexamples to unsharpened paper statements.
- `Papers.arxiv_2208_06254.LPos`, `witness_u1_LPos`–`witness_u6_LPosDual`: joint satisfiability
  and positive `IsUninorm` witnesses on non-degenerate bounded lattices.

## Source correspondence

- , , : `L1`, `tab01`, `tab02`, `u1_L1_*`, `u2_L1_*`
- , , : `tab03`, `tab04`, `u3_L1_*`, `u4_L1_*`
- , , : `L2`, `tab05`, `tab06`, `u5_L2_*`, `u6_L2_*`

## Formalization Notes

Documents counterexamples for `th2.0` ($S_e$ $t$-norm vs $t$-conorm), `th2.5` (operator domain and
parameter $a \neq e$), `th3.2` (empty $I_e \cup ]0, e[$ / $I_e \cup ]e, 1[$), and `th3.3`/`th3.4`
($x, y < 1$ vs $x, y \in ]e, 1[$ and dual).
-/

public section

namespace Papers.arxiv_2208_06254

open Order

section Helpers

private lemma u1_eval {L : Type*} [Lattice L] [BoundedOrder L] [DecidableEq L]
    [DecidableRel (· ≤ · : L → L → Prop)] [DecidableRel (· < · : L → L → Prop)]
    (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) :
    u1 e T S x y =
      if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
      else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
      else if (¬ x ≤ e ∧ ¬ e ≤ x) ∧ ((e ≤ y ∧ y < ⊤) ∨ y < e) then x
      else if ((e ≤ x ∧ x < ⊤) ∨ x < e) ∧ (¬ y ≤ e ∧ ¬ e ≤ y) then y
      else if ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ (¬ y ≤ e ∧ ¬ e ≤ y)) ∨
          ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ y = ⊤) ∨ (x = ⊤ ∧ (¬ y ≤ e ∧ ¬ e ≤ y)) ∨
          (x < e ∧ y = ⊤) ∨ (x = ⊤ ∧ y < e) then x ⊔ y
      else x ⊓ y := by
  rw [u1_apply]; simp only [mem_incompSet_iff]

private lemma u2_eval {L : Type*} [Lattice L] [BoundedOrder L] [DecidableEq L]
    [DecidableRel (· ≤ · : L → L → Prop)] [DecidableRel (· < · : L → L → Prop)]
    (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e)
    (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) :
    u2 e T S x y =
      if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
      else if h' : e ≤ x ∧ e ≤ y then (S ⟨x, h'.1⟩ ⟨y, h'.2⟩ : L)
      else if (¬ x ≤ e ∧ ¬ e ≤ x) ∧ (e < y ∨ (⊥ < y ∧ y ≤ e)) then x
      else if (e < x ∨ (⊥ < x ∧ x ≤ e)) ∧ (¬ y ≤ e ∧ ¬ e ≤ y) then y
      else if ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ (¬ y ≤ e ∧ ¬ e ≤ y)) ∨
          ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ y = ⊥) ∨ (x = ⊥ ∧ (¬ y ≤ e ∧ ¬ e ≤ y)) ∨
          (e < x ∧ y = ⊥) ∨ (x = ⊥ ∧ e < y) then x ⊓ y
      else x ⊔ y := by
  rw [u2_apply]; simp only [mem_incompSet_iff]

private lemma u3_eval {L : Type*} [Lattice L] [BoundedOrder L] [DecidableEq L]
    [DecidableRel (· ≤ · : L → L → Prop)] [DecidableRel (· < · : L → L → Prop)]
    (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (R : L → L → L) (x y : L) :
    u3 e T R x y =
      if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
      else if (¬ x ≤ e ∧ ¬ e ≤ x) ∧ ((⊥ < y ∧ y ≤ e) ∨ (e < y ∧ y < ⊤)) then x
      else if ((⊥ < x ∧ x ≤ e) ∨ (e < x ∧ x < ⊤)) ∧ (¬ y ≤ e ∧ ¬ e ≤ y) then y
      else if ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ (¬ y ≤ e ∧ ¬ e ≤ y)) ∨ (e < x ∧ e < y) then R x y
      else if ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ y = ⊤) ∨ (x = ⊤ ∧ (¬ y ≤ e ∧ ¬ e ≤ y)) ∨
          (⊥ < x ∧ x < e ∧ y = ⊤) ∨ (x = ⊤ ∧ ⊥ < y ∧ y < e) ∨
          (e < x ∧ y = e) ∨ (x = e ∧ e < y) then x ⊔ y
      else x ⊓ y := by
  rw [u3_apply]; simp only [mem_dPrimeSet_iff, mem_incompSet_iff]

private lemma u4_eval {L : Type*} [Lattice L] [BoundedOrder L] [DecidableEq L]
    [DecidableRel (· ≤ · : L → L → Prop)] [DecidableRel (· < · : L → L → Prop)]
    (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (F : L → L → L) (x y : L) :
    u4 e S F x y =
      if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
      else if (¬ x ≤ e ∧ ¬ e ≤ x) ∧ ((e ≤ y ∧ y < ⊤) ∨ (⊥ < y ∧ y < e)) then x
      else if ((e ≤ x ∧ x < ⊤) ∨ (⊥ < x ∧ x < e)) ∧ (¬ y ≤ e ∧ ¬ e ≤ y) then y
      else if ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ (¬ y ≤ e ∧ ¬ e ≤ y)) ∨ (x < e ∧ y < e) then F x y
      else if ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ y = ⊥) ∨ (x = ⊥ ∧ (¬ y ≤ e ∧ ¬ e ≤ y)) ∨
          (e < x ∧ x < ⊤ ∧ y = ⊥) ∨ (x = ⊥ ∧ e < y ∧ y < ⊤) ∨
          (x < e ∧ y = e) ∨ (x = e ∧ y < e) then x ⊓ y
      else x ⊔ y := by
  rw [u4_apply]; simp only [mem_ePrimeSet_iff, mem_incompSet_iff]

private lemma u5_eval {L : Type*} [Lattice L] [BoundedOrder L] [DecidableEq L]
    [DecidableRel (· ≤ · : L → L → Prop)] [DecidableRel (· < · : L → L → Prop)]
    (e : L) (T : Set.Iic e → Set.Iic e → Set.Iic e) (R : L → L → L) (x y : L) :
    u5 e T R x y =
      if h : x ≤ e ∧ y ≤ e then (T ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
      else if (x < e ∧ (¬ y ≤ e ∧ ¬ e ≤ y)) ∨ ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ y < e) ∨
          (x < e ∧ e < y) ∨ (e < x ∧ y < e) then x ⊓ y
      else if x = e ∧ ((¬ y ≤ e ∧ ¬ e ≤ y) ∨ e < y) then y
      else if ((¬ x ≤ e ∧ ¬ e ≤ x) ∨ e < x) ∧ y = e then x
      else if (¬ x ≤ e ∧ ¬ e ≤ x) ∧ (¬ y ≤ e ∧ ¬ e ≤ y) then R x y
      else ⊤ := by
  rw [u5_apply]; simp only [mem_incompSet_iff]

private lemma u6_eval {L : Type*} [Lattice L] [BoundedOrder L] [DecidableEq L]
    [DecidableRel (· ≤ · : L → L → Prop)] [DecidableRel (· < · : L → L → Prop)]
    (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (F : L → L → L) (x y : L) :
    u6 e S F x y =
      if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
      else if (e < x ∧ (¬ y ≤ e ∧ ¬ e ≤ y)) ∨ ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ e < y) ∨
          (x < e ∧ e < y) ∨ (e < x ∧ y < e) then x ⊔ y
      else if x = e ∧ ((¬ y ≤ e ∧ ¬ e ≤ y) ∨ y < e) then y
      else if ((¬ x ≤ e ∧ ¬ e ≤ x) ∨ x < e) ∧ y = e then x
      else if (¬ x ≤ e ∧ ¬ e ≤ x) ∧ (¬ y ≤ e ∧ ¬ e ≤ y) then F x y
      else ⊥ := by
  rw [u6_apply]; simp only [mem_incompSet_iff]

private lemma uSe_eval {L : Type*} [Lattice L]
    [DecidableRel (· ≤ · : L → L → Prop)]
    (e : L) (S : Set.Ici e → Set.Ici e → Set.Ici e) (x y : L) :
    uSe e S x y =
      if h : e ≤ x ∧ e ≤ y then (S ⟨x, h.1⟩ ⟨y, h.2⟩ : L)
      else if (¬ x ≤ e ∧ ¬ e ≤ x) ∧ e ≤ y then x
      else if e ≤ x ∧ (¬ y ≤ e ∧ ¬ e ≤ y) then y
      else x ⊓ y ⊓ e := by
  rw [uSe_apply]; simp only [mem_incompSet_iff]

end Helpers

section LatticeL1

/-- The 7-element bounded lattice $L_1 = \{0, a, e, c, f, g, 1\}$ from `Fig. 1`
(`0 < a < {e, c, f} < g < 1`, with `e, c, f` pairwise incomparable). -/
inductive L1 : Type
  | bot | a | e | c | f | g | top
  deriving DecidableEq

/-- Order decision table for `L1`. -/
@[expose] def L1.leBool : L1 → L1 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true | .a, .e => true | .a, .c => true | .a, .f => true | .a, .g => true
  | .e, .e => true | .e, .g => true
  | .c, .c => true | .c, .g => true
  | .f, .f => true | .f, .g => true
  | .g, .g => true
  | _, _ => false

/-- Join table for `L1`. -/
@[expose] def L1.supFun : L1 → L1 → L1
  | .top, _ | _, .top => .top
  | .bot, y => y
  | x, .bot => x
  | .a, y => y
  | x, .a => x
  | .g, _ | _, .g => .g
  | .e, .e => .e
  | .c, .c => .c
  | .f, .f => .f
  | _, _ => .g

/-- Meet table for `L1`. -/
@[expose] def L1.infFun : L1 → L1 → L1
  | .bot, _ | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .g, y => y
  | x, .g => x
  | .a, _ | _, .a => .a
  | .e, .e => .e
  | .c, .c => .c
  | .f, .f => .f
  | _, _ => .a

instance instLatticeL1 : Lattice L1 where
  le x y := x.leBool y = true
  lt x y := x.leBool y = true ∧ ¬ y.leBool x = true
  sup := L1.supFun
  inf := L1.infFun
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance instDecidableLEL1 : DecidableRel (· ≤ · : L1 → L1 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.leBool y = true))

instance instDecidableLTL1 : DecidableRel (· < · : L1 → L1 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.leBool y = true ∧ ¬ y.leBool x = true))

instance instBoundedOrderL1 : BoundedOrder L1 where
  top := .top
  bot := .bot
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- On $L_1$, `c, f ∈ I_e`, `c < g ∈ [e, 1[`, and `a ∈ ]0, e]` lies below `c`, so both
incomparability hypotheses `∀ x ∈ I_e, ∀ y ∈ [e, 1[, x ∥ y` and `∀ x ∈ I_e, ∀ y ∈ ]0, e], x ∥ y`
fail. -/
theorem L1_incomp_hyp_fails :
    L1.c ∈ incompSet L1.e ∧ L1.f ∈ incompSet L1.e ∧ L1.c < L1.g ∧
    L1.g ∈ Set.Ico L1.e ⊤ ∧
    ¬ (∀ x ∈ incompSet L1.e, ∀ y ∈ Set.Ico L1.e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) ∧
    ¬ (∀ x ∈ incompSet L1.e, ∀ y ∈ Set.Ioc ⊥ L1.e, ¬ x ≤ y ∧ ¬ y ≤ x) := by
  simp only [mem_incompSet_iff, Set.mem_Ico, Set.mem_Ioc]
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro h; exact (h L1.c (by decide) L1.g (by decide)).1 (by decide)
  · intro h; exact (h L1.c (by decide) L1.a (by decide)).2 (by decide)

/-- Explicit table `Tab:01` for $U_1$ on $L_1$ from Example `ex3.1`. -/
def tab01 : L1 → L1 → L1
  | .bot, .bot => .bot | .bot, .a => .bot | .bot, .e => .bot | .bot, .c => .c
  | .bot, .f => .f | .bot, .g => .bot | .bot, .top => .top
  | .a, .bot => .bot | .a, .a => .a | .a, .e => .a | .a, .c => .c
  | .a, .f => .f | .a, .g => .a | .a, .top => .top
  | .e, y => y
  | .c, .bot => .c | .c, .a => .c | .c, .e => .c | .c, .c => .c
  | .c, .f => .g | .c, .g => .c | .c, .top => .top
  | .f, .bot => .f | .f, .a => .f | .f, .e => .f | .f, .c => .g
  | .f, .f => .f | .f, .g => .f | .f, .top => .top
  | .g, .bot => .bot | .g, .a => .a | .g, .e => .g | .g, .c => .c
  | .g, .f => .f | .g, .g => .g | .g, .top => .top
  | .top, _ => .top

/-- Explicit table `Tab:02` for $U_2$ on $L_1$ from Example `ex3.1`. -/
def tab02 : L1 → L1 → L1
  | .bot, _ => .bot
  | .a, .bot => .bot | .a, .a => .a | .a, .e => .a | .a, .c => .c
  | .a, .f => .f | .a, .g => .g | .a, .top => .top
  | .e, y => y
  | .c, .bot => .bot | .c, .a => .c | .c, .e => .c | .c, .c => .c
  | .c, .f => .a | .c, .g => .c | .c, .top => .c
  | .f, .bot => .bot | .f, .a => .f | .f, .e => .f | .f, .c => .a
  | .f, .f => .f | .f, .g => .f | .f, .top => .f
  | .g, .bot => .bot | .g, .a => .g | .g, .e => .g | .g, .c => .c
  | .g, .f => .f | .g, .g => .g | .g, .top => .top
  | .top, .bot => .bot | .top, .a => .top | .top, .e => .top | .top, .c => .c
  | .top, .f => .f | .top, .g => .top | .top, .top => .top

/-- Explicit table `Tab:03` for $U_3$ on $L_1$ from Example `ex3.2`. -/
def tab03 : L1 → L1 → L1
  | .bot, _ => .bot
  | .a, .bot => .bot | .a, .a => .a | .a, .e => .a | .a, .c => .c
  | .a, .f => .f | .a, .g => .a | .a, .top => .top
  | .e, y => y
  | .c, .bot => .bot | .c, .a => .c | .c, .e => .c | .c, .c => .c
  | .c, .f => .g | .c, .g => .c | .c, .top => .top
  | .f, .bot => .bot | .f, .a => .f | .f, .e => .f | .f, .c => .g
  | .f, .f => .f | .f, .g => .f | .f, .top => .top
  | .g, .bot => .bot | .g, .a => .a | .g, .e => .g | .g, .c => .c
  | .g, .f => .f | .g, .g => .g | .g, .top => .top
  | .top, .bot => .bot | .top, _ => .top

/-- Explicit table `Tab:4` for $U_4$ on $L_1$ from Example `ex3.2`. -/
def tab04 : L1 → L1 → L1
  | .bot, .top => .top | .bot, _ => .bot
  | .a, .bot => .bot | .a, .a => .a | .a, .e => .a | .a, .c => .c
  | .a, .f => .f | .a, .g => .g | .a, .top => .top
  | .e, y => y
  | .c, .bot => .bot | .c, .a => .c | .c, .e => .c | .c, .c => .c
  | .c, .f => .a | .c, .g => .c | .c, .top => .top
  | .f, .bot => .bot | .f, .a => .f | .f, .e => .f | .f, .c => .a
  | .f, .f => .f | .f, .g => .f | .f, .top => .top
  | .g, .bot => .bot | .g, .a => .g | .g, .e => .g | .g, .c => .c
  | .g, .f => .f | .g, .g => .g | .g, .top => .top
  | .top, _ => .top

/-- Cell-by-cell verification of `Tab:01` for `u1` on $L_1$ (`ex3.1`). -/
theorem u1_L1_eq_tab01 :
    ∀ x y : L1, u1 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b) x y = tab01 x y := by
  intro x y; rw [u1_eval]; cases x <;> cases y <;> decide

/-- Associativity failure of $U_1$ on $L_1$ at `(a, c, f)` (`ex3.1`). -/
theorem u1_L1_assoc_counterexample :
    u1 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b) .a
        (u1 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b) .c .f) = .a ∧
      u1 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b)
        (u1 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b) .a .c) .f = .g := by
  simp only [u1_L1_eq_tab01]; decide

/-- `u1` on $L_1$ fails to be a uninorm (`ex3.1`). -/
theorem u1_L1_not_isUninorm :
    ¬ IsUninorm L1.e (u1 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b)) := by
  intro hU
  have hass := hU.assoc .a .c .f
  rw [u1_L1_assoc_counterexample.1, u1_L1_assoc_counterexample.2] at hass
  exact absurd hass (by decide)

/-- Cell-by-cell verification of `Tab:02` for `u2` on $L_1$ (`ex3.1`). -/
theorem u2_L1_eq_tab02 :
    ∀ x y : L1, u2 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b) x y = tab02 x y := by
  intro x y; rw [u2_eval]; cases x <;> cases y <;> decide

/-- Associativity failure of $U_2$ on $L_1$ at `(g, c, f)` (`ex3.1`). -/
theorem u2_L1_assoc_counterexample :
    u2 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b) .g
        (u2 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b) .c .f) = .g ∧
      u2 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b)
        (u2 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b) .g .c) .f = .a := by
  simp only [u2_L1_eq_tab02]; decide

/-- `u2` on $L_1$ fails to be a uninorm (`ex3.1`). -/
theorem u2_L1_not_isUninorm :
    ¬ IsUninorm L1.e (u2 L1.e (fun a b ↦ a ⊓ b) (fun a b ↦ a ⊔ b)) := by
  intro hU
  have hass := hU.assoc .g .c .f
  rw [u2_L1_assoc_counterexample.1, u2_L1_assoc_counterexample.2] at hass
  exact absurd hass (by decide)

/-- Cell-by-cell verification of `Tab:03` for `u3` on $L_1$ (`ex3.2`). -/
theorem u3_L1_eq_tab03 :
    ∀ x y : L1, u3 L1.e (fun a b ↦ a ⊓ b) (· ⊔ ·) x y = tab03 x y := by
  intro x y; rw [u3_eval]; cases x <;> cases y <;> decide

/-- Associativity failure of $U_3$ on $L_1$ at `(a, c, f)` (`ex3.2`). -/
theorem u3_L1_assoc_counterexample :
    u3 L1.e (fun a b ↦ a ⊓ b) (· ⊔ ·) .a (u3 L1.e (fun a b ↦ a ⊓ b) (· ⊔ ·) .c .f) = .a ∧
      u3 L1.e (fun a b ↦ a ⊓ b) (· ⊔ ·) (u3 L1.e (fun a b ↦ a ⊓ b) (· ⊔ ·) .a .c) .f = .g := by
  simp only [u3_L1_eq_tab03]; decide

/-- `u3` on $L_1$ fails to be a uninorm (`ex3.2`). -/
theorem u3_L1_not_isUninorm :
    ¬ IsUninorm L1.e (u3 L1.e (fun a b ↦ a ⊓ b) (· ⊔ ·)) := by
  intro hU
  have hass := hU.assoc .a .c .f
  rw [u3_L1_assoc_counterexample.1, u3_L1_assoc_counterexample.2] at hass
  exact absurd hass (by decide)

/-- Cell-by-cell verification of `Tab:4` for `u4` on $L_1$ (`ex3.2`). -/
theorem u4_L1_eq_tab04 :
    ∀ x y : L1, u4 L1.e (fun a b ↦ a ⊔ b) (· ⊓ ·) x y = tab04 x y := by
  intro x y; rw [u4_eval]; cases x <;> cases y <;> decide

/-- Associativity failure of $U_4$ on $L_1$ at `(g, c, f)` (`ex3.2`). -/
theorem u4_L1_assoc_counterexample :
    u4 L1.e (fun a b ↦ a ⊔ b) (· ⊓ ·) .g (u4 L1.e (fun a b ↦ a ⊔ b) (· ⊓ ·) .c .f) = .g ∧
      u4 L1.e (fun a b ↦ a ⊔ b) (· ⊓ ·) (u4 L1.e (fun a b ↦ a ⊔ b) (· ⊓ ·) .g .c) .f = .a := by
  simp only [u4_L1_eq_tab04]; decide

/-- `u4` on $L_1$ fails to be a uninorm (`ex3.2`). -/
theorem u4_L1_not_isUninorm :
    ¬ IsUninorm L1.e (u4 L1.e (fun a b ↦ a ⊔ b) (· ⊓ ·)) := by
  intro hU
  have hass := hU.assoc .g .c .f
  rw [u4_L1_assoc_counterexample.1, u4_L1_assoc_counterexample.2] at hass
  exact absurd hass (by decide)

end LatticeL1

section LatticeL2

/-- The 8-element bounded lattice $L_2 = \{0, a, e, c, d, f, g, 1\}$ from `Fig. 2`
(`0 < a < e < g < 1`, `a < c < d < g`, `a < f < g`, with `{e}`, `{c, d}`, `{f}` mutually
incomparable). -/
inductive L2 : Type
  | bot | a | e | c | d | f | g | top
  deriving DecidableEq

/-- Order decision table for `L2`. -/
@[expose] def L2.leBool : L2 → L2 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true | .a, .e => true | .a, .c => true | .a, .d => true
  | .a, .f => true | .a, .g => true
  | .e, .e => true | .e, .g => true
  | .c, .c => true | .c, .d => true | .c, .g => true
  | .d, .d => true | .d, .g => true
  | .f, .f => true | .f, .g => true
  | .g, .g => true
  | _, _ => false

/-- Join table for `L2`. -/
@[expose] def L2.supFun : L2 → L2 → L2
  | .top, _ | _, .top => .top
  | .bot, y => y
  | x, .bot => x
  | .a, y => y
  | x, .a => x
  | .g, _ | _, .g => .g
  | .e, .e => .e
  | .c, .c => .c | .c, .d => .d | .d, .c => .d | .d, .d => .d
  | .f, .f => .f
  | _, _ => .g

/-- Meet table for `L2`. -/
@[expose] def L2.infFun : L2 → L2 → L2
  | .bot, _ | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .g, y => y
  | x, .g => x
  | .a, _ | _, .a => .a
  | .e, .e => .e
  | .c, .c => .c | .c, .d => .c | .d, .c => .c | .d, .d => .d
  | .f, .f => .f
  | _, _ => .a

instance instLatticeL2 : Lattice L2 where
  le x y := x.leBool y = true
  lt x y := x.leBool y = true ∧ ¬ y.leBool x = true
  sup := L2.supFun
  inf := L2.infFun
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance instDecidableLEL2 : DecidableRel (· ≤ · : L2 → L2 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.leBool y = true))

instance instDecidableLTL2 : DecidableRel (· < · : L2 → L2 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.leBool y = true ∧ ¬ y.leBool x = true))

instance instBoundedOrderL2 : BoundedOrder L2 where
  top := .top
  bot := .bot
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

/-- On $L_2$, `c, d, f ∈ I_e`, `c < g ∈ [e, 1[`, and `a ∈ ]0, e]` lies below `c`, so the
incomparability hypotheses for $U_5$ and $U_6$ fail (`ex3.6`). -/
theorem L2_incomp_hyp_fails :
    L2.c ∈ incompSet L2.e ∧ L2.d ∈ incompSet L2.e ∧ L2.f ∈ incompSet L2.e ∧
    L2.c < L2.g ∧
    ¬ (∀ x ∈ incompSet L2.e, ∀ y ∈ Set.Ico L2.e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) ∧
    ¬ (∀ x ∈ incompSet L2.e, ∀ y ∈ Set.Ioc ⊥ L2.e, ¬ x ≤ y ∧ ¬ y ≤ x) := by
  simp only [mem_incompSet_iff, Set.mem_Ico, Set.mem_Ioc]
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro h; exact (h L2.c (by decide) L2.g (by decide)).1 (by decide)
  · intro h; exact (h L2.c (by decide) L2.a (by decide)).2 (by decide)

/-- Explicit table `Tab:05` for $U_5$ on $L_2$ from Example `ex3.6`. -/
def tab05 : L2 → L2 → L2
  | .bot, _ => .bot
  | .a, .bot => .bot | .a, _ => .a
  | .e, y => y
  | .c, .bot => .bot | .c, .a => .a | .c, .e => .c | .c, .c => .c
  | .c, .d => .d | .c, .f => .g | .c, .g => .top | .c, .top => .top
  | .d, .bot => .bot | .d, .a => .a | .d, .e => .d | .d, .c => .d
  | .d, .d => .d | .d, .f => .g | .d, .g => .top | .d, .top => .top
  | .f, .bot => .bot | .f, .a => .a | .f, .e => .f | .f, .c => .g
  | .f, .d => .g | .f, .f => .f | .f, .g => .top | .f, .top => .top
  | .g, .bot => .bot | .g, .a => .a | .g, .e => .g | .g, _ => .top
  | .top, .bot => .bot | .top, .a => .a | .top, .e => .top | .top, _ => .top

/-- Explicit table `Tab:06` for $U_6$ on $L_2$ from Example `ex3.6`. -/
def tab06 : L2 → L2 → L2
  | .bot, .g => .g | .bot, .top => .top | .bot, _ => .bot
  | .a, .e => .a | .a, .g => .g | .a, .top => .top | .a, _ => .bot
  | .e, y => y
  | .c, .bot => .bot | .c, .a => .bot | .c, .e => .c | .c, .c => .c
  | .c, .d => .c | .c, .f => .a | .c, .g => .g | .c, .top => .top
  | .d, .bot => .bot | .d, .a => .bot | .d, .e => .d | .d, .c => .c
  | .d, .d => .d | .d, .f => .a | .d, .g => .g | .d, .top => .top
  | .f, .bot => .bot | .f, .a => .bot | .f, .e => .f | .f, .c => .a
  | .f, .d => .a | .f, .f => .f | .f, .g => .g | .f, .top => .top
  | .g, .top => .top | .g, _ => .g
  | .top, _ => .top

/-- Cell-by-cell verification of `Tab:05` for `u5` on $L_2$ (`ex3.6`). -/
theorem u5_L2_eq_tab05 :
    ∀ x y : L2, u5 L2.e (fun a b ↦ a ⊓ b) (· ⊔ ·) x y = tab05 x y := by
  intro x y; rw [u5_eval]; cases x <;> cases y <;> decide

/-- Associativity failure of $U_5$ on $L_2$ at `(f, c, d)` (`ex3.6`). -/
theorem u5_L2_assoc_counterexample :
    u5 L2.e (fun a b ↦ a ⊓ b) (· ⊔ ·) .f (u5 L2.e (fun a b ↦ a ⊓ b) (· ⊔ ·) .c .d) = .g ∧
      u5 L2.e (fun a b ↦ a ⊓ b) (· ⊔ ·) (u5 L2.e (fun a b ↦ a ⊓ b) (· ⊔ ·) .f .c) .d = .top := by
  simp only [u5_L2_eq_tab05]; decide

/-- `u5` on $L_2$ fails to be a uninorm (`ex3.6`). -/
theorem u5_L2_not_isUninorm :
    ¬ IsUninorm L2.e (u5 L2.e (fun a b ↦ a ⊓ b) (· ⊔ ·)) := by
  intro hU
  have hass := hU.assoc .f .c .d
  rw [u5_L2_assoc_counterexample.1, u5_L2_assoc_counterexample.2] at hass
  exact absurd hass (by decide)

/-- Cell-by-cell verification of `Tab:06` for `u6` on $L_2$ (`ex3.6`). -/
theorem u6_L2_eq_tab06 :
    ∀ x y : L2, u6 L2.e (fun a b ↦ a ⊔ b) (· ⊓ ·) x y = tab06 x y := by
  intro x y; rw [u6_eval]; cases x <;> cases y <;> decide

/-- Associativity failure of $U_6$ on $L_2$ at `(f, c, d)` (`ex3.6`). -/
theorem u6_L2_assoc_counterexample :
    u6 L2.e (fun a b ↦ a ⊔ b) (· ⊓ ·) .f (u6 L2.e (fun a b ↦ a ⊔ b) (· ⊓ ·) .c .d) = .a ∧
      u6 L2.e (fun a b ↦ a ⊔ b) (· ⊓ ·) (u6 L2.e (fun a b ↦ a ⊔ b) (· ⊓ ·) .f .c) .d = .bot := by
  simp only [u6_L2_eq_tab06]; decide

/-- `u6` on $L_2$ fails to be a uninorm (`ex3.6`). -/
theorem u6_L2_not_isUninorm :
    ¬ IsUninorm L2.e (u6 L2.e (fun a b ↦ a ⊔ b) (· ⊓ ·)) := by
  intro hU
  have hass := hU.assoc .f .c .d
  rw [u6_L2_assoc_counterexample.1, u6_L2_assoc_counterexample.2] at hass
  exact absurd hass (by decide)

end LatticeL2

section ErrataCounterexamples

/-- Drastic $t$-conorm on a bounded lattice: `S ⊥ x = x`, `S x ⊥ = x`, and `⊤` otherwise. -/
noncomputable def drasticTConorm (α : Type*) [LE α] [OrderBot α] [OrderTop α] (x y : α) : α := by
  classical exact if x = ⊥ then y else if y = ⊥ then x else ⊤

/-- Evaluation formula for `drasticTConorm`. -/
lemma drasticTConorm_apply (α : Type*) [LE α] [OrderBot α] [OrderTop α] (x y : α) :
    drasticTConorm α x y = by
      classical exact if x = ⊥ then y else if y = ⊥ then x else ⊤ := by
  unfold drasticTConorm; rfl

/-- Drastic $t$-norm on a bounded lattice: `T ⊤ x = x`, `T x ⊤ = x`, and `⊥` otherwise. -/
noncomputable def drasticTNorm (α : Type*) [LE α] [OrderBot α] [OrderTop α] (x y : α) : α := by
  classical exact if x = ⊤ then y else if y = ⊤ then x else ⊥

/-- Evaluation formula for `drasticTNorm`. -/
lemma drasticTNorm_apply (α : Type*) [LE α] [OrderBot α] [OrderTop α] (x y : α) :
    drasticTNorm α x y = by
      classical exact if x = ⊤ then y else if y = ⊤ then x else ⊥ := by
  unfold drasticTNorm; rfl

private lemma isLatticeTConorm_drasticTConorm {α : Type*} [PartialOrder α] [BoundedOrder α] :
    IsLatticeTConorm (drasticTConorm α) := by
  classical
  refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun x₁ x₂ y₁ y₂ hx hy ↦ ?_, fun x ↦ ?_⟩
  · simp only [drasticTConorm_apply]
    by_cases hx : x = ⊥
    · simp [hx]
    · have htb : (⊤ : α) ≠ ⊥ := fun h ↦ hx (le_antisymm (le_top.trans h.le) bot_le)
      by_cases hy : y = ⊥ <;> by_cases hz : z = ⊥ <;> simp [hx, hy, hz, htb]
  · simp only [drasticTConorm_apply]
    by_cases hx : x = ⊥ <;> by_cases hy : y = ⊥ <;> simp [hx, hy]
  · simp only [drasticTConorm_apply]
    by_cases hx1 : x₁ = ⊥
    · subst hx1; by_cases hx2 : x₂ = ⊥
      · simp [hx2, hy]
      · by_cases hy2 : y₂ = ⊥
        · have hy1 : y₁ = ⊥ := le_bot_iff.mp (hy.trans hy2.le)
          simp [hx2, hy2, hy1]
        · simp [hx2, hy2]
    · have hx2 : x₂ ≠ ⊥ := fun h ↦ hx1 (le_bot_iff.mp (hx.trans h.le))
      by_cases hy1 : y₁ = ⊥
      · subst hy1; by_cases hy2 : y₂ = ⊥
        · simp [hx1, hx2, hy2, hx]
        · simp [hx1, hx2, hy2]
      · have hy2 : y₂ ≠ ⊥ := fun h ↦ hy1 (le_bot_iff.mp (hy.trans h.le))
        simp [hx1, hx2, hy1, hy2]
  · simp [drasticTConorm_apply]

private lemma isLatticeTNorm_drasticTNorm {α : Type*} [PartialOrder α] [BoundedOrder α] :
    IsLatticeTNorm (drasticTNorm α) := by
  classical
  refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun x₁ x₂ y₁ y₂ hx hy ↦ ?_, fun x ↦ ?_⟩
  · simp only [drasticTNorm_apply]
    by_cases hx : x = ⊤
    · simp [hx]
    · have hbt : (⊥ : α) ≠ ⊤ := fun h ↦ hx (le_antisymm le_top (h.symm.le.trans bot_le))
      by_cases hy : y = ⊤ <;> by_cases hz : z = ⊤ <;> simp [hx, hy, hz, hbt]
  · simp only [drasticTNorm_apply]
    by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [hx, hy]
  · simp only [drasticTNorm_apply]
    by_cases hx2 : x₂ = ⊤
    · subst hx2; by_cases hx1 : x₁ = ⊤
      · simp [hx1, hy]
      · by_cases hy1 : y₁ = ⊤
        · have hy2 : y₂ = ⊤ := top_le_iff.mp (hy1.symm.le.trans hy)
          simp [hx1, hy1, hy2]
        · simp [hx1, hy1]
    · have hx1 : x₁ ≠ ⊤ := fun h ↦ hx2 (top_le_iff.mp (h.symm.le.trans hx))
      by_cases hy2 : y₂ = ⊤
      · subst hy2; by_cases hy1 : y₁ = ⊤
        · simp [hx1, hx2, hy1, hx]
        · simp [hx1, hx2, hy1]
      · have hy1 : y₁ ≠ ⊤ := fun h ↦ hy2 (top_le_iff.mp (h.symm.le.trans hy))
        simp [hx1, hx2, hy1, hy2]
  · simp [drasticTNorm_apply]

/-- Counterexample to the unsharpened necessity direction of Theorem `th3.2(i)`: on `Fin 4`
at `e = 1`, `I_1 ∪ ]0, 1[ = ∅`, so `u1e 1 inf S_D` is a uninorm even though `S_D 2 2 = 3 = ⊤`. -/
theorem erratum_th32_empty_incomp :
    let e : Fin 4 := 1
    let T : Set.Iic e → Set.Iic e → Set.Iic e := fun x y ↦ x ⊓ y
    let S : Set.Ici e → Set.Ici e → Set.Ici e := drasticTConorm (Set.Ici e)
    IsLatticeTNorm T ∧ IsLatticeTConorm S ∧
      (∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) ∧
      IsUninorm e (u1e e T S) ∧
      ∃ x y : Set.Ici e, (x : Fin 4) < ⊤ ∧ (y : Fin 4) < ⊤ ∧ (S x y : Fin 4) = ⊤ := by
  intro e T S
  have hT : IsLatticeTNorm T := inf_isLatticeTNorm
  have hS : IsLatticeTConorm S := isLatticeTConorm_drasticTConorm
  have hinc : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x := fun x hx ↦
    False.elim (by cases le_total x e <;> [exact hx.1 ‹_›; exact hx.2 ‹_›])
  have hU : IsUninorm e (u1e e T S) := by
    refine (isUninorm_u1e_iff_sharp (by decide) (by decide) hT hS hinc).mpr ⟨?_, ?_⟩
    · intro x y hx hy; exact lt_min hx hy
    · rintro ⟨z, hz | hz⟩
      · exact False.elim (by cases le_total z e <;> [exact hz.1 ‹_›; exact hz.2 ‹_›])
      · exfalso; obtain ⟨h0, h1⟩ := hz
        have : z.1 > 0 ∧ z.1 < 1 := ⟨h0, h1⟩
        omega
  refine ⟨hT, hS, hinc, hU, ⟨2, by decide⟩, ⟨2, by decide⟩, by decide, by decide, ?_⟩
  classical
  have hne : (⟨2, by decide⟩ : Set.Ici e) ≠ ⊥ := by
    intro h; have := congrArg Subtype.val h; revert this; decide
  change (drasticTConorm (Set.Ici e) ⟨2, by decide⟩ ⟨2, by decide⟩ : Fin 4) = ⊤
  rw [drasticTConorm_apply, ite_eq_right hne, ite_eq_right hne]; rfl

/-- Dual counterexample to Theorem `th3.2(ii)`: on `Fin 4` at `e = 2`, `I_2 ∪ ]2, 3[ = ∅`, so
`u2e 2 T_D sup` is a uninorm even though `T_D 1 1 = 0 = ⊥`. -/
theorem erratum_th32_dual_empty_incomp :
    let e : Fin 4 := 2
    let T : Set.Iic e → Set.Iic e → Set.Iic e := drasticTNorm (Set.Iic e)
    let S : Set.Ici e → Set.Ici e → Set.Ici e := fun x y ↦ x ⊔ y
    IsLatticeTNorm T ∧ IsLatticeTConorm S ∧
      (∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x) ∧
      IsUninorm e (u2e e T S) ∧
      ∃ x y : Set.Iic e, ⊥ < (x : Fin 4) ∧ ⊥ < (y : Fin 4) ∧ (T x y : Fin 4) = ⊥ := by
  intro e T S
  have hT : IsLatticeTNorm T := isLatticeTNorm_drasticTNorm
  have hS : IsLatticeTConorm S := sup_isLatticeTConorm
  have hinc : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x := fun x hx ↦
    False.elim (by cases le_total x e <;> [exact hx.1 ‹_›; exact hx.2 ‹_›])
  have hU : IsUninorm e (u2e e T S) := by
    refine (isUninorm_u2e_iff_sharp (by decide) (by decide) hT hS hinc).mpr ⟨?_, ?_⟩
    · intro x y hx hy; exact max_lt hx hy
    · rintro ⟨z, hz | hz⟩
      · exact False.elim (by cases le_total z e <;> [exact hz.1 ‹_›; exact hz.2 ‹_›])
      · exfalso; obtain ⟨h0, h1⟩ := hz
        have : z.1 > 2 ∧ z.1 < 3 := ⟨h0, h1⟩
        omega
  refine ⟨hT, hS, hinc, hU, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide, by decide, ?_⟩
  classical
  have hne : (⟨1, by decide⟩ : Set.Iic e) ≠ ⊤ := by
    intro h; have := congrArg Subtype.val h; revert this; decide
  change (drasticTNorm (Set.Iic e) ⟨1, by decide⟩ ⟨1, by decide⟩ : Fin 4) = ⊥
  rw [drasticTNorm_apply, ite_eq_right hne, ite_eq_right hne]; rfl

/-- The 5-element bounded lattice `{0, e, b, c, 1}` with `0 < e < b < 1`, `0 < c < 1`,
`c ∥ e`, and `c ∥ b`. -/
inductive L5 : Type
  | bot | e | b | c | top
  deriving DecidableEq

/-- Order decision table for `L5`. -/
@[expose] def L5.leBool : L5 → L5 → Bool
  | .bot, _ => true
  | _, .top => true
  | .e, .e => true | .e, .b => true
  | .b, .b => true
  | .c, .c => true
  | _, _ => false

/-- Join table for `L5`. -/
@[expose] def L5.supFun : L5 → L5 → L5
  | .top, _ | _, .top => .top
  | .bot, y => y
  | x, .bot => x
  | .e, .e => .e | .e, .b => .b | .b, .e => .b | .b, .b => .b
  | .c, .c => .c
  | _, _ => .top

/-- Meet table for `L5`. -/
@[expose] def L5.infFun : L5 → L5 → L5
  | .bot, _ | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .e, .e => .e | .e, .b => .e | .b, .e => .e | .b, .b => .b
  | .c, .c => .c
  | _, _ => .bot

instance instLatticeL5 : Lattice L5 where
  le x y := x.leBool y = true
  lt x y := x.leBool y = true ∧ ¬ y.leBool x = true
  sup := L5.supFun
  inf := L5.infFun
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance instDecidableLEL5 : DecidableRel (· ≤ · : L5 → L5 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.leBool y = true))

instance instDecidableLTL5 : DecidableRel (· < · : L5 → L5 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.leBool y = true ∧ ¬ y.leBool x = true))

instance instBoundedOrderL5 : BoundedOrder L5 where
  top := .top
  bot := .bot
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

private lemma L5_incomp_Ico :
    ∀ x ∈ incompSet L5.e, ∀ y ∈ Set.Ico L5.e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x := by
  intro x hx y hy
  simp only [mem_incompSet_iff] at hx
  simp only [Set.mem_Ico] at hy
  revert hx hy; cases x <;> cases y <;> decide

private lemma L5Dual_incomp_Ioc :
    ∀ x ∈ incompSet (OrderDual.toDual L5.e),
      ∀ y ∈ Set.Ioc ⊥ (OrderDual.toDual L5.e), ¬ x ≤ y ∧ ¬ y ≤ x := by
  intro x hx y hy
  have hx' : OrderDual.ofDual x ∈ incompSet L5.e := mem_incompSet_ofDual_iff.mp hx
  have hy' : OrderDual.ofDual y ∈ Set.Ico L5.e ⊤ := ⟨hy.2, hy.1⟩
  exact (L5_incomp_Ico (OrderDual.ofDual x) hx' (OrderDual.ofDual y) hy').symm

/-- Counterexample to the unsharpened necessity condition of Theorem `th3.4(i)` (`R x y < ⊤`
for all `x, y < ⊤`): on `L5` with `R := (· ⊔ ·)`, `uRe e inf sup` is a uninorm while
`L5.c < ⊤`, `L5.b < ⊤`, and `L5.c ⊔ L5.b = ⊤`. -/
theorem erratum_th34_join_counterexample :
    IsTSubconorm (· ⊔ · : L5 → L5 → L5) ∧
      (∀ x ∈ incompSet L5.e, ∀ y ∈ Set.Ico L5.e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) ∧
      IsUninorm L5.e (uRe L5.e (fun a b ↦ a ⊓ b) (· ⊔ ·)) ∧
      (L5.c < ⊤ ∧ L5.b < ⊤ ∧ L5.c ⊔ L5.b = ⊤) := by
  have hT : IsLatticeTNorm (fun a b : Set.Iic L5.e ↦ a ⊓ b) := inf_isLatticeTNorm
  have hR : IsTSubconorm (· ⊔ · : L5 → L5 → L5) := sup_isLatticeTConorm.isTSubconorm
  refine ⟨hR, L5_incomp_Ico, ?_, by decide, by decide, by decide⟩
  refine (isUninorm_uRe_iff_sharp (by decide) (by decide) hT hR L5_incomp_Ico).mpr ?_
  intro x hx y hy
  simp only [Set.mem_Ioo] at hx hy
  revert hx hy; cases x <;> cases y <;> decide

/-- Dual counterexample to Theorem `th3.4(ii)` on `L5ᵒᵈ`: `uFe (toDual e) sup inf` is a
uninorm while `⊥ < toDual c`, `⊥ < toDual b`, and `toDual c ⊓ toDual b = ⊥`. -/
theorem erratum_th34_dual :
    let e₀ : L5ᵒᵈ := OrderDual.toDual L5.e
    IsTSubnorm (· ⊓ · : L5ᵒᵈ → L5ᵒᵈ → L5ᵒᵈ) ∧
      (∀ x ∈ incompSet e₀, ∀ y ∈ Set.Ioc ⊥ e₀, ¬ x ≤ y ∧ ¬ y ≤ x) ∧
      IsUninorm e₀ (uFe e₀ (fun a b ↦ a ⊔ b) (· ⊓ ·)) ∧
      (⊥ < OrderDual.toDual L5.c ∧ ⊥ < OrderDual.toDual L5.b ∧
        OrderDual.toDual L5.c ⊓ OrderDual.toDual L5.b = ⊥) := by
  intro e₀
  have hS : IsLatticeTConorm (fun a b : Set.Ici e₀ ↦ a ⊔ b) := sup_isLatticeTConorm
  have hF : IsTSubnorm (· ⊓ · : L5ᵒᵈ → L5ᵒᵈ → L5ᵒᵈ) := inf_isLatticeTNorm.isTSubnorm
  refine ⟨hF, L5Dual_incomp_Ioc, ?_, by decide, by decide, by decide⟩
  refine (isUninorm_uFe_iff_sharp (by decide) (by decide) hS hF L5Dual_incomp_Ioc).mpr ?_
  intro x hx y hy
  simp only [Set.mem_Ioo] at hx hy
  cases x using OrderDual.rec with
  | toDual x =>
    cases y using OrderDual.rec with
    | toDual y =>
      revert hx hy; cases x <;> cases y <;> decide

/-- Counterexample to the unsharpened necessity condition of Theorem `th3.3(i)`: on `L5`,
`u3 e inf sup` is a uninorm while `L5.c < ⊤`, `L5.b < ⊤`, and `L5.c ⊔ L5.b = ⊤`. -/
theorem erratum_th33_join_counterexample :
    IsLatticeTNorm (fun a b : Set.Iic L5.e ↦ a ⊓ b) ∧
      IsTSubconorm (· ⊔ · : L5 → L5 → L5) ∧
      (∀ x ∈ incompSet L5.e, ∀ y ∈ Set.Ico L5.e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) ∧
      IsUninorm L5.e (u3 L5.e (fun a b ↦ a ⊓ b) (· ⊔ ·)) ∧
      (L5.c < ⊤ ∧ L5.b < ⊤ ∧ L5.c ⊔ L5.b = ⊤) := by
  have hT : IsLatticeTNorm (fun a b : Set.Iic L5.e ↦ a ⊓ b) := inf_isLatticeTNorm
  have hR : IsTSubconorm (· ⊔ · : L5 → L5 → L5) := sup_isLatticeTConorm.isTSubconorm
  refine ⟨hT, hR, L5_incomp_Ico, ?_, by decide, by decide, by decide⟩
  refine (isUninorm_u3_iff_sharp (by decide) (by decide) hT hR L5_incomp_Ico).mpr ⟨?_, ?_⟩
  · intro x y hx hy
    have h1 : x.1 = L5.e := by
      have hle := x.2; revert hle hx; cases x.1 <;> decide
    have h2 : y.1 = L5.e := by
      have hle := y.2; revert hle hy; cases y.1 <;> decide
    change (⊥ : L5) < x.1 ⊓ y.1
    rw [h1, h2]; decide
  · intro _ x hx y hy
    simp only [Set.mem_Ioo] at hx hy
    revert hx hy; cases x <;> cases y <;> decide

/-- Dual counterexample to Theorem `th3.3(ii)` on `L5ᵒᵈ`: `u4 (toDual e) sup inf` is a uninorm
while `⊥ < toDual c`, `⊥ < toDual b`, and `toDual c ⊓ toDual b = ⊥`. -/
theorem erratum_th33_dual :
    let e₀ : L5ᵒᵈ := OrderDual.toDual L5.e
    IsLatticeTConorm (fun a b : Set.Ici e₀ ↦ a ⊔ b) ∧
      IsTSubnorm (· ⊓ · : L5ᵒᵈ → L5ᵒᵈ → L5ᵒᵈ) ∧
      (∀ x ∈ incompSet e₀, ∀ y ∈ Set.Ioc ⊥ e₀, ¬ x ≤ y ∧ ¬ y ≤ x) ∧
      IsUninorm e₀ (u4 e₀ (fun a b ↦ a ⊔ b) (· ⊓ ·)) ∧
      (⊥ < OrderDual.toDual L5.c ∧ ⊥ < OrderDual.toDual L5.b ∧
        OrderDual.toDual L5.c ⊓ OrderDual.toDual L5.b = ⊥) := by
  intro e₀
  have hS : IsLatticeTConorm (fun a b : Set.Ici e₀ ↦ a ⊔ b) := sup_isLatticeTConorm
  have hF : IsTSubnorm (· ⊓ · : L5ᵒᵈ → L5ᵒᵈ → L5ᵒᵈ) := inf_isLatticeTNorm.isTSubnorm
  refine ⟨hS, hF, L5Dual_incomp_Ioc, ?_, by decide, by decide, by decide⟩
  refine (isUninorm_u4_iff_sharp (by decide) (by decide) hS hF L5Dual_incomp_Ioc).mpr ⟨?_, ?_⟩
  · intro x y hx hy
    have h1 : OrderDual.ofDual x.1 = L5.e := by
      have hle : OrderDual.ofDual x.1 ≤ L5.e := x.2
      have hlt : L5.bot < OrderDual.ofDual x.1 := hx
      revert hle hlt; cases OrderDual.ofDual x.1 <;> decide
    have h2 : OrderDual.ofDual y.1 = L5.e := by
      have hle : OrderDual.ofDual y.1 ≤ L5.e := y.2
      have hlt : L5.bot < OrderDual.ofDual y.1 := hy
      revert hle hlt; cases OrderDual.ofDual y.1 <;> decide
    change x.1 ⊔ y.1 < (⊤ : L5ᵒᵈ)
    rw [show x.1 = e₀ from OrderDual.ofDual.injective h1,
      show y.1 = e₀ from OrderDual.ofDual.injective h2]
    decide
  · intro _ x hx y hy
    simp only [Set.mem_Ioo] at hx hy
    cases x using OrderDual.rec with
    | toDual x =>
      cases y using OrderDual.rec with
      | toDual y =>
        revert hx hy; cases x <;> cases y <;> decide

/-- Counterexample to the literal typo in Theorem `th2.0` (`S_e` stated as a $t$-norm on `[e, 1]`):
on `Fin 3` (`e = 1`), taking `S_e := min` makes `uSe 1 S_e 1 2 = 1 ≠ 2`, failing neutrality. -/
theorem erratum_th20_tnorm_se :
    let e : Fin 3 := 1
    let S : Set.Ici e → Set.Ici e → Set.Ici e := fun x y ↦ x ⊓ y
    IsLatticeTNorm S ∧ ¬ IsUninorm e (uSe e S) := by
  intro e S
  refine ⟨inf_isLatticeTNorm, fun hU ↦ ?_⟩
  have h12 := hU.neut_left (2 : Fin 3)
  have hev : uSe e S e 2 = 1 := by
    rw [uSe_eval]; simp only [e, S]; decide
  rw [hev] at h12
  exact absurd h12 (by decide)

/-- Literal piecewise disjunctive formula of Theorem `th2.5` (`main.tex:378-384`) parameterized by
an explicit element `a : L` in the `otherwise` clause `S (x ⊔ a) (y ⊔ a)` and global `T, S`. -/
noncomputable def uDisjParam {L : Type*} [Lattice L] (e a : L) (T S : L → L → L) (x y : L) :
    L := by
  classical exact
    if x ≤ e ∧ y ≤ e then T x y
    else if e < x ∧ e < y then S x y
    else if ¬ x ≤ e ∧ y ≤ e then x
    else if x ≤ e ∧ ¬ y ≤ e then y
    else (S (x ⊔ a) (y ⊔ a))

/-- Evaluation formula for `uDisjParam`. -/
lemma uDisjParam_apply {L : Type*} [Lattice L] (e a : L) (T S : L → L → L) (x y : L) :
    uDisjParam e a T S x y = by
      classical exact
        if x ≤ e ∧ y ≤ e then T x y
        else if e < x ∧ e < y then S x y
        else if ¬ x ≤ e ∧ y ≤ e then x
        else if x ≤ e ∧ ¬ y ≤ e then y
        else (S (x ⊔ a) (y ⊔ a)) := by
  unfold uDisjParam; rfl

/-- Counterexample to Theorem `th2.5` when the unbound parameter `a` in `S(x ∨ a, y ∨ a)` is
distinct from `e`: on $L_1$ with `a = ⊤`, `c ≤ g` yet `uDisjParam e ⊤ inf sup c c = ⊤` while
`uDisjParam e ⊤ inf sup g g = g`, violating monotonicity. -/
theorem erratum_th25_param_a_ne_e :
    L1.top ≠ L1.e ∧
      IsLatticeTNorm (· ⊓ · : L1 → L1 → L1) ∧
      IsLatticeTConorm (· ⊔ · : L1 → L1 → L1) ∧
      ¬ IsUninorm L1.e (uDisjParam L1.e L1.top (· ⊓ ·) (· ⊔ ·)) := by
  refine ⟨by decide, inf_isLatticeTNorm, sup_isLatticeTConorm, fun hU ↦ ?_⟩
  have hmono := hU.mono (show L1.c ≤ L1.g by decide) (show L1.c ≤ L1.g by decide)
  have hcc : uDisjParam L1.e L1.top (· ⊓ ·) (· ⊔ ·) .c .c = .top := by
    rw [uDisjParam_apply]
    split_ifs with h1 h2 h3 h4
    · exact absurd h1.1 (by decide)
    · exact absurd h2.1 (by decide)
    · exact absurd h3.2 (by decide)
    · exact absurd h4.1 (by decide)
    · decide
  have hgg : uDisjParam L1.e L1.top (· ⊓ ·) (· ⊔ ·) .g .g = .g := by
    rw [uDisjParam_apply]
    split_ifs with h1 h2 h3 h4
    · exact absurd h1.1 (by decide)
    · decide
    · exact absurd ⟨by decide, by decide⟩ h2
    · exact absurd ⟨by decide, by decide⟩ h2
    · exact absurd ⟨by decide, by decide⟩ h2
  rw [hcc, hgg] at hmono
  exact absurd hmono (by decide)

/-- Counterexample to Theorem `th2.5` when `T : L² → L` is a global $t$-norm on $L$ (as literally
stated in `main.tex:376`): on `Fin 3` (`e = 1`), taking `T := drasticTNorm (Fin 3)` breaks
neutrality (`U_d(1, 1) = 0 ≠ 1`). -/
theorem erratum_th25_global_tnorm :
    IsLatticeTNorm (drasticTNorm (Fin 3)) ∧
      IsLatticeTConorm (· ⊔ · : Fin 3 → Fin 3 → Fin 3) ∧
      ¬ IsUninorm (1 : Fin 3) (uDisjParam (1 : Fin 3) 1 (drasticTNorm (Fin 3)) (· ⊔ ·)) := by
  refine ⟨isLatticeTNorm_drasticTNorm, sup_isLatticeTConorm, fun hU ↦ ?_⟩
  have h11 := hU.neut_left (1 : Fin 3)
  have hev : uDisjParam (1 : Fin 3) 1 (drasticTNorm (Fin 3)) (· ⊔ ·) 1 1 = 0 := by
    rw [uDisjParam_apply]
    split_ifs with h1 h2 h3 h4
    · rw [drasticTNorm_apply]
      split_ifs with h5
      · exact absurd h5 (by decide)
      · rfl
    · exact absurd ⟨le_rfl, le_rfl⟩ h1
    · exact absurd ⟨le_rfl, le_rfl⟩ h1
    · exact absurd ⟨le_rfl, le_rfl⟩ h1
    · exact absurd ⟨le_rfl, le_rfl⟩ h1
  rw [hev] at h11
  exact absurd h11 (by decide)

end ErrataCounterexamples

section PositiveWitnesses

/-- The 6-element bounded lattice `{0, a, e, b, c, 1}` with `0 < a < e < b < 1`, `a < c < 1`,
`c ∥ e`, and `c ∥ b`, having nonempty `]0, e[`, `]e, 1[`, and `I_e`. -/
inductive LPos : Type
  | bot | a | e | b | c | top
  deriving DecidableEq

/-- Order decision table for `LPos`. -/
@[expose] def LPos.leBool : LPos → LPos → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true | .a, .e => true | .a, .b => true | .a, .c => true
  | .e, .e => true | .e, .b => true
  | .b, .b => true
  | .c, .c => true
  | _, _ => false

/-- Join table for `LPos`. -/
@[expose] def LPos.supFun : LPos → LPos → LPos
  | .top, _ | _, .top => .top
  | .bot, y => y
  | x, .bot => x
  | .a, y => y
  | x, .a => x
  | .e, .e => .e | .e, .b => .b | .b, .e => .b | .b, .b => .b
  | .c, .c => .c
  | _, _ => .top

/-- Meet table for `LPos`. -/
@[expose] def LPos.infFun : LPos → LPos → LPos
  | .bot, _ | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .e, .e => .e | .e, .b => .e | .b, .e => .e | .b, .b => .b
  | .c, .c => .c
  | _, _ => .a

instance instLatticeLPos : Lattice LPos where
  le x y := x.leBool y = true
  lt x y := x.leBool y = true ∧ ¬ y.leBool x = true
  sup := LPos.supFun
  inf := LPos.infFun
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance instDecidableLELPos : DecidableRel (· ≤ · : LPos → LPos → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.leBool y = true))

instance instDecidableLTLPos : DecidableRel (· < · : LPos → LPos → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.leBool y = true ∧ ¬ y.leBool x = true))

instance instBoundedOrderLPos : BoundedOrder LPos where
  top := .top
  bot := .bot
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

private lemma LPos_incomp_Ico :
    ∀ x ∈ incompSet LPos.e, ∀ y ∈ Set.Ico LPos.e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x := by
  intro x hx y hy
  simp only [mem_incompSet_iff] at hx; simp only [Set.mem_Ico] at hy
  revert hx hy; cases x <;> cases y <;> decide

private lemma LPos_lt_of_incomp :
    ∀ x ∈ incompSet LPos.e, ∀ y ∈ Set.Ico ⊥ LPos.e, y < x := by
  intro x hx y hy
  simp only [mem_incompSet_iff] at hx; simp only [Set.mem_Ico] at hy
  revert hx hy; cases x <;> cases y <;> decide

private lemma LPosDual_incomp_Ioc :
    ∀ x ∈ incompSet (OrderDual.toDual LPos.e),
      ∀ y ∈ Set.Ioc ⊥ (OrderDual.toDual LPos.e), ¬ x ≤ y ∧ ¬ y ≤ x := by
  intro x hx y hy
  have hx' : OrderDual.ofDual x ∈ incompSet LPos.e := mem_incompSet_ofDual_iff.mp hx
  have hy' : OrderDual.ofDual y ∈ Set.Ico LPos.e ⊤ := ⟨hy.2, hy.1⟩
  exact (LPos_incomp_Ico (OrderDual.ofDual x) hx' (OrderDual.ofDual y) hy').symm

private lemma LPosDual_lt_of_incomp :
    ∀ x ∈ incompSet (OrderDual.toDual LPos.e),
      ∀ y ∈ Set.Ioc (OrderDual.toDual LPos.e) ⊤, x < y := by
  intro x hx y hy
  have hx' : OrderDual.ofDual x ∈ incompSet LPos.e := mem_incompSet_ofDual_iff.mp hx
  have hy' : OrderDual.ofDual y ∈ Set.Ico ⊥ LPos.e := ⟨hy.2, hy.1⟩
  exact LPos_lt_of_incomp (OrderDual.ofDual x) hx' (OrderDual.ofDual y) hy'

private lemma LPos_sup_lt_top {u v : LPos} (hue : LPos.e ≤ u) (hu : u < .top)
    (hve : LPos.e ≤ v) (hv : v < .top) : u ⊔ v < .top := by
  revert hue hu hve hv; cases u <;> cases v <;> decide

private lemma LPosDual_bot_lt_inf {u v : LPosᵒᵈ} (hue : u ≤ OrderDual.toDual LPos.e)
    (hu : (⊥ : LPosᵒᵈ) < u) (hve : v ≤ OrderDual.toDual LPos.e) (hv : (⊥ : LPosᵒᵈ) < v) :
    (⊥ : LPosᵒᵈ) < u ⊓ v := by
  cases u using OrderDual.rec with
  | toDual u₀ =>
    cases v using OrderDual.rec with
    | toDual v₀ =>
      revert hue hu hve hv; cases u₀ <;> cases v₀ <;> decide

/-- Non-degeneracy witness for `LPos`: `e ≠ ⊥, ⊤`, `I_e`, `]0, e[`, and `]e, 1[` are all
nonempty, and both lattice hypotheses of `th3.1`–`th3.5` hold jointly. -/
theorem LPos_intended_domain :
    LPos.e ≠ ⊥ ∧ LPos.e ≠ ⊤ ∧ (incompSet LPos.e).Nonempty ∧
      (Set.Ioo (⊥ : LPos) LPos.e).Nonempty ∧ (Set.Ioo LPos.e (⊤ : LPos)).Nonempty ∧
      (∀ x ∈ incompSet LPos.e, ∀ y ∈ Set.Ico LPos.e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x) ∧
      (∀ x ∈ incompSet LPos.e, ∀ y ∈ Set.Ico ⊥ LPos.e, y < x) :=
  ⟨by decide, by decide, ⟨.c, mem_incompSet_iff.mpr (by decide)⟩, ⟨.a, by decide⟩,
    ⟨.b, by decide⟩, LPos_incomp_Ico, LPos_lt_of_incomp⟩

/-- Non-degeneracy witness for `LPosᵒᵈ`: dual intervals and incomparability hypotheses hold
jointly with `I_e`, `]0, e[`, and `]e, 1[` all nonempty. -/
theorem LPosDual_intended_domain :
    let e₀ : LPosᵒᵈ := OrderDual.toDual LPos.e
    e₀ ≠ ⊥ ∧ e₀ ≠ ⊤ ∧ (incompSet e₀).Nonempty ∧
      (Set.Ioo (⊥ : LPosᵒᵈ) e₀).Nonempty ∧ (Set.Ioo e₀ (⊤ : LPosᵒᵈ)).Nonempty ∧
      (∀ x ∈ incompSet e₀, ∀ y ∈ Set.Ioc ⊥ e₀, ¬ x ≤ y ∧ ¬ y ≤ x) ∧
      (∀ x ∈ incompSet e₀, ∀ y ∈ Set.Ioc e₀ ⊤, x < y) :=
  ⟨by decide, by decide, ⟨OrderDual.toDual LPos.c, mem_incompSet_iff.mpr (by decide)⟩,
    ⟨OrderDual.toDual LPos.b, by decide⟩, ⟨OrderDual.toDual LPos.a, by decide⟩,
    LPosDual_incomp_Ioc, LPosDual_lt_of_incomp⟩

/-- Positive intended-domain witness for `isUninorm_u1_iff` (`th3.1(i)`). -/
theorem witness_u1_LPos :
    IsUninorm LPos.e (u1 LPos.e (fun x y ↦ x ⊓ y) (fun x y ↦ x ⊔ y)) := by
  refine (isUninorm_u1_iff (by decide) (by decide) inf_isLatticeTNorm sup_isLatticeTConorm
    LPos_incomp_Ico).mpr ?_
  intro x y hx hy
  exact LPos_sup_lt_top x.2 hx y.2 hy

/-- Positive intended-domain witness for `isUninorm_u3_iff_sharp` (`th3.3(i)`). -/
theorem witness_u3_LPos :
    IsUninorm LPos.e (u3 LPos.e (fun x y ↦ x ⊓ y) (· ⊔ ·)) := by
  refine (isUninorm_u3_iff_sharp (by decide) (by decide) inf_isLatticeTNorm
    sup_isLatticeTConorm.isTSubconorm LPos_incomp_Ico).mpr ⟨?_, ?_⟩
  · intro x y hx hy
    change LPos.bot < x.1 ⊓ y.1
    have h1 := x.2; have h2 := y.2
    revert h1 h2 hx hy; cases x.1 <;> cases y.1 <;> decide
  · intro _ x hx y hy; exact LPos_sup_lt_top hx.1.le hx.2 hy.1.le hy.2

/-- Positive intended-domain witness for `isUninorm_u5_iff` (`th3.5(i)`). -/
theorem witness_u5_LPos :
    IsUninorm LPos.e (u5 LPos.e (fun x y ↦ x ⊓ y) (· ⊔ ·)) :=
  (isUninorm_u5_iff (by decide) inf_isLatticeTNorm sup_isLatticeTConorm.isTSubconorm
    LPos_incomp_Ico).mpr LPos_lt_of_incomp

/-- Positive intended-domain witness for `isUninorm_u1e_iff` (`th3.2(i)`). -/
theorem witness_u1e_LPos :
    IsUninorm LPos.e (u1e LPos.e (fun x y ↦ x ⊓ y) (fun x y ↦ x ⊔ y)) := by
  refine (isUninorm_u1e_iff (by decide) (by decide) inf_isLatticeTNorm sup_isLatticeTConorm
    LPos_incomp_Ico ⟨.c, mem_incompSet_iff.mpr (by decide)⟩).mpr ⟨?_, ?_⟩
  · intro x y hx hy
    change LPos.bot < x.1 ⊓ y.1
    have h1 := x.2; have h2 := y.2
    revert h1 h2 hx hy; cases x.1 <;> cases y.1 <;> decide
  · intro x y hx hy; exact LPos_sup_lt_top x.2 hx y.2 hy

/-- Positive intended-domain witness for `isUninorm_uRe_iff_sharp` (`th3.4(i)`). -/
theorem witness_uRe_LPos :
    IsUninorm LPos.e (uRe LPos.e (fun x y ↦ x ⊓ y) (· ⊔ ·)) :=
  (isUninorm_uRe_iff_sharp (by decide) (by decide) inf_isLatticeTNorm
    sup_isLatticeTConorm.isTSubconorm LPos_incomp_Ico).mpr
    (fun _ hx _ hy ↦ LPos_sup_lt_top hx.1.le hx.2 hy.1.le hy.2)

/-- Positive intended-domain witness for `isUninorm_u2_iff` (`th3.1(ii)`) on `LPosᵒᵈ`. -/
theorem witness_u2_LPosDual :
    let e₀ : LPosᵒᵈ := OrderDual.toDual LPos.e
    IsUninorm e₀ (u2 e₀ (fun x y ↦ x ⊓ y) (fun x y ↦ x ⊔ y)) := by
  intro e₀
  refine (isUninorm_u2_iff (by decide) (by decide) inf_isLatticeTNorm sup_isLatticeTConorm
    LPosDual_incomp_Ioc).mpr ?_
  intro x y hx hy
  exact LPosDual_bot_lt_inf x.2 hx y.2 hy

/-- Positive intended-domain witness for `isUninorm_u4_iff_sharp` (`th3.3(ii)`) on `LPosᵒᵈ`. -/
theorem witness_u4_LPosDual :
    let e₀ : LPosᵒᵈ := OrderDual.toDual LPos.e
    IsUninorm e₀ (u4 e₀ (fun x y ↦ x ⊔ y) (· ⊓ ·)) := by
  intro e₀
  refine (isUninorm_u4_iff_sharp (by decide) (by decide) sup_isLatticeTConorm
    inf_isLatticeTNorm.isTSubnorm LPosDual_incomp_Ioc).mpr ⟨?_, ?_⟩
  · intro x y hx hy
    have hx' : LPos.bot < OrderDual.ofDual x.1 := hx
    have hy' : LPos.bot < OrderDual.ofDual y.1 := hy
    have hxe : OrderDual.ofDual x.1 ≤ LPos.e := x.2
    have hye : OrderDual.ofDual y.1 ≤ LPos.e := y.2
    change LPos.bot < OrderDual.ofDual x.1 ⊓ OrderDual.ofDual y.1
    generalize OrderDual.ofDual x.1 = u at hx' hxe ⊢
    generalize OrderDual.ofDual y.1 = v at hy' hye ⊢
    revert hx' hy' hxe hye; cases u <;> cases v <;> decide
  · intro _ x hx y hy; exact LPosDual_bot_lt_inf hx.2.le hx.1 hy.2.le hy.1

/-- Positive intended-domain witness for `isUninorm_u6_iff` (`th3.5(ii)`) on `LPosᵒᵈ`. -/
theorem witness_u6_LPosDual :
    let e₀ : LPosᵒᵈ := OrderDual.toDual LPos.e
    IsUninorm e₀ (u6 e₀ (fun x y ↦ x ⊔ y) (· ⊓ ·)) :=
  (isUninorm_u6_iff (by decide) sup_isLatticeTConorm inf_isLatticeTNorm.isTSubnorm
    LPosDual_incomp_Ioc).mpr LPosDual_lt_of_incomp

end PositiveWitnesses

end Papers.arxiv_2208_06254
