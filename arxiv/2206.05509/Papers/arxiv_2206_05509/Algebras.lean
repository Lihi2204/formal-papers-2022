module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguang Zhao,
   "Correspondence and Canonicity Theory of Quasi-Inequalities and \Pi_2-Statements
   in Modal Subordination Algebras", arXiv:2206.05509 (v1),
   https://arxiv.org/abs/2206.05509. Original paper copyright (c) 2022 Zhiguang Zhao,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Logic.NonClassical.ModalAlgebra
public import Mathlib.Data.Fintype.Order

/-!
# Modal Subordination Algebras, de Vries Algebras, and Subordination Upsets

This module formalizes the algebraic hierarchy of Section 2.1 and the algebraic portion of
Section 2.2 (up to subordination upsets) of Zhiguang Zhao, *Correspondence and Canonicity Theory
of Quasi-Inequalities and $\Pi_2$-Statements in Modal Subordination Algebras*
(`arXiv:2206.05509v1`):

- Subordination relations on Boolean algebras (`Subordination`,
  `SubordinationAlgebra.IsSubordination`, `IsSubordinationAlgebra`), two-valued strict-implication
  operations (`SquigArrow`), and their unconditional bijection
  (`SubordinationAlgebra.equivSquigArrow`).
- Contact algebras (`IsContactAlgebra`), compingent algebras (`IsCompingentAlgebra`), and de Vries
  algebras (`IsDeVriesAlgebra`), together with the discrete de Vries structure on any complete
  Boolean algebra (`SubordinationAlgebra.Discrete.instIsDeVriesAlgebraDiscrete`).
- Modal operators (`ModalOp`, `ModalOp.box`), modal de Vries algebras (`IsModalDeVriesAlgebra`,
  `SubordinationAlgebra.IsDeVriesAdditive`), proximity preservation
  (`SubordinationAlgebra.IsProximityPreserving`), upper continuity
  (`SubordinationAlgebra.IsUpperContinuous`), monotonicity and finite additivity of upper
  continuous modal de Vries algebras, and compiling counterexamples documenting three statement
  discrepancies in Section 2.1 of `arXiv:2206.05509v1`.
- Modal subordination algebras (`IsModalSubordinationAlgebra`), their bridge to normal modal
  algebras (`SubordinationAlgebra.toModalAlgebra`), special subclasses (`IsModalContactAlgebra`,
  `IsModalCompingentAlgebra`, `IsAdditiveModalDeVriesAlgebra`,
  `IsUpperContinuousModalDeVriesAlgebra`), subordination upsets and induced order filters
  (`SubordinationAlgebra.subordUpset`, `SubordinationAlgebra.subordPFilter`), and concrete
  nontrivial witnesses on `Bool × Bool` with non-identity subordination and modal operations.

## Main declarations

- `Subordination`, `SubordinationAlgebra.IsSubordination`, `IsSubordinationAlgebra`,
  `SquigArrow`, `SubordinationAlgebra.equivSquigArrow`, `SubordinationAlgebra.toSquigArrow`
- `IsContactAlgebra`, `IsCompingentAlgebra`, `IsDeVriesAlgebra`,
  `SubordinationAlgebra.Discrete.instSubordinationDiscrete`,
  `SubordinationAlgebra.Discrete.instIsDeVriesAlgebraDiscrete`
- `ModalOp`, `ModalOp.box`, `SubordinationAlgebra.IsDeVriesAdditive`, `IsModalDeVriesAlgebra`,
  `SubordinationAlgebra.IsProximityPreserving`,
  `SubordinationAlgebra.isProximityPreserving_of_isModalDeVriesAlgebra`,
  `SubordinationAlgebra.isDeVriesAdditive_of_dia_sup_of_isProximityPreserving`,
  `SubordinationAlgebra.IsUpperContinuous`,
  `SubordinationAlgebra.dia_mono_of_isUpperContinuous`,
  `SubordinationAlgebra.dia_sup_of_isUpperContinuous`
- `SubordinationAlgebra.IsLiteralPaperDeVriesAdditive`,
  `SubordinationAlgebra.dia_eq_bot_of_isLiteralPaperDeVriesAdditive`,
  `SubordinationAlgebra.IsRhsJoinedDeVriesAdditive`,
  `SubordinationAlgebra.boolProd_id_not_isLiteralPaperDeVriesAdditive`,
  `SubordinationAlgebra.boolProd_topDetector_not_dia_sup`,
  `SubordinationAlgebra.bool_constTop_not_dia_bot`
- `IsModalSubordinationAlgebra`, `SubordinationAlgebra.toModalAlgebra`,
  `IsModalContactAlgebra`, `IsModalCompingentAlgebra`, `IsAdditiveModalDeVriesAlgebra`,
  `IsUpperContinuousModalDeVriesAlgebra`,
  `SubordinationAlgebra.isUpperContinuousModalDeVriesAlgebra_iff_modalDeVries`
- `SubordinationAlgebra.subordUpset`, `SubordinationAlgebra.isUpperSet_subordUpset`,
  `SubordinationAlgebra.isPFilter_subordUpset`, `SubordinationAlgebra.subordPFilter`

## Source correspondence

Corresponds to Section 2, Subsection 2.1,
and Subsection 2.2 (lines 189–292) of `arXiv:2206.05509v1` (`Modal_Subord_Algebra.tex`):

- Definition 1 (, lines 195–215): `Subordination`,
  `SubordinationAlgebra.IsSubordination`, `IsSubordinationAlgebra`, `SquigArrow`,
  `SubordinationAlgebra.equivSquigArrow`, `SubordinationAlgebra.toSquigArrow`.
- Definition 2 (lines 217–223): `IsContactAlgebra`.
- Definition 3 (lines 225–231): `IsCompingentAlgebra`.
- Definition 4 (lines 233–235): `IsDeVriesAlgebra`,
  `SubordinationAlgebra.Discrete.instSubordinationDiscrete`,
  `SubordinationAlgebra.Discrete.instIsDeVriesAlgebraDiscrete`,
  `SubordinationAlgebra.isDeVriesAlgebra_discrete`.
- Definition 5 (lines 237–243): `ModalOp`, `SubordinationAlgebra.IsDeVriesAdditive`,
  `IsModalDeVriesAlgebra`.
- Proposition 6 (lines 245–247): `SubordinationAlgebra.IsProximityPreserving`,
  `SubordinationAlgebra.isProximityPreserving_of_isModalDeVriesAlgebra`,
  `SubordinationAlgebra.dia_subord_dia`.
- Proposition 7 (lines 249–251):
  `SubordinationAlgebra.isDeVriesAdditive_of_dia_sup_of_isProximityPreserving`,
  `SubordinationAlgebra.isModalDeVriesAlgebra_of_dia_sup_of_isProximityPreserving`.
- Definition 8 (lines 255–258): `SubordinationAlgebra.IsUpperContinuous`,
  `SubordinationAlgebra.isUpperContinuous_iff_sInf`.
- Proposition 9 (, lines 260–262):
  `SubordinationAlgebra.dia_mono_of_isUpperContinuous`,
  `SubordinationAlgebra.dia_sup_of_isUpperContinuous`.
- Definition 10 (lines 268–273): `IsModalSubordinationAlgebra`,
  `SubordinationAlgebra.dia_mono`, `SubordinationAlgebra.box_top`,
  `SubordinationAlgebra.box_inf`, `SubordinationAlgebra.toModalAlgebra`.
- Definition 11 (lines 275–284): `IsModalContactAlgebra`, `IsModalCompingentAlgebra`,
  `IsAdditiveModalDeVriesAlgebra`, `IsUpperContinuousModalDeVriesAlgebra`,
  `SubordinationAlgebra.isUpperContinuousModalDeVriesAlgebra_iff_modalDeVries`.
- Definition 12 (lines 288–291): `SubordinationAlgebra.subordUpset`,
  `SubordinationAlgebra.isUpperSet_subordUpset`, `SubordinationAlgebra.subordPFilter`.

## Formalization Notes

In `arXiv:2206.05509v1`, Section 2.1 contains three minor statement discrepancies when transcribing
preliminaries from Bezhanishvili, Bezhanishvili, and Harding (`[BeBeHa15]`):

1. **Definition 5 (line 241, de Vries additivity)**: The second condition of de Vries additivity is
   written in `arXiv:2206.05509v1` as
   "$a_1 \prec a_2$ and $b_1 \prec b_2$ implies
   $\Diamond(a_1 \lor a_2) \prec \Diamond(b_1 \lor b_2)$"
   instead of `[BeBeHa15, Definition 4.7]`:
   "$a_1 \prec b_1$ and $a_2 \prec b_2$ implies
   $\Diamond(a_1 \lor a_2) \prec \Diamond b_1 \lor \Diamond b_2$".
   - Under the literal wording (`SubordinationAlgebra.IsLiteralPaperDeVriesAdditive`), any contact
     algebra satisfies $\Diamond x = \bot$ for all $x$
     (`SubordinationAlgebra.dia_eq_bot_of_isLiteralPaperDeVriesAdditive`), refuting Proposition 7
     on `Bool × Bool` with discrete subordination `≤` and $\Diamond = \mathrm{id}$
     (`SubordinationAlgebra.boolProd_id_not_isLiteralPaperDeVriesAdditive`).
   - Even if the antecedent alone is adjusted to $a_1 \prec b_1 \land a_2 \prec b_2$ while keeping
     the joined right-hand side $\Diamond(b_1 \lor b_2)$
     (`SubordinationAlgebra.IsRhsJoinedDeVriesAdditive`), Proposition 9 fails on `Bool × Bool`
     with discrete subordination `≤` and
     top-detecting $\Diamond$ sending $\top \mapsto \top$ and $x \neq \top \mapsto \bot$
     (`SubordinationAlgebra.boolProd_topDetector_not_dia_sup`).
   `SubordinationAlgebra.IsDeVriesAdditive` and `IsModalDeVriesAlgebra` therefore use the standard
   `[BeBeHa15, Definition 4.7]` formulation.
2. **Proposition 7 (lines 249–251, normality hypothesis)**: Proposition 7 parenthetically defines
   finite additivity solely as $\Diamond(a \lor b) = \Diamond a \lor \Diamond b$ without
   $\Diamond 0 = 0$ (which `[BeBeHa15]` includes in additive operators). Without
   $\Diamond \bot = \bot$, the constant map $\Diamond x = \top$ on `Bool` with discrete
   subordination `≤` preserves binary joins and subordination yet fails $\Diamond \bot = \bot$
   (`SubordinationAlgebra.bool_constTop_not_dia_bot`). Proposition 7 is formalized with explicit
   hypothesis `dia ⊥ = ⊥`.
3. **Definition 8 (line 257, bound variable in quantifier)**: Line 257 writes
   "$\Diamond a = \bigwedge\{\Diamond b : a \prec b\}$ for any $a, b \in B$"; here $b$ is bound
   inside the infimum comprehension, so `SubordinationAlgebra.IsUpperContinuous` quantifies over
   `a : B`.
-/

@[expose] public section

namespace Papers.arxiv_2206_05509

/-! ### Subordination relations, subordination algebras, and squigarrow operations -/

/-- Typeclass equipping a carrier `B` with a binary subordination relation `subord` ($\prec$). -/
class Subordination (B : Type*) where
  /-- The binary subordination relation $a \prec b$. -/
  subord : B → B → Prop

namespace Subordination

/-- Two `Subordination` structures on `B` are equal iff they relate the same pairs of elements. -/
@[ext]
theorem ext {B : Type*} {s₁ s₂ : Subordination B}
    (h : ∀ a b : B, @subord B s₁ a b ↔ @subord B s₂ a b) : s₁ = s₂ := by
  cases s₁ with | mk f₁ =>
  cases s₂ with | mk f₂ =>
  have hf : f₁ = f₂ := funext fun a ↦ funext fun b ↦ propext (h a b)
  subst hf
  rfl

end Subordination

/-- A subordination algebra is a Boolean algebra `B` equipped with a binary relation
`Subordination.subord` ($\prec$) satisfying $\bot \prec \bot$, $\top \prec \top$, preservation of
binary meets in the second coordinate and binary joins in the first coordinate, and two-sided
compatibility with the Boolean lattice order. -/
class IsSubordinationAlgebra (B : Type*) [BooleanAlgebra B] [Subordination B] : Prop where
  /-- Bottom is subordinated to bottom: $\bot \prec \bot$. -/
  bot_subord_bot : Subordination.subord (⊥ : B) ⊥
  /-- Top is subordinated to top: $\top \prec \top$. -/
  top_subord_top : Subordination.subord (⊤ : B) ⊤
  /-- Subordination distributes over binary meets on the right:
  $a \prec b \land a \prec c \implies a \prec b \sqcap c$. -/
  subord_inf {a b c : B} :
    Subordination.subord a b → Subordination.subord a c → Subordination.subord a (b ⊓ c)
  /-- Subordination distributes over binary joins on the left:
  $a \prec c \land b \prec c \implies a \sqcup b \prec c$. -/
  sup_subord {a b c : B} :
    Subordination.subord a c → Subordination.subord b c → Subordination.subord (a ⊔ b) c
  /-- Compatibility with the Boolean order: $a \le b \prec c \le d \implies a \prec d$. -/
  subord_of_le {a b c d : B} :
    a ≤ b → Subordination.subord b c → c ≤ d → Subordination.subord a d

/-- A `{⊥, ⊤}`-valued strict implication (squigarrow) operation $\rightsquigarrow : B \to B \to B$
encoding a subordination relation on a Boolean algebra `B`. -/
@[ext]
structure SquigArrow (B : Type*) [BooleanAlgebra B] where
  /-- The underlying binary operation $a \rightsquigarrow b \in \{\bot, \top\}$. -/
  squig : B → B → B
  /-- Every value of `squig` lies in `{⊥, ⊤}`. -/
  mem_bot_top : ∀ a b : B, squig a b = ⊥ ∨ squig a b = ⊤
  /-- $\bot \rightsquigarrow \bot = \top$. -/
  bot_squig_bot : squig ⊥ ⊥ = ⊤
  /-- $\top \rightsquigarrow \top = \top$. -/
  top_squig_top : squig ⊤ ⊤ = ⊤
  /-- Right meet preservation at `⊤`:
  $a \rightsquigarrow b = \top \land a \rightsquigarrow c = \top \implies
  a \rightsquigarrow (b \sqcap c) = \top$. -/
  squig_inf {a b c : B} : squig a b = ⊤ → squig a c = ⊤ → squig a (b ⊓ c) = ⊤
  /-- Left join reversal at `⊤`:
  $a \rightsquigarrow c = \top \land b \rightsquigarrow c = \top \implies
  (a \sqcup b) \rightsquigarrow c = \top$. -/
  sup_squig {a b c : B} : squig a c = ⊤ → squig b c = ⊤ → squig (a ⊔ b) c = ⊤
  /-- Two-sided compatibility with the lattice order at `⊤`:
  $a \le b,\, b \rightsquigarrow c = \top,\, c \le d \implies a \rightsquigarrow d = \top$. -/
  squig_of_le {a b c d : B} : a ≤ b → squig b c = ⊤ → c ≤ d → squig a d = ⊤

namespace SquigArrow

section BooleanAlgebra

variable {B : Type*} [BooleanAlgebra B] (s : SquigArrow B)

/-- Bottom is sent to `⊤` on the left by any `SquigArrow`: $\bot \rightsquigarrow a = \top$. -/
@[simp, grind =]
theorem bot_squig (a : B) : s.squig ⊥ a = ⊤ :=
  s.squig_of_le le_rfl s.bot_squig_bot bot_le

/-- Top is sent to `⊤` on the right by any `SquigArrow`: $a \rightsquigarrow \top = \top$. -/
@[simp, grind =]
theorem squig_top (a : B) : s.squig a ⊤ = ⊤ :=
  s.squig_of_le le_top s.top_squig_top le_rfl

/-- Right monotonicity of `s.squig a`. -/
theorem squig_mono_right (a : B) : Monotone (s.squig a) := by
  intro b c hbc
  rcases s.mem_bot_top a b with hb | hb
  · rw [hb]
    exact bot_le
  · rw [s.squig_of_le le_rfl hb hbc]
    exact le_top

/-- Left antitonicity of `fun a ↦ s.squig a b`. -/
theorem squig_anti_left (b : B) : Antitone (fun a ↦ s.squig a b) := by
  intro a₁ a₂ ha
  dsimp only
  rcases s.mem_bot_top a₂ b with hb | hb
  · rw [hb]
    exact bot_le
  · rw [s.squig_of_le ha hb le_rfl]
    exact le_top

/-- `SquigArrow` preserves binary meets in its second coordinate:
$a \rightsquigarrow (b \sqcap c) = (a \rightsquigarrow b) \sqcap (a \rightsquigarrow c)$. -/
@[simp, grind =]
theorem squig_inf_eq (a b c : B) : s.squig a (b ⊓ c) = s.squig a b ⊓ s.squig a c := by
  refine le_antisymm
    (le_inf (s.squig_mono_right a inf_le_left) (s.squig_mono_right a inf_le_right)) ?_
  rcases s.mem_bot_top a b with hb | hb
  · rw [hb, bot_inf_eq]
    exact bot_le
  · rcases s.mem_bot_top a c with hc | hc
    · rw [hc, inf_bot_eq]
      exact bot_le
    · rw [hb, hc, top_inf_eq, s.squig_inf hb hc]

/-- `SquigArrow` turns binary joins in its first coordinate into binary meets:
$(a \sqcup b) \rightsquigarrow c = (a \rightsquigarrow c) \sqcap (b \rightsquigarrow c)$. -/
@[simp, grind =]
theorem sup_squig_eq (a b c : B) : s.squig (a ⊔ b) c = s.squig a c ⊓ s.squig b c := by
  refine le_antisymm
    (le_inf (s.squig_anti_left c le_sup_left) (s.squig_anti_left c le_sup_right)) ?_
  rcases s.mem_bot_top a c with ha | ha
  · rw [ha, bot_inf_eq]
    exact bot_le
  · rcases s.mem_bot_top b c with hb | hb
    · rw [hb, inf_bot_eq]
      exact bot_le
    · rw [ha, hb, top_inf_eq, s.sup_squig ha hb]

end BooleanAlgebra

end SquigArrow

/-! ### Contact, compingent, and de Vries algebras -/

/-- A contact algebra is a subordination algebra `(B, ≺)` in which subordination implies the
Boolean order ($a \prec b \implies a \le b$) and contraposes under complementation
($a \prec b \implies b^{\mathrm{c}} \prec a^{\mathrm{c}}$). -/
class IsContactAlgebra (B : Type*) [BooleanAlgebra B] [Subordination B] : Prop
    extends IsSubordinationAlgebra B where
  /-- Reflexive-order bound: $a \prec b \implies a \le b$. -/
  le_of_subord {a b : B} : Subordination.subord a b → a ≤ b
  /-- Contraposition under Boolean complement:
  $a \prec b \implies b^{\mathrm{c}} \prec a^{\mathrm{c}}$. -/
  compl_subord_compl {a b : B} : Subordination.subord a b → Subordination.subord bᶜ aᶜ

/-- A compingent algebra is a contact algebra `(B, ≺)` whose subordination relation is dense
($a \prec b \implies \exists c,\, a \prec c \prec b$) and admits nonzero subordinated elements
below every nonzero element ($a \neq \bot \implies \exists b \neq \bot,\, b \prec a$). -/
class IsCompingentAlgebra (B : Type*) [BooleanAlgebra B] [Subordination B] : Prop
    extends IsContactAlgebra B where
  /-- Interpolation (density) of subordination: $a \prec b \implies \exists c,\, a \prec c \land
  c \prec b$. -/
  exists_between_of_subord {a b : B} :
    Subordination.subord a b → ∃ c : B, Subordination.subord a c ∧ Subordination.subord c b
  /-- Downward nontriviality below nonzero elements:
  $a \neq \bot \implies \exists b \neq \bot,\, b \prec a$. -/
  exists_ne_bot_subord {a : B} : a ≠ ⊥ → ∃ b ≠ ⊥, Subordination.subord b a

/-- A de Vries algebra is a compingent algebra `(B, ≺)` whose underlying Boolean algebra `B` is
complete. -/
class IsDeVriesAlgebra (B : Type*) [CompleteBooleanAlgebra B] [Subordination B] : Prop
    extends IsCompingentAlgebra B

/-! ### Modal operators, modal de Vries algebras, and modal subordination algebras -/

/-- Typeclass equipping a carrier `B` with a unary possibility operator `dia` ($\Diamond$). -/
class ModalOp (B : Type*) where
  /-- The unary possibility modality $\Diamond : B \to B$. -/
  dia : B → B

namespace ModalOp

/-- Two `ModalOp` structures on `B` coincide iff their `dia` operations agree pointwise. -/
@[ext]
theorem ext {B : Type*} {m₁ m₂ : ModalOp B}
    (h : ∀ a : B, @dia B m₁ a = @dia B m₂ a) : m₁ = m₂ := by
  cases m₁ with | mk f₁ =>
  cases m₂ with | mk f₂ =>
  have hf : f₁ = f₂ := funext h
  subst hf
  rfl

section BooleanAlgebra

variable {B : Type*} [BooleanAlgebra B] [ModalOp B]

/-- Dual necessity modality $\Box a \coloneqq (\Diamond a^{\mathrm{c}})^{\mathrm{c}}$ on a Boolean
algebra equipped with `ModalOp`. -/
def box (a : B) : B := (dia aᶜ)ᶜ

/-- Definitional unfolding of `ModalOp.box`. -/
lemma box_def (a : B) : box a = (dia aᶜ)ᶜ := rfl

/-- De Morgan duality pushing complementation inward past `dia`. -/
@[simp, grind =]
lemma compl_dia (a : B) : (dia a)ᶜ = box aᶜ := by
  rw [box_def, compl_compl]

/-- De Morgan duality pushing complementation inward past `box`. -/
@[simp, grind =]
lemma compl_box (a : B) : (box a)ᶜ = dia aᶜ := by
  rw [box_def, compl_compl]

/-- De Morgan recovery of `box` as `(dia aᶜ)ᶜ`. -/
@[grind =]
lemma compl_dia_compl (a : B) : (dia aᶜ)ᶜ = box a := rfl

/-- De Morgan recovery of `dia` as `(box aᶜ)ᶜ`. -/
@[grind =]
lemma compl_box_compl (a : B) : (box aᶜ)ᶜ = dia a := by simp

end BooleanAlgebra

end ModalOp

/-- A modal de Vries algebra is a de Vries algebra `(B, ≺)` equipped with a possibility operator
`ModalOp.dia` satisfying $\Diamond \bot = \bot$ and de Vries additivity
($a_1 \prec b_1 \land a_2 \prec b_2 \implies \Diamond(a_1 \sqcup a_2) \prec \Diamond b_1 \sqcup
\Diamond b_2$). -/
class IsModalDeVriesAlgebra (B : Type*) [CompleteBooleanAlgebra B] [Subordination B]
    [ModalOp B] : Prop extends IsDeVriesAlgebra B where
  /-- Normality of possibility: $\Diamond \bot = \bot$. -/
  dia_bot : ModalOp.dia (⊥ : B) = ⊥
  /-- De Vries additivity of possibility with respect to subordination and binary joins. -/
  dia_sup_subord {a₁ a₂ b₁ b₂ : B} :
    Subordination.subord a₁ b₁ → Subordination.subord a₂ b₂ →
      Subordination.subord (ModalOp.dia (a₁ ⊔ a₂)) (ModalOp.dia b₁ ⊔ ModalOp.dia b₂)

/-- A modal subordination algebra is a subordination algebra `(B, ≺)` equipped with a normal
($\Diamond \bot = \bot$) and finitely additive ($\Diamond(a \sqcup b) = \Diamond a \sqcup
\Diamond b$) unary possibility modality `ModalOp.dia`. -/
class IsModalSubordinationAlgebra (B : Type*) [BooleanAlgebra B] [Subordination B]
    [ModalOp B] : Prop extends IsSubordinationAlgebra B where
  /-- Normality of possibility: $\Diamond \bot = \bot$. -/
  dia_bot : ModalOp.dia (⊥ : B) = ⊥
  /-- Finite additivity of possibility: $\Diamond(a \sqcup b) = \Diamond a \sqcup \Diamond b$. -/
  dia_sup (a b : B) : ModalOp.dia (a ⊔ b) = ModalOp.dia a ⊔ ModalOp.dia b

/-- A modal contact algebra is a modal subordination algebra whose underlying subordination
algebra is a contact algebra. -/
class IsModalContactAlgebra (B : Type*) [BooleanAlgebra B] [Subordination B]
    [ModalOp B] : Prop extends IsModalSubordinationAlgebra B, IsContactAlgebra B

/-- A modal compingent algebra is a modal subordination algebra whose underlying subordination
algebra is a compingent algebra. -/
class IsModalCompingentAlgebra (B : Type*) [BooleanAlgebra B] [Subordination B]
    [ModalOp B] : Prop extends IsModalContactAlgebra B, IsCompingentAlgebra B

/-- An additive modal de Vries algebra is a modal subordination algebra over a complete Boolean
algebra `B` whose underlying subordination structure is a de Vries algebra and whose possibility
operator preserves subordination ($a \prec b \implies \Diamond a \prec \Diamond b$). -/
class IsAdditiveModalDeVriesAlgebra (B : Type*) [CompleteBooleanAlgebra B] [Subordination B]
    [ModalOp B] : Prop extends IsModalCompingentAlgebra B, IsDeVriesAlgebra B where
  /-- Proximity preservation of possibility: $a \prec b \implies \Diamond a \prec \Diamond b$. -/
  dia_subord {a b : B} :
    Subordination.subord a b → Subordination.subord (ModalOp.dia a) (ModalOp.dia b)

/-- An upper continuous modal de Vries algebra is an additive modal de Vries algebra satisfying
$\Diamond a = \bigwedge \{\Diamond b \mid a \prec b\}$ for every $a \in B$. -/
class IsUpperContinuousModalDeVriesAlgebra (B : Type*) [CompleteBooleanAlgebra B]
    [Subordination B] [ModalOp B] : Prop extends IsAdditiveModalDeVriesAlgebra B where
  /-- Upper continuity of possibility:
  $\Diamond a = \bigwedge_{a \prec b} \Diamond b$. -/
  dia_eq_iInf (a : B) : ModalOp.dia a = ⨅ (b : B) (_ : Subordination.subord a b), ModalOp.dia b

namespace SubordinationAlgebra

export Subordination (subord)
export ModalOp (dia box)

/-! ### Subordination predicate, helper lemmas, and squigarrow bijection -/

/-- Standalone predicate stating that `prec : B → B → Prop` is a subordination relation on a
Boolean algebra `B`. -/
structure IsSubordination {B : Type*} [BooleanAlgebra B] (prec : B → B → Prop) : Prop where
  /-- Bottom is subordinated to bottom: $\bot \prec \bot$. -/
  bot_subord_bot : prec ⊥ ⊥
  /-- Top is subordinated to top: $\top \prec \top$. -/
  top_subord_top : prec ⊤ ⊤
  /-- Subordination distributes over binary meets on the right. -/
  subord_inf {a b c : B} : prec a b → prec a c → prec a (b ⊓ c)
  /-- Subordination distributes over binary joins on the left. -/
  sup_subord {a b c : B} : prec a c → prec b c → prec (a ⊔ b) c
  /-- Two-sided compatibility with the Boolean order. -/
  subord_of_le {a b c d : B} : a ≤ b → prec b c → c ≤ d → prec a d

/-- Characterization of `IsSubordination prec` via its five defining axioms. -/
@[grind =]
theorem isSubordination_iff {B : Type*} [BooleanAlgebra B] {prec : B → B → Prop} :
    IsSubordination prec ↔
      prec ⊥ ⊥ ∧ prec ⊤ ⊤ ∧
        (∀ {a b c : B}, prec a b → prec a c → prec a (b ⊓ c)) ∧
        (∀ {a b c : B}, prec a c → prec b c → prec (a ⊔ b) c) ∧
        (∀ {a b c d : B}, a ≤ b → prec b c → c ≤ d → prec a d) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- `Subordination.subord` satisfies `IsSubordination` iff `IsSubordinationAlgebra B` holds. -/
@[simp, grind =]
theorem isSubordination_subord_iff (B : Type*) [BooleanAlgebra B] [Subordination B] :
    IsSubordination (subord (B := B)) ↔ IsSubordinationAlgebra B :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- Two-valued indicator characterization for any subordination `prec`: the conditional
`if prec a b then ⊤ else ⊥` equals `⊤` iff `prec a b` holds, unconditionally on any Boolean
algebra `B` (including subsingletons). -/
theorem ite_top_bot_eq_top_iff {B : Type*} [BooleanAlgebra B] {prec : B → B → Prop}
    (hp : IsSubordination prec) (a b : B) (d : Decidable (prec a b)) :
    @ite B (prec a b) d ⊤ ⊥ = ⊤ ↔ prec a b := by
  cases d with
  | isTrue h => exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  | isFalse h =>
    refine ⟨fun hbot ↦ ?_, fun hpab ↦ absurd hpab h⟩
    have hbot' : (⊥ : B) = ⊤ := hbot
    exact hp.subord_of_le (le_top.trans_eq hbot'.symm) hp.bot_subord_bot bot_le

/-- Canonical bijection between subordination relations on a Boolean algebra `B` and `{⊥, ⊤}`-valued
squigarrow operations `SquigArrow B`. -/
noncomputable def equivSquigArrow (B : Type*) [BooleanAlgebra B] :
    {prec : B → B → Prop // IsSubordination prec} ≃ SquigArrow B where
  toFun p :=
    { squig := fun a b ↦ @ite B (p.1 a b) (Classical.propDecidable _) ⊤ ⊥
      mem_bot_top := fun a b ↦ by
        cases Classical.propDecidable (p.1 a b) with
        | isTrue _ => exact Or.inr rfl
        | isFalse _ => exact Or.inl rfl
      bot_squig_bot :=
        (ite_top_bot_eq_top_iff p.2 ⊥ ⊥ _).mpr p.2.bot_subord_bot
      top_squig_top :=
        (ite_top_bot_eq_top_iff p.2 ⊤ ⊤ _).mpr p.2.top_subord_top
      squig_inf := fun hab hac ↦
        (ite_top_bot_eq_top_iff p.2 _ _ _).mpr <|
          p.2.subord_inf ((ite_top_bot_eq_top_iff p.2 _ _ _).mp hab)
            ((ite_top_bot_eq_top_iff p.2 _ _ _).mp hac)
      sup_squig := fun hac hbc ↦
        (ite_top_bot_eq_top_iff p.2 _ _ _).mpr <|
          p.2.sup_subord ((ite_top_bot_eq_top_iff p.2 _ _ _).mp hac)
            ((ite_top_bot_eq_top_iff p.2 _ _ _).mp hbc)
      squig_of_le := fun hab hbc hcd ↦
        (ite_top_bot_eq_top_iff p.2 _ _ _).mpr <|
          p.2.subord_of_le hab ((ite_top_bot_eq_top_iff p.2 _ _ _).mp hbc) hcd }
  invFun s :=
    ⟨fun a b ↦ s.squig a b = ⊤,
      { bot_subord_bot := s.bot_squig_bot
        top_subord_top := s.top_squig_top
        subord_inf := s.squig_inf
        sup_subord := s.sup_squig
        subord_of_le := s.squig_of_le }⟩
  left_inv p := by
    ext a b
    exact ite_top_bot_eq_top_iff p.2 a b _
  right_inv s := by
    ext a b
    rcases s.mem_bot_top a b with h | h <;>
      cases Classical.propDecidable (s.squig a b = ⊤) <;> simp_all

/-- Forward evaluation of `equivSquigArrow` at `⊤` recovers the subordination relation. -/
@[simp, grind =]
theorem equivSquigArrow_apply_eq_top_iff {B : Type*} [BooleanAlgebra B]
    (p : {prec : B → B → Prop // IsSubordination prec}) (a b : B) :
    (equivSquigArrow B p).squig a b = ⊤ ↔ p.1 a b :=
  ite_top_bot_eq_top_iff p.2 a b _

/-- Pointwise conditional formula for `(equivSquigArrow B p).squig`. -/
theorem equivSquigArrow_apply_squig {B : Type*} [BooleanAlgebra B]
    (p : {prec : B → B → Prop // IsSubordination prec}) (a b : B) :
    (equivSquigArrow B p).squig a b =
      @ite B (p.1 a b) (Classical.propDecidable _) ⊤ ⊥ := rfl

/-- Inverse evaluation of `equivSquigArrow` tests whether `s.squig a b = ⊤`. -/
@[simp, grind =]
theorem equivSquigArrow_symm_apply {B : Type*} [BooleanAlgebra B]
    (s : SquigArrow B) (a b : B) :
    ((equivSquigArrow B).symm s).1 a b ↔ s.squig a b = ⊤ := Iff.rfl

section SubordinationBasic

variable {B : Type*} [BooleanAlgebra B] [Subordination B] [IsSubordinationAlgebra B]

/-- In any subordination algebra, `⊥` is subordinated to every element: $\bot \prec a$. -/
@[simp]
theorem bot_subord (a : B) : subord ⊥ a :=
  IsSubordinationAlgebra.subord_of_le le_rfl IsSubordinationAlgebra.bot_subord_bot bot_le

/-- In any subordination algebra, every element is subordinated to `⊤`: $a \prec \top$. -/
@[simp]
theorem subord_top (a : B) : subord a ⊤ :=
  IsSubordinationAlgebra.subord_of_le le_top IsSubordinationAlgebra.top_subord_top le_rfl

/-- Right upward monotonicity of subordination: $a \prec b \le c \implies a \prec c$. -/
theorem subord_mono_right {a b c : B} (hab : subord a b) (hbc : b ≤ c) : subord a c :=
  IsSubordinationAlgebra.subord_of_le le_rfl hab hbc

/-- Left downward antitonicity of subordination: $a \le b \prec c \implies a \prec c$. -/
theorem subord_anti_left {a b c : B} (hab : a ≤ b) (hbc : subord b c) : subord a c :=
  IsSubordinationAlgebra.subord_of_le hab hbc le_rfl

/-- Subordination into a binary meet holds iff subordination holds into each factor. -/
@[simp, grind =]
theorem subord_inf_iff {a b c : B} : subord a (b ⊓ c) ↔ subord a b ∧ subord a c :=
  ⟨fun h ↦ ⟨subord_mono_right h inf_le_left, subord_mono_right h inf_le_right⟩,
    fun ⟨hb, hc⟩ ↦ IsSubordinationAlgebra.subord_inf hb hc⟩

/-- Subordination from a binary join holds iff subordination holds from each summand. -/
@[simp, grind =]
theorem sup_subord_iff {a b c : B} : subord (a ⊔ b) c ↔ subord a c ∧ subord b c :=
  ⟨fun h ↦ ⟨subord_anti_left le_sup_left h, subord_anti_left le_sup_right h⟩,
    fun ⟨ha, hb⟩ ↦ IsSubordinationAlgebra.sup_subord ha hb⟩

/-- For every `a : B`, the set `{b : B | subord a b}` is nonempty (witnessed by `⊤`). -/
theorem nonempty_setOf_subord (a : B) : {b : B | subord a b}.Nonempty :=
  ⟨⊤, subord_top a⟩

variable (B) in
/-- The bundled `SquigArrow B` associated with a subordination algebra `B`. -/
noncomputable def toSquigArrow : SquigArrow B :=
  equivSquigArrow B ⟨subord, (isSubordination_subord_iff B).mpr ‹_›⟩

/-- `(toSquigArrow B).squig a b = ⊤` iff `subord a b`. -/
@[simp, grind =]
theorem toSquigArrow_squig_eq_top_iff {a b : B} :
    (toSquigArrow B).squig a b = ⊤ ↔ subord a b :=
  equivSquigArrow_apply_eq_top_iff _ a b

end SubordinationBasic

section ContactCompingentDeVries

variable {B : Type*} [BooleanAlgebra B] [Subordination B]

/-- Characterization of `IsContactAlgebra B` as a subordination algebra satisfying reflexivity
bound and complement contraposition. -/
@[grind =]
theorem isContactAlgebra_iff :
    IsContactAlgebra B ↔
      IsSubordinationAlgebra B ∧
        (∀ {a b : B}, subord a b → a ≤ b) ∧
        (∀ {a b : B}, subord a b → subord bᶜ aᶜ) :=
  ⟨fun h ↦ ⟨h.toIsSubordinationAlgebra, h.le_of_subord, h.compl_subord_compl⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ { toIsSubordinationAlgebra := h₁, le_of_subord := h₂,
                         compl_subord_compl := h₃ }⟩

/-- Characterization of `IsCompingentAlgebra B` as a contact algebra satisfying interpolation and
nonzero downward nontriviality. -/
@[grind =]
theorem isCompingentAlgebra_iff :
    IsCompingentAlgebra B ↔
      IsContactAlgebra B ∧
        (∀ {a b : B}, subord a b → ∃ c : B, subord a c ∧ subord c b) ∧
        (∀ {a : B}, a ≠ ⊥ → ∃ b ≠ ⊥, subord b a) :=
  ⟨fun h ↦ ⟨h.toIsContactAlgebra, h.exists_between_of_subord, h.exists_ne_bot_subord⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ { toIsContactAlgebra := h₁, exists_between_of_subord := h₂,
                         exists_ne_bot_subord := h₃ }⟩

section ContactLemmas

variable [IsContactAlgebra B]

/-- Complement contraposition equivalence $a^{\mathrm{c}} \prec b^{\mathrm{c}} \iff b \prec a$. -/
@[simp, grind =]
theorem compl_subord_compl_iff {a b : B} : subord aᶜ bᶜ ↔ subord b a :=
  ⟨fun h ↦ by simpa using IsContactAlgebra.compl_subord_compl h,
    IsContactAlgebra.compl_subord_compl⟩

/-- Symmetry of subordination into a complement:
$a \prec b^{\mathrm{c}} \iff b \prec a^{\mathrm{c}}$. -/
theorem subord_compl_iff {a b : B} : subord a bᶜ ↔ subord b aᶜ :=
  ⟨fun h ↦ by simpa using IsContactAlgebra.compl_subord_compl h,
    fun h ↦ by simpa using IsContactAlgebra.compl_subord_compl h⟩

/-- Symmetry of subordination from a complement:
$a^{\mathrm{c}} \prec b \iff b^{\mathrm{c}} \prec a$. -/
theorem compl_subord_iff {a b : B} : subord aᶜ b ↔ subord bᶜ a :=
  ⟨fun h ↦ by simpa using IsContactAlgebra.compl_subord_compl h,
    fun h ↦ by simpa using IsContactAlgebra.compl_subord_compl h⟩

/-- In a contact algebra, $a \prec \bot \iff a = \bot$. -/
@[simp, grind =]
theorem subord_bot_iff {a : B} : subord a ⊥ ↔ a = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp (IsContactAlgebra.le_of_subord h), by rintro rfl; exact bot_subord ⊥⟩

/-- In a contact algebra, $\top \prec a \iff a = \top$. -/
@[simp, grind =]
theorem top_subord_iff {a : B} : subord ⊤ a ↔ a = ⊤ :=
  ⟨fun h ↦ top_le_iff.mp (IsContactAlgebra.le_of_subord h), by rintro rfl; exact subord_top ⊤⟩

end ContactLemmas

section CompingentLemmas

variable [IsCompingentAlgebra B]

/-- Dual upward nontriviality in a compingent algebra: every $a \neq \top$ is subordinated to
some $c \neq \top$. -/
theorem exists_subord_ne_top {a : B} (ha : a ≠ ⊤) : ∃ c ≠ ⊤, subord a c := by
  have hac : aᶜ ≠ ⊥ := fun h ↦ ha (compl_inj_iff.mp (by simp [h]))
  obtain ⟨b, hb, hba⟩ := IsCompingentAlgebra.exists_ne_bot_subord hac
  refine ⟨bᶜ, fun h ↦ hb (compl_inj_iff.mp (by simp [h])), ?_⟩
  simpa using IsContactAlgebra.compl_subord_compl hba

/-- Order characterization via subordinated predecessors in any compingent algebra:
$a \le b \iff \forall c,\, c \prec a \to c \prec b$. -/
theorem le_iff_forall_subord_left {a b : B} :
    a ≤ b ↔ ∀ c : B, subord c a → subord c b := by
  refine ⟨fun hab c hca ↦ subord_mono_right hca hab, fun h ↦ ?_⟩
  by_contra hab
  have hne : a ⊓ bᶜ ≠ ⊥ := by
    intro heq
    apply hab
    calc
      a = a ⊓ (b ⊔ bᶜ) := by simp
      _ = (a ⊓ b) ⊔ (a ⊓ bᶜ) := inf_sup_left a b bᶜ
      _ = a ⊓ b := by simp [heq]
      _ ≤ b := inf_le_right
  obtain ⟨c, hc, hcab⟩ := IsCompingentAlgebra.exists_ne_bot_subord hne
  rw [subord_inf_iff] at hcab
  have hcbot : subord c (b ⊓ bᶜ) := IsSubordinationAlgebra.subord_inf (h c hcab.1) hcab.2
  rw [inf_compl_eq_bot, subord_bot_iff] at hcbot
  exact hc hcbot

/-- Dual order characterization via subordinated successors in any compingent algebra:
$a \le b \iff \forall c,\, b \prec c \to a \prec c$. -/
theorem le_iff_forall_subord_right {a b : B} :
    a ≤ b ↔ ∀ c : B, subord b c → subord a c := by
  rw [← compl_le_compl_iff_le, le_iff_forall_subord_left]
  refine ⟨fun h c hbc ↦ ?_, fun h c hbc ↦ ?_⟩
  · simpa using IsContactAlgebra.compl_subord_compl (h cᶜ (IsContactAlgebra.compl_subord_compl hbc))
  · have hbc' : subord b cᶜ := by simpa using IsContactAlgebra.compl_subord_compl hbc
    simpa using IsContactAlgebra.compl_subord_compl (h cᶜ hbc')

end CompingentLemmas

end ContactCompingentDeVries

section DeVriesLemmas

variable {B : Type*} [CompleteBooleanAlgebra B] [Subordination B] [IsDeVriesAlgebra B]

/-- In any de Vries algebra, every element equals the join of its subordinated predecessors:
$a = \bigsqcup_{b \prec a} b$. -/
theorem iSup_subord_eq (a : B) : (⨆ (b : B) (_ : subord b a), b) = a := by
  refine le_antisymm (iSup₂_le fun b hb ↦ IsContactAlgebra.le_of_subord hb) ?_
  rw [le_iff_forall_subord_left]
  intro c hca
  obtain ⟨d, hcd, hda⟩ := IsCompingentAlgebra.exists_between_of_subord hca
  exact subord_mono_right hcd (le_iSup₂ (f := fun (b : B) (_ : subord b a) ↦ b) d hda)

/-- In any de Vries algebra, every element equals the meet of its subordinated successors:
$a = \bigwedge_{a \prec b} b$. -/
theorem iInf_subord_eq (a : B) : (⨅ (b : B) (_ : subord a b), b) = a := by
  refine le_antisymm ?_ (le_iInf₂ fun b hb ↦ IsContactAlgebra.le_of_subord hb)
  rw [le_iff_forall_subord_right]
  intro c hac
  obtain ⟨d, had, hdc⟩ := IsCompingentAlgebra.exists_between_of_subord hac
  exact subord_anti_left (iInf₂_le (f := fun (b : B) (_ : subord a b) ↦ b) d had) hdc

end DeVriesLemmas

/-! ### Discrete de Vries subordination on complete Boolean algebras -/

namespace Discrete

/-- The discrete subordination `a ≤ b` on any preordered carrier `B` (activated as a scoped
instance via `open scoped SubordinationAlgebra.Discrete` to avoid global diamonds with
non-discrete subordinations). -/
scoped instance instSubordinationDiscrete {B : Type*} [LE B] : Subordination B where
  subord := (· ≤ ·)

@[scoped simp, grind =]
lemma subord_discrete_iff {B : Type*} [LE B] {a b : B} :
    subord a b ↔ a ≤ b := Iff.rfl

/-- Every Boolean algebra is a subordination algebra under the discrete subordination `a ≤ b`. -/
scoped instance instIsSubordinationAlgebraDiscrete (B : Type*) [BooleanAlgebra B] :
    IsSubordinationAlgebra B where
  bot_subord_bot := le_rfl
  top_subord_top := le_rfl
  subord_inf := le_inf
  sup_subord := sup_le
  subord_of_le h₁ h₂ h₃ := h₁.trans (h₂.trans h₃)

/-- Every Boolean algebra is a contact algebra under the discrete subordination `a ≤ b`. -/
scoped instance instIsContactAlgebraDiscrete (B : Type*) [BooleanAlgebra B] :
    IsContactAlgebra B where
  le_of_subord h := h
  compl_subord_compl := compl_le_compl

/-- Every Boolean algebra is a compingent algebra under the discrete subordination `a ≤ b`. -/
scoped instance instIsCompingentAlgebraDiscrete (B : Type*) [BooleanAlgebra B] :
    IsCompingentAlgebra B where
  exists_between_of_subord h := ⟨_, le_rfl, h⟩
  exists_ne_bot_subord ha := ⟨_, ha, le_rfl⟩

/-- Every complete Boolean algebra is a de Vries algebra under the discrete subordination
`a ≤ b`. -/
scoped instance instIsDeVriesAlgebraDiscrete (B : Type*) [CompleteBooleanAlgebra B] :
    IsDeVriesAlgebra B where

end Discrete

/-- Explicit constructor showing that every complete Boolean algebra carries the discrete
de Vries algebra structure `(· ≤ ·)`. -/
theorem isDeVriesAlgebra_discrete (B : Type*) [CompleteBooleanAlgebra B] :
    @IsDeVriesAlgebra B _ Discrete.instSubordinationDiscrete :=
  Discrete.instIsDeVriesAlgebraDiscrete B

/-! ### De Vries additivity, proximity preservation, and upper continuity -/

/-- De Vries additivity of a modal operator `ModalOp.dia` on `(B, ≺)` (in the formulation of
Bezhanishvili, Bezhanishvili, and Harding): $\Diamond \bot = \bot$ and
$a_1 \prec b_1 \land a_2 \prec b_2 \implies \Diamond(a_1 \sqcup a_2) \prec \Diamond b_1 \sqcup
\Diamond b_2$. -/
def IsDeVriesAdditive (B : Type*) [BooleanAlgebra B] [Subordination B] [ModalOp B] : Prop :=
  dia (⊥ : B) = ⊥ ∧
    ∀ a₁ a₂ b₁ b₂ : B, subord a₁ b₁ → subord a₂ b₂ →
      subord (dia (a₁ ⊔ a₂)) (dia b₁ ⊔ dia b₂)

/-- Definitional unfolding of `IsDeVriesAdditive`. -/
lemma isDeVriesAdditive_def (B : Type*) [BooleanAlgebra B] [Subordination B] [ModalOp B] :
    IsDeVriesAdditive B =
      (dia (⊥ : B) = ⊥ ∧
        ∀ a₁ a₂ b₁ b₂ : B, subord a₁ b₁ → subord a₂ b₂ →
          subord (dia (a₁ ⊔ a₂)) (dia b₁ ⊔ dia b₂)) := rfl

/-- Characterization of `IsModalDeVriesAlgebra B` via `IsDeVriesAlgebra B` and
`IsDeVriesAdditive B`. -/
@[grind =]
theorem isModalDeVriesAlgebra_iff (B : Type*) [CompleteBooleanAlgebra B] [Subordination B]
    [ModalOp B] :
    IsModalDeVriesAlgebra B ↔ IsDeVriesAlgebra B ∧ IsDeVriesAdditive B :=
  ⟨fun h ↦ ⟨h.toIsDeVriesAlgebra, h.dia_bot, fun _ _ _ _ ↦ h.dia_sup_subord⟩,
    fun ⟨h₁, hbot, hsup⟩ ↦
      { toIsDeVriesAlgebra := h₁, dia_bot := hbot, dia_sup_subord := hsup _ _ _ _ }⟩

/-- Proximity preservation of a modal operator `ModalOp.dia` with respect to subordination:
$a \prec b \implies \Diamond a \prec \Diamond b$ for all $a, b \in B$. -/
def IsProximityPreserving (B : Type*) [Subordination B] [ModalOp B] : Prop :=
  ∀ a b : B, subord a b → subord (dia a) (dia b)

/-- Definitional unfolding of `IsProximityPreserving`. -/
lemma isProximityPreserving_def (B : Type*) [Subordination B] [ModalOp B] :
    IsProximityPreserving B = ∀ a b : B, subord a b → subord (dia a) (dia b) := rfl

/-- Characterization of `IsProximityPreserving B`. -/
@[simp, grind =]
lemma isProximityPreserving_iff {B : Type*} [Subordination B] [ModalOp B] :
    IsProximityPreserving B ↔ ∀ a b : B, subord a b → subord (dia a) (dia b) := Iff.rfl

/-- In any modal de Vries algebra `(B, ≺, ⋄)`, the possibility operator `dia` preserves
subordination ($a \prec b \implies \Diamond a \prec \Diamond b$). -/
theorem dia_subord_dia {B : Type*} [CompleteBooleanAlgebra B] [Subordination B] [ModalOp B]
    [IsModalDeVriesAlgebra B] {a b : B} (hab : subord a b) :
    subord (dia a) (dia b) := by
  have h := IsModalDeVriesAlgebra.dia_sup_subord hab IsSubordinationAlgebra.bot_subord_bot
  rwa [sup_bot_eq, IsModalDeVriesAlgebra.dia_bot, sup_bot_eq] at h

/-- In any modal de Vries algebra `(B, ≺, ⋄)`, `dia` is proximity preserving. -/
theorem isProximityPreserving_of_isModalDeVriesAlgebra (B : Type*) [CompleteBooleanAlgebra B]
    [Subordination B] [ModalOp B] [IsModalDeVriesAlgebra B] :
    IsProximityPreserving B :=
  fun _ _ ↦ dia_subord_dia

/-- In any de Vries algebra `(B, ≺)`, if `dia` satisfies `dia ⊥ = ⊥`, preserves binary joins
(`dia (a ⊔ b) = dia a ⊔ dia b`), and is proximity preserving, then `dia` is de Vries additive. -/
theorem isDeVriesAdditive_of_dia_sup_of_isProximityPreserving {B : Type*}
    [CompleteBooleanAlgebra B] [Subordination B] [IsDeVriesAlgebra B] [ModalOp B]
    (hdia_bot : dia (⊥ : B) = ⊥)
    (hdia_sup : ∀ a b : B, dia (a ⊔ b) = dia a ⊔ dia b)
    (hprox : IsProximityPreserving B) :
    IsDeVriesAdditive B := by
  refine ⟨hdia_bot, fun a₁ a₂ b₁ b₂ ha hb ↦ ?_⟩
  rw [hdia_sup]
  exact IsSubordinationAlgebra.sup_subord
    (subord_mono_right (hprox a₁ b₁ ha) le_sup_left)
    (subord_mono_right (hprox a₂ b₂ hb) le_sup_right)

/-- Constructor upgrading a de Vries algebra equipped with a normal, finitely additive,
proximity-preserving possibility operator to a modal de Vries algebra. -/
theorem isModalDeVriesAlgebra_of_dia_sup_of_isProximityPreserving {B : Type*}
    [CompleteBooleanAlgebra B] [Subordination B] [IsDeVriesAlgebra B] [ModalOp B]
    (hdia_bot : dia (⊥ : B) = ⊥)
    (hdia_sup : ∀ a b : B, dia (a ⊔ b) = dia a ⊔ dia b)
    (hprox : IsProximityPreserving B) :
    IsModalDeVriesAlgebra B :=
  (isModalDeVriesAlgebra_iff B).mpr
    ⟨‹_›, isDeVriesAdditive_of_dia_sup_of_isProximityPreserving hdia_bot hdia_sup hprox⟩

/-- Upper continuity of `ModalOp.dia` on a complete Boolean algebra `(B, ≺)`:
$\Diamond a = \bigwedge_{a \prec b} \Diamond b$ for every $a \in B$. -/
def IsUpperContinuous (B : Type*) [CompleteBooleanAlgebra B] [Subordination B] [ModalOp B] :
    Prop :=
  ∀ a : B, dia a = ⨅ (b : B) (_ : subord a b), dia b

/-- Definitional unfolding of `IsUpperContinuous`. -/
lemma isUpperContinuous_def (B : Type*) [CompleteBooleanAlgebra B] [Subordination B]
    [ModalOp B] :
    IsUpperContinuous B = ∀ a : B, dia a = ⨅ (b : B) (_ : subord a b), dia b := rfl

/-- Equivalence of `IsUpperContinuous` with the set-infimum formulation
$\Diamond a = \inf \{y \in B \mid \exists b,\, a \prec b \land y = \Diamond b\}$. -/
theorem isUpperContinuous_iff_sInf {B : Type*} [CompleteBooleanAlgebra B] [Subordination B]
    [ModalOp B] :
    IsUpperContinuous B ↔ ∀ a : B, dia a = sInf {y : B | ∃ b : B, subord a b ∧ y = dia b} := by
  refine forall_congr' fun a ↦ ?_
  have hset : {y : B | ∃ b : B, subord a b ∧ y = dia b} = dia '' {b : B | subord a b} := by
    ext y
    simp [eq_comm]
  rw [hset, sInf_image]
  rfl

/-- Equivalence of `IsUpperContinuous` with `sInf (dia '' {b : B | subord a b})`. -/
theorem isUpperContinuous_iff_sInf_image {B : Type*} [CompleteBooleanAlgebra B] [Subordination B]
    [ModalOp B] :
    IsUpperContinuous B ↔ ∀ a : B, dia a = sInf (dia '' {b : B | subord a b}) := by
  refine forall_congr' fun a ↦ ?_
  rw [sInf_image]
  rfl

/-- In an upper continuous modal de Vries algebra `(B, ≺, ⋄)`, the possibility operator `dia` is
monotone (order-preserving). -/
theorem dia_mono_of_isUpperContinuous {B : Type*} [CompleteBooleanAlgebra B] [Subordination B]
    [ModalOp B] [IsModalDeVriesAlgebra B] (huc : IsUpperContinuous B) :
    Monotone (dia : B → B) := by
  intro a₁ a₂ hle
  rw [huc a₁, huc a₂]
  exact le_iInf₂ fun b hb ↦ iInf₂_le b (subord_anti_left hle hb)

/-- In an upper continuous modal de Vries algebra `(B, ≺, ⋄)`, the possibility operator `dia` is
finitely additive: $\Diamond(a_1 \sqcup a_2) = \Diamond a_1 \sqcup \Diamond a_2$. -/
theorem dia_sup_of_isUpperContinuous {B : Type*} [CompleteBooleanAlgebra B] [Subordination B]
    [ModalOp B] [IsModalDeVriesAlgebra B] (huc : IsUpperContinuous B) (a₁ a₂ : B) :
    dia (a₁ ⊔ a₂) = dia a₁ ⊔ dia a₂ := by
  have hmono := dia_mono_of_isUpperContinuous huc
  refine le_antisymm ?_ (sup_le (hmono le_sup_left) (hmono le_sup_right))
  conv_rhs => rw [huc a₁, huc a₂]
  rw [iInf₂_sup_eq]
  refine le_iInf₂ fun b₁ hb₁ ↦ ?_
  rw [sup_iInf₂_eq]
  exact le_iInf₂ fun b₂ hb₂ ↦
    IsContactAlgebra.le_of_subord (IsModalDeVriesAlgebra.dia_sup_subord hb₁ hb₂)

/-! ### Statement discrepancy predicates and compiling counterexamples -/

/-- The literal unedited wording of de Vries additivity printed in `arXiv:2206.05509v1`
(`dia ⊥ = ⊥` together with
$a_1 \prec a_2 \land b_1 \prec b_2 \implies \Diamond(a_1 \sqcup a_2) \prec
\Diamond(b_1 \sqcup b_2)$). -/
def IsLiteralPaperDeVriesAdditive (B : Type*) [BooleanAlgebra B] [Subordination B]
    [ModalOp B] : Prop :=
  dia (⊥ : B) = ⊥ ∧
    ∀ a₁ a₂ b₁ b₂ : B, subord a₁ a₂ → subord b₁ b₂ →
      subord (dia (a₁ ⊔ a₂)) (dia (b₁ ⊔ b₂))

/-- Definitional unfolding of `IsLiteralPaperDeVriesAdditive`. -/
lemma isLiteralPaperDeVriesAdditive_def (B : Type*) [BooleanAlgebra B] [Subordination B]
    [ModalOp B] :
    IsLiteralPaperDeVriesAdditive B =
      (dia (⊥ : B) = ⊥ ∧
        ∀ a₁ a₂ b₁ b₂ : B, subord a₁ a₂ → subord b₁ b₂ →
          subord (dia (a₁ ⊔ a₂)) (dia (b₁ ⊔ b₂))) := rfl

/-- In every contact algebra, `IsLiteralPaperDeVriesAdditive` collapses `dia` to the constant
bottom map `dia x = ⊥`. -/
theorem dia_eq_bot_of_isLiteralPaperDeVriesAdditive {B : Type*} [BooleanAlgebra B]
    [Subordination B] [IsContactAlgebra B] [ModalOp B]
    (h : IsLiteralPaperDeVriesAdditive B) (x : B) :
    dia x = ⊥ := by
  have hsub : subord (dia (⊥ ⊔ x)) (dia (⊥ ⊔ ⊥)) :=
    h.2 ⊥ x ⊥ ⊥ (bot_subord x) IsSubordinationAlgebra.bot_subord_bot
  rw [bot_sup_eq, bot_sup_eq, h.1] at hsub
  exact le_bot_iff.mp (IsContactAlgebra.le_of_subord hsub)

/-- Variant of de Vries additivity fixing the antecedent to $a_1 \prec b_1 \land a_2 \prec b_2$
while retaining the joined right-hand side $\Diamond(b_1 \sqcup b_2)$. -/
def IsRhsJoinedDeVriesAdditive (B : Type*) [BooleanAlgebra B] [Subordination B]
    [ModalOp B] : Prop :=
  dia (⊥ : B) = ⊥ ∧
    ∀ a₁ a₂ b₁ b₂ : B, subord a₁ b₁ → subord a₂ b₂ →
      subord (dia (a₁ ⊔ a₂)) (dia (b₁ ⊔ b₂))

/-- Definitional unfolding of `IsRhsJoinedDeVriesAdditive`. -/
lemma isRhsJoinedDeVriesAdditive_def (B : Type*) [BooleanAlgebra B] [Subordination B]
    [ModalOp B] :
    IsRhsJoinedDeVriesAdditive B =
      (dia (⊥ : B) = ⊥ ∧
        ∀ a₁ a₂ b₁ b₂ : B, subord a₁ b₁ → subord a₂ b₂ →
          subord (dia (a₁ ⊔ a₂)) (dia (b₁ ⊔ b₂))) := rfl

namespace Counterexamples

namespace IdModal

/-- Identity modal operator $\Diamond x = x$, scoped for counterexample construction. -/
scoped instance instModalOpId {B : Type*} : ModalOp B where
  dia := id

@[scoped simp, grind =]
lemma dia_id_apply {B : Type*} (x : B) : dia x = x := rfl

end IdModal

namespace TopDetectorModal

/-- Top-detecting modal operator on `Bool × Bool` sending `⊤` to `⊤` and all proper elements
to `⊥`. -/
scoped instance instModalOpTopDetector : ModalOp (Bool × Bool) where
  dia x := if x = ⊤ then ⊤ else ⊥

@[scoped simp, grind =]
lemma dia_topDetector_apply (x : Bool × Bool) :
    dia x = if x = ⊤ then ⊤ else ⊥ := rfl

end TopDetectorModal

namespace ConstTopModal

/-- Constant-top modal operator $\Diamond x = \top$ on `Bool`. -/
scoped instance instModalOpConstTopBool : ModalOp Bool where
  dia _ := ⊤

@[scoped simp, grind =]
lemma dia_constTop_apply (x : Bool) : dia x = ⊤ := rfl

end ConstTopModal

end Counterexamples

open scoped Discrete Counterexamples.IdModal in
/-- Counterexample on the de Vries algebra `Bool × Bool` (with discrete subordination `≤` and
`dia = id`): `dia ⊥ = ⊥`, `dia` is finitely additive, and `dia` is proximity preserving, yet
`¬ IsLiteralPaperDeVriesAdditive (Bool × Bool)`. -/
theorem boolProd_id_not_isLiteralPaperDeVriesAdditive :
    IsDeVriesAlgebra (Bool × Bool) ∧
      dia (⊥ : Bool × Bool) = ⊥ ∧
      (∀ a b : Bool × Bool, dia (a ⊔ b) = dia a ⊔ dia b) ∧
      IsProximityPreserving (Bool × Bool) ∧
      ¬ IsLiteralPaperDeVriesAdditive (Bool × Bool) := by
  refine ⟨inferInstance, rfl, fun _ _ ↦ rfl, fun _ _ h ↦ h, fun h ↦ ?_⟩
  have hbot := dia_eq_bot_of_isLiteralPaperDeVriesAdditive h (true, false)
  exact absurd hbot (by decide)

open scoped Counterexamples.TopDetectorModal in
private lemma monotone_dia_topDetector : Monotone (dia : Bool × Bool → Bool × Bool) := by
  intro x y hxy
  simp only [Counterexamples.TopDetectorModal.dia_topDetector_apply]
  split_ifs with hx hy
  · exact le_rfl
  · exact absurd (top_le_iff.mp (hx ▸ hxy)) hy
  · exact bot_le
  · exact bot_le

open scoped Discrete Counterexamples.TopDetectorModal in
/-- Counterexample on the de Vries algebra `Bool × Bool` (with discrete subordination `≤` and
`dia x = if x = ⊤ then ⊤ else ⊥`): both `IsRhsJoinedDeVriesAdditive (Bool × Bool)` and
`IsUpperContinuous (Bool × Bool)` hold, yet `dia ((true, false) ⊔ (false, true)) ≠
dia (true, false) ⊔ dia (false, true)`. -/
theorem boolProd_topDetector_not_dia_sup :
    IsDeVriesAlgebra (Bool × Bool) ∧
      IsRhsJoinedDeVriesAdditive (Bool × Bool) ∧
      IsUpperContinuous (Bool × Bool) ∧
      dia ((true, false) ⊔ (false, true)) ≠ dia (true, false) ⊔ dia (false, true) := by
  refine ⟨inferInstance, ⟨by decide, fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ ?_⟩, fun a ↦ ?_, by decide⟩
  · exact monotone_dia_topDetector (sup_le_sup h₁ h₂)
  · exact le_antisymm (le_iInf₂ fun b hab ↦ monotone_dia_topDetector hab) (iInf₂_le a le_rfl)

open scoped Discrete Counterexamples.ConstTopModal in
/-- Counterexample on the de Vries algebra `Bool` (with discrete subordination `≤` and
`dia _ = ⊤`): `dia` distributes over binary joins and is proximity preserving, yet `dia ⊥ ≠ ⊥`
(so `¬ IsDeVriesAdditive Bool`). -/
theorem bool_constTop_not_dia_bot :
    IsDeVriesAlgebra Bool ∧
      (∀ a b : Bool, dia (a ⊔ b) = dia a ⊔ dia b) ∧
      IsProximityPreserving Bool ∧
      dia (⊥ : Bool) ≠ ⊥ ∧
      ¬ IsDeVriesAdditive Bool :=
  ⟨inferInstance, fun _ _ ↦ by simp, fun _ _ _ ↦ le_rfl, by decide, fun h ↦ by simpa using h.1⟩

/-! ### Modal subordination algebras, normal modal bridge, and subclass equivalences -/

section ModalSubordination

variable {B : Type*} [BooleanAlgebra B] [Subordination B] [ModalOp B]

/-- Characterization of `IsModalSubordinationAlgebra B`. -/
@[grind =]
theorem isModalSubordinationAlgebra_iff :
    IsModalSubordinationAlgebra B ↔
      IsSubordinationAlgebra B ∧ dia (⊥ : B) = ⊥ ∧ ∀ a b : B, dia (a ⊔ b) = dia a ⊔ dia b :=
  ⟨fun h ↦ ⟨h.toIsSubordinationAlgebra, h.dia_bot, h.dia_sup⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ { toIsSubordinationAlgebra := h₁, dia_bot := h₂, dia_sup := h₃ }⟩

/-- Characterization of `IsModalContactAlgebra B`. -/
@[grind =]
theorem isModalContactAlgebra_iff :
    IsModalContactAlgebra B ↔ IsModalSubordinationAlgebra B ∧ IsContactAlgebra B :=
  ⟨fun h ↦ ⟨h.toIsModalSubordinationAlgebra, h.toIsContactAlgebra⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsModalSubordinationAlgebra := h₁, le_of_subord := h₂.le_of_subord,
                     compl_subord_compl := h₂.compl_subord_compl }⟩

/-- Characterization of `IsModalCompingentAlgebra B`. -/
@[grind =]
theorem isModalCompingentAlgebra_iff :
    IsModalCompingentAlgebra B ↔ IsModalSubordinationAlgebra B ∧ IsCompingentAlgebra B :=
  ⟨fun h ↦ ⟨h.toIsModalSubordinationAlgebra, h.toIsCompingentAlgebra⟩,
    fun ⟨h₁, h₂⟩ ↦
      { toIsModalContactAlgebra := (isModalContactAlgebra_iff).mpr ⟨h₁, h₂.toIsContactAlgebra⟩
        exists_between_of_subord := h₂.exists_between_of_subord
        exists_ne_bot_subord := h₂.exists_ne_bot_subord }⟩

section Basic

variable [IsModalSubordinationAlgebra B]

attribute [simp, grind =] IsModalSubordinationAlgebra.dia_bot IsModalSubordinationAlgebra.dia_sup

/-- In any modal subordination algebra, the possibility operator `dia` is monotone. -/
theorem dia_mono : Monotone (dia : B → B) := by
  intro a b hab
  have h : dia a ⊔ dia b = dia b := by
    rw [← IsModalSubordinationAlgebra.dia_sup, sup_eq_right.mpr hab]
  exact sup_eq_right.mp h

/-- Congruence monotonicity lemma for `dia`. -/
@[gcongr]
lemma dia_le_dia {a b : B} (h : a ≤ b) : dia a ≤ dia b := dia_mono h

/-- Submultiplicativity of `dia` on binary meets: $\Diamond(a \sqcap b) \le \Diamond a \sqcap
\Diamond b$. -/
lemma dia_inf_le (a b : B) : dia (a ⊓ b) ≤ dia a ⊓ dia b :=
  le_inf (dia_mono inf_le_left) (dia_mono inf_le_right)

/-- In any modal subordination algebra, the dual necessity operator preserves `⊤`:
$\Box \top = \top$. -/
@[simp, grind =]
theorem box_top : box (⊤ : B) = ⊤ := by
  rw [ModalOp.box_def, compl_top, IsModalSubordinationAlgebra.dia_bot, compl_bot]

/-- In any modal subordination algebra, the dual necessity operator distributes over binary meets:
$\Box(a \sqcap b) = \Box a \sqcap \Box b$. -/
@[simp, grind =]
theorem box_inf (a b : B) : box (a ⊓ b) = box a ⊓ box b := by
  rw [ModalOp.box_def, compl_inf, IsModalSubordinationAlgebra.dia_sup, compl_sup,
    ← ModalOp.box_def, ← ModalOp.box_def]

/-- In any modal subordination algebra, the dual necessity operator `box` is monotone. -/
theorem box_mono : Monotone (box : B → B) := by
  intro a b hab
  rw [ModalOp.box_def, ModalOp.box_def, compl_le_compl_iff_le]
  exact dia_mono (compl_le_compl hab)

/-- Congruence monotonicity lemma for `box`. -/
@[gcongr]
lemma box_le_box {a b : B} (h : a ≤ b) : box a ≤ box b := box_mono h

/-- Superadditivity of `box` on binary joins: $\Box a \sqcup \Box b \le \Box(a \sqcup b)$. -/
lemma le_box_sup (a b : B) : box a ⊔ box b ≤ box (a ⊔ b) :=
  sup_le (box_mono le_sup_left) (box_mono le_sup_right)

variable (B) in
/-- Underlying normal `ModalAlgebra` structure on a modal subordination algebra `B`, with
necessity given by `ModalOp.box`. -/
@[instance_reducible]
def toModalAlgebra : ModalAlgebra B where
  box := box
  box_top := box_top
  box_inf := box_inf

/-- Necessity in `toModalAlgebra B` agrees with `ModalOp.box`. -/
@[simp, grind =]
lemma toModalAlgebra_box (a : B) :
    @ModalAlgebra.box B (toModalAlgebra B) a = box a := rfl

/-- Possibility in `toModalAlgebra B` agrees with `ModalOp.dia`. -/
@[simp, grind =]
lemma toModalAlgebra_diamond (a : B) :
    @ModalAlgebra.diamond B (toModalAlgebra B) a = dia a := by
  change (box aᶜ)ᶜ = dia a
  simp

end Basic

end ModalSubordination

section ModalDeVriesHierarchy

variable {B : Type*} [CompleteBooleanAlgebra B] [Subordination B] [ModalOp B]

/-- Every additive modal de Vries algebra is a modal de Vries algebra. -/
instance instIsModalDeVriesAlgebraOfAdditive [IsAdditiveModalDeVriesAlgebra B] :
    IsModalDeVriesAlgebra B :=
  isModalDeVriesAlgebra_of_dia_sup_of_isProximityPreserving
    IsModalSubordinationAlgebra.dia_bot
    IsModalSubordinationAlgebra.dia_sup
    (fun _ _ ↦ IsAdditiveModalDeVriesAlgebra.dia_subord)

/-- Characterization of `IsAdditiveModalDeVriesAlgebra B`. -/
@[grind =]
theorem isAdditiveModalDeVriesAlgebra_iff :
    IsAdditiveModalDeVriesAlgebra B ↔
      IsModalSubordinationAlgebra B ∧ IsDeVriesAlgebra B ∧ IsProximityPreserving B :=
  ⟨fun h ↦ ⟨h.toIsModalSubordinationAlgebra, h.toIsDeVriesAlgebra, fun _ _ ↦ h.dia_subord⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦
      { toIsModalCompingentAlgebra :=
          isModalCompingentAlgebra_iff.mpr ⟨h₁, h₂.toIsCompingentAlgebra⟩
        dia_subord := h₃ _ _ }⟩

/-- Characterization of `IsUpperContinuousModalDeVriesAlgebra B`. -/
@[grind =]
theorem isUpperContinuousModalDeVriesAlgebra_iff :
    IsUpperContinuousModalDeVriesAlgebra B ↔
      IsAdditiveModalDeVriesAlgebra B ∧ IsUpperContinuous B :=
  ⟨fun h ↦ ⟨h.toIsAdditiveModalDeVriesAlgebra, h.dia_eq_iInf⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsAdditiveModalDeVriesAlgebra := h₁, dia_eq_iInf := h₂ }⟩

/-- Equivalence identifying upper continuous modal de Vries algebras defined as additive modal
de Vries algebras with `IsUpperContinuous` and modal de Vries algebras satisfying
`IsUpperContinuous`. -/
theorem isUpperContinuousModalDeVriesAlgebra_iff_modalDeVries :
    IsUpperContinuousModalDeVriesAlgebra B ↔
      IsModalDeVriesAlgebra B ∧ IsUpperContinuous B := by
  refine ⟨fun h ↦ ⟨inferInstance, h.dia_eq_iInf⟩, fun ⟨hmdv, huc⟩ ↦ ?_⟩
  have hmsa : IsModalSubordinationAlgebra B :=
    { dia_bot := hmdv.dia_bot
      dia_sup := dia_sup_of_isUpperContinuous huc }
  have hadd : IsAdditiveModalDeVriesAlgebra B :=
    isAdditiveModalDeVriesAlgebra_iff.mpr
      ⟨hmsa, hmdv.toIsDeVriesAlgebra, isProximityPreserving_of_isModalDeVriesAlgebra B⟩
  exact isUpperContinuousModalDeVriesAlgebra_iff.mpr ⟨hadd, huc⟩

end ModalDeVriesHierarchy

/-! ### Subordination upsets and induced order filters -/

section SubordUpset

/-- The subordination upset $\twoheaduparrow S = \{b \in B \mid \exists s \in S,\, s \prec b\}$
of a subset `S : Set B` with respect to `Subordination.subord`. -/
def subordUpset {B : Type*} [Subordination B] (S : Set B) : Set B :=
  {b : B | ∃ s ∈ S, Subordination.subord s b}

/-- Definitional unfolding of `subordUpset`. -/
lemma subordUpset_def {B : Type*} [Subordination B] (S : Set B) :
    subordUpset S = {b : B | ∃ s ∈ S, Subordination.subord s b} := rfl

/-- Membership characterization for `subordUpset S`. -/
@[simp, grind =]
lemma mem_subordUpset_iff {B : Type*} [Subordination B] {S : Set B} {b : B} :
    b ∈ subordUpset S ↔ ∃ s ∈ S, Subordination.subord s b := Iff.rfl

/-- The subordination upset of `∅` is `∅`. -/
@[simp, grind =]
lemma subordUpset_empty {B : Type*} [Subordination B] :
    subordUpset (∅ : Set B) = ∅ := by
  ext b
  simp

/-- The subordination upset of `{a}` is `{b | subord a b}`. -/
@[simp, grind =]
lemma subordUpset_singleton {B : Type*} [Subordination B] (a : B) :
    subordUpset ({a} : Set B) = {b : B | Subordination.subord a b} := by
  ext b
  simp

/-- `subordUpset` is monotone with respect to set inclusion. -/
theorem subordUpset_mono {B : Type*} [Subordination B] :
    Monotone (subordUpset (B := B)) :=
  fun _ _ hST _ ⟨s, hs, hsb⟩ ↦ ⟨s, hST hs, hsb⟩

/-- Congruence monotonicity lemma for `subordUpset`. -/
@[gcongr]
lemma subordUpset_subset_subordUpset {B : Type*} [Subordination B] {S T : Set B} (h : S ⊆ T) :
    subordUpset S ⊆ subordUpset T := subordUpset_mono h

/-- `subordUpset` distributes over binary set unions. -/
@[simp, grind =]
lemma subordUpset_union {B : Type*} [Subordination B] (S T : Set B) :
    subordUpset (S ∪ T) = subordUpset S ∪ subordUpset T := by
  ext b
  simp only [mem_subordUpset_iff, Set.mem_union]
  aesop

section SubordinationAlgebraUpset

variable {B : Type*} [BooleanAlgebra B] [Subordination B] [IsSubordinationAlgebra B]

/-- In any subordination algebra, `subordUpset S` is an upper set with respect to `≤`. -/
theorem isUpperSet_subordUpset (S : Set B) : IsUpperSet (subordUpset S) :=
  fun _ _ hbc ⟨s, hs, hsb⟩ ↦ ⟨s, hs, subord_mono_right hsb hbc⟩

/-- If `S` is nonempty, `⊤ ∈ subordUpset S`. -/
theorem top_mem_subordUpset_of_nonempty {S : Set B} (hS : S.Nonempty) :
    ⊤ ∈ subordUpset S :=
  let ⟨s, hs⟩ := hS
  ⟨s, hs, subord_top s⟩

/-- The subordination upset of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem subordUpset_univ : subordUpset (Set.univ : Set B) = Set.univ := by
  ext b
  simp only [mem_subordUpset_iff, Set.mem_univ, true_and, iff_true]
  exact ⟨⊥, bot_subord b⟩

/-- In any subordination algebra, the subordination upset of an order filter predicate
`Order.IsPFilter S` is again an order filter predicate. -/
theorem isPFilter_subordUpset {S : Set B} (hS : Order.IsPFilter S) :
    Order.IsPFilter (subordUpset S) := by
  let F : Order.PFilter B := hS.toPFilter
  have hFS : (F : Set B) = S := rfl
  refine Order.IsPFilter.of_def ⟨⊤, top_mem_subordUpset_of_nonempty (hFS ▸ F.nonempty)⟩ ?_
    (fun hxy hx ↦ isUpperSet_subordUpset S hxy hx)
  rintro b ⟨s₁, hs₁, hsb⟩ c ⟨s₂, hs₂, hsc⟩
  obtain ⟨s, hs, hs₁', hs₂'⟩ := F.directed s₁ hs₁ s₂ hs₂
  exact ⟨b ⊓ c, ⟨s, hs, IsSubordinationAlgebra.subord_inf
    (subord_anti_left hs₁' hsb) (subord_anti_left hs₂' hsc)⟩, inf_le_left, inf_le_right⟩

/-- Bundled order filter $\twoheaduparrow F$ on a subordination algebra `B` induced by an order
filter `F : Order.PFilter B`. -/
def subordPFilter (F : Order.PFilter B) : Order.PFilter B :=
  (isPFilter_subordUpset F.isPFilter).toPFilter

/-- Underlying set of `subordPFilter F` equals `subordUpset (F : Set B)`. -/
@[simp, grind =]
lemma coe_subordPFilter (F : Order.PFilter B) :
    (subordPFilter F : Set B) = subordUpset (F : Set B) := rfl

/-- Membership characterization for `subordPFilter F`. -/
@[simp, grind =]
lemma mem_subordPFilter_iff {F : Order.PFilter B} {b : B} :
    b ∈ subordPFilter F ↔ ∃ s ∈ F, subord s b := Iff.rfl

/-- `subordPFilter` is monotone with respect to filter inclusion. -/
theorem subordPFilter_mono : Monotone (subordPFilter (B := B)) :=
  fun _ _ hFG _ hb ↦ subordUpset_mono hFG hb

end SubordinationAlgebraUpset

section ContactAlgebraUpset

variable {B : Type*} [BooleanAlgebra B] [Subordination B] [IsContactAlgebra B]

/-- In a contact algebra, the subordination upset of any upper set `S` is contained in `S`. -/
theorem subordUpset_subset_of_isUpperSet {S : Set B} (hS : IsUpperSet S) :
    subordUpset S ⊆ S :=
  fun _ ⟨_, hs, hsb⟩ ↦ hS (IsContactAlgebra.le_of_subord hsb) hs

/-- In a contact algebra, `subordPFilter F ≤ F` for every order filter `F`. -/
theorem subordPFilter_le (F : Order.PFilter B) : subordPFilter F ≤ F :=
  subordUpset_subset_of_isUpperSet (fun _ _ hxy hx ↦ F.mem_of_le hxy hx)

/-- In a contact algebra, if `F` is a prime order filter, then `⊥ ∉ subordPFilter F`. -/
theorem bot_notMem_subordPFilter (F : Order.PFilter B) [F.IsPrime] :
    ⊥ ∉ subordPFilter F :=
  fun hbot ↦ Order.PFilter.bot_notMem F (subordPFilter_le F hbot)

end ContactAlgebraUpset

end SubordUpset

/-! ### Concrete non-degenerate witnesses on `Bool × Bool` -/

namespace Examples

namespace UpperModal

/-- Non-identity, non-self-dual normal additive modality on `Bool × Bool` defined by
$\Diamond(x_1, x_2) = (x_1 \lor x_2, x_2)$, corresponding to the Kripke relation
$\{(1, 1), (1, 2), (2, 2)\}$. -/
scoped instance instModalOpUpperBoolProd : ModalOp (Bool × Bool) where
  dia x := (x.1 || x.2, x.2)

@[scoped simp, grind =]
lemma dia_upper_apply (x : Bool × Bool) : dia x = (x.1 || x.2, x.2) := rfl

end UpperModal

namespace CoarseContact

/-- Minimum (coarse) contact subordination $a \prec b \iff a = \bot \lor b = \top$ on
`Bool × Bool`, strictly coarser than the discrete order `≤`. -/
scoped instance instSubordinationCoarseBoolProd : Subordination (Bool × Bool) where
  subord a b := a = ⊥ ∨ b = ⊤

@[scoped simp, grind =]
lemma subord_coarse_iff {a b : Bool × Bool} :
    subord a b ↔ a = ⊥ ∨ b = ⊤ := Iff.rfl

/-- `Bool × Bool` with the coarse subordination `a = ⊥ ∨ b = ⊤` is a contact algebra. -/
scoped instance instIsContactAlgebraCoarseBoolProd : IsContactAlgebra (Bool × Bool) where
  bot_subord_bot := Or.inl rfl
  top_subord_top := Or.inr rfl
  subord_inf := by
    rintro a b c (ha | hb) (ha' | hc) <;> simp_all
  sup_subord := by
    rintro a b c (ha | hc) (hb | hc') <;> simp_all
  subord_of_le := by
    rintro a b c d hab (rfl | rfl) hcd
    · exact Or.inl (le_bot_iff.mp hab)
    · exact Or.inr (top_le_iff.mp hcd)
  le_of_subord := by
    rintro a b (rfl | rfl)
    · exact bot_le
    · exact le_top
  compl_subord_compl := by
    rintro a b (rfl | rfl) <;> simp

end CoarseContact

namespace ShiftSubord

/-- Non-contact subordination $a \prec b \iff (a_1 = \mathrm{true} \to b_2 = \mathrm{true})$ on
`Bool × Bool`. -/
scoped instance instSubordinationShiftBoolProd : Subordination (Bool × Bool) where
  subord a b := a.1 = true → b.2 = true

@[scoped simp, grind =]
lemma subord_shift_iff {a b : Bool × Bool} :
    subord a b ↔ (a.1 = true → b.2 = true) := Iff.rfl

/-- `Bool × Bool` with `subord a b ↔ (a.1 = true → b.2 = true)` is a subordination algebra. -/
scoped instance instIsSubordinationAlgebraShiftBoolProd :
    IsSubordinationAlgebra (Bool × Bool) where
  bot_subord_bot h := Bool.noConfusion h
  top_subord_top _ := rfl
  subord_inf hb hc ha := Bool.and_eq_true_iff.mpr ⟨hb ha, hc ha⟩
  sup_subord ha hb h := by
    rcases Bool.or_eq_true_iff.mp h with h₁ | h₂
    · exact ha h₁
    · exact hb h₂
  subord_of_le {a b c d} hab hbc hcd ha := by
    have hb : b.1 = true := by
      have h1 : a.1 ≤ b.1 := hab.1
      rw [ha] at h1
      cases hb1 : b.1
      · rw [hb1] at h1
        exact absurd h1 (by decide)
      · rfl
    have h2 : c.2 ≤ d.2 := hcd.2
    rw [hbc hb] at h2
    cases hd2 : d.2
    · rw [hd2] at h2
      exact absurd h2 (by decide)
    · rfl

end ShiftSubord

end Examples

open scoped Examples.CoarseContact Examples.UpperModal in
/-- `Bool × Bool` with coarse subordination `a = ⊥ ∨ b = ⊤` and upper-triangular modality
`dia (x₁, x₂) = (x₁ || x₂, x₂)` is a proximity-preserving modal contact algebra with
non-identity subordination and non-identity modality, and is not a compingent algebra. -/
theorem boolProd_coarseContact_upperModal_witness :
    IsModalContactAlgebra (Bool × Bool) ∧
      IsProximityPreserving (Bool × Bool) ∧
      (subord (B := Bool × Bool) ≠ (· ≤ ·)) ∧
      (dia (B := Bool × Bool) ≠ id) ∧
      ¬ IsCompingentAlgebra (Bool × Bool) := by
  have hmsa : IsModalSubordinationAlgebra (Bool × Bool) :=
    { dia_bot := rfl
      dia_sup := fun a b ↦ by
        ext <;> simp [Bool.or_left_comm, Bool.or_assoc] }
  refine ⟨isModalContactAlgebra_iff.mpr ⟨hmsa, inferInstance⟩, ?_, ?_, ?_, ?_⟩
  · rintro a b (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    have htf : subord ((true, false) : Bool × Bool) (true, false) := h ▸ le_rfl
    rw [Examples.CoarseContact.subord_coarse_iff] at htf
    exact absurd htf (by decide)
  · intro h
    have hft := congrFun h (false, true)
    simp at hft
  · intro hcomp
    obtain ⟨b, hbne, hbsub⟩ :=
      @IsCompingentAlgebra.exists_ne_bot_subord (Bool × Bool) _ _ hcomp (true, false) (by decide)
    rcases hbsub with rfl | htop
    · exact hbne rfl
    · exact absurd htop (by decide)

open scoped Examples.ShiftSubord Examples.UpperModal in
/-- `Bool × Bool` with shift subordination `a.1 = true → b.2 = true` and modality
`dia (x₁, x₂) = (x₁ || x₂, x₂)` is a modal subordination algebra that is not a contact algebra. -/
theorem boolProd_shiftSubord_upperModal_witness :
    IsModalSubordinationAlgebra (Bool × Bool) ∧
      (subord (B := Bool × Bool) ≠ (· ≤ ·)) ∧
      (dia (B := Bool × Bool) ≠ id) ∧
      ¬ IsContactAlgebra (Bool × Bool) := by
  refine ⟨{ dia_bot := rfl
            dia_sup := fun a b ↦ by ext <;> simp [Bool.or_left_comm, Bool.or_assoc] },
    ?_, ?_, ?_⟩
  · intro h
    have hft : subord ((false, true) : Bool × Bool) (false, false) :=
      fun hfalse ↦ Bool.noConfusion hfalse
    rw [h] at hft
    exact absurd hft (by decide)
  · intro h
    have hft := congrFun h (false, true)
    simp at hft
  · intro hcont
    have hle : ((false, true) : Bool × Bool) ≤ (false, false) :=
      @IsContactAlgebra.le_of_subord (Bool × Bool) _ _ hcont _ _
        (fun hfalse ↦ Bool.noConfusion hfalse)
    exact absurd hle (by decide)

open scoped Discrete Examples.UpperModal in
/-- `Bool × Bool` with discrete subordination `≤` and non-identity modality
`dia (x₁, x₂) = (x₁ || x₂, x₂)` is an upper continuous modal de Vries algebra. -/
theorem boolProd_discrete_upperModal_isUpperContinuousModalDeVriesAlgebra :
    IsUpperContinuousModalDeVriesAlgebra (Bool × Bool) ∧
      (dia (B := Bool × Bool) ≠ id) ∧
      (dia (B := Bool × Bool) ≠ box) := by
  have hmsa : IsModalSubordinationAlgebra (Bool × Bool) :=
    { dia_bot := rfl
      dia_sup := fun a b ↦ by ext <;> simp [Bool.or_left_comm, Bool.or_assoc] }
  have hprox : IsProximityPreserving (Bool × Bool) :=
    fun a b hab ↦ @dia_mono (Bool × Bool) _ _ _ hmsa a b hab
  have hadd : IsAdditiveModalDeVriesAlgebra (Bool × Bool) :=
    isAdditiveModalDeVriesAlgebra_iff.mpr ⟨hmsa, inferInstance, hprox⟩
  have huc : IsUpperContinuous (Bool × Bool) := fun a ↦
    le_antisymm
      (le_iInf₂ fun b hab ↦ @dia_mono (Bool × Bool) _ _ _ hmsa a b hab)
      (iInf₂_le a le_rfl)
  refine ⟨isUpperContinuousModalDeVriesAlgebra_iff.mpr ⟨hadd, huc⟩, ?_, ?_⟩
  · intro h
    have hft := congrFun h (false, true)
    simp at hft
  · intro h
    have htf := congrFun h (true, false)
    simp only [Examples.UpperModal.dia_upper_apply, ModalOp.box_def] at htf
    exact absurd htf (by decide)

end SubordinationAlgebra

end Papers.arxiv_2206_05509
