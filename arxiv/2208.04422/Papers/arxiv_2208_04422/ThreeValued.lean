module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophia Knight, Pavel Naumov, Qi Shi,
   Vigasan Suntharraj, "Truth Set Algebra: A New Way to Prove Undefinability", arXiv:2208.04422
   (v1), https://arxiv.org/abs/2208.04422. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.FuzzyImplication
public import PaperLib.Logic.ManyValued.FuzzySet
public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.UnitInterval

/-!
# Three-Valued Logic, Fuzzy Truth Sets, and Definability Equivalences

This module formalizes the syntax, three-valued semantics, fuzzy truth sets, negation
undefinability theorem, and positive connective-definability equivalences for three-valued logic
from Section 5 of Sophia Knight, Pavel Naumov, Qi Shi, and Vigasan Suntharraj,
*"Truth Set Algebra: A New Way to Prove Undefinability"* (`arXiv:2208.04422v1`):

1. **Three truth values and unit-interval embedding (`TriVal`)**: the three truth values `zero`
   ($0$, false), `half` ($1/2$, unknown), and `one` ($1$, true), endowed with `Fintype`
   (`card = 3`), term-mode `LinearOrder` (`zero < half < one`), `BoundedOrder`, and
   `CompleteLattice`, together with the strict-monotone embedding
   `TriVal.toUnitInterval : TriVal → unitInterval` preserving negation (`unitInterval.symm`),
   conjunction (`min`), disjunction (`max`), Łukasiewicz implication ($\min(1, 1 - x + y)$), and
   Kleene implication ($\max(1 - x, y)$).
2. **Three-valued connectives and language $\Phi_3$ (`PropFormula₃`)**: truth tables for $\neg$,
   $\wedge$, $\vee$, Łukasiewicz implication $\to_{\mathrm{L}}$, and Kleene implication
   $\to_{\mathrm{K}}$, formula syntax $\Phi_3$ with simultaneous substitution `PropFormula₃.bind`,
   valuation evaluation `eval₃`, and two-variable evaluation `eval₃₂`.
3. **Fuzzy truth sets and semantic equivalence**: fuzzy truth sets `fuzzyTruthSet` and
   `fuzzyTruthSet₂` valued in `FuzzySet.LFuzzySet TriVal`, pointwise fuzzy operations (`⊔`, `⊓`,
   `fuzzyCompl`, `fuzzyKimp`, `fuzzyLimp`), semantic equivalence `SemEquiv₃` and `SemEquiv₃₂`,
   and invariance under substitution (`SemEquiv₃.bind`).
4. **Undefinability of negation and positive definability equivalences**: undefinability of
   $\neg p$ by any formula in $\{\wedge, \vee, \to_{\mathrm{K}}, \to_{\mathrm{L}}\}$
   (`not_semEquiv₃_neg_of_usesNoNeg`), and the nine positive definability equivalences for
   conjunction $\wedge$, disjunction $\vee$, and Kleene implication $\to_{\mathrm{K}}$.

## Main declarations

- `TriVal`, `TriVal.toUnitInterval`, `TriVal.neg`, `TriVal.tand`, `TriVal.tor`, `TriVal.limp`,
  `TriVal.kimp`.
- `PropFormula₃`, `PropFormula₃.bind`, `eval₃`, `eval₃₂`, `fuzzyTruthSet`, `fuzzyTruthSet₂`,
  `fuzzyCompl`, `fuzzyKimp`, `fuzzyLimp`.
- `SemEquiv₃`, `SemEquiv₃.refl`, `SemEquiv₃.symm`, `SemEquiv₃.trans`, `SemEquiv₃₂`,
  `SemEquiv₃₂.refl`, `SemEquiv₃₂.symm`, `SemEquiv₃₂.trans`, `semEquiv₃_fin2_iff_semEquiv₃₂`,
  `SemEquiv₃.bind`.
- `UsesNoNeg`, `eval₃_all_one_of_usesNoNeg`, `not_semEquiv₃_neg_of_usesNoNeg`,
  `not_semEquiv₃_neg_unit_of_usesNoNeg`.
- `semEquiv₃_and_neg_or`, `semEquiv₃_and_neg_kimp`, `semEquiv₃_and_neg_limp`,
  `semEquiv₃_or_neg_and`, `semEquiv₃_or_neg_kimp`, `semEquiv₃_or_limp_limp`,
  `semEquiv₃_kimp_neg_or`, `semEquiv₃_kimp_neg_and`, `semEquiv₃_kimp_limp_neg_limp`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2208.04422v1`):

- Section 5 (`\section{Three-Valued Logic}`, lines 584–616) and Figure 9
  (, `Images/3-valued-welcome.pdf`): `TriVal`,
  `TriVal.toUnitInterval`, `TriVal.neg`, `TriVal.tand`, `TriVal.tor`, `TriVal.limp`, `TriVal.kimp`,
  `PropFormula₃`, `PropFormula₃.bind`, `eval₃`, `eval₃₂`.
- Subsection 5.1 (`\subsection{Fuzzy Truth Sets}`, lines 617–650):
  -  (lines 629–636): `fuzzyTruthSet`, `fuzzyTruthSet₂`,
    `fuzzyCompl`, `fuzzyKimp`, `fuzzyLimp`, and compositional fuzzy truth set lemmas.
  -  (lines 639–641): `SemEquiv₃`, `SemEquiv₃₂`, `SemEquiv₃.refl`,
    `SemEquiv₃.symm`, `SemEquiv₃.trans`, `SemEquiv₃₂.refl`, `SemEquiv₃₂.symm`, `SemEquiv₃₂.trans`,
    `semEquiv₃_fin2_iff_semEquiv₃₂`, `SemEquiv₃.bind`.
  -  (lines 644–649): `UsesNoNeg`,
    `eval₃_all_one_of_usesNoNeg`, `not_semEquiv₃_neg_of_usesNoNeg`,
    `not_semEquiv₃_neg_unit_of_usesNoNeg`.
- Subsection 5.3 (`\subsection{Undefinability of Conjunction}`, lines 729–742):
  -  (lines 733–740): `semEquiv₃_and_neg_or`,
    `semEquiv₃_and_neg_kimp`, `semEquiv₃_and_neg_limp`.
- Subsection 5.4 (`\subsection{Undefinability of Disjunction}`, lines 752–765):
  -  (lines 756–763): `semEquiv₃_or_neg_and`,
    `semEquiv₃_or_neg_kimp`, `semEquiv₃_or_limp_limp`.
- Subsection 5.5 (`\subsection{Undefinability of Kleene Implication}`, lines 773–786):
  - Positive definability theorem for Kleene implication (lines 777–784):
    `semEquiv₃_kimp_neg_or`, `semEquiv₃_kimp_neg_and`, `semEquiv₃_kimp_limp_neg_limp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04422

/-! ### Three truth values and unit-interval embedding -/

/-- The three truth values of three-valued logic: `zero` ($0$, false), `half` ($1/2$, unknown),
and `one` ($1$, true). -/
inductive TriVal : Type
  | zero
  | half
  | one
  deriving DecidableEq, Repr

namespace TriVal

/-- Default truth value `TriVal.zero` ($0$). -/
instance : Inhabited TriVal := ⟨.zero⟩

/-- Finite enumeration of the three truth values `{zero, half, one}`. -/
instance : Fintype TriVal where
  elems := {.zero, .half, .one}
  complete := fun
    | .zero => by simp
    | .half => by simp
    | .one => by simp

/-- The type `TriVal` has cardinality `3`. -/
@[simp] theorem card_eq_three : Fintype.card TriVal = 3 := rfl

/-- Integer rank of a three-valued truth value (`0`, `1`, `2`). -/
def toNat : TriVal → ℕ
  | .zero => 0
  | .half => 1
  | .one => 2

/-- Rank of `TriVal.zero` is `0`. -/
@[simp, grind =] lemma toNat_zero : toNat .zero = 0 := rfl

/-- Rank of `TriVal.half` is `1`. -/
@[simp, grind =] lemma toNat_half : toNat .half = 1 := rfl

/-- Rank of `TriVal.one` is `2`. -/
@[simp, grind =] lemma toNat_one : toNat .one = 2 := rfl

/-- Linear order `zero < half < one` on `TriVal`. -/
instance : LinearOrder TriVal where
  le a b := a.toNat ≤ b.toNat
  lt a b := a.toNat < b.toNat
  le_refl a := Nat.le_refl a.toNat
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := Nat.lt_iff_le_and_not_ge
  le_antisymm := fun
    | .zero, .zero, _, _ => rfl
    | .half, .half, _, _ => rfl
    | .one, .one, _, _ => rfl
  le_total _ _ := Nat.le_total _ _
  toDecidableLE a b := inferInstanceAs (Decidable (a.toNat ≤ b.toNat))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.toNat < b.toNat))

/-- Bounded order on `TriVal` with bottom `zero` and top `one`. -/
instance : BoundedOrder TriVal where
  top := .one
  bot := .zero
  le_top := fun
    | .zero => Nat.zero_le 2
    | .half => Nat.le_succ 1
    | .one => Nat.le_refl 2
  bot_le _ := Nat.zero_le _

/-- Bottom element of `TriVal` is `zero`. -/
@[simp, grind =] lemma bot_eq : (⊥ : TriVal) = .zero := rfl

/-- Top element of `TriVal` is `one`. -/
@[simp, grind =] lemma top_eq : (⊤ : TriVal) = .one := rfl

/-- `zero < half` in `TriVal`. -/
@[simp] lemma zero_lt_half : zero < half := Nat.zero_lt_one

/-- `half < one` in `TriVal`. -/
@[simp] lemma half_lt_one : half < one := Nat.lt_succ_self 1

/-- `zero < one` in `TriVal`. -/
@[simp] lemma zero_lt_one : zero < one := Nat.zero_lt_two

/-- `zero` is the least element of `TriVal`. -/
@[simp] lemma zero_le (a : TriVal) : zero ≤ a := Nat.zero_le _

/-- `one` is the greatest element of `TriVal`. -/
@[simp] lemma le_one (a : TriVal) : a ≤ one := OrderTop.le_top a

/-! ### Three-valued logical connectives -/

/-- Three-valued negation $\neg a = 1 - a$: `zero ↦ one`, `half ↦ half`, `one ↦ zero`. -/
def neg : TriVal → TriVal
  | zero => one
  | half => half
  | one => zero

/-- Negation of `zero` is `one`. -/
@[simp, grind =] lemma neg_zero : neg zero = one := rfl

/-- Negation of `half` is `half`. -/
@[simp, grind =] lemma neg_half : neg half = half := rfl

/-- Negation of `one` is `zero`. -/
@[simp, grind =] lemma neg_one : neg one = zero := rfl

/-- Three-valued negation is involutive. -/
@[simp, grind =] lemma neg_neg (a : TriVal) : neg (neg a) = a := by cases a <;> rfl

/-- Three-valued conjunction $a \wedge b = \min\{a, b\}$. -/
def tand (a b : TriVal) : TriVal := min a b

/-- Definitional unfolding of `TriVal.tand`. -/
lemma tand_def (a b : TriVal) : tand a b = min a b := rfl

/-- `zero ∧ b = zero`. -/
@[simp, grind =] lemma tand_zero_left (b : TriVal) : tand zero b = zero := min_eq_left (zero_le b)

/-- `a ∧ zero = zero`. -/
@[simp, grind =] lemma tand_zero_right (a : TriVal) : tand a zero = zero := min_eq_right (zero_le a)

/-- `one ∧ b = b`. -/
@[simp, grind =] lemma tand_one_left (b : TriVal) : tand one b = b := min_eq_right (le_one b)

/-- `a ∧ one = a`. -/
@[simp, grind =] lemma tand_one_right (a : TriVal) : tand a one = a := min_eq_left (le_one a)

/-- `half ∧ half = half`. -/
@[simp, grind =] lemma tand_half_half : tand half half = half := rfl

/-- Three-valued disjunction $a \vee b = \max\{a, b\}$. -/
def tor (a b : TriVal) : TriVal := max a b

/-- Definitional unfolding of `TriVal.tor`. -/
lemma tor_def (a b : TriVal) : tor a b = max a b := rfl

/-- `zero ∨ b = b`. -/
@[simp, grind =] lemma tor_zero_left (b : TriVal) : tor zero b = b := max_eq_right (zero_le b)

/-- `a ∨ zero = a`. -/
@[simp, grind =] lemma tor_zero_right (a : TriVal) : tor a zero = a := max_eq_left (zero_le a)

/-- `one ∨ b = one`. -/
@[simp, grind =] lemma tor_one_left (b : TriVal) : tor one b = one := max_eq_left (le_one b)

/-- `a ∨ one = one`. -/
@[simp, grind =] lemma tor_one_right (a : TriVal) : tor a one = one := max_eq_right (le_one a)

/-- `half ∨ half = half`. -/
@[simp, grind =] lemma tor_half_half : tor half half = half := rfl

/-- Łukasiewicz three-valued implication $a \to_{\mathrm{L}} b = \min(1, 1 - a + b)$. -/
def limp : TriVal → TriVal → TriVal
  | zero, _ => one
  | half, zero => half
  | half, half => one
  | half, one => one
  | one, b => b

/-- `zero →_L b = one`. -/
@[simp, grind =] lemma limp_zero_left (b : TriVal) : limp zero b = one := rfl

/-- `one →_L b = b`. -/
@[simp, grind =] lemma limp_one_left (b : TriVal) : limp one b = b := rfl

/-- `a →_L one = one`. -/
@[simp, grind =] lemma limp_one_right (a : TriVal) : limp a one = one := by cases a <;> rfl

/-- `half →_L zero = half`. -/
@[simp, grind =] lemma limp_half_zero : limp half zero = half := rfl

/-- `half →_L half = one`. -/
@[simp, grind =] lemma limp_half_half : limp half half = one := rfl

/-- `a →_L a = one` for every truth value `a`. -/
@[simp, grind =] lemma limp_self (a : TriVal) : limp a a = one := by cases a <;> rfl

/-- Kleene three-valued implication $a \to_{\mathrm{K}} b = \max(1 - a, b)$. -/
def kimp (a b : TriVal) : TriVal := max (neg a) b

/-- Definitional unfolding of `TriVal.kimp`. -/
lemma kimp_def (a b : TriVal) : kimp a b = max (neg a) b := rfl

/-- `zero →_K b = one`. -/
@[simp, grind =] lemma kimp_zero_left (b : TriVal) : kimp zero b = one := max_eq_left (le_one b)

/-- `one →_K b = b`. -/
@[simp, grind =] lemma kimp_one_left (b : TriVal) : kimp one b = b := max_eq_right (zero_le b)

/-- `a →_K one = one`. -/
@[simp, grind =] lemma kimp_one_right (a : TriVal) : kimp a one = one :=
  max_eq_right (le_one (neg a))

/-- `half →_K zero = half`. -/
@[simp, grind =] lemma kimp_half_zero : kimp half zero = half := rfl

/-- `half →_K half = half`. -/
@[simp, grind =] lemma kimp_half_half : kimp half half = half := rfl

/-- Complete lattice structure on `TriVal` compatible with its linear and bounded orders. -/
noncomputable instance : CompleteLattice TriVal where
  __ := LinearOrder.toLattice
  top := .one
  le_top := OrderTop.le_top
  bot := .zero
  bot_le := OrderBot.bot_le
  sSup S := by classical exact if one ∈ S then one else if half ∈ S then half else zero
  isLUB_sSup S := by
    classical
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · split_ifs with h1 hh <;> cases x <;> simp_all
    · split_ifs with h1 hh
      exacts [hx h1, hx hh, zero_le x]
  sInf S := by classical exact if zero ∈ S then zero else if half ∈ S then half else one
  isGLB_sInf S := by
    classical
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · split_ifs with h0 hh <;> cases x <;> simp_all
    · split_ifs with h0 hh
      exacts [hx h0, hx hh, le_one x]

/-! ### Order-preserving embedding into `unitInterval` -/

/-- Canonical embedding of `TriVal` into `unitInterval` (`zero ↦ 0`, `half ↦ 1/2`, `one ↦ 1`). -/
noncomputable def toUnitInterval : TriVal → unitInterval
  | zero => 0
  | half => ⟨1 / 2, by norm_num⟩
  | one => 1

/-- `toUnitInterval zero = 0`. -/
@[simp, grind =] lemma toUnitInterval_zero : toUnitInterval zero = 0 := rfl

/-- `toUnitInterval one = 1`. -/
@[simp, grind =] lemma toUnitInterval_one : toUnitInterval one = 1 := rfl

/-- Real coercion of `toUnitInterval half` is `1 / 2`. -/
@[simp, grind =] lemma coe_toUnitInterval_half : (toUnitInterval half : ℝ) = 1 / 2 := rfl

/-- `TriVal.toUnitInterval` is strictly monotone. -/
theorem strictMono_toUnitInterval : StrictMono toUnitInterval := by
  intro a b hab
  rw [← Subtype.coe_lt_coe]
  cases a <;> cases b
  all_goals first
    | exact absurd hab (by decide)
    | (change (0 : ℝ) < 1 / 2; norm_num)
    | (change (0 : ℝ) < 1; norm_num)
    | (change (1 / 2 : ℝ) < 1; norm_num)

/-- `TriVal.toUnitInterval` is monotone. -/
theorem monotone_toUnitInterval : Monotone toUnitInterval := strictMono_toUnitInterval.monotone

/-- `TriVal.toUnitInterval` is injective. -/
theorem injective_toUnitInterval : Function.Injective toUnitInterval :=
  strictMono_toUnitInterval.injective

/-- Order-reflection for `TriVal.toUnitInterval`. -/
@[simp, grind =] theorem toUnitInterval_le_iff {a b : TriVal} :
    toUnitInterval a ≤ toUnitInterval b ↔ a ≤ b := strictMono_toUnitInterval.le_iff_le

/-- Strict-order reflection for `TriVal.toUnitInterval`. -/
@[simp, grind =] theorem toUnitInterval_lt_iff {a b : TriVal} :
    toUnitInterval a < toUnitInterval b ↔ a < b := strictMono_toUnitInterval.lt_iff_lt

/-- `TriVal.toUnitInterval` maps `TriVal.neg` to `unitInterval.symm` ($x \mapsto 1 - x$). -/
theorem toUnitInterval_neg (a : TriVal) :
    toUnitInterval (neg a) = unitInterval.symm (toUnitInterval a) := by
  cases a <;> ext <;> norm_num

/-- `TriVal.toUnitInterval` maps `TriVal.tand` to `min`. -/
theorem toUnitInterval_tand (a b : TriVal) :
    toUnitInterval (tand a b) = min (toUnitInterval a) (toUnitInterval b) :=
  monotone_toUnitInterval.map_min

/-- `TriVal.toUnitInterval` maps `TriVal.tor` to `max`. -/
theorem toUnitInterval_tor (a b : TriVal) :
    toUnitInterval (tor a b) = max (toUnitInterval a) (toUnitInterval b) :=
  monotone_toUnitInterval.map_max

/-- Real coercion of `toUnitInterval (limp a b)` matches Łukasiewicz implication
$\min(1, 1 - x + y)$. -/
theorem coe_toUnitInterval_limp (a b : TriVal) :
    (toUnitInterval (limp a b) : ℝ) =
      min 1 (1 - (toUnitInterval a : ℝ) + (toUnitInterval b : ℝ)) := by
  cases a <;> cases b <;> norm_num

/-- Real coercion of `toUnitInterval (kimp a b)` matches Kleene implication
$\max(1 - x, y)$. -/
theorem coe_toUnitInterval_kimp (a b : TriVal) :
    (toUnitInterval (kimp a b) : ℝ) =
      max (1 - (toUnitInterval a : ℝ)) (toUnitInterval b : ℝ) := by
  cases a <;> cases b <;> norm_num

/-- `TriVal.toUnitInterval` maps `TriVal.limp` to `lukasiewiczImplication`. -/
theorem toUnitInterval_limp (a b : TriVal) :
    toUnitInterval (limp a b) =
      lukasiewiczImplication (toUnitInterval a) (toUnitInterval b) := by
  ext
  rw [coe_toUnitInterval_limp, coe_lukasiewiczImplication]

/-- `TriVal.toUnitInterval` maps `TriVal.kimp` to `kleeneDienesImplication`. -/
theorem toUnitInterval_kimp (a b : TriVal) :
    toUnitInterval (kimp a b) =
      kleeneDienesImplication (toUnitInterval a) (toUnitInterval b) := by
  rw [kimp_def, monotone_toUnitInterval.map_max, toUnitInterval_neg, kleeneDienesImplication_apply]

/-- Canonical order isomorphism `TriVal ≃o KleeneThreeChain` identifying `zero`, `half`, `one`
with `.bot`, `.mid`, `.top` of `KleeneThreeChain`. -/
def equivKleeneThreeChain : TriVal ≃o KleeneThreeChain where
  toFun
    | .zero => .bot
    | .half => .mid
    | .one => .top
  invFun
    | .bot => .zero
    | .mid => .half
    | .top => .one
  left_inv a := by cases a <;> rfl
  right_inv b := by cases b <;> rfl
  map_rel_iff' {a b} := by cases a <;> cases b <;> decide

/-- `TriVal.equivKleeneThreeChain` intertwines `TriVal.neg` with `KleeneThreeChain.inv`. -/
theorem equivKleeneThreeChain_neg (a : TriVal) :
    equivKleeneThreeChain a.neg = (equivKleeneThreeChain a).inv := by
  cases a <;> rfl

end TriVal

/-! ### Language $\Phi_3$ and three-valued evaluation -/

/-- Formula syntax of the three-valued propositional language $\Phi_3$ over variable type `V`. -/
inductive PropFormula₃ (V : Type*) : Type _
  | var : V → PropFormula₃ V
  | neg : PropFormula₃ V → PropFormula₃ V
  | and : PropFormula₃ V → PropFormula₃ V → PropFormula₃ V
  | or : PropFormula₃ V → PropFormula₃ V → PropFormula₃ V
  | limp : PropFormula₃ V → PropFormula₃ V → PropFormula₃ V
  | kimp : PropFormula₃ V → PropFormula₃ V → PropFormula₃ V
  deriving DecidableEq, Repr

/-- Default formula `PropFormula₃.var default` when the variable type `V` is inhabited. -/
instance {V : Type*} [Inhabited V] : Inhabited (PropFormula₃ V) := ⟨.var default⟩

namespace PropFormula₃

/-- Simultaneous substitution on $\Phi_3$-formulae, replacing each variable `x : V` by
`σ x : PropFormula₃ W`. -/
def bind {V W : Type*} (φ : PropFormula₃ V) (σ : V → PropFormula₃ W) : PropFormula₃ W :=
  match φ with
  | var x => σ x
  | neg ψ => neg (bind ψ σ)
  | and ψ₁ ψ₂ => and (bind ψ₁ σ) (bind ψ₂ σ)
  | or ψ₁ ψ₂ => or (bind ψ₁ σ) (bind ψ₂ σ)
  | limp ψ₁ ψ₂ => limp (bind ψ₁ σ) (bind ψ₂ σ)
  | kimp ψ₁ ψ₂ => kimp (bind ψ₁ σ) (bind ψ₂ σ)

/-- Substitution on a variable `var x` yields `σ x`. -/
@[simp, grind =] lemma bind_var {V W : Type*} (x : V) (σ : V → PropFormula₃ W) :
    (var x).bind σ = σ x := rfl

/-- Substitution distributes over `neg`. -/
@[simp, grind =] lemma bind_neg {V W : Type*} (ψ : PropFormula₃ V) (σ : V → PropFormula₃ W) :
    (neg ψ).bind σ = neg (ψ.bind σ) := rfl

/-- Substitution distributes over `and`. -/
@[simp, grind =] lemma bind_and {V W : Type*} (ψ₁ ψ₂ : PropFormula₃ V)
    (σ : V → PropFormula₃ W) : (and ψ₁ ψ₂).bind σ = and (ψ₁.bind σ) (ψ₂.bind σ) := rfl

/-- Substitution distributes over `or`. -/
@[simp, grind =] lemma bind_or {V W : Type*} (ψ₁ ψ₂ : PropFormula₃ V)
    (σ : V → PropFormula₃ W) : (or ψ₁ ψ₂).bind σ = or (ψ₁.bind σ) (ψ₂.bind σ) := rfl

/-- Substitution distributes over `limp`. -/
@[simp, grind =] lemma bind_limp {V W : Type*} (ψ₁ ψ₂ : PropFormula₃ V)
    (σ : V → PropFormula₃ W) : (limp ψ₁ ψ₂).bind σ = limp (ψ₁.bind σ) (ψ₂.bind σ) := rfl

/-- Substitution distributes over `kimp`. -/
@[simp, grind =] lemma bind_kimp {V W : Type*} (ψ₁ ψ₂ : PropFormula₃ V)
    (σ : V → PropFormula₃ W) : (kimp ψ₁ ψ₂).bind σ = kimp (ψ₁.bind σ) (ψ₂.bind σ) := rfl

/-- Substituting `PropFormula₃.var` leaves every formula unchanged. -/
@[simp, grind =] theorem bind_id {V : Type*} (φ : PropFormula₃ V) : φ.bind var = φ := by
  induction φ <;> simp [*]

/-- Composition law for simultaneous substitution on $\Phi_3$-formulae. -/
theorem bind_bind {U V W : Type*} (φ : PropFormula₃ U) (σ : U → PropFormula₃ V)
    (τ : V → PropFormula₃ W) :
    (φ.bind σ).bind τ = φ.bind (fun x ↦ (σ x).bind τ) := by
  induction φ <;> simp [*]

end PropFormula₃

/-- Three-valued truth evaluation of a $\Phi_3$-formula `φ` under a valuation `v : V → TriVal`. -/
def eval₃ {V : Type*} (v : V → TriVal) : PropFormula₃ V → TriVal
  | .var x => v x
  | .neg ψ => (eval₃ v ψ).neg
  | .and ψ₁ ψ₂ => (eval₃ v ψ₁).tand (eval₃ v ψ₂)
  | .or ψ₁ ψ₂ => (eval₃ v ψ₁).tor (eval₃ v ψ₂)
  | .limp ψ₁ ψ₂ => (eval₃ v ψ₁).limp (eval₃ v ψ₂)
  | .kimp ψ₁ ψ₂ => (eval₃ v ψ₁).kimp (eval₃ v ψ₂)

/-- Evaluation of a propositional variable `var x` under `v`. -/
@[simp, grind =] lemma eval₃_var {V : Type*} (v : V → TriVal) (x : V) :
    eval₃ v (.var x) = v x := rfl

/-- Evaluation of `neg ψ` under `v`. -/
@[simp, grind =] lemma eval₃_neg {V : Type*} (v : V → TriVal) (ψ : PropFormula₃ V) :
    eval₃ v (.neg ψ) = (eval₃ v ψ).neg := rfl

/-- Evaluation of `and ψ₁ ψ₂` under `v`. -/
@[simp, grind =] lemma eval₃_and {V : Type*} (v : V → TriVal) (ψ₁ ψ₂ : PropFormula₃ V) :
    eval₃ v (.and ψ₁ ψ₂) = (eval₃ v ψ₁).tand (eval₃ v ψ₂) := rfl

/-- Evaluation of `or ψ₁ ψ₂` under `v`. -/
@[simp, grind =] lemma eval₃_or {V : Type*} (v : V → TriVal) (ψ₁ ψ₂ : PropFormula₃ V) :
    eval₃ v (.or ψ₁ ψ₂) = (eval₃ v ψ₁).tor (eval₃ v ψ₂) := rfl

/-- Evaluation of `limp ψ₁ ψ₂` under `v`. -/
@[simp, grind =] lemma eval₃_limp {V : Type*} (v : V → TriVal) (ψ₁ ψ₂ : PropFormula₃ V) :
    eval₃ v (.limp ψ₁ ψ₂) = (eval₃ v ψ₁).limp (eval₃ v ψ₂) := rfl

/-- Evaluation of `kimp ψ₁ ψ₂` under `v`. -/
@[simp, grind =] lemma eval₃_kimp {V : Type*} (v : V → TriVal) (ψ₁ ψ₂ : PropFormula₃ V) :
    eval₃ v (.kimp ψ₁ ψ₂) = (eval₃ v ψ₁).kimp (eval₃ v ψ₂) := rfl

/-- Evaluation commutes with simultaneous substitution `PropFormula₃.bind`. -/
@[simp, grind =] theorem eval₃_bind {V W : Type*} (w : W → TriVal) (φ : PropFormula₃ V)
    (σ : V → PropFormula₃ W) : eval₃ w (φ.bind σ) = eval₃ (fun x ↦ eval₃ w (σ x)) φ := by
  induction φ <;> simp [*]

/-- Two-variable evaluation $\phi[b_1, b_2]$ of a formula `φ : PropFormula₃ (Fin 2)` where
variable `0` ($p$) takes value `b₁` and variable `1` ($q$) takes value `b₂`. -/
def eval₃₂ (b₁ b₂ : TriVal) (φ : PropFormula₃ (Fin 2)) : TriVal :=
  eval₃ (Fin.cases b₁ (fun _ ↦ b₂)) φ

/-- Definitional unfolding of `eval₃₂`. -/
lemma eval₃₂_def (b₁ b₂ : TriVal) (φ : PropFormula₃ (Fin 2)) :
    eval₃₂ b₁ b₂ φ = eval₃ (Fin.cases b₁ (fun _ ↦ b₂)) φ := rfl

/-- Evaluation of variable `0` ($p$) under `(b₁, b₂)` is `b₁`. -/
@[simp, grind =] lemma eval₃₂_var_zero (b₁ b₂ : TriVal) : eval₃₂ b₁ b₂ (.var 0) = b₁ := rfl

/-- Evaluation of variable `1` ($q$) under `(b₁, b₂)` is `b₂`. -/
@[simp, grind =] lemma eval₃₂_var_one (b₁ b₂ : TriVal) : eval₃₂ b₁ b₂ (.var 1) = b₂ := rfl

/-- Two-variable evaluation commutes with `neg`. -/
@[simp, grind =] lemma eval₃₂_neg (b₁ b₂ : TriVal) (ψ : PropFormula₃ (Fin 2)) :
    eval₃₂ b₁ b₂ (.neg ψ) = (eval₃₂ b₁ b₂ ψ).neg := rfl

/-- Two-variable evaluation commutes with `and`. -/
@[simp, grind =] lemma eval₃₂_and (b₁ b₂ : TriVal) (ψ₁ ψ₂ : PropFormula₃ (Fin 2)) :
    eval₃₂ b₁ b₂ (.and ψ₁ ψ₂) = (eval₃₂ b₁ b₂ ψ₁).tand (eval₃₂ b₁ b₂ ψ₂) := rfl

/-- Two-variable evaluation commutes with `or`. -/
@[simp, grind =] lemma eval₃₂_or (b₁ b₂ : TriVal) (ψ₁ ψ₂ : PropFormula₃ (Fin 2)) :
    eval₃₂ b₁ b₂ (.or ψ₁ ψ₂) = (eval₃₂ b₁ b₂ ψ₁).tor (eval₃₂ b₁ b₂ ψ₂) := rfl

/-- Two-variable evaluation commutes with `limp`. -/
@[simp, grind =] lemma eval₃₂_limp (b₁ b₂ : TriVal) (ψ₁ ψ₂ : PropFormula₃ (Fin 2)) :
    eval₃₂ b₁ b₂ (.limp ψ₁ ψ₂) = (eval₃₂ b₁ b₂ ψ₁).limp (eval₃₂ b₁ b₂ ψ₂) := rfl

/-- Two-variable evaluation commutes with `kimp`. -/
@[simp, grind =] lemma eval₃₂_kimp (b₁ b₂ : TriVal) (ψ₁ ψ₂ : PropFormula₃ (Fin 2)) :
    eval₃₂ b₁ b₂ (.kimp ψ₁ ψ₂) = (eval₃₂ b₁ b₂ ψ₁).kimp (eval₃₂ b₁ b₂ ψ₂) := rfl

/-! ### Fuzzy truth sets and pointwise operations -/

/-- The fuzzy truth set `⟦φ⟧` of a $\Phi_3$-formula `φ` over variable type `V`, assigning to each
valuation `v : V → TriVal` its truth degree `eval₃ v φ : TriVal`. -/
def fuzzyTruthSet {V : Type*} (φ : PropFormula₃ V) : FuzzySet.LFuzzySet TriVal (V → TriVal) :=
  ⟨fun v ↦ eval₃ v φ⟩

/-- Definitional unfolding of `fuzzyTruthSet`. -/
lemma fuzzyTruthSet_def {V : Type*} (φ : PropFormula₃ V) :
    fuzzyTruthSet φ = ⟨fun v ↦ eval₃ v φ⟩ := rfl

/-- Pointwise evaluation of `fuzzyTruthSet φ` at valuation `v`. -/
@[simp, grind =] lemma fuzzyTruthSet_apply {V : Type*} (φ : PropFormula₃ V) (v : V → TriVal) :
    fuzzyTruthSet φ v = eval₃ v φ := rfl

/-- The two-variable fuzzy truth set `⟦φ⟧` of a $\Phi_3$-formula `φ` over `{0, 1}`, assigning to
each pair `(b₁, b₂) : TriVal × TriVal` the truth value `eval₃₂ b₁ b₂ φ`. -/
def fuzzyTruthSet₂ (φ : PropFormula₃ (Fin 2)) : FuzzySet.LFuzzySet TriVal (TriVal × TriVal) :=
  ⟨fun p ↦ eval₃₂ p.1 p.2 φ⟩

/-- Definitional unfolding of `fuzzyTruthSet₂`. -/
lemma fuzzyTruthSet₂_def (φ : PropFormula₃ (Fin 2)) :
    fuzzyTruthSet₂ φ = ⟨fun p ↦ eval₃₂ p.1 p.2 φ⟩ := rfl

/-- Pointwise evaluation of `fuzzyTruthSet₂ φ` at pair `p : TriVal × TriVal`. -/
@[simp, grind =] lemma fuzzyTruthSet₂_apply (φ : PropFormula₃ (Fin 2)) (p : TriVal × TriVal) :
    fuzzyTruthSet₂ φ p = eval₃₂ p.1 p.2 φ := rfl

/-- Full membership in `fuzzyTruthSet₂ φ` corresponds to `eval₃₂ b₁ b₂ φ = TriVal.one`. -/
theorem fuzzyTruthSet₂_apply_eq_one_iff (φ : PropFormula₃ (Fin 2)) (b₁ b₂ : TriVal) :
    fuzzyTruthSet₂ φ (b₁, b₂) = .one ↔ eval₃₂ b₁ b₂ φ = .one := Iff.rfl

/-- Half-membership in `fuzzyTruthSet₂ φ` corresponds to `eval₃₂ b₁ b₂ φ = TriVal.half`. -/
theorem fuzzyTruthSet₂_apply_eq_half_iff (φ : PropFormula₃ (Fin 2)) (b₁ b₂ : TriVal) :
    fuzzyTruthSet₂ φ (b₁, b₂) = .half ↔ eval₃₂ b₁ b₂ φ = .half := Iff.rfl

/-- Pointwise complement of a three-valued fuzzy set: `(fuzzyCompl μ) x = (μ x).neg`. -/
def fuzzyCompl {X : Type*} (μ : FuzzySet.LFuzzySet TriVal X) : FuzzySet.LFuzzySet TriVal X :=
  ⟨fun x ↦ (μ x).neg⟩

/-- Definitional unfolding of `fuzzyCompl`. -/
lemma fuzzyCompl_def {X : Type*} (μ : FuzzySet.LFuzzySet TriVal X) :
    fuzzyCompl μ = ⟨fun x ↦ (μ x).neg⟩ := rfl

/-- Pointwise evaluation of `fuzzyCompl μ`. -/
@[simp, grind =] lemma fuzzyCompl_apply {X : Type*} (μ : FuzzySet.LFuzzySet TriVal X) (x : X) :
    fuzzyCompl μ x = (μ x).neg := rfl

/-- `fuzzyCompl` is involutive on `FuzzySet.LFuzzySet TriVal X`. -/
@[simp, grind =] theorem fuzzyCompl_fuzzyCompl {X : Type*} (μ : FuzzySet.LFuzzySet TriVal X) :
    fuzzyCompl (fuzzyCompl μ) = μ := by ext x; exact TriVal.neg_neg (μ x)

/-- Pointwise Kleene implication of two three-valued fuzzy sets. -/
def fuzzyKimp {X : Type*} (μ₁ μ₂ : FuzzySet.LFuzzySet TriVal X) :
    FuzzySet.LFuzzySet TriVal X := ⟨fun x ↦ (μ₁ x).kimp (μ₂ x)⟩

/-- Definitional unfolding of `fuzzyKimp`. -/
lemma fuzzyKimp_def {X : Type*} (μ₁ μ₂ : FuzzySet.LFuzzySet TriVal X) :
    fuzzyKimp μ₁ μ₂ = ⟨fun x ↦ (μ₁ x).kimp (μ₂ x)⟩ := rfl

/-- Pointwise evaluation of `fuzzyKimp μ₁ μ₂`. -/
@[simp, grind =] lemma fuzzyKimp_apply {X : Type*} (μ₁ μ₂ : FuzzySet.LFuzzySet TriVal X) (x : X) :
    fuzzyKimp μ₁ μ₂ x = (μ₁ x).kimp (μ₂ x) := rfl

/-- Pointwise Łukasiewicz implication of two three-valued fuzzy sets. -/
def fuzzyLimp {X : Type*} (μ₁ μ₂ : FuzzySet.LFuzzySet TriVal X) :
    FuzzySet.LFuzzySet TriVal X := ⟨fun x ↦ (μ₁ x).limp (μ₂ x)⟩

/-- Definitional unfolding of `fuzzyLimp`. -/
lemma fuzzyLimp_def {X : Type*} (μ₁ μ₂ : FuzzySet.LFuzzySet TriVal X) :
    fuzzyLimp μ₁ μ₂ = ⟨fun x ↦ (μ₁ x).limp (μ₂ x)⟩ := rfl

/-- Pointwise evaluation of `fuzzyLimp μ₁ μ₂`. -/
@[simp, grind =] lemma fuzzyLimp_apply {X : Type*} (μ₁ μ₂ : FuzzySet.LFuzzySet TriVal X) (x : X) :
    fuzzyLimp μ₁ μ₂ x = (μ₁ x).limp (μ₂ x) := rfl

/-- Fuzzy truth set of a negation: `⟦¬φ⟧ = fuzzyCompl ⟦φ⟧`. -/
theorem fuzzyTruthSet_neg {V : Type*} (φ : PropFormula₃ V) :
    fuzzyTruthSet (.neg φ) = fuzzyCompl (fuzzyTruthSet φ) := rfl

/-- Fuzzy truth set of a conjunction: `⟦φ ∧ ψ⟧ = ⟦φ⟧ ⊓ ⟦ψ⟧`. -/
theorem fuzzyTruthSet_and {V : Type*} (φ ψ : PropFormula₃ V) :
    fuzzyTruthSet (.and φ ψ) = fuzzyTruthSet φ ⊓ fuzzyTruthSet ψ := rfl

/-- Fuzzy truth set of a disjunction: `⟦φ ∨ ψ⟧ = ⟦φ⟧ ⊔ ⟦ψ⟧`. -/
theorem fuzzyTruthSet_or {V : Type*} (φ ψ : PropFormula₃ V) :
    fuzzyTruthSet (.or φ ψ) = fuzzyTruthSet φ ⊔ fuzzyTruthSet ψ := rfl

/-- Fuzzy truth set of a Kleene implication: `⟦φ →_K ψ⟧ = fuzzyKimp ⟦φ⟧ ⟦ψ⟧`. -/
theorem fuzzyTruthSet_kimp {V : Type*} (φ ψ : PropFormula₃ V) :
    fuzzyTruthSet (.kimp φ ψ) = fuzzyKimp (fuzzyTruthSet φ) (fuzzyTruthSet ψ) := rfl

/-- Fuzzy truth set of a Łukasiewicz implication: `⟦φ →_L ψ⟧ = fuzzyLimp ⟦φ⟧ ⟦ψ⟧`. -/
theorem fuzzyTruthSet_limp {V : Type*} (φ ψ : PropFormula₃ V) :
    fuzzyTruthSet (.limp φ ψ) = fuzzyLimp (fuzzyTruthSet φ) (fuzzyTruthSet ψ) := rfl

/-- Two-variable fuzzy truth set of a negation: `⟦¬φ⟧ = fuzzyCompl ⟦φ⟧`. -/
theorem fuzzyTruthSet₂_neg (φ : PropFormula₃ (Fin 2)) :
    fuzzyTruthSet₂ (.neg φ) = fuzzyCompl (fuzzyTruthSet₂ φ) := rfl

/-- Two-variable fuzzy truth set of a conjunction: `⟦φ ∧ ψ⟧ = ⟦φ⟧ ⊓ ⟦ψ⟧`. -/
theorem fuzzyTruthSet₂_and (φ ψ : PropFormula₃ (Fin 2)) :
    fuzzyTruthSet₂ (.and φ ψ) = fuzzyTruthSet₂ φ ⊓ fuzzyTruthSet₂ ψ := rfl

/-- Two-variable fuzzy truth set of a disjunction: `⟦φ ∨ ψ⟧ = ⟦φ⟧ ⊔ ⟦ψ⟧`. -/
theorem fuzzyTruthSet₂_or (φ ψ : PropFormula₃ (Fin 2)) :
    fuzzyTruthSet₂ (.or φ ψ) = fuzzyTruthSet₂ φ ⊔ fuzzyTruthSet₂ ψ := rfl

/-- Two-variable fuzzy truth set of a Kleene implication: `⟦φ →_K ψ⟧ = fuzzyKimp ⟦φ⟧ ⟦ψ⟧`. -/
theorem fuzzyTruthSet₂_kimp (φ ψ : PropFormula₃ (Fin 2)) :
    fuzzyTruthSet₂ (.kimp φ ψ) = fuzzyKimp (fuzzyTruthSet₂ φ) (fuzzyTruthSet₂ ψ) := rfl

/-- Two-variable fuzzy truth set of a Łukasiewicz implication: `⟦φ →_L ψ⟧ = fuzzyLimp ⟦φ⟧ ⟦ψ⟧`. -/
theorem fuzzyTruthSet₂_limp (φ ψ : PropFormula₃ (Fin 2)) :
    fuzzyTruthSet₂ (.limp φ ψ) = fuzzyLimp (fuzzyTruthSet₂ φ) (fuzzyTruthSet₂ ψ) := rfl

/-! ### Semantic equivalence in three-valued logic -/

/-- Two $\Phi_3$-formulae `φ` and `ψ` are semantically (3-value) equivalent if their fuzzy truth
sets coincide: `fuzzyTruthSet φ = fuzzyTruthSet ψ`. -/
def SemEquiv₃ {V : Type*} (φ ψ : PropFormula₃ V) : Prop :=
  fuzzyTruthSet φ = fuzzyTruthSet ψ

/-- Definitional unfolding of `SemEquiv₃`. -/
lemma semEquiv₃_def {V : Type*} (φ ψ : PropFormula₃ V) :
    SemEquiv₃ φ ψ ↔ fuzzyTruthSet φ = fuzzyTruthSet ψ := Iff.rfl

/-- Pointwise evaluation characterization of `SemEquiv₃`. -/
theorem semEquiv₃_iff_forall_eval₃ {V : Type*} {φ ψ : PropFormula₃ V} :
    SemEquiv₃ φ ψ ↔ ∀ v : V → TriVal, eval₃ v φ = eval₃ v ψ :=
  ⟨fun h v ↦ congr_fun (congr_arg FuzzySet.LFuzzySet.memGrade h) v,
    fun h ↦ FuzzySet.LFuzzySet.ext (funext h)⟩

/-- Reflexivity of `SemEquiv₃`. -/
@[refl] theorem SemEquiv₃.refl {V : Type*} (φ : PropFormula₃ V) : SemEquiv₃ φ φ := rfl

/-- Symmetry of `SemEquiv₃`. -/
@[symm] theorem SemEquiv₃.symm {V : Type*} {φ ψ : PropFormula₃ V} (h : SemEquiv₃ φ ψ) :
    SemEquiv₃ ψ φ := Eq.symm h

/-- Transitivity of `SemEquiv₃`. -/
@[trans] theorem SemEquiv₃.trans {V : Type*} {φ ψ χ : PropFormula₃ V} (h₁ : SemEquiv₃ φ ψ)
    (h₂ : SemEquiv₃ ψ χ) : SemEquiv₃ φ χ := Eq.trans h₁ h₂

/-- `SemEquiv₃` is preserved under simultaneous substitution `PropFormula₃.bind`. -/
theorem SemEquiv₃.bind {V W : Type*} {φ ψ : PropFormula₃ V} (h : SemEquiv₃ φ ψ)
    (σ : V → PropFormula₃ W) : SemEquiv₃ (φ.bind σ) (ψ.bind σ) := by
  rw [semEquiv₃_iff_forall_eval₃] at h ⊢
  intro w; simp only [eval₃_bind]; exact h (fun x ↦ eval₃ w (σ x))

/-- Two-variable semantic (3-value) equivalence for formulae in `PropFormula₃ (Fin 2)`:
`fuzzyTruthSet₂ φ = fuzzyTruthSet₂ ψ`. -/
def SemEquiv₃₂ (φ ψ : PropFormula₃ (Fin 2)) : Prop :=
  fuzzyTruthSet₂ φ = fuzzyTruthSet₂ ψ

/-- Definitional unfolding of `SemEquiv₃₂`. -/
lemma semEquiv₃₂_def (φ ψ : PropFormula₃ (Fin 2)) :
    SemEquiv₃₂ φ ψ ↔ fuzzyTruthSet₂ φ = fuzzyTruthSet₂ ψ := Iff.rfl

/-- Pointwise evaluation characterization of `SemEquiv₃₂`. -/
theorem semEquiv₃₂_iff_forall_eval₃₂ {φ ψ : PropFormula₃ (Fin 2)} :
    SemEquiv₃₂ φ ψ ↔ ∀ b₁ b₂ : TriVal, eval₃₂ b₁ b₂ φ = eval₃₂ b₁ b₂ ψ :=
  ⟨fun h b₁ b₂ ↦ congr_fun (congr_arg FuzzySet.LFuzzySet.memGrade h) (b₁, b₂),
    fun h ↦ FuzzySet.LFuzzySet.ext (funext fun ⟨b₁, b₂⟩ ↦ h b₁ b₂)⟩

/-- Reflexivity of `SemEquiv₃₂`. -/
@[refl] theorem SemEquiv₃₂.refl (φ : PropFormula₃ (Fin 2)) : SemEquiv₃₂ φ φ := rfl

/-- Symmetry of `SemEquiv₃₂`. -/
@[symm] theorem SemEquiv₃₂.symm {φ ψ : PropFormula₃ (Fin 2)} (h : SemEquiv₃₂ φ ψ) :
    SemEquiv₃₂ ψ φ := Eq.symm h

/-- Transitivity of `SemEquiv₃₂`. -/
@[trans] theorem SemEquiv₃₂.trans {φ ψ χ : PropFormula₃ (Fin 2)} (h₁ : SemEquiv₃₂ φ ψ)
    (h₂ : SemEquiv₃₂ ψ χ) : SemEquiv₃₂ φ χ := Eq.trans h₁ h₂

/-- On `PropFormula₃ (Fin 2)`, `SemEquiv₃` coincides with `SemEquiv₃₂`. -/
theorem semEquiv₃_fin2_iff_semEquiv₃₂ {φ ψ : PropFormula₃ (Fin 2)} :
    SemEquiv₃ φ ψ ↔ SemEquiv₃₂ φ ψ := by
  rw [semEquiv₃_iff_forall_eval₃, semEquiv₃₂_iff_forall_eval₃₂]
  refine ⟨fun h b₁ b₂ ↦ h _, fun h v ↦ ?_⟩
  have hv : v = Fin.cases (v 0) (fun _ ↦ v 1) := by ext i; fin_cases i <;> rfl
  rw [hv]; exact h (v 0) (v 1)

/-! ### Undefinability of negation without negation -/

/-- Predicate asserting that a $\Phi_3$-formula is built using only propositional variables and
the binary connectives $\wedge$, $\vee$, $\to_{\mathrm{K}}$, and $\to_{\mathrm{L}}$ (without
negation $\neg$). -/
def UsesNoNeg {V : Type*} : PropFormula₃ V → Prop
  | .var _ => True
  | .neg _ => False
  | .and φ ψ => UsesNoNeg φ ∧ UsesNoNeg ψ
  | .or φ ψ => UsesNoNeg φ ∧ UsesNoNeg ψ
  | .limp φ ψ => UsesNoNeg φ ∧ UsesNoNeg ψ
  | .kimp φ ψ => UsesNoNeg φ ∧ UsesNoNeg ψ

/-- Propositional variables satisfy `UsesNoNeg`. -/
@[simp, grind =] lemma usesNoNeg_var {V : Type*} (x : V) :
    UsesNoNeg (PropFormula₃.var x) ↔ True := Iff.rfl

/-- Negated formulae never satisfy `UsesNoNeg`. -/
@[simp, grind =] lemma usesNoNeg_neg {V : Type*} (φ : PropFormula₃ V) :
    UsesNoNeg (.neg φ) ↔ False := Iff.rfl

/-- `UsesNoNeg` on a conjunction `and φ ψ`. -/
@[simp, grind =] lemma usesNoNeg_and {V : Type*} (φ ψ : PropFormula₃ V) :
    UsesNoNeg (.and φ ψ) ↔ UsesNoNeg φ ∧ UsesNoNeg ψ := Iff.rfl

/-- `UsesNoNeg` on a disjunction `or φ ψ`. -/
@[simp, grind =] lemma usesNoNeg_or {V : Type*} (φ ψ : PropFormula₃ V) :
    UsesNoNeg (.or φ ψ) ↔ UsesNoNeg φ ∧ UsesNoNeg ψ := Iff.rfl

/-- `UsesNoNeg` on a Łukasiewicz implication `limp φ ψ`. -/
@[simp, grind =] lemma usesNoNeg_limp {V : Type*} (φ ψ : PropFormula₃ V) :
    UsesNoNeg (.limp φ ψ) ↔ UsesNoNeg φ ∧ UsesNoNeg ψ := Iff.rfl

/-- `UsesNoNeg` on a Kleene implication `kimp φ ψ`. -/
@[simp, grind =] lemma usesNoNeg_kimp {V : Type*} (φ ψ : PropFormula₃ V) :
    UsesNoNeg (.kimp φ ψ) ↔ UsesNoNeg φ ∧ UsesNoNeg ψ := Iff.rfl

/-- Under the all-true valuation `fun _ ↦ TriVal.one`, every negation-free $\Phi_3$-formula
evaluates to `TriVal.one`. -/
theorem eval₃_all_one_of_usesNoNeg {V : Type*} {φ : PropFormula₃ V} (h : UsesNoNeg φ) :
    eval₃ (fun _ ↦ .one) φ = .one := by
  induction φ with
  | var _ => rfl
  | neg _ => exact False.elim h
  | _ => simp_all

/-- Formula $\neg p$ is not semantically equivalent to any $\Phi_3$-formula built using only
$\wedge$, $\vee$, $\to_{\mathrm{K}}$, and $\to_{\mathrm{L}}$. -/
theorem not_semEquiv₃_neg_of_usesNoNeg {V : Type*} (p : V) {φ : PropFormula₃ V}
    (h : UsesNoNeg φ) : ¬ SemEquiv₃ (.neg (.var p)) φ := by
  rw [semEquiv₃_iff_forall_eval₃]; intro heq
  have h1 := heq (fun _ ↦ .one)
  rw [eval₃_neg, eval₃_var, TriVal.neg_one, eval₃_all_one_of_usesNoNeg h] at h1
  exact TriVal.noConfusion h1

/-- Single-variable specialization (`V = Unit`) of negation undefinability without $\neg$. -/
theorem not_semEquiv₃_neg_unit_of_usesNoNeg {φ : PropFormula₃ Unit} (h : UsesNoNeg φ) :
    ¬ SemEquiv₃ (.neg (.var ())) φ :=
  not_semEquiv₃_neg_of_usesNoNeg () h

/-- Two-variable specialization (`V = Fin 2`) of negation undefinability without $\neg$. -/
theorem not_semEquiv₃₂_neg_of_usesNoNeg {φ : PropFormula₃ (Fin 2)} (h : UsesNoNeg φ) :
    ¬ SemEquiv₃₂ (.neg (.var 0)) φ := by
  rw [← semEquiv₃_fin2_iff_semEquiv₃₂]
  exact not_semEquiv₃_neg_of_usesNoNeg 0 h

/-! ### Positive definability equivalences -/

/-- Conjunction via negation and disjunction: $p \wedge q \equiv \neg(\neg p \vee \neg q)$. -/
theorem semEquiv₃_and_neg_or {V : Type*} (p q : V) :
    SemEquiv₃ (.and (.var p) (.var q)) (.neg (.or (.neg (.var p)) (.neg (.var q)))) := by
  rw [semEquiv₃_iff_forall_eval₃]; intro v
  simp only [eval₃_and, eval₃_neg, eval₃_or, eval₃_var]; cases v p <;> cases v q <;> simp

/-- Conjunction via negation and Kleene implication:
$p \wedge q \equiv \neg(p \to_{\mathrm{K}} \neg q)$. -/
theorem semEquiv₃_and_neg_kimp {V : Type*} (p q : V) :
    SemEquiv₃ (.and (.var p) (.var q)) (.neg (.kimp (.var p) (.neg (.var q)))) := by
  rw [semEquiv₃_iff_forall_eval₃]; intro v
  simp only [eval₃_and, eval₃_neg, eval₃_kimp, eval₃_var]; cases v p <;> cases v q <;> simp

/-- Conjunction via negation and Łukasiewicz implication:
$p \wedge q \equiv \neg(p \to_{\mathrm{L}} \neg(p \to_{\mathrm{L}} q))$. -/
theorem semEquiv₃_and_neg_limp {V : Type*} (p q : V) :
    SemEquiv₃ (.and (.var p) (.var q))
      (.neg (.limp (.var p) (.neg (.limp (.var p) (.var q))))) := by
  rw [semEquiv₃_iff_forall_eval₃]; intro v
  simp only [eval₃_and, eval₃_neg, eval₃_limp, eval₃_var]; cases v p <;> cases v q <;> simp

/-- Disjunction via negation and conjunction: $p \vee q \equiv \neg(\neg p \wedge \neg q)$. -/
theorem semEquiv₃_or_neg_and {V : Type*} (p q : V) :
    SemEquiv₃ (.or (.var p) (.var q)) (.neg (.and (.neg (.var p)) (.neg (.var q)))) := by
  rw [semEquiv₃_iff_forall_eval₃]; intro v
  simp only [eval₃_or, eval₃_neg, eval₃_and, eval₃_var]; cases v p <;> cases v q <;> simp

/-- Disjunction via negation and Kleene implication: $p \vee q \equiv \neg p \to_{\mathrm{K}} q$. -/
theorem semEquiv₃_or_neg_kimp {V : Type*} (p q : V) :
    SemEquiv₃ (.or (.var p) (.var q)) (.kimp (.neg (.var p)) (.var q)) := by
  rw [semEquiv₃_iff_forall_eval₃]; intro v
  simp only [eval₃_or, eval₃_kimp, eval₃_neg, eval₃_var]; cases v p <;> cases v q <;> simp

/-- Disjunction solely via Łukasiewicz implication:
$p \vee q \equiv (p \to_{\mathrm{L}} q) \to_{\mathrm{L}} q$. -/
theorem semEquiv₃_or_limp_limp {V : Type*} (p q : V) :
    SemEquiv₃ (.or (.var p) (.var q)) (.limp (.limp (.var p) (.var q)) (.var q)) := by
  rw [semEquiv₃_iff_forall_eval₃]; intro v
  simp only [eval₃_or, eval₃_limp, eval₃_var]; cases v p <;> cases v q <;> simp

/-- Kleene implication via negation and disjunction: $p \to_{\mathrm{K}} q \equiv \neg p \vee q$. -/
theorem semEquiv₃_kimp_neg_or {V : Type*} (p q : V) :
    SemEquiv₃ (.kimp (.var p) (.var q)) (.or (.neg (.var p)) (.var q)) := by
  rw [semEquiv₃_iff_forall_eval₃]; intro v
  simp only [eval₃_kimp, eval₃_or, eval₃_neg, eval₃_var]; cases v p <;> cases v q <;> simp

/-- Kleene implication via negation and conjunction:
$p \to_{\mathrm{K}} q \equiv \neg(p \wedge \neg q)$. -/
theorem semEquiv₃_kimp_neg_and {V : Type*} (p q : V) :
    SemEquiv₃ (.kimp (.var p) (.var q)) (.neg (.and (.var p) (.neg (.var q)))) := by
  rw [semEquiv₃_iff_forall_eval₃]; intro v
  simp only [eval₃_kimp, eval₃_neg, eval₃_and, eval₃_var]; cases v p <;> cases v q <;> simp

/-- Kleene implication via negation and Łukasiewicz implication:
$p \to_{\mathrm{K}} q \equiv p \to_{\mathrm{L}} \neg(p \to_{\mathrm{L}} \neg q)$. -/
theorem semEquiv₃_kimp_limp_neg_limp {V : Type*} (p q : V) :
    SemEquiv₃ (.kimp (.var p) (.var q))
      (.limp (.var p) (.neg (.limp (.var p) (.neg (.var q))))) := by
  rw [semEquiv₃_iff_forall_eval₃]; intro v
  simp only [eval₃_kimp, eval₃_limp, eval₃_neg, eval₃_var]; cases v p <;> cases v q <;> simp

end Papers.arxiv_2208_04422
