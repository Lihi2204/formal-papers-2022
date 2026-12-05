module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Extensions and congruences of partial lattices",
arXiv:2201.06046 (v1), https://arxiv.org/abs/2201.06046. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Order.Lattice.IteratedOrdinalSum
public import Papers.arxiv_2201_06046.Congruence

import Mathlib.Tactic.FinCases

/-!
# Section 5 Examples: Two-Point Extensions and Quotient Partial Lattices

This module formalizes Section 5 ("Examples", Examples 5.1–5.4, Figures 4–18) of Ivan Chajda and
Helmut Länger, *Extensions and congruences of partial lattices* (`arXiv:2201.06046v1`), illustrating
two-point extensions $\mathbf{L}^*$ and quotient partial lattices $\mathbf{L}/E$:

1. **Example 5.1 (Figures 4–8)**: On `Ex51L` ($a < c$, $b$ incomparable to $a, c$),
   $\mathbf{L}^* \simeq_o \mathbf{N}_5$ (`PentagonN5`). For $E = \{a, c\}^2 \cup \{b\}^2$,
   $\Theta(E) = \{0_{\mathbf{L}^*\}^2 \cup \{a, c\}^2 \cup \{b\}^2 \cup \{1_{\mathbf{L}^*\}^2$,
   $\mathbf{L}/E$ is the two-element antichain, and
   $(\mathbf{L}/E)^* \simeq_o \mathbf{L}^*/\Theta(E)$ is the four-element diamond lattice.
2. **Example 5.2 (, Figures 9–13)**: On `Ex52L` ($a < c$, $b < c$, $b < d$, with $a, d$
   incomparable), $E = \{a\}^2 \cup \{b, d\}^2 \cup \{c\}^2$ has
   $\Theta(E) = \{0_{\mathbf{L}^*\}^2 \cup \{a\}^2 \cup \{b, d\}^2 \cup \{c, 1_{\mathbf{L}^*\}^2$.
   In $\mathbf{L}/E$, $[a]E \vee [d]E = [c]E$ is defined while $[a]E \wedge [d]E$ is undefined, so
   $0_{(\mathbf{L}/E)^*} \in (L/E)^*$ and $1_{(\mathbf{L}/E)^*} \notin (L/E)^*$.
3. **Example 5.3 (Figures 14–16)**: On `Ex52L`, $E = \{a, c\}^2 \cup \{b\}^2 \cup \{d\}^2$ has
   $\Theta(E) = \{0_{\mathbf{L}^*}, b\}^2 \cup \{a, c\}^2 \cup \{d\}^2 \cup \{1_{\mathbf{L}^*\}^2$.
   In $\mathbf{L}/E$, $[a]E \wedge [d]E = [b]E = [a]E \wedge [b]E$ are defined while
   $[a]E \vee [d]E$ is undefined, so $0_{(\mathbf{L}/E)^*} \notin (L/E)^*$ and
   $1_{(\mathbf{L}/E)^*} \in (L/E)^*$.
4. **Example 5.4 (Figures 17–18)**: On `Ex52L`, $E = \{a\}^2 \cup \{b, c\}^2 \cup \{d\}^2$ has
   $\Theta(E) = \{0_{\mathbf{L}^*}, a\}^2 \cup \{b, c\}^2 \cup \{d, 1_{\mathbf{L}^*\}^2$. The
   quotient $\mathbf{L}/E$ is a three-element chain, so $(\mathbf{L}/E)^* \cong \mathbf{L}/E$
   and $0_{(\mathbf{L}/E)^*}, 1_{(\mathbf{L}/E)^*} \notin (L/E)^*$.

## Main declarations

* `Ex51L`, `Ex51L.instPartialLattice`, `twoPointExtEx51LOrderIsoPentagonN5`, `ex51Theta`,
  `ex51Con`, `ex51Con_theta`, `ex51Con_apply`, `ex51QuotientEquivBool`,
  `twoPointExtEx51QuotientOrderIsoDiamond`, `ex51ThetaQuotientOrderIsoDiamond`,
  `twoPointExtEx51QuotientOrderIso`: Example 5.1 (Figures 4–8).
* `Ex52L`, `Ex52L.instPartialLattice`, `ex52Theta`, `ex52Con`, `ex52Con_theta`,
  `ex52Con_apply`, `ex52QuotientEquivFin3`, `twoPointExtEx52QuotientOrderIsoDiamond`,
  `ex52ThetaQuotientOrderIsoDiamond`, `twoPointExtEx52QuotientOrderIso`: Example 5.2 (Figures 9–13).
* `ex53Theta`, `ex53Con`, `ex53Con_theta`, `ex53Con_apply`, `ex53QuotientEquivFin3`,
  `twoPointExtEx53QuotientOrderIsoDiamond`, `ex53ThetaQuotientOrderIsoDiamond`,
  `twoPointExtEx53QuotientOrderIso`: Example 5.3 (Figures 14–16).
* `ex54Theta`, `ex54Con`, `ex54Con_theta`, `ex54Con_apply`, `ex54QuotientOrderIsoFin3`,
  `twoPointExtEx54QuotientIsoSelf`, `twoPointExtEx54QuotientOrderIsoFin3`,
  `ex54ThetaQuotientOrderIsoFin3`, `twoPointExtEx54QuotientOrderIso`: Example 5.4 (Figures 17–18).

## Source correspondence

* Example 5.1, Figures 4–8 (`main.tex` lines 642–757): `Ex51L`, `card_twoPointExt_ex51L`,
  `twoPointExtEx51LOrderIsoPentagonN5`, `ex51Theta`, `ex51Con`, `ex51Con_theta`,
  `ex51QuotientEquivBool`, `card_ex51Quotient`, `ex51Quotient_not_isTotalSup`,
  `ex51Quotient_not_isTotalInf`, `card_twoPointExt_ex51Quotient`,
  `twoPointExtEx51QuotientOrderIsoDiamond`, `ex51ThetaQuotientOrderIsoDiamond`,
  `twoPointExtEx51QuotientOrderIso`.
* Example 5.2, Figures 9–13 (`main.tex` lines 759–885): `Ex52L`,
  `card_twoPointExt_ex52L`, `ex52Theta`, `ex52Con`, `ex52Con_theta`, `ex52_psup_a_d_quotient`,
  `ex52QuotientEquivFin3`, `card_ex52Quotient`, `ex52Quotient_not_isTotalInf`,
  `ex52Quotient_isTotalSup`, `card_twoPointExt_ex52Quotient`,
  `twoPointExtEx52QuotientOrderIsoDiamond`, `ex52ThetaQuotientOrderIsoDiamond`,
  `twoPointExtEx52QuotientOrderIso`.
* Example 5.3, Figures 14–16 (`main.tex` lines 887–959): `ex53Theta`, `ex53Con`, `ex53Con_theta`,
  `ex53_pinf_exists_quotient`, `ex53QuotientEquivFin3`, `card_ex53Quotient`,
  `ex53Quotient_isTotalInf`, `ex53Quotient_not_isTotalSup`, `card_twoPointExt_ex53Quotient`,
  `twoPointExtEx53QuotientOrderIsoDiamond`, `ex53ThetaQuotientOrderIsoDiamond`,
  `twoPointExtEx53QuotientOrderIso`.
* Example 5.4, Figures 17–18 (`main.tex` lines 963–1000): `ex54Theta`, `ex54Con`, `ex54Con_theta`,
  `ex54QuotientOrderIsoFin3`, `card_ex54Quotient`, `ex54Quotient_isTotalSup`,
  `ex54Quotient_isTotalInf`, `twoPointExtEx54QuotientIsoSelf`, `card_twoPointExt_ex54Quotient`,
  `twoPointExtEx54QuotientOrderIsoFin3`, `ex54ThetaQuotientOrderIsoFin3`,
  `twoPointExtEx54QuotientOrderIso`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06046

/-! ### 1. Example 5.1 (Figures 4–8) -/

/-- Three-element carrier `{a, b, c}` of the partial lattice $\mathbf{L}$ depicted in Figure 4 of
Example 5.1 (`a < c`, with `b` incomparable to both `a` and `c`). -/
inductive Ex51L : Type
  /-- Bottom element `a` of the left two-chain `a < c`. -/
  | a : Ex51L
  /-- Isolated element `b` incomparable with `a` and `c`. -/
  | b : Ex51L
  /-- Top element `c` of the left two-chain `a < c`. -/
  | c : Ex51L
  deriving DecidableEq

namespace Ex51L

/-- Equivalence between `Ex51L` and `Fin 3`. -/
def equivFin3 : Ex51L ≃ Fin 3 where
  toFun | .a => 0 | .b => 1 | .c => 2
  invFun | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨2, _⟩ => .c
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Ex51L`. -/
instance instFintype : Fintype Ex51L :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- `Ex51L` has cardinality `3`. -/
@[simp, grind =]
theorem card_eq : Fintype.card Ex51L = 3 := by
  rw [Fintype.card_congr equivFin3, Fintype.card_fin]

/-- Partial join operation on `Ex51L`: defined on `{a, c}` and diagonal pairs, and undefined
whenever `b` is paired with `a` or `c`. -/
def psupFun : Ex51L → Ex51L → Option Ex51L
  | .a, .a => some .a
  | .a, .c | .c, .a | .c, .c => some .c
  | .b, .b => some .b
  | _, _ => none

/-- Partial meet operation on `Ex51L`: defined on `{a, c}` and diagonal pairs, and undefined
whenever `b` is paired with `a` or `c`. -/
def pinfFun : Ex51L → Ex51L → Option Ex51L
  | .a, .a | .a, .c | .c, .a => some .a
  | .c, .c => some .c
  | .b, .b => some .b
  | _, _ => none

/-- `PartialLattice` instance on `Ex51L` realizing Figure 4. -/
instance instPartialLattice : PartialLattice Ex51L where
  psup := psupFun
  pinf := pinfFun
  psup_idem x := by cases x <;> rfl
  pinf_idem x := by cases x <;> rfl
  psup_comm x y := by cases x <;> cases y <;> rfl
  pinf_comm x y := by cases x <;> cases y <;> rfl
  psup_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  pinf_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  pinf_of_psup_eq_left {x y} h := by
    cases x <;> cases y <;> first | rfl | exact (nomatch h)
  psup_of_pinf_eq_left {x y} h := by
    cases x <;> cases y <;> first | rfl | exact (nomatch h)

/-- Definitional evaluation of `PartialLattice.psup` on `Ex51L`. -/
@[simp, grind =]
theorem psup_eq (x y : Ex51L) : PartialLattice.psup x y = psupFun x y := rfl

/-- Definitional evaluation of `PartialLattice.pinf` on `Ex51L`. -/
@[simp, grind =]
theorem pinf_eq (x y : Ex51L) : PartialLattice.pinf x y = pinfFun x y := rfl

/-- Partial join is not everywhere defined on `Ex51L` (`psup a b = none`), so
$1_{\mathbf{L}^*} \in L^*$. -/
theorem not_isTotalSup : ¬ PartialLattice.IsTotalSup Ex51L := by
  intro h; have hab := h .a .b; cases hab

/-- Partial meet is not everywhere defined on `Ex51L` (`pinf a b = none`), so
$0_{\mathbf{L}^*} \in L^*$. -/
theorem not_isTotalInf : ¬ PartialLattice.IsTotalInf Ex51L := by
  intro h; have hab := h .a .b; cases hab

/-- Kernel decidability of `PartialLattice.IsTotalSup Ex51L`. -/
instance instDecidableIsTotalSup : Decidable (PartialLattice.IsTotalSup Ex51L) :=
  isFalse not_isTotalSup

/-- Kernel decidability of `PartialLattice.IsTotalInf Ex51L`. -/
instance instDecidableIsTotalInf : Decidable (PartialLattice.IsTotalInf Ex51L) :=
  isFalse not_isTotalInf

end Ex51L

/-- The two-point extension $\mathbf{L}^*$ of `Ex51L` has cardinality `5`. -/
@[simp, grind =]
theorem card_twoPointExt_ex51L : Fintype.card (TwoPointExt Ex51L) = 5 := by
  rw [TwoPointExt.card_eq_of_not_total Ex51L.not_isTotalInf Ex51L.not_isTotalSup, Ex51L.card_eq]

private def ex51ExtEquivFin5 : TwoPointExt Ex51L ≃ Fin 5 where
  toFun | .bot _ => 0 | .coe .a => 1 | .coe .b => 2 | .coe .c => 3 | .top _ => 4
  invFun
    | ⟨0, _⟩ => .bot Ex51L.not_isTotalInf | ⟨1, _⟩ => .coe .a | ⟨2, _⟩ => .coe .b
    | ⟨3, _⟩ => .coe .c | ⟨4, _⟩ => .top Ex51L.not_isTotalSup
  left_inv x := by cases x with | bot _ | top _ => rfl | coe u => cases u <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma pentagonN5_le_top (u : PentagonN5) : u ≤ .top := by
  rw [← sup_eq_right]; cases u <;> rfl

private lemma pentagonN5_bot_le (u : PentagonN5) : .bot ≤ u := by
  rw [← sup_eq_right]; cases u <;> rfl

private lemma pentagonN5_not_top_le_of_ne_top {u : PentagonN5} (hu : u ≠ .top) :
    ¬ (PentagonN5.top ≤ u) := by
  rw [← sup_eq_right]
  cases u with | top => exact (hu rfl).elim | bot | a | b | c => intro h; cases h

private lemma pentagonN5_not_le_bot_of_ne_bot {u : PentagonN5} (hu : u ≠ .bot) :
    ¬ (u ≤ PentagonN5.bot) := by
  rw [← sup_eq_right]
  cases u with | bot => exact (hu rfl).elim | a | b | c | top => intro h; cases h

/-- Canonical order isomorphism $\mathbf{L}^* \simeq_o \mathbf{N}_5$ between the two-point
extension of `Ex51L` (Figure 5) and the five-element pentagon lattice `PentagonN5`. -/
@[expose]
def twoPointExtEx51LOrderIsoPentagonN5 : TwoPointExt Ex51L ≃o PentagonN5 where
  toFun | .bot _ => .bot | .coe .a => .a | .coe .c => .b | .coe .b => .c | .top _ => .top
  invFun
    | .bot => .bot Ex51L.not_isTotalInf | .a => .coe .a | .b => .coe .c
    | .c => .coe .b | .top => .top Ex51L.not_isTotalSup
  left_inv x := by cases x with | bot _ | top _ => rfl | coe u => cases u <;> rfl
  right_inv y := by cases y <;> rfl
  map_rel_iff' {x y} := by
    cases x with
    | bot _ => exact iff_of_true (pentagonN5_bot_le _) (TwoPointExt.bot_le _ _)
    | top hx =>
      cases y with
      | bot hy =>
        exact iff_of_false (pentagonN5_not_top_le_of_ne_top (fun h ↦ by cases h))
          (TwoPointExt.not_top_le_bot hx hy)
      | top hy => have heq : TwoPointExt.top hx = TwoPointExt.top hy := rfl; simp [heq]
      | coe v =>
        refine iff_of_false (pentagonN5_not_top_le_of_ne_top ?_) (TwoPointExt.not_top_le_coe hx v)
        cases v <;> intro h <;> cases h
    | coe u =>
      cases y with
      | bot hy =>
        refine iff_of_false (pentagonN5_not_le_bot_of_ne_bot ?_) (TwoPointExt.not_coe_le_bot u hy)
        cases u <;> intro h <;> cases h
      | top hy => exact iff_of_true (pentagonN5_le_top _) (TwoPointExt.le_top _ hy)
      | coe v =>
        rw [TwoPointExt.coe_le_coe, PartialLattice.le_iff_psup, ← sup_eq_right]
        cases u <;> cases v <;> decide

/-- `twoPointExtEx51LOrderIsoPentagonN5` maps `bot _` to `PentagonN5.bot`. -/
@[simp, grind =]
theorem twoPointExtEx51LOrderIsoPentagonN5_bot (h : ¬ PartialLattice.IsTotalInf Ex51L) :
    twoPointExtEx51LOrderIsoPentagonN5 (.bot h) = .bot := rfl

/-- `twoPointExtEx51LOrderIsoPentagonN5` maps `coe a` to `PentagonN5.a`. -/
@[simp, grind =]
theorem twoPointExtEx51LOrderIsoPentagonN5_coe_a :
    twoPointExtEx51LOrderIsoPentagonN5 (.coe .a) = .a := rfl

/-- `twoPointExtEx51LOrderIsoPentagonN5` maps `coe c` to `PentagonN5.b`. -/
@[simp, grind =]
theorem twoPointExtEx51LOrderIsoPentagonN5_coe_c :
    twoPointExtEx51LOrderIsoPentagonN5 (.coe .c) = .b := rfl

/-- `twoPointExtEx51LOrderIsoPentagonN5` maps `coe b` to `PentagonN5.c`. -/
@[simp, grind =]
theorem twoPointExtEx51LOrderIsoPentagonN5_coe_b :
    twoPointExtEx51LOrderIsoPentagonN5 (.coe .b) = .c := rfl

/-- `twoPointExtEx51LOrderIsoPentagonN5` maps `top _` to `PentagonN5.top`. -/
@[simp, grind =]
theorem twoPointExtEx51LOrderIsoPentagonN5_top (h : ¬ PartialLattice.IsTotalSup Ex51L) :
    twoPointExtEx51LOrderIsoPentagonN5 (.top h) = .top := rfl

private def ex51ThetaBool : Fin 5 → Fin 5 → Bool
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => true
  | 1, 3 | 3, 1 => true
  | _, _ => false

private def ex51ThetaRel (u v : TwoPointExt Ex51L) : Prop :=
  ex51ThetaBool (ex51ExtEquivFin5 u) (ex51ExtEquivFin5 v) = true

private lemma ex51ThetaRel_iff (u v : TwoPointExt Ex51L) :
    ex51ThetaRel u v ↔ u = v ∨ (u = .coe .a ∧ v = .coe .c) ∨ (u = .coe .c ∧ v = .coe .a) := by
  obtain ⟨i, rfl⟩ := ex51ExtEquivFin5.symm.surjective u
  obtain ⟨j, rfl⟩ := ex51ExtEquivFin5.symm.surjective v
  fin_cases i <;> fin_cases j <;>
    simp [ex51ThetaRel, ex51ExtEquivFin5, ex51ThetaBool]

/-- The lattice congruence $\Theta(E) = \{0_{\mathbf{L}^*\}^2 \cup \{a, c\}^2 \cup \{b\}^2 \cup
\{1_{\mathbf{L}^*\}^2$ on `TwoPointExt Ex51L`. -/
def ex51Theta : LatticeCon (TwoPointExt Ex51L) where
  r := ex51ThetaRel
  iseqv :=
    { refl := fun x ↦ by
        obtain ⟨i, rfl⟩ := ex51ExtEquivFin5.symm.surjective x
        simp only [ex51ThetaRel, ex51ExtEquivFin5, Equiv.coe_fn_symm_mk]; revert i; decide
      symm := fun {x y} ↦ by
        obtain ⟨i, rfl⟩ := ex51ExtEquivFin5.symm.surjective x
        obtain ⟨j, rfl⟩ := ex51ExtEquivFin5.symm.surjective y
        simp only [ex51ThetaRel, ex51ExtEquivFin5, Equiv.coe_fn_symm_mk]; revert i j; decide
      trans := fun {x y z} ↦ by
        obtain ⟨i, rfl⟩ := ex51ExtEquivFin5.symm.surjective x
        obtain ⟨j, rfl⟩ := ex51ExtEquivFin5.symm.surjective y
        obtain ⟨k, rfl⟩ := ex51ExtEquivFin5.symm.surjective z
        simp only [ex51ThetaRel, ex51ExtEquivFin5, Equiv.coe_fn_symm_mk]; revert i j k; decide }
  sup {w x y z} := by
    obtain ⟨i, rfl⟩ := ex51ExtEquivFin5.symm.surjective w
    obtain ⟨j, rfl⟩ := ex51ExtEquivFin5.symm.surjective x
    obtain ⟨k, rfl⟩ := ex51ExtEquivFin5.symm.surjective y
    obtain ⟨l, rfl⟩ := ex51ExtEquivFin5.symm.surjective z
    simp only [ex51ThetaRel, ex51ExtEquivFin5, Equiv.coe_fn_symm_mk]; revert i j k l; decide
  inf {w x y z} := by
    obtain ⟨i, rfl⟩ := ex51ExtEquivFin5.symm.surjective w
    obtain ⟨j, rfl⟩ := ex51ExtEquivFin5.symm.surjective x
    obtain ⟨k, rfl⟩ := ex51ExtEquivFin5.symm.surjective y
    obtain ⟨l, rfl⟩ := ex51ExtEquivFin5.symm.surjective z
    simp only [ex51ThetaRel, ex51ExtEquivFin5, Equiv.coe_fn_symm_mk]; revert i j k l; decide

/-- Definitional relation of `ex51Theta`. -/
theorem ex51Theta_def :
    (ex51Theta : TwoPointExt Ex51L → TwoPointExt Ex51L → Prop) =
      fun u v ↦ u = v ∨ (u = .coe .a ∧ v = .coe .c) ∨ (u = .coe .c ∧ v = .coe .a) := by
  funext u v; exact propext (ex51ThetaRel_iff u v)

/-- Relational evaluation of `ex51Theta`: $\Theta(E) = \{0_{\mathbf{L}^*\}^2 \cup \{a, c\}^2 \cup
\{b\}^2 \cup \{1_{\mathbf{L}^*\}^2$. -/
@[simp, grind =]
theorem ex51Theta_apply (u v : TwoPointExt Ex51L) :
    ex51Theta u v ↔ u = v ∨ (u = .coe .a ∧ v = .coe .c) ∨ (u = .coe .c ∧ v = .coe .a) :=
  ex51ThetaRel_iff u v

/-- The partial lattice congruence $E = \{a, c\}^2 \cup \{b\}^2$ on `Ex51L`. -/
@[expose]
def ex51Con : PartialLatticeCon Ex51L :=
  PartialLatticeCon.ofLatticeCon ex51Theta

/-- Definitional unfolding of `ex51Con`. -/
theorem ex51Con_def : ex51Con = PartialLatticeCon.ofLatticeCon ex51Theta := rfl

/-- Relational characterization of `ex51Con`:
$\Theta(E) \cap L^2 = E = \{a, c\}^2 \cup \{b\}^2$. -/
@[simp, grind =]
theorem ex51Con_apply (x y : Ex51L) :
    ex51Con x y ↔ x = y ∨ (x = .a ∧ y = .c) ∨ (x = .c ∧ y = .a) := by
  rw [ex51Con_def, PartialLatticeCon.ofLatticeCon_apply, ex51Theta_apply]; simp

/-- The lattice congruence generated by `ex51Con` on `TwoPointExt Ex51L` is `ex51Theta`. -/
theorem ex51Con_theta : ex51Con.theta = ex51Theta := by
  refine le_antisymm (PartialLatticeCon.thetaOfRel_le_iff.mpr fun _ _ h ↦ h) fun u v huv ↦ ?_
  rcases (ex51Theta_apply u v).mp huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ex51Con.theta.refl _
  · exact PartialLatticeCon.thetaOfRel_of_rel
      ((ex51Con_apply .a .c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact PartialLatticeCon.thetaOfRel_of_rel
      ((ex51Con_apply .c .a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

private def ex51QuotientToBool : Ex51L → Bool
  | .a | .c => false
  | .b => true

/-- Bijection between `Quotient ex51Con.toSetoid` (Figure 6) and `Bool`, identifying `[a]E = [c]E`
with `false` and `[b]E` with `true`. -/
def ex51QuotientEquivBool : Quotient ex51Con.toSetoid ≃ Bool where
  toFun := Quotient.lift ex51QuotientToBool fun x y hxy ↦ by
    cases x <;> cases y <;> first | rfl | exact (nomatch hxy)
  invFun
    | false => Quotient.mk ex51Con.toSetoid .a
    | true => Quotient.mk ex51Con.toSetoid .b
  left_inv q := by
    rcases Quotient.exists_rep q with ⟨x, rfl⟩
    cases x with
    | a | b => rfl
    | c => exact Quotient.sound ((ex51Con_apply .a .c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  right_inv b := by cases b <;> rfl

/-- `Fintype` instance on `Quotient ex51Con.toSetoid`. -/
instance instFintypeQuotientEx51Con : Fintype (Quotient ex51Con.toSetoid) :=
  Fintype.ofEquiv Bool ex51QuotientEquivBool.symm

/-- The quotient partial lattice $\mathbf{L}/E$ in Example 5.1 has cardinality `2`. -/
@[simp, grind =]
theorem card_ex51Quotient : Fintype.card (Quotient ex51Con.toSetoid) = 2 := by
  rw [Fintype.card_congr ex51QuotientEquivBool, Fintype.card_bool]

/-- In $\mathbf{L}/E$ (Figure 6), the partial join $[a]E \vee [b]E$ is undefined (`none`). -/
theorem ex51_psup_a_b_quotient :
    PartialLattice.psup (Quotient.mk ex51Con.toSetoid .a) (Quotient.mk ex51Con.toSetoid .b) =
      none := by
  rw [PartialLatticeCon.psup_quotient_eq]
  refine PartialLatticeCon.psupQuot_mk_eq_none_of_empty ex51Con
    (PartialLattice.psup_eq_none_iff_empty.mp rfl) Ex51L.not_isTotalSup fun z hz ↦ ?_
  rw [ex51Con_theta, ex51Theta_apply] at hz
  rcases hz with rfl | ⟨_, h⟩ | ⟨_, h⟩ <;> first | rfl | cases h

/-- In $\mathbf{L}/E$ (Figure 6), the partial meet $[a]E \wedge [b]E$ is undefined (`none`). -/
theorem ex51_pinf_a_b_quotient :
    PartialLattice.pinf (Quotient.mk ex51Con.toSetoid .a) (Quotient.mk ex51Con.toSetoid .b) =
      none := by
  rw [PartialLatticeCon.pinf_quotient_eq]
  refine PartialLatticeCon.pinfQuot_mk_eq_none_of_empty ex51Con
    (PartialLattice.pinf_eq_none_iff_empty.mp rfl) Ex51L.not_isTotalInf fun z hz ↦ ?_
  rw [ex51Con_theta, ex51Theta_apply] at hz
  rcases hz with rfl | ⟨_, h⟩ | ⟨_, h⟩ <;> first | rfl | cases h

/-- Partial join is not everywhere defined on $\mathbf{L}/E$, so
$1_{(\mathbf{L}/E)^*} \in (L/E)^*$. -/
theorem ex51Quotient_not_isTotalSup :
    ¬ PartialLattice.IsTotalSup (Quotient ex51Con.toSetoid) := by
  intro h
  have hab := h (Quotient.mk ex51Con.toSetoid .a) (Quotient.mk ex51Con.toSetoid .b)
  rw [ex51_psup_a_b_quotient] at hab; cases hab

/-- Partial meet is not everywhere defined on $\mathbf{L}/E$, so
$0_{(\mathbf{L}/E)^*} \in (L/E)^*$. -/
theorem ex51Quotient_not_isTotalInf :
    ¬ PartialLattice.IsTotalInf (Quotient ex51Con.toSetoid) := by
  intro h
  have hab := h (Quotient.mk ex51Con.toSetoid .a) (Quotient.mk ex51Con.toSetoid .b)
  rw [ex51_pinf_a_b_quotient] at hab; cases hab

/-- Kernel decidability of `PartialLattice.IsTotalSup (Quotient ex51Con.toSetoid)`. -/
instance instDecidableIsTotalSupEx51Quotient :
    Decidable (PartialLattice.IsTotalSup (Quotient ex51Con.toSetoid)) :=
  isFalse ex51Quotient_not_isTotalSup

/-- Kernel decidability of `PartialLattice.IsTotalInf (Quotient ex51Con.toSetoid)`. -/
instance instDecidableIsTotalInfEx51Quotient :
    Decidable (PartialLattice.IsTotalInf (Quotient ex51Con.toSetoid)) :=
  isFalse ex51Quotient_not_isTotalInf

/-- The two-point extension $(\mathbf{L}/E)^*$ in Example 5.1 (Figure 7) has cardinality `4`. -/
@[simp, grind =]
theorem card_twoPointExt_ex51Quotient :
    Fintype.card (TwoPointExt (Quotient ex51Con.toSetoid)) = 4 := by
  rw [TwoPointExt.card_eq_of_not_total ex51Quotient_not_isTotalInf ex51Quotient_not_isTotalSup,
    card_ex51Quotient]

/-- Order isomorphism between $(\mathbf{L}/E)^*$ (Figure 7) and the four-element diamond lattice
`Bool × Bool`. -/
def twoPointExtEx51QuotientOrderIsoDiamond :
    TwoPointExt (Quotient ex51Con.toSetoid) ≃o Bool × Bool where
  toFun
    | .bot _ => (false, false)
    | .coe q => if ex51QuotientEquivBool q then (false, true) else (true, false)
    | .top _ => (true, true)
  invFun
    | (false, false) => .bot ex51Quotient_not_isTotalInf
    | (true, false) => .coe (Quotient.mk ex51Con.toSetoid .a)
    | (false, true) => .coe (Quotient.mk ex51Con.toSetoid .b)
    | (true, true) => .top ex51Quotient_not_isTotalSup
  left_inv x := by
    cases x with
    | bot _ | top _ => rfl
    | coe q => obtain ⟨b, rfl⟩ := ex51QuotientEquivBool.symm.surjective q; cases b <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  map_rel_iff' {x y} := by
    cases x with
    | bot _ =>
      exact iff_of_true (Prod.mk_le_mk.mpr ⟨Bool.false_le _, Bool.false_le _⟩)
        (TwoPointExt.bot_le _ _)
    | top hx =>
      cases y with
      | bot hy => simp [TwoPointExt.not_top_le_bot]
      | top hy =>
        have heq : TwoPointExt.top hx = TwoPointExt.top hy := rfl
        simp [heq]
      | coe q =>
        obtain ⟨b, rfl⟩ := ex51QuotientEquivBool.symm.surjective q
        cases b <;> simp [TwoPointExt.not_top_le_coe]
    | coe q₁ =>
      obtain ⟨b₁, rfl⟩ := ex51QuotientEquivBool.symm.surjective q₁
      cases y with
      | bot hy => cases b₁ <;> simp [TwoPointExt.not_coe_le_bot]
      | top hy =>
        refine iff_of_true ?_ (TwoPointExt.le_top _ hy)
        cases b₁ <;> exact Prod.mk_le_mk.mpr ⟨Bool.le_true _, Bool.le_true _⟩
      | coe q₂ =>
        obtain ⟨b₂, rfl⟩ := ex51QuotientEquivBool.symm.surjective q₂
        rw [TwoPointExt.coe_le_coe, PartialLattice.le_iff_psup]
        cases b₁ <;> cases b₂ <;>
          simp only [ex51QuotientEquivBool, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
            Quotient.lift_mk, ex51QuotientToBool, Bool.false_eq_true, ↓reduceIte,
            PartialLattice.psup_self, ex51_psup_a_b_quotient]
        · simp
        · simp
        · rw [PartialLattice.psup_comm, ex51_psup_a_b_quotient]; simp
        · simp

/-- Canonical order isomorphism $(\mathbf{L}/E)^* \simeq_o \mathbf{L}^*/\Theta(E)$ in Example 5.1
(Figures 7–8). -/
noncomputable def twoPointExtEx51QuotientOrderIso :
    TwoPointExt (Quotient ex51Con.toSetoid) ≃o ex51Con.theta.Quotient :=
  PartialLatticeCon.twoPointExtQuotientOrderIso ex51Con

/-- Order isomorphism between $\mathbf{L}^*/\Theta(E)$ (Figure 8) and the four-element diamond
lattice `Bool × Bool`. -/
noncomputable def ex51ThetaQuotientOrderIsoDiamond :
    ex51Con.theta.Quotient ≃o Bool × Bool :=
  twoPointExtEx51QuotientOrderIso.symm.trans twoPointExtEx51QuotientOrderIsoDiamond

/-- `Fintype` instance on `ex51Con.theta.Quotient`. -/
noncomputable instance instFintypeEx51ThetaQuotient : Fintype ex51Con.theta.Quotient :=
  Fintype.ofEquiv (Bool × Bool) ex51ThetaQuotientOrderIsoDiamond.toEquiv.symm

/-- The quotient lattice $\mathbf{L}^*/\Theta(E)$ in Example 5.1 (Figure 8) has cardinality `4`. -/
@[simp, grind =]
theorem card_ex51ThetaQuotient : Fintype.card ex51Con.theta.Quotient = 4 := by
  rw [Fintype.card_congr ex51ThetaQuotientOrderIsoDiamond.toEquiv, Fintype.card_prod,
    Fintype.card_bool]

/-! ### 2. Example 5.2 (Figures 9–13) -/

/-- Four-element carrier `{a, b, c, d}` of the partial lattice $\mathbf{L}$ depicted in Figure 9 of
Example 5.2 and reused in Examples 5.3 and 5.4 (`a < c`, `b < c`, `b < d`, with `a` and `d`
incomparable). -/
inductive Ex52L : Type
  /-- Element `a` with `a < c` and `a` incomparable to `b, d`. -/
  | a : Ex52L
  /-- Element `b` with `b < c` and `b < d`. -/
  | b : Ex52L
  /-- Element `c` covering `a` and `b`. -/
  | c : Ex52L
  /-- Element `d` covering `b` and incomparable to `a, c`. -/
  | d : Ex52L
  deriving DecidableEq

namespace Ex52L

/-- Equivalence between `Ex52L` and `Fin 4`. -/
def equivFin4 : Ex52L ≃ Fin 4 where
  toFun | .a => 0 | .b => 1 | .c => 2 | .d => 3
  invFun | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨2, _⟩ => .c | ⟨3, _⟩ => .d
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Ex52L`. -/
instance instFintype : Fintype Ex52L :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

/-- `Ex52L` has cardinality `4`. -/
@[simp, grind =]
theorem card_eq : Fintype.card Ex52L = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

/-- Partial join operation on `Ex52L`: `a ∨ b = c`, `b ∨ d = d`, order-comparable joins, and
`none` on `{a, d}` and `{c, d}`. -/
def psupFun : Ex52L → Ex52L → Option Ex52L
  | .a, .a => some .a
  | .b, .b => some .b
  | .a, .b | .b, .a | .a, .c | .c, .a | .b, .c | .c, .b | .c, .c => some .c
  | .b, .d | .d, .b | .d, .d => some .d
  | _, _ => none

/-- Partial meet operation on `Ex52L`: `a ∧ c = a`, `c ∧ d = b`, order-comparable meets, and
`none` on `{a, b}` and `{a, d}`. -/
def pinfFun : Ex52L → Ex52L → Option Ex52L
  | .a, .a | .a, .c | .c, .a => some .a
  | .b, .b | .b, .c | .c, .b | .b, .d | .d, .b | .c, .d | .d, .c => some .b
  | .c, .c => some .c
  | .d, .d => some .d
  | _, _ => none

/-- `PartialLattice` instance on `Ex52L` realizing Figure 9. -/
instance instPartialLattice : PartialLattice Ex52L where
  psup := psupFun
  pinf := pinfFun
  psup_idem x := by cases x <;> rfl
  pinf_idem x := by cases x <;> rfl
  psup_comm x y := by cases x <;> cases y <;> rfl
  pinf_comm x y := by cases x <;> cases y <;> rfl
  psup_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  pinf_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  pinf_of_psup_eq_left {x y} h := by
    cases x <;> cases y <;> first | rfl | exact (nomatch h)
  psup_of_pinf_eq_left {x y} h := by
    cases x <;> cases y <;> first | rfl | exact (nomatch h)

/-- Definitional evaluation of `PartialLattice.psup` on `Ex52L`. -/
@[simp, grind =]
theorem psup_eq (x y : Ex52L) : PartialLattice.psup x y = psupFun x y := rfl

/-- Definitional evaluation of `PartialLattice.pinf` on `Ex52L`. -/
@[simp, grind =]
theorem pinf_eq (x y : Ex52L) : PartialLattice.pinf x y = pinfFun x y := rfl

/-- Partial join is not everywhere defined on `Ex52L` (`psup a d = none`), so
$1_{\mathbf{L}^*} \in L^*$. -/
theorem not_isTotalSup : ¬ PartialLattice.IsTotalSup Ex52L := by
  intro h; have had := h .a .d; cases had

/-- Partial meet is not everywhere defined on `Ex52L` (`pinf a d = none`), so
$0_{\mathbf{L}^*} \in L^*$. -/
theorem not_isTotalInf : ¬ PartialLattice.IsTotalInf Ex52L := by
  intro h; have had := h .a .d; cases had

/-- Kernel decidability of `PartialLattice.IsTotalSup Ex52L`. -/
instance instDecidableIsTotalSup : Decidable (PartialLattice.IsTotalSup Ex52L) :=
  isFalse not_isTotalSup

/-- Kernel decidability of `PartialLattice.IsTotalInf Ex52L`. -/
instance instDecidableIsTotalInf : Decidable (PartialLattice.IsTotalInf Ex52L) :=
  isFalse not_isTotalInf

end Ex52L

/-- The two-point extension $\mathbf{L}^*$ of `Ex52L` (Figure 10) has cardinality `6`. -/
@[simp, grind =]
theorem card_twoPointExt_ex52L : Fintype.card (TwoPointExt Ex52L) = 6 := by
  rw [TwoPointExt.card_eq_of_not_total Ex52L.not_isTotalInf Ex52L.not_isTotalSup, Ex52L.card_eq]

private def ex52ExtEquivFin6 : TwoPointExt Ex52L ≃ Fin 6 where
  toFun
    | .bot _ => 0 | .coe .a => 1 | .coe .b => 2 | .coe .c => 3 | .coe .d => 4 | .top _ => 5
  invFun
    | ⟨0, _⟩ => .bot Ex52L.not_isTotalInf | ⟨1, _⟩ => .coe .a | ⟨2, _⟩ => .coe .b
    | ⟨3, _⟩ => .coe .c | ⟨4, _⟩ => .coe .d | ⟨5, _⟩ => .top Ex52L.not_isTotalSup
  left_inv x := by cases x with | bot _ | top _ => rfl | coe u => cases u <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def mkEx52LatticeCon (B : Fin 6 → Fin 6 → Bool)
    (hrefl : ∀ i : Fin 6, B i i = true)
    (hsymm : ∀ i j : Fin 6, B i j = true → B j i = true)
    (htrans : ∀ i j k : Fin 6, B i j = true → B j k = true → B i k = true)
    (hsup : ∀ i j k l : Fin 6, B i j = true → B k l = true →
      B (ex52ExtEquivFin6 (ex52ExtEquivFin6.symm i ⊔ ex52ExtEquivFin6.symm k))
        (ex52ExtEquivFin6 (ex52ExtEquivFin6.symm j ⊔ ex52ExtEquivFin6.symm l)) = true)
    (hinf : ∀ i j k l : Fin 6, B i j = true → B k l = true →
      B (ex52ExtEquivFin6 (ex52ExtEquivFin6.symm i ⊓ ex52ExtEquivFin6.symm k))
        (ex52ExtEquivFin6 (ex52ExtEquivFin6.symm j ⊓ ex52ExtEquivFin6.symm l)) = true) :
    LatticeCon (TwoPointExt Ex52L) where
  r u v := B (ex52ExtEquivFin6 u) (ex52ExtEquivFin6 v) = true
  iseqv :=
    { refl := fun x ↦ hrefl _
      symm := fun h ↦ hsymm _ _ h
      trans := fun h₁ h₂ ↦ htrans _ _ _ h₁ h₂ }
  sup {w x y z} h₁ h₂ := by
    obtain ⟨i, rfl⟩ := ex52ExtEquivFin6.symm.surjective w
    obtain ⟨j, rfl⟩ := ex52ExtEquivFin6.symm.surjective x
    obtain ⟨k, rfl⟩ := ex52ExtEquivFin6.symm.surjective y
    obtain ⟨l, rfl⟩ := ex52ExtEquivFin6.symm.surjective z
    rw [ex52ExtEquivFin6.apply_symm_apply, ex52ExtEquivFin6.apply_symm_apply] at h₁ h₂
    exact hsup i j k l h₁ h₂
  inf {w x y z} h₁ h₂ := by
    obtain ⟨i, rfl⟩ := ex52ExtEquivFin6.symm.surjective w
    obtain ⟨j, rfl⟩ := ex52ExtEquivFin6.symm.surjective x
    obtain ⟨k, rfl⟩ := ex52ExtEquivFin6.symm.surjective y
    obtain ⟨l, rfl⟩ := ex52ExtEquivFin6.symm.surjective z
    rw [ex52ExtEquivFin6.apply_symm_apply, ex52ExtEquivFin6.apply_symm_apply] at h₁ h₂
    exact hinf i j k l h₁ h₂

private lemma isTotalSup_of_fin3 {Q : Type*} [PartialLattice Q] (e : Q ≃ Fin 3)
    (h01 : (PartialLattice.psup (e.symm 0) (e.symm 1)).isSome)
    (h02 : (PartialLattice.psup (e.symm 0) (e.symm 2)).isSome)
    (h12 : (PartialLattice.psup (e.symm 1) (e.symm 2)).isSome) :
    PartialLattice.IsTotalSup Q := by
  intro q₁ q₂
  obtain ⟨i, rfl⟩ := e.symm.surjective q₁
  obtain ⟨j, rfl⟩ := e.symm.surjective q₂
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    PartialLattice.psup_self, Option.isSome_some, h01, h02, h12]
  all_goals rw [PartialLattice.psup_comm]
  exacts [h01, h02, h12]

private lemma isTotalInf_of_fin3 {Q : Type*} [PartialLattice Q] (e : Q ≃ Fin 3)
    (h01 : (PartialLattice.pinf (e.symm 0) (e.symm 1)).isSome)
    (h02 : (PartialLattice.pinf (e.symm 0) (e.symm 2)).isSome)
    (h12 : (PartialLattice.pinf (e.symm 1) (e.symm 2)).isSome) :
    PartialLattice.IsTotalInf Q := by
  intro q₁ q₂
  obtain ⟨i, rfl⟩ := e.symm.surjective q₁
  obtain ⟨j, rfl⟩ := e.symm.surjective q₂
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    PartialLattice.pinf_self, Option.isSome_some, h01, h02, h12]
  all_goals rw [PartialLattice.pinf_comm]
  exacts [h01, h02, h12]

private def hatOrderIsoDiamond {Q : Type*} [PartialLattice Q]
    (e : Q ≃ Fin 3) (hinf : ¬ PartialLattice.IsTotalInf Q) (hsup : PartialLattice.IsTotalSup Q)
    (h01 : PartialLattice.psup (e.symm 0) (e.symm 1) = some (e.symm 2))
    (h02 : PartialLattice.psup (e.symm 0) (e.symm 2) = some (e.symm 2))
    (h12 : PartialLattice.psup (e.symm 1) (e.symm 2) = some (e.symm 2)) :
    TwoPointExt Q ≃o Bool × Bool where
  toFun
    | .bot _ => (false, false)
    | .coe q => match e q with
      | ⟨0, _⟩ => (true, false) | ⟨1, _⟩ => (false, true) | ⟨2, _⟩ => (true, true)
    | .top h => (h hsup).elim
  invFun
    | (false, false) => .bot hinf | (true, false) => .coe (e.symm 0)
    | (false, true) => .coe (e.symm 1) | (true, true) => .coe (e.symm 2)
  left_inv x := by
    cases x with
    | bot _ => rfl
    | top h => exact (h hsup).elim
    | coe q => obtain ⟨i, rfl⟩ := e.symm.surjective q; fin_cases i <;> simp
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> simp
  map_rel_iff' {x y} := by
    cases x with
    | bot _ =>
      exact iff_of_true (Prod.mk_le_mk.mpr ⟨Bool.false_le _, Bool.false_le _⟩)
        (TwoPointExt.bot_le _ _)
    | top h => exact (h hsup).elim
    | coe q₁ =>
      obtain ⟨i, rfl⟩ := e.symm.surjective q₁
      cases y with
      | bot hy => refine iff_of_false ?_ (TwoPointExt.not_coe_le_bot _ hy); fin_cases i <;> simp
      | top h => exact (h hsup).elim
      | coe q₂ =>
        obtain ⟨j, rfl⟩ := e.symm.surjective q₂
        rw [TwoPointExt.coe_le_coe, PartialLattice.le_iff_psup]
        have h20 : e.symm 2 ≠ e.symm 0 := fun h ↦ by have := e.symm.injective h; cases this
        have h21 : e.symm 2 ≠ e.symm 1 := fun h ↦ by have := e.symm.injective h; cases this
        simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply]
        fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk])
        · simp [PartialLattice.psup_self]
        · rw [h01]; simp [h21]
        · rw [h02]; simp
        · rw [PartialLattice.psup_comm, h01]; simp [h20]
        · simp [PartialLattice.psup_self]
        · rw [h12]; simp
        · rw [PartialLattice.psup_comm, h02]; simp [h20]
        · rw [PartialLattice.psup_comm, h12]; simp [h21]
        · simp [PartialLattice.psup_self]

private def veeOrderIsoDiamond {Q : Type*} [PartialLattice Q]
    (e : Q ≃ Fin 3) (hinf : PartialLattice.IsTotalInf Q) (hsup : ¬ PartialLattice.IsTotalSup Q)
    (h01 : PartialLattice.psup (e.symm 0) (e.symm 1) = some (e.symm 1))
    (h02 : PartialLattice.psup (e.symm 0) (e.symm 2) = some (e.symm 2))
    (h12 : PartialLattice.psup (e.symm 1) (e.symm 2) = none) :
    TwoPointExt Q ≃o Bool × Bool where
  toFun
    | .bot h => (h hinf).elim
    | .coe q => match e q with
      | ⟨0, _⟩ => (false, false) | ⟨1, _⟩ => (true, false) | ⟨2, _⟩ => (false, true)
    | .top _ => (true, true)
  invFun
    | (false, false) => .coe (e.symm 0) | (true, false) => .coe (e.symm 1)
    | (false, true) => .coe (e.symm 2) | (true, true) => .top hsup
  left_inv x := by
    cases x with
    | bot h => exact (h hinf).elim
    | top _ => rfl
    | coe q => obtain ⟨i, rfl⟩ := e.symm.surjective q; fin_cases i <;> simp
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> simp
  map_rel_iff' {x y} := by
    cases x with
    | bot h => exact (h hinf).elim
    | top hx =>
      cases y with
      | bot h => exact (h hinf).elim
      | top hy => have heq : TwoPointExt.top hx = TwoPointExt.top hy := rfl; simp [heq]
      | coe q =>
        obtain ⟨i, rfl⟩ := e.symm.surjective q
        refine iff_of_false ?_ (TwoPointExt.not_top_le_coe hx _); fin_cases i <;> simp
    | coe q₁ =>
      obtain ⟨i, rfl⟩ := e.symm.surjective q₁
      cases y with
      | bot h => exact (h hinf).elim
      | top hy =>
        refine iff_of_true ?_ (TwoPointExt.le_top _ hy)
        fin_cases i <;> exact Prod.mk_le_mk.mpr ⟨Bool.le_true _, Bool.le_true _⟩
      | coe q₂ =>
        obtain ⟨j, rfl⟩ := e.symm.surjective q₂
        rw [TwoPointExt.coe_le_coe, PartialLattice.le_iff_psup]
        have h10 : e.symm 1 ≠ e.symm 0 := fun h ↦ by have := e.symm.injective h; cases this
        have h20 : e.symm 2 ≠ e.symm 0 := fun h ↦ by have := e.symm.injective h; cases this
        simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply]
        fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk])
        · simp [PartialLattice.psup_self]
        · rw [h01]; simp
        · rw [h02]; simp
        · rw [PartialLattice.psup_comm, h01]; simp [h10]
        · simp [PartialLattice.psup_self]
        · rw [h12]; simp
        · rw [PartialLattice.psup_comm, h02]; simp [h20]
        · rw [PartialLattice.psup_comm, h12]; simp
        · simp [PartialLattice.psup_self]

private def ex52ThetaBool : Fin 6 → Fin 6 → Bool
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => true
  | 2, 4 | 4, 2 | 3, 5 | 5, 3 => true
  | _, _ => false

/-- The lattice congruence $\Theta(E) = \{0_{\mathbf{L}^*\}^2 \cup \{a\}^2 \cup \{b, d\}^2 \cup
\{c, 1_{\mathbf{L}^*\}^2$ on `TwoPointExt Ex52L` in Example 5.2. -/
def ex52Theta : LatticeCon (TwoPointExt Ex52L) :=
  mkEx52LatticeCon ex52ThetaBool (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ex52ThetaRel_iff (u v : TwoPointExt Ex52L) :
    ex52Theta u v ↔
      u = v ∨ (u = .coe .b ∧ v = .coe .d) ∨ (u = .coe .d ∧ v = .coe .b) ∨
        (u = .coe .c ∧ v = .top Ex52L.not_isTotalSup) ∨
        (u = .top Ex52L.not_isTotalSup ∧ v = .coe .c) := by
  change ex52ThetaBool (ex52ExtEquivFin6 u) (ex52ExtEquivFin6 v) = true ↔ _
  obtain ⟨i, rfl⟩ := ex52ExtEquivFin6.symm.surjective u
  obtain ⟨j, rfl⟩ := ex52ExtEquivFin6.symm.surjective v
  fin_cases i <;> fin_cases j <;> simp [ex52ExtEquivFin6, ex52ThetaBool]

/-- Definitional relation of `ex52Theta`. -/
theorem ex52Theta_def :
    (ex52Theta : TwoPointExt Ex52L → TwoPointExt Ex52L → Prop) =
      fun u v ↦ u = v ∨ (u = .coe .b ∧ v = .coe .d) ∨ (u = .coe .d ∧ v = .coe .b) ∨
        (u = .coe .c ∧ v = .top Ex52L.not_isTotalSup) ∨
        (u = .top Ex52L.not_isTotalSup ∧ v = .coe .c) := by
  funext u v; exact propext (ex52ThetaRel_iff u v)

/-- Relational evaluation of `ex52Theta`: $\Theta(E) = \{0_{\mathbf{L}^*\}^2 \cup \{a\}^2 \cup
\{b, d\}^2 \cup \{c, 1_{\mathbf{L}^*\}^2$. -/
@[simp, grind =]
theorem ex52Theta_apply (u v : TwoPointExt Ex52L) :
    ex52Theta u v ↔
      u = v ∨ (u = .coe .b ∧ v = .coe .d) ∨ (u = .coe .d ∧ v = .coe .b) ∨
        (u = .coe .c ∧ v = .top Ex52L.not_isTotalSup) ∨
        (u = .top Ex52L.not_isTotalSup ∧ v = .coe .c) :=
  ex52ThetaRel_iff u v

/-- The partial lattice congruence $E = \{a\}^2 \cup \{b, d\}^2 \cup \{c\}^2$ on `Ex52L` in
Example 5.2. -/
@[expose]
def ex52Con : PartialLatticeCon Ex52L :=
  PartialLatticeCon.ofLatticeCon ex52Theta

/-- Definitional unfolding of `ex52Con`. -/
theorem ex52Con_def : ex52Con = PartialLatticeCon.ofLatticeCon ex52Theta := rfl

/-- Relational characterization of `ex52Con`:
$\Theta(E) \cap L^2 = E = \{a\}^2 \cup \{b, d\}^2 \cup \{c\}^2$. -/
@[simp, grind =]
theorem ex52Con_apply (x y : Ex52L) :
    ex52Con x y ↔ x = y ∨ (x = .b ∧ y = .d) ∨ (x = .d ∧ y = .b) := by
  rw [ex52Con_def, PartialLatticeCon.ofLatticeCon_apply, ex52Theta_apply]; simp

/-- The lattice congruence generated by `ex52Con` on `TwoPointExt Ex52L` is `ex52Theta`. -/
theorem ex52Con_theta : ex52Con.theta = ex52Theta := by
  refine le_antisymm (PartialLatticeCon.thetaOfRel_le_iff.mpr fun _ _ h ↦ h) fun u v huv ↦ ?_
  have hbd : ex52Con.theta (.coe .b) (.coe .d) :=
    PartialLatticeCon.thetaOfRel_of_rel ((ex52Con_apply .b .d).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hctop : ex52Con.theta (.coe .c) (.top Ex52L.not_isTotalSup) := by
    have hsup := ex52Con.theta.sup (ex52Con.theta.refl (.coe .a)) hbd
    have h1 : (TwoPointExt.coe Ex52L.a) ⊔ (.coe .b) = .coe .c :=
      TwoPointExt.sup_coe_coe_of_psup_eq_some rfl
    have h2 : (TwoPointExt.coe Ex52L.a) ⊔ (.coe .d) = .top Ex52L.not_isTotalSup :=
      TwoPointExt.sup_coe_coe_of_psup_eq_none rfl Ex52L.not_isTotalSup
    rwa [h1, h2] at hsup
  rcases (ex52Theta_apply u v).mp huv with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ex52Con.theta.refl _
  · exact hbd
  · exact ex52Con.theta.symm hbd
  · exact hctop
  · exact ex52Con.theta.symm hctop

/-- In Example 5.2, `(b, d) ∈ E`, `a ∨ b = c` in `Ex52L`, `a ∨ d` is undefined in `Ex52L`, and
yet `[a]E ∨ [d]E = [c]E` is defined in $\mathbf{L}/E$ (Figure 11). -/
theorem ex52_psup_a_d_quotient :
    ex52Con .b .d ∧
      PartialLattice.psup Ex52L.a .b = some .c ∧
      PartialLattice.psup Ex52L.a .d = none ∧
      PartialLattice.psup (Quotient.mk ex52Con.toSetoid .a) (Quotient.mk ex52Con.toSetoid .d) =
        some (Quotient.mk ex52Con.toSetoid .c) := by
  have hbd : ex52Con .b .d := (ex52Con_apply .b .d).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  refine ⟨hbd, rfl, rfl, ?_⟩
  have hmk : Quotient.mk ex52Con.toSetoid .d = Quotient.mk ex52Con.toSetoid .b :=
    (Quotient.sound hbd).symm
  rw [hmk]
  exact (PartialLatticeCon.quotientMkHom ex52Con).map_psup (a := .a) (b := .b) (c := .c) rfl

private def ex52QuotientToFin3 : Ex52L → Fin 3
  | .a => 0
  | .b | .d => 1
  | .c => 2

/-- Bijection between `Quotient ex52Con.toSetoid` (Figure 11) and `Fin 3`, mapping `[a]E ↦ 0`,
`[b]E = [d]E ↦ 1`, and `[c]E ↦ 2`. -/
def ex52QuotientEquivFin3 : Quotient ex52Con.toSetoid ≃ Fin 3 where
  toFun := Quotient.lift ex52QuotientToFin3 fun x y hxy ↦ by
    cases x <;> cases y <;> first | rfl | exact (nomatch hxy)
  invFun
    | ⟨0, _⟩ => Quotient.mk ex52Con.toSetoid .a
    | ⟨1, _⟩ => Quotient.mk ex52Con.toSetoid .d
    | ⟨2, _⟩ => Quotient.mk ex52Con.toSetoid .c
  left_inv q := by
    rcases Quotient.exists_rep q with ⟨x, rfl⟩
    cases x with
    | a | c | d => rfl
    | b => exact Quotient.sound ((ex52Con_apply .d .b).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Quotient ex52Con.toSetoid`. -/
instance instFintypeQuotientEx52Con : Fintype (Quotient ex52Con.toSetoid) :=
  Fintype.ofEquiv (Fin 3) ex52QuotientEquivFin3.symm

/-- The quotient partial lattice $\mathbf{L}/E$ in Example 5.2 (Figure 11) has cardinality `3`. -/
@[simp, grind =]
theorem card_ex52Quotient : Fintype.card (Quotient ex52Con.toSetoid) = 3 := by
  rw [Fintype.card_congr ex52QuotientEquivFin3, Fintype.card_fin]

/-- In $\mathbf{L}/E$ (Figure 11), the partial meet $[a]E \wedge [d]E$ is undefined (`none`). -/
theorem ex52_pinf_a_d_quotient :
    PartialLattice.pinf (Quotient.mk ex52Con.toSetoid .a) (Quotient.mk ex52Con.toSetoid .d) =
      none := by
  rw [PartialLatticeCon.pinf_quotient_eq]
  refine PartialLatticeCon.pinfQuot_mk_eq_none_of_empty ex52Con
    (PartialLattice.pinf_eq_none_iff_empty.mp rfl) Ex52L.not_isTotalInf fun z hz ↦ ?_
  rw [ex52Con_theta, ex52Theta_apply] at hz
  rcases hz with rfl | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | rfl | cases h

/-- Partial meet is not everywhere defined on $\mathbf{L}/E$ in Example 5.2, so
$0_{(\mathbf{L}/E)^*} \in (L/E)^*$. -/
theorem ex52Quotient_not_isTotalInf :
    ¬ PartialLattice.IsTotalInf (Quotient ex52Con.toSetoid) := by
  intro h
  have had := h (Quotient.mk ex52Con.toSetoid .a) (Quotient.mk ex52Con.toSetoid .d)
  rw [ex52_pinf_a_d_quotient] at had; cases had

private lemma ex52_psup_a_c_quotient :
    PartialLattice.psup (Quotient.mk ex52Con.toSetoid .a) (Quotient.mk ex52Con.toSetoid .c) =
      some (Quotient.mk ex52Con.toSetoid .c) :=
  (PartialLatticeCon.quotientMkHom ex52Con).map_psup (a := .a) (b := .c) (c := .c) rfl

private lemma ex52_psup_d_c_quotient :
    PartialLattice.psup (Quotient.mk ex52Con.toSetoid .d) (Quotient.mk ex52Con.toSetoid .c) =
      some (Quotient.mk ex52Con.toSetoid .c) := by
  have hmk : Quotient.mk ex52Con.toSetoid .d = Quotient.mk ex52Con.toSetoid .b :=
    (Quotient.sound ((ex52Con_apply .b .d).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).symm
  rw [hmk]
  exact (PartialLatticeCon.quotientMkHom ex52Con).map_psup (a := .b) (b := .c) (c := .c) rfl

/-- Partial join is everywhere defined on $\mathbf{L}/E$ in Example 5.2 (Figure 11), so
$1_{(\mathbf{L}/E)^*} \notin (L/E)^*$. -/
theorem ex52Quotient_isTotalSup :
    PartialLattice.IsTotalSup (Quotient ex52Con.toSetoid) :=
  isTotalSup_of_fin3 ex52QuotientEquivFin3
    (by dsimp [ex52QuotientEquivFin3]; rw [ex52_psup_a_d_quotient.2.2.2]; rfl)
    (by dsimp [ex52QuotientEquivFin3]; rw [ex52_psup_a_c_quotient]; rfl)
    (by dsimp [ex52QuotientEquivFin3]; rw [ex52_psup_d_c_quotient]; rfl)

/-- Kernel decidability of `PartialLattice.IsTotalInf (Quotient ex52Con.toSetoid)`. -/
instance instDecidableIsTotalInfEx52Quotient :
    Decidable (PartialLattice.IsTotalInf (Quotient ex52Con.toSetoid)) :=
  isFalse ex52Quotient_not_isTotalInf

/-- Kernel decidability of `PartialLattice.IsTotalSup (Quotient ex52Con.toSetoid)`. -/
instance instDecidableIsTotalSupEx52Quotient :
    Decidable (PartialLattice.IsTotalSup (Quotient ex52Con.toSetoid)) :=
  isTrue ex52Quotient_isTotalSup

/-- The two-point extension $(\mathbf{L}/E)^*$ in Example 5.2 (Figure 12) has cardinality `4`. -/
@[simp, grind =]
theorem card_twoPointExt_ex52Quotient :
    Fintype.card (TwoPointExt (Quotient ex52Con.toSetoid)) = 4 := by
  rw [TwoPointExt.card_eq_of_totalSup_not_totalInf ex52Quotient_isTotalSup
    ex52Quotient_not_isTotalInf, card_ex52Quotient]

/-- Order isomorphism between $(\mathbf{L}/E)^*$ in Example 5.2 (Figure 12) and the four-element
diamond lattice `Bool × Bool`. -/
noncomputable def twoPointExtEx52QuotientOrderIsoDiamond :
    TwoPointExt (Quotient ex52Con.toSetoid) ≃o Bool × Bool :=
  hatOrderIsoDiamond ex52QuotientEquivFin3 ex52Quotient_not_isTotalInf ex52Quotient_isTotalSup
    ex52_psup_a_d_quotient.2.2.2 ex52_psup_a_c_quotient ex52_psup_d_c_quotient

/-- Canonical order isomorphism $(\mathbf{L}/E)^* \simeq_o \mathbf{L}^*/\Theta(E)$ in Example 5.2
(Figures 12–13). -/
noncomputable def twoPointExtEx52QuotientOrderIso :
    TwoPointExt (Quotient ex52Con.toSetoid) ≃o ex52Con.theta.Quotient :=
  PartialLatticeCon.twoPointExtQuotientOrderIso ex52Con

/-- Order isomorphism between $\mathbf{L}^*/\Theta(E)$ (Figure 13) and the four-element diamond
lattice `Bool × Bool`. -/
noncomputable def ex52ThetaQuotientOrderIsoDiamond :
    ex52Con.theta.Quotient ≃o Bool × Bool :=
  twoPointExtEx52QuotientOrderIso.symm.trans twoPointExtEx52QuotientOrderIsoDiamond

/-- `Fintype` instance on `ex52Con.theta.Quotient`. -/
noncomputable instance instFintypeEx52ThetaQuotient : Fintype ex52Con.theta.Quotient :=
  Fintype.ofEquiv (Bool × Bool) ex52ThetaQuotientOrderIsoDiamond.toEquiv.symm

/-- The quotient lattice $\mathbf{L}^*/\Theta(E)$ in Example 5.2 (Figure 13) has cardinality `4`. -/
@[simp, grind =]
theorem card_ex52ThetaQuotient : Fintype.card ex52Con.theta.Quotient = 4 := by
  rw [Fintype.card_congr ex52ThetaQuotientOrderIsoDiamond.toEquiv, Fintype.card_prod,
    Fintype.card_bool]

/-! ### 3. Example 5.3 (Figures 14–16) -/

private def ex53ThetaBool : Fin 6 → Fin 6 → Bool
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => true
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => true
  | _, _ => false

/-- The lattice congruence $\Theta(E) = \{0_{\mathbf{L}^*}, b\}^2 \cup \{a, c\}^2 \cup \{d\}^2 \cup
\{1_{\mathbf{L}^*\}^2$ on `TwoPointExt Ex52L` in Example 5.3. -/
def ex53Theta : LatticeCon (TwoPointExt Ex52L) :=
  mkEx52LatticeCon ex53ThetaBool (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ex53ThetaRel_iff (u v : TwoPointExt Ex52L) :
    ex53Theta u v ↔
      u = v ∨ (u = .coe .a ∧ v = .coe .c) ∨ (u = .coe .c ∧ v = .coe .a) ∨
        (u = .bot Ex52L.not_isTotalInf ∧ v = .coe .b) ∨
        (u = .coe .b ∧ v = .bot Ex52L.not_isTotalInf) := by
  change ex53ThetaBool (ex52ExtEquivFin6 u) (ex52ExtEquivFin6 v) = true ↔ _
  obtain ⟨i, rfl⟩ := ex52ExtEquivFin6.symm.surjective u
  obtain ⟨j, rfl⟩ := ex52ExtEquivFin6.symm.surjective v
  fin_cases i <;> fin_cases j <;> simp [ex52ExtEquivFin6, ex53ThetaBool]

/-- Definitional relation of `ex53Theta`. -/
theorem ex53Theta_def :
    (ex53Theta : TwoPointExt Ex52L → TwoPointExt Ex52L → Prop) =
      fun u v ↦ u = v ∨ (u = .coe .a ∧ v = .coe .c) ∨ (u = .coe .c ∧ v = .coe .a) ∨
        (u = .bot Ex52L.not_isTotalInf ∧ v = .coe .b) ∨
        (u = .coe .b ∧ v = .bot Ex52L.not_isTotalInf) := by
  funext u v; exact propext (ex53ThetaRel_iff u v)

/-- Relational evaluation of `ex53Theta`: $\Theta(E) = \{0_{\mathbf{L}^*}, b\}^2 \cup \{a, c\}^2
\cup \{d\}^2 \cup \{1_{\mathbf{L}^*\}^2$. -/
@[simp, grind =]
theorem ex53Theta_apply (u v : TwoPointExt Ex52L) :
    ex53Theta u v ↔
      u = v ∨ (u = .coe .a ∧ v = .coe .c) ∨ (u = .coe .c ∧ v = .coe .a) ∨
        (u = .bot Ex52L.not_isTotalInf ∧ v = .coe .b) ∨
        (u = .coe .b ∧ v = .bot Ex52L.not_isTotalInf) :=
  ex53ThetaRel_iff u v

/-- The partial lattice congruence $E = \{a, c\}^2 \cup \{b\}^2 \cup \{d\}^2$ on `Ex52L` in
Example 5.3. -/
@[expose]
def ex53Con : PartialLatticeCon Ex52L :=
  PartialLatticeCon.ofLatticeCon ex53Theta

/-- Definitional unfolding of `ex53Con`. -/
theorem ex53Con_def : ex53Con = PartialLatticeCon.ofLatticeCon ex53Theta := rfl

/-- Relational characterization of `ex53Con`:
$\Theta(E) \cap L^2 = E = \{a, c\}^2 \cup \{b\}^2 \cup \{d\}^2$. -/
@[simp, grind =]
theorem ex53Con_apply (x y : Ex52L) :
    ex53Con x y ↔ x = y ∨ (x = .a ∧ y = .c) ∨ (x = .c ∧ y = .a) := by
  rw [ex53Con_def, PartialLatticeCon.ofLatticeCon_apply, ex53Theta_apply]; simp

/-- The lattice congruence generated by `ex53Con` on `TwoPointExt Ex52L` is `ex53Theta`. -/
theorem ex53Con_theta : ex53Con.theta = ex53Theta := by
  refine le_antisymm (PartialLatticeCon.thetaOfRel_le_iff.mpr fun _ _ h ↦ h) fun u v huv ↦ ?_
  have hac : ex53Con.theta (.coe .a) (.coe .c) :=
    PartialLatticeCon.thetaOfRel_of_rel ((ex53Con_apply .a .c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hbotb : ex53Con.theta (.bot Ex52L.not_isTotalInf) (.coe .b) := by
    have hinf := ex53Con.theta.inf hac (ex53Con.theta.refl (.coe .d))
    have h1 : (TwoPointExt.coe Ex52L.a) ⊓ (.coe .d) = .bot Ex52L.not_isTotalInf :=
      TwoPointExt.inf_coe_coe_of_pinf_eq_none rfl Ex52L.not_isTotalInf
    have h2 : (TwoPointExt.coe Ex52L.c) ⊓ (.coe .d) = .coe .b :=
      TwoPointExt.inf_coe_coe_of_pinf_eq_some rfl
    rwa [h1, h2] at hinf
  rcases (ex53Theta_apply u v).mp huv with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ex53Con.theta.refl _
  · exact hac
  · exact ex53Con.theta.symm hac
  · exact hbotb
  · exact ex53Con.theta.symm hbotb

/-- In Example 5.3, `(a, c) ∈ E`, `c ∧ d = b` in `Ex52L`, `a ∧ d` and `a ∧ b` are undefined in
`Ex52L`, while both `[a]E ∧ [d]E = [b]E` and `[a]E ∧ [b]E = [b]E` exist in $\mathbf{L}/E$
(Figure 14). -/
theorem ex53_pinf_exists_quotient :
    ex53Con .a .c ∧
      PartialLattice.pinf Ex52L.c .d = some .b ∧
      PartialLattice.pinf Ex52L.a .d = none ∧
      PartialLattice.pinf Ex52L.a .b = none ∧
      PartialLattice.pinf (Quotient.mk ex53Con.toSetoid .a) (Quotient.mk ex53Con.toSetoid .d) =
        some (Quotient.mk ex53Con.toSetoid .b) ∧
      PartialLattice.pinf (Quotient.mk ex53Con.toSetoid .a) (Quotient.mk ex53Con.toSetoid .b) =
        some (Quotient.mk ex53Con.toSetoid .b) := by
  have hac : ex53Con .a .c := (ex53Con_apply .a .c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hmk : Quotient.mk ex53Con.toSetoid .a = Quotient.mk ex53Con.toSetoid .c :=
    Quotient.sound hac
  refine ⟨hac, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hmk]
    exact (PartialLatticeCon.quotientMkHom ex53Con).map_pinf (a := .c) (b := .d) (d := .b) rfl
  · rw [hmk]
    exact (PartialLatticeCon.quotientMkHom ex53Con).map_pinf (a := .c) (b := .b) (d := .b) rfl

private def ex53QuotientToFin3 : Ex52L → Fin 3
  | .b => 0 | .a | .c => 1 | .d => 2

/-- Bijection between `Quotient ex53Con.toSetoid` (Figure 14) and `Fin 3`, mapping `[b]E ↦ 0`,
`[a]E = [c]E ↦ 1`, and `[d]E ↦ 2`. -/
def ex53QuotientEquivFin3 : Quotient ex53Con.toSetoid ≃ Fin 3 where
  toFun := Quotient.lift ex53QuotientToFin3 fun x y hxy ↦ by
    cases x <;> cases y <;> first | rfl | exact (nomatch hxy)
  invFun
    | ⟨0, _⟩ => Quotient.mk ex53Con.toSetoid .b
    | ⟨1, _⟩ => Quotient.mk ex53Con.toSetoid .a
    | ⟨2, _⟩ => Quotient.mk ex53Con.toSetoid .d
  left_inv q := by
    rcases Quotient.exists_rep q with ⟨x, rfl⟩
    cases x with
    | a | b | d => rfl
    | c => exact Quotient.sound ((ex53Con_apply .a .c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Quotient ex53Con.toSetoid`. -/
instance instFintypeQuotientEx53Con : Fintype (Quotient ex53Con.toSetoid) :=
  Fintype.ofEquiv (Fin 3) ex53QuotientEquivFin3.symm

/-- The quotient partial lattice $\mathbf{L}/E$ in Example 5.3 (Figure 14) has cardinality `3`. -/
@[simp, grind =]
theorem card_ex53Quotient : Fintype.card (Quotient ex53Con.toSetoid) = 3 := by
  rw [Fintype.card_congr ex53QuotientEquivFin3, Fintype.card_fin]

/-- In $\mathbf{L}/E$ (Figure 14), the partial join $[a]E \vee [d]E$ is undefined (`none`). -/
theorem ex53_psup_a_d_quotient :
    PartialLattice.psup (Quotient.mk ex53Con.toSetoid .a) (Quotient.mk ex53Con.toSetoid .d) =
      none := by
  rw [PartialLatticeCon.psup_quotient_eq]
  refine PartialLatticeCon.psupQuot_mk_eq_none_of_empty ex53Con
    (PartialLattice.psup_eq_none_iff_empty.mp rfl) Ex52L.not_isTotalSup fun z hz ↦ ?_
  rw [ex53Con_theta, ex53Theta_apply] at hz
  rcases hz with rfl | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | rfl | cases h

/-- Partial join is not everywhere defined on $\mathbf{L}/E$ in Example 5.3, so
$1_{(\mathbf{L}/E)^*} \in (L/E)^*$. -/
theorem ex53Quotient_not_isTotalSup :
    ¬ PartialLattice.IsTotalSup (Quotient ex53Con.toSetoid) := by
  intro h
  have had := h (Quotient.mk ex53Con.toSetoid .a) (Quotient.mk ex53Con.toSetoid .d)
  rw [ex53_psup_a_d_quotient] at had; cases had

private lemma ex53_pinf_b_d_quotient :
    PartialLattice.pinf (Quotient.mk ex53Con.toSetoid .b) (Quotient.mk ex53Con.toSetoid .d) =
      some (Quotient.mk ex53Con.toSetoid .b) :=
  (PartialLatticeCon.quotientMkHom ex53Con).map_pinf (a := .b) (b := .d) (d := .b) rfl

/-- Partial meet is everywhere defined on $\mathbf{L}/E$ in Example 5.3 (Figure 14), so
$0_{(\mathbf{L}/E)^*} \notin (L/E)^*$. -/
theorem ex53Quotient_isTotalInf :
    PartialLattice.IsTotalInf (Quotient ex53Con.toSetoid) :=
  isTotalInf_of_fin3 ex53QuotientEquivFin3
    (by dsimp [ex53QuotientEquivFin3]
        rw [PartialLattice.pinf_comm, ex53_pinf_exists_quotient.2.2.2.2.2]; rfl)
    (by dsimp [ex53QuotientEquivFin3]; rw [ex53_pinf_b_d_quotient]; rfl)
    (by dsimp [ex53QuotientEquivFin3]; rw [ex53_pinf_exists_quotient.2.2.2.2.1]; rfl)

/-- Kernel decidability of `PartialLattice.IsTotalInf (Quotient ex53Con.toSetoid)`. -/
instance instDecidableIsTotalInfEx53Quotient :
    Decidable (PartialLattice.IsTotalInf (Quotient ex53Con.toSetoid)) :=
  isTrue ex53Quotient_isTotalInf

/-- Kernel decidability of `PartialLattice.IsTotalSup (Quotient ex53Con.toSetoid)`. -/
instance instDecidableIsTotalSupEx53Quotient :
    Decidable (PartialLattice.IsTotalSup (Quotient ex53Con.toSetoid)) :=
  isFalse ex53Quotient_not_isTotalSup

/-- The two-point extension $(\mathbf{L}/E)^*$ in Example 5.3 (Figure 15) has cardinality `4`. -/
@[simp, grind =]
theorem card_twoPointExt_ex53Quotient :
    Fintype.card (TwoPointExt (Quotient ex53Con.toSetoid)) = 4 := by
  rw [TwoPointExt.card_eq_of_totalInf_not_totalSup ex53Quotient_isTotalInf
    ex53Quotient_not_isTotalSup, card_ex53Quotient]

private lemma ex53_psup_b_a_quotient :
    PartialLattice.psup (Quotient.mk ex53Con.toSetoid .b) (Quotient.mk ex53Con.toSetoid .a) =
      some (Quotient.mk ex53Con.toSetoid .a) := by
  have hmk : Quotient.mk ex53Con.toSetoid .a = Quotient.mk ex53Con.toSetoid .c :=
    Quotient.sound ((ex53Con_apply .a .c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [hmk]
  exact (PartialLatticeCon.quotientMkHom ex53Con).map_psup (a := .b) (b := .c) (c := .c) rfl

private lemma ex53_psup_b_d_quotient :
    PartialLattice.psup (Quotient.mk ex53Con.toSetoid .b) (Quotient.mk ex53Con.toSetoid .d) =
      some (Quotient.mk ex53Con.toSetoid .d) :=
  (PartialLatticeCon.quotientMkHom ex53Con).map_psup (a := .b) (b := .d) (c := .d) rfl

/-- Order isomorphism between $(\mathbf{L}/E)^*$ in Example 5.3 (Figure 15) and the four-element
diamond lattice `Bool × Bool`. -/
noncomputable def twoPointExtEx53QuotientOrderIsoDiamond :
    TwoPointExt (Quotient ex53Con.toSetoid) ≃o Bool × Bool :=
  veeOrderIsoDiamond ex53QuotientEquivFin3 ex53Quotient_isTotalInf ex53Quotient_not_isTotalSup
    ex53_psup_b_a_quotient ex53_psup_b_d_quotient ex53_psup_a_d_quotient

/-- Canonical order isomorphism $(\mathbf{L}/E)^* \simeq_o \mathbf{L}^*/\Theta(E)$ in Example 5.3
(Figures 15–16). -/
noncomputable def twoPointExtEx53QuotientOrderIso :
    TwoPointExt (Quotient ex53Con.toSetoid) ≃o ex53Con.theta.Quotient :=
  PartialLatticeCon.twoPointExtQuotientOrderIso ex53Con

/-- Order isomorphism between $\mathbf{L}^*/\Theta(E)$ (Figure 16) and the four-element diamond
lattice `Bool × Bool`. -/
noncomputable def ex53ThetaQuotientOrderIsoDiamond :
    ex53Con.theta.Quotient ≃o Bool × Bool :=
  twoPointExtEx53QuotientOrderIso.symm.trans twoPointExtEx53QuotientOrderIsoDiamond

/-- `Fintype` instance on `ex53Con.theta.Quotient`. -/
noncomputable instance instFintypeEx53ThetaQuotient : Fintype ex53Con.theta.Quotient :=
  Fintype.ofEquiv (Bool × Bool) ex53ThetaQuotientOrderIsoDiamond.toEquiv.symm

/-- The quotient lattice $\mathbf{L}^*/\Theta(E)$ in Example 5.3 (Figure 16) has cardinality `4`. -/
@[simp, grind =]
theorem card_ex53ThetaQuotient : Fintype.card ex53Con.theta.Quotient = 4 := by
  rw [Fintype.card_congr ex53ThetaQuotientOrderIsoDiamond.toEquiv, Fintype.card_prod,
    Fintype.card_bool]

/-! ### 4. Example 5.4 (Figures 17–18) -/

private def ex54ThetaBool : Fin 6 → Fin 6 → Bool
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => true
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 4, 5 | 5, 4 => true
  | _, _ => false

/-- The lattice congruence $\Theta(E) = \{0_{\mathbf{L}^*}, a\}^2 \cup \{b, c\}^2 \cup
\{d, 1_{\mathbf{L}^*\}^2$ on `TwoPointExt Ex52L` in Example 5.4. -/
def ex54Theta : LatticeCon (TwoPointExt Ex52L) :=
  mkEx52LatticeCon ex54ThetaBool (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ex54ThetaRel_iff (u v : TwoPointExt Ex52L) :
    ex54Theta u v ↔
      u = v ∨ (u = .coe .b ∧ v = .coe .c) ∨ (u = .coe .c ∧ v = .coe .b) ∨
        (u = .bot Ex52L.not_isTotalInf ∧ v = .coe .a) ∨
        (u = .coe .a ∧ v = .bot Ex52L.not_isTotalInf) ∨
        (u = .coe .d ∧ v = .top Ex52L.not_isTotalSup) ∨
        (u = .top Ex52L.not_isTotalSup ∧ v = .coe .d) := by
  change ex54ThetaBool (ex52ExtEquivFin6 u) (ex52ExtEquivFin6 v) = true ↔ _
  obtain ⟨i, rfl⟩ := ex52ExtEquivFin6.symm.surjective u
  obtain ⟨j, rfl⟩ := ex52ExtEquivFin6.symm.surjective v
  fin_cases i <;> fin_cases j <;> simp [ex52ExtEquivFin6, ex54ThetaBool]

/-- Definitional relation of `ex54Theta`. -/
theorem ex54Theta_def :
    (ex54Theta : TwoPointExt Ex52L → TwoPointExt Ex52L → Prop) =
      fun u v ↦ u = v ∨ (u = .coe .b ∧ v = .coe .c) ∨ (u = .coe .c ∧ v = .coe .b) ∨
        (u = .bot Ex52L.not_isTotalInf ∧ v = .coe .a) ∨
        (u = .coe .a ∧ v = .bot Ex52L.not_isTotalInf) ∨
        (u = .coe .d ∧ v = .top Ex52L.not_isTotalSup) ∨
        (u = .top Ex52L.not_isTotalSup ∧ v = .coe .d) := by
  funext u v; exact propext (ex54ThetaRel_iff u v)

/-- Relational evaluation of `ex54Theta`: $\Theta(E) = \{0_{\mathbf{L}^*}, a\}^2 \cup \{b, c\}^2
\cup \{d, 1_{\mathbf{L}^*\}^2$. -/
@[simp, grind =]
theorem ex54Theta_apply (u v : TwoPointExt Ex52L) :
    ex54Theta u v ↔
      u = v ∨ (u = .coe .b ∧ v = .coe .c) ∨ (u = .coe .c ∧ v = .coe .b) ∨
        (u = .bot Ex52L.not_isTotalInf ∧ v = .coe .a) ∨
        (u = .coe .a ∧ v = .bot Ex52L.not_isTotalInf) ∨
        (u = .coe .d ∧ v = .top Ex52L.not_isTotalSup) ∨
        (u = .top Ex52L.not_isTotalSup ∧ v = .coe .d) :=
  ex54ThetaRel_iff u v

/-- The partial lattice congruence $E = \{a\}^2 \cup \{b, c\}^2 \cup \{d\}^2$ on `Ex52L` in
Example 5.4. -/
@[expose]
def ex54Con : PartialLatticeCon Ex52L :=
  PartialLatticeCon.ofLatticeCon ex54Theta

/-- Definitional unfolding of `ex54Con`. -/
theorem ex54Con_def : ex54Con = PartialLatticeCon.ofLatticeCon ex54Theta := rfl

/-- Relational characterization of `ex54Con`:
$\Theta(E) \cap L^2 = E = \{a\}^2 \cup \{b, c\}^2 \cup \{d\}^2$. -/
@[simp, grind =]
theorem ex54Con_apply (x y : Ex52L) :
    ex54Con x y ↔ x = y ∨ (x = .b ∧ y = .c) ∨ (x = .c ∧ y = .b) := by
  rw [ex54Con_def, PartialLatticeCon.ofLatticeCon_apply, ex54Theta_apply]; simp

/-- The lattice congruence generated by `ex54Con` on `TwoPointExt Ex52L` is `ex54Theta`. -/
theorem ex54Con_theta : ex54Con.theta = ex54Theta := by
  refine le_antisymm (PartialLatticeCon.thetaOfRel_le_iff.mpr fun _ _ h ↦ h) fun u v huv ↦ ?_
  have hbc : ex54Con.theta (.coe .b) (.coe .c) :=
    PartialLatticeCon.thetaOfRel_of_rel ((ex54Con_apply .b .c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hbota : ex54Con.theta (.bot Ex52L.not_isTotalInf) (.coe .a) := by
    have hinf := ex54Con.theta.inf (ex54Con.theta.refl (.coe .a)) hbc
    have h1 : (TwoPointExt.coe Ex52L.a) ⊓ (.coe .b) = .bot Ex52L.not_isTotalInf :=
      TwoPointExt.inf_coe_coe_of_pinf_eq_none rfl Ex52L.not_isTotalInf
    have h2 : (TwoPointExt.coe Ex52L.a) ⊓ (.coe .c) = .coe .a :=
      TwoPointExt.inf_coe_coe_of_pinf_eq_some rfl
    rwa [h1, h2] at hinf
  have hdtop : ex54Con.theta (.coe .d) (.top Ex52L.not_isTotalSup) := by
    have hsup := ex54Con.theta.sup hbc (ex54Con.theta.refl (.coe .d))
    have h1 : (TwoPointExt.coe Ex52L.b) ⊔ (.coe .d) = .coe .d :=
      TwoPointExt.sup_coe_coe_of_psup_eq_some rfl
    have h2 : (TwoPointExt.coe Ex52L.c) ⊔ (.coe .d) = .top Ex52L.not_isTotalSup :=
      TwoPointExt.sup_coe_coe_of_psup_eq_none rfl Ex52L.not_isTotalSup
    rwa [h1, h2] at hsup
  rcases (ex54Theta_apply u v).mp huv with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ex54Con.theta.refl _
  · exact hbc
  · exact ex54Con.theta.symm hbc
  · exact hbota
  · exact ex54Con.theta.symm hbota
  · exact hdtop
  · exact ex54Con.theta.symm hdtop

private def ex54QuotientToFin3 : Ex52L → Fin 3
  | .a => 0 | .b | .c => 1 | .d => 2

/-- Bijection between `Quotient ex54Con.toSetoid` (Figure 17) and `Fin 3`, mapping `[a]E ↦ 0`,
`[b]E = [c]E ↦ 1`, and `[d]E ↦ 2`. -/
def ex54QuotientEquivFin3 : Quotient ex54Con.toSetoid ≃ Fin 3 where
  toFun := Quotient.lift ex54QuotientToFin3 fun x y hxy ↦ by
    cases x <;> cases y <;> first | rfl | exact (nomatch hxy)
  invFun
    | ⟨0, _⟩ => Quotient.mk ex54Con.toSetoid .a
    | ⟨1, _⟩ => Quotient.mk ex54Con.toSetoid .b
    | ⟨2, _⟩ => Quotient.mk ex54Con.toSetoid .d
  left_inv q := by
    rcases Quotient.exists_rep q with ⟨x, rfl⟩
    cases x with
    | a | b | d => rfl
    | c => exact Quotient.sound ((ex54Con_apply .b .c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Quotient ex54Con.toSetoid`. -/
instance instFintypeQuotientEx54Con : Fintype (Quotient ex54Con.toSetoid) :=
  Fintype.ofEquiv (Fin 3) ex54QuotientEquivFin3.symm

/-- The quotient partial lattice $\mathbf{L}/E$ in Example 5.4 (Figure 17) has cardinality `3`. -/
@[simp, grind =]
theorem card_ex54Quotient : Fintype.card (Quotient ex54Con.toSetoid) = 3 := by
  rw [Fintype.card_congr ex54QuotientEquivFin3, Fintype.card_fin]

/-- In $\mathbf{L}/E$ (Figure 17), $[a]E \vee [d]E = [d]E$. -/
theorem ex54_psup_a_d_quotient :
    PartialLattice.psup (Quotient.mk ex54Con.toSetoid .a) (Quotient.mk ex54Con.toSetoid .d) =
      some (Quotient.mk ex54Con.toSetoid .d) := by
  rw [PartialLatticeCon.psup_quotient_eq]
  refine PartialLatticeCon.psupQuot_mk_eq_some_of_mem ?_
  rw [PartialLatticeCon.mem_supClassSet_iff,
    TwoPointExt.sup_coe_coe_of_psup_eq_none rfl Ex52L.not_isTotalSup, ex54Con_theta,
    ex54Theta_apply]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))

/-- In $\mathbf{L}/E$ (Figure 17), $[a]E \wedge [d]E = [a]E$. -/
theorem ex54_pinf_a_d_quotient :
    PartialLattice.pinf (Quotient.mk ex54Con.toSetoid .a) (Quotient.mk ex54Con.toSetoid .d) =
      some (Quotient.mk ex54Con.toSetoid .a) := by
  rw [PartialLatticeCon.pinf_quotient_eq]
  refine PartialLatticeCon.pinfQuot_mk_eq_some_of_mem ?_
  rw [PartialLatticeCon.mem_infClassSet_iff,
    TwoPointExt.inf_coe_coe_of_pinf_eq_none rfl Ex52L.not_isTotalInf, ex54Con_theta,
    ex54Theta_apply]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

private lemma ex54_psup_a_b_quotient :
    PartialLattice.psup (Quotient.mk ex54Con.toSetoid .a) (Quotient.mk ex54Con.toSetoid .b) =
      some (Quotient.mk ex54Con.toSetoid .b) := by
  have hmk : Quotient.mk ex54Con.toSetoid .b = Quotient.mk ex54Con.toSetoid .c :=
    Quotient.sound ((ex54Con_apply .b .c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [hmk]
  exact (PartialLatticeCon.quotientMkHom ex54Con).map_psup (a := .a) (b := .c) (c := .c) rfl

private lemma ex54_psup_b_d_quotient :
    PartialLattice.psup (Quotient.mk ex54Con.toSetoid .b) (Quotient.mk ex54Con.toSetoid .d) =
      some (Quotient.mk ex54Con.toSetoid .d) :=
  (PartialLatticeCon.quotientMkHom ex54Con).map_psup (a := .b) (b := .d) (c := .d) rfl

private lemma ex54_pinf_a_b_quotient :
    PartialLattice.pinf (Quotient.mk ex54Con.toSetoid .a) (Quotient.mk ex54Con.toSetoid .b) =
      some (Quotient.mk ex54Con.toSetoid .a) := by
  have hmk : Quotient.mk ex54Con.toSetoid .b = Quotient.mk ex54Con.toSetoid .c :=
    Quotient.sound ((ex54Con_apply .b .c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [hmk]
  exact (PartialLatticeCon.quotientMkHom ex54Con).map_pinf (a := .a) (b := .c) (d := .a) rfl

private lemma ex54_pinf_b_d_quotient :
    PartialLattice.pinf (Quotient.mk ex54Con.toSetoid .b) (Quotient.mk ex54Con.toSetoid .d) =
      some (Quotient.mk ex54Con.toSetoid .b) :=
  (PartialLatticeCon.quotientMkHom ex54Con).map_pinf (a := .b) (b := .d) (d := .b) rfl

/-- Partial join is everywhere defined on $\mathbf{L}/E$ in Example 5.4 (Figure 17), so
$1_{(\mathbf{L}/E)^*} \notin (L/E)^*$. -/
theorem ex54Quotient_isTotalSup :
    PartialLattice.IsTotalSup (Quotient ex54Con.toSetoid) :=
  isTotalSup_of_fin3 ex54QuotientEquivFin3
    (by dsimp [ex54QuotientEquivFin3]; rw [ex54_psup_a_b_quotient]; rfl)
    (by dsimp [ex54QuotientEquivFin3]; rw [ex54_psup_a_d_quotient]; rfl)
    (by dsimp [ex54QuotientEquivFin3]; rw [ex54_psup_b_d_quotient]; rfl)

/-- Partial meet is everywhere defined on $\mathbf{L}/E$ in Example 5.4 (Figure 17), so
$0_{(\mathbf{L}/E)^*} \notin (L/E)^*$. -/
theorem ex54Quotient_isTotalInf :
    PartialLattice.IsTotalInf (Quotient ex54Con.toSetoid) :=
  isTotalInf_of_fin3 ex54QuotientEquivFin3
    (by dsimp [ex54QuotientEquivFin3]; rw [ex54_pinf_a_b_quotient]; rfl)
    (by dsimp [ex54QuotientEquivFin3]; rw [ex54_pinf_a_d_quotient]; rfl)
    (by dsimp [ex54QuotientEquivFin3]; rw [ex54_pinf_b_d_quotient]; rfl)

/-- Kernel decidability of `PartialLattice.IsTotalSup (Quotient ex54Con.toSetoid)`. -/
instance instDecidableIsTotalSupEx54Quotient :
    Decidable (PartialLattice.IsTotalSup (Quotient ex54Con.toSetoid)) :=
  isTrue ex54Quotient_isTotalSup

/-- Kernel decidability of `PartialLattice.IsTotalInf (Quotient ex54Con.toSetoid)`. -/
instance instDecidableIsTotalInfEx54Quotient :
    Decidable (PartialLattice.IsTotalInf (Quotient ex54Con.toSetoid)) :=
  isTrue ex54Quotient_isTotalInf

/-- Order isomorphism identifying $\mathbf{L}/E$ in Example 5.4 (Figure 17) with the
three-element chain `Fin 3`. -/
noncomputable def ex54QuotientOrderIsoFin3 : Quotient ex54Con.toSetoid ≃o Fin 3 where
  toEquiv := ex54QuotientEquivFin3
  map_rel_iff' {q₁ q₂} := by
    obtain ⟨i, rfl⟩ := ex54QuotientEquivFin3.symm.surjective q₁
    obtain ⟨j, rfl⟩ := ex54QuotientEquivFin3.symm.surjective q₂
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, PartialLattice.le_iff_psup]
    have h10 : Quotient.mk ex54Con.toSetoid .b ≠ Quotient.mk ex54Con.toSetoid .a := fun h ↦ by
      have := Quotient.exact h; simp at this
    have h20 : Quotient.mk ex54Con.toSetoid .d ≠ Quotient.mk ex54Con.toSetoid .a := fun h ↦ by
      have := Quotient.exact h; simp at this
    have h21 : Quotient.mk ex54Con.toSetoid .d ≠ Quotient.mk ex54Con.toSetoid .b := fun h ↦ by
      have := Quotient.exact h; simp at this
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ex54QuotientEquivFin3,
        Equiv.coe_fn_symm_mk, PartialLattice.psup_self, ex54_psup_a_b_quotient,
        ex54_psup_a_d_quotient, ex54_psup_b_d_quotient, iff_true]
    · decide
    · decide
    · decide
    · rw [PartialLattice.psup_comm, ex54_psup_a_b_quotient]
      simp only [Option.some.injEq, h10, iff_false]; decide
    · decide
    · decide
    · rw [PartialLattice.psup_comm, ex54_psup_a_d_quotient]
      simp only [Option.some.injEq, h20, iff_false]; decide
    · rw [PartialLattice.psup_comm, ex54_psup_b_d_quotient]
      simp only [Option.some.injEq, h21, iff_false]; decide
    · decide

/-- Since $\mathbf{L}/E$ in Example 5.4 is a chain (hence a lattice), it is canonically
isomorphic as a partial lattice to $(\mathbf{L}/E)^*$ via `TwoPointExt.isoSelf`. -/
noncomputable def twoPointExtEx54QuotientIsoSelf :
    @PartialLatticeIso (Quotient ex54Con.toSetoid) (TwoPointExt (Quotient ex54Con.toSetoid)) _
      (PartialLattice.ofLattice (TwoPointExt (Quotient ex54Con.toSetoid))) :=
  TwoPointExt.isoSelf ex54Quotient_isTotalSup ex54Quotient_isTotalInf

/-- The two-point extension $(\mathbf{L}/E)^*$ in Example 5.4 has cardinality `3`. -/
@[simp, grind =]
theorem card_twoPointExt_ex54Quotient :
    Fintype.card (TwoPointExt (Quotient ex54Con.toSetoid)) = 3 := by
  rw [TwoPointExt.card_eq_of_total ex54Quotient_isTotalSup ex54Quotient_isTotalInf,
    card_ex54Quotient]

/-- Order isomorphism identifying $(\mathbf{L}/E)^*$ in Example 5.4 with the three-element chain
`Fin 3`. -/
noncomputable def twoPointExtEx54QuotientOrderIsoFin3 :
    TwoPointExt (Quotient ex54Con.toSetoid) ≃o Fin 3 where
  toFun
    | .coe q => ex54QuotientOrderIsoFin3 q
    | .bot h => (h ex54Quotient_isTotalInf).elim
    | .top h => (h ex54Quotient_isTotalSup).elim
  invFun i := .coe (ex54QuotientOrderIsoFin3.symm i)
  left_inv x := by
    cases x with
    | coe q => exact congrArg TwoPointExt.coe (ex54QuotientOrderIsoFin3.symm_apply_apply q)
    | bot h => exact (h ex54Quotient_isTotalInf).elim
    | top h => exact (h ex54Quotient_isTotalSup).elim
  right_inv i := ex54QuotientOrderIsoFin3.apply_symm_apply i
  map_rel_iff' {x y} := by
    cases x with
    | bot h => exact (h ex54Quotient_isTotalInf).elim
    | top h => exact (h ex54Quotient_isTotalSup).elim
    | coe q₁ =>
      cases y with
      | bot h => exact (h ex54Quotient_isTotalInf).elim
      | top h => exact (h ex54Quotient_isTotalSup).elim
      | coe q₂ =>
        change ex54QuotientOrderIsoFin3 q₁ ≤ ex54QuotientOrderIsoFin3 q₂ ↔
          (TwoPointExt.coe q₁ : TwoPointExt (Quotient ex54Con.toSetoid)) ≤ .coe q₂
        rw [TwoPointExt.coe_le_coe]
        exact ex54QuotientOrderIsoFin3.map_rel_iff

/-- Canonical order isomorphism $(\mathbf{L}/E)^* \simeq_o \mathbf{L}^*/\Theta(E)$ in Example 5.4
(Figure 18). -/
noncomputable def twoPointExtEx54QuotientOrderIso :
    TwoPointExt (Quotient ex54Con.toSetoid) ≃o ex54Con.theta.Quotient :=
  PartialLatticeCon.twoPointExtQuotientOrderIso ex54Con

/-- Order isomorphism identifying $\mathbf{L}^*/\Theta(E)$ in Example 5.4 (Figure 18) with the
three-element chain `Fin 3`. -/
noncomputable def ex54ThetaQuotientOrderIsoFin3 : ex54Con.theta.Quotient ≃o Fin 3 :=
  twoPointExtEx54QuotientOrderIso.symm.trans twoPointExtEx54QuotientOrderIsoFin3

/-- `Fintype` instance on `ex54Con.theta.Quotient`. -/
noncomputable instance instFintypeEx54ThetaQuotient : Fintype ex54Con.theta.Quotient :=
  Fintype.ofEquiv (Fin 3) ex54ThetaQuotientOrderIsoFin3.toEquiv.symm

/-- The quotient lattice $\mathbf{L}^*/\Theta(E)$ in Example 5.4 (Figure 18) has cardinality `3`. -/
@[simp, grind =]
theorem card_ex54ThetaQuotient : Fintype.card ex54Con.theta.Quotient = 3 := by
  rw [Fintype.card_congr ex54ThetaQuotientOrderIsoFin3.toEquiv, Fintype.card_fin]

end Papers.arxiv_2201_06046
