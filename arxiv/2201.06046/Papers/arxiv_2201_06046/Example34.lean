module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Extensions and congruences of partial lattices",
arXiv:2201.06046 (v1), https://arxiv.org/abs/2201.06046. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Order.Lattice.IteratedOrdinalSum
public import Mathlib.Order.ModularLattice
public import Papers.arxiv_2201_06046.TwoPointExtension

import Mathlib.Tactic.FinCases

/-!
# Example 3.4 and Section 6 Counterexamples for Two-Point Extensions

This module formalizes Example 3.4 (Figures 2 and 3) and the counterexamples from Section 6
("Conclusion") of Ivan Chajda and Helmut Länger, *Extensions and congruences of partial lattices*
(`arXiv:2201.06046v1`).

In Example 3.4, a four-element partial lattice $\mathbf{L}_1$ (`Ex34L1`, Figure 2) is compared
with a four-element diamond lattice $\mathbf{L}_2$ (`Ex34L2`, Figure 3) via the canonical
bijection `ex34Incl`. While `ex34Incl` preserves all defined joins, `pinf a c = some zero` in
`Ex34L1` whereas `pinf a c = some a` in `Ex34L2`, so `ex34Incl` fails to be a partial lattice
homomorphism (`not_exists_hom_ex34Incl`). Furthermore, $\mathbf{L}_1^* \simeq_o \mathbf{N}_5$
(`PentagonN5`, cardinality $5$) while $\mathbf{L}_2^* \cong \mathbf{L}_2$ (cardinality $4$),
so there is no injective map $\mathbf{L}_1^* \to \mathbf{L}_2^*$ (`L₁* ⊈ L₂*`).

In Section 6, discrete antichain partial lattices `Antichain α` satisfy strong distributivity
and strong modularity, yet for $|\alpha| \ge 3$ their two-point extensions $\mathbf{M}_\alpha$
are modular (`IsModularLattice`) and fail distributivity
(`not_distribLattice_twoPointExt_antichain`).
Moreover, the four-element partial lattice `TwoChainsPartialLattice` of two disjoint two-chains
is strongly modular while its six-element two-point extension fails modularity.

## Main declarations

* `Ex34L1`, `Ex34L1.instPartialLattice`, `Ex34L2`, `Ex34L2.instLattice`,
  `Ex34L2.instPartialLattice`: the four-element partial lattice of Figure 2 and the four-element
  lattice of Figure 3.
* `ex34Incl`, `ex34Incl_map_psup`, `not_exists_hom_ex34Incl`,
  `not_isPartialSublattice_range_ex34Incl`: join preservation and meet discrepancy on `{a, c}`
  between `Ex34L1` and `Ex34L2`.
* `twoPointExtEx34L1OrderIsoPentagonN5`, `twoPointExtEx34L2IsoSelf`,
  `twoPointExtEx34L2OrderIsoSelf`, `card_twoPointExt_ex34L1`, `card_twoPointExt_ex34L2`,
  `not_exists_injective_twoPointExt_ex34`: order isomorphism $\mathbf{L}_1^* \simeq_o \mathbf{N}_5$,
  self-isomorphism $\mathbf{L}_2^* \cong \mathbf{L}_2$, and non-existence of any injection
  $\mathbf{L}_1^* \to \mathbf{L}_2^*$.
* `Antichain`, `Antichain.instPartialLattice`, `isStronglyDistributive_antichain`,
  `isStronglyModular_antichain`, `isModularLattice_twoPointExt_antichain`,
  `exists_not_inf_sup_left_twoPointExt_antichain`, `not_distribLattice_twoPointExt_antichain`,
  `not_distribLattice_twoPointExt_antichain_fin`: antichain partial lattices and their two-point
  extensions $\mathbf{M}_\alpha$.
* `TwoChainsPartialLattice`, `TwoChainsPartialLattice.instPartialLattice`,
  `isStronglyModular_twoChainsPartialLattice`, `not_isModularLattice_twoPointExt_twoChains`:
  strong modularity of two disjoint two-chains and failure of modularity in its two-point
  extension.

## Source correspondence

* Example 3.4 and Figures 2–3 (`main.tex` lines 375–420):
  - Partial lattice $\mathbf{L}_1$ (Figure 2): `Ex34L1`, `Ex34L1.instPartialLattice`,
    `Ex34L1.isTotalInf`, `Ex34L1.not_isTotalSup`.
  - Partial lattice $\mathbf{L}_2$ (Figure 3): `Ex34L2`, `Ex34L2.instLattice`,
    `Ex34L2.instPartialLattice`, `Ex34L2.isTotalSup`, `Ex34L2.isTotalInf`.
  - Comparison along `ex34Incl`: `ex34Incl`, `ex34Incl_map_psup`, `not_exists_hom_ex34Incl`,
    `not_isPartialSublattice_range_ex34Incl`.
  - Comparison of two-point extensions $\mathbf{L}_1^* \simeq_o \mathbf{N}_5$ and
    $\mathbf{L}_2^* \cong \mathbf{L}_2$: `twoPointExtEx34L1OrderIsoPentagonN5`,
    `twoPointExtEx34L2IsoSelf`, `twoPointExtEx34L2OrderIsoSelf`, `card_twoPointExt_ex34L1`,
    `card_twoPointExt_ex34L2`, `not_exists_injective_twoPointExt_ex34`.
* Section 6 Conclusion (`main.tex` lines 1002–1005):
  - Antichain partial lattices and $\mathbf{M}_n$: `Antichain`, `Antichain.instPartialLattice`,
    `isStronglyDistributive_antichain`, `isStronglyModular_antichain`,
    `isModularLattice_twoPointExt_antichain`, `not_distribLattice_twoPointExt_antichain`,
    `not_distribLattice_twoPointExt_antichain_fin`.
  - Non-preservation of strong modularity: `TwoChainsPartialLattice`,
    `isStronglyModular_twoChainsPartialLattice`, `not_isModularLattice_twoPointExt_twoChains`.

## Formalization Notes

1. In Example 3.4 (`main.tex` lines 398–419), the text states that $\mathbf{L}_1$ (Figure 2) is a
   partial sublattice of $\mathbf{L}_2$ (Figure 3) and that $\mathrm{id}_{L_1}$ is a non-closed
   homomorphism from $\mathbf{L}_1$ to $\mathbf{L}_2$. In Figure 2, $a$ and $c$ are incomparable
   with common lower bound $0$, so $a \wedge_{\mathbf{L}_1} c = 0$, whereas in Figure 3, $a < c$,
   so $a \wedge_{\mathbf{L}_2} c = a \ne 0$. Hence `ex34Incl` preserves all partial joins
   (`ex34Incl_map_psup`) but fails to preserve $a \wedge c$, so `ex34Incl` is neither a partial
   lattice homomorphism (`not_exists_hom_ex34Incl`) nor a partial sublattice embedding
   (`not_isPartialSublattice_range_ex34Incl`).
2. In Section 6 (`main.tex` line 1004), the text describes the two-point extension
   $\mathbf{M}_n$ of an $n$-element antichain ($n \ge 3$) as "non-modular" when illustrating that
   strong distributivity is not preserved by two-point extensions. Every $\mathbf{M}_n$ is in fact
   modular (`isModularLattice_twoPointExt_antichain`) and non-distributive
   (`not_distribLattice_twoPointExt_antichain`), while strong modularity fails under two-point
   extensions for two disjoint two-chains (`isStronglyModular_twoChainsPartialLattice`,
   `not_isModularLattice_twoPointExt_twoChains`).
-/

@[expose] public section

namespace Papers.arxiv_2201_06046

/-! ### 1. Example 3.4: Partial lattice L₁ (Figure 2) and lattice L₂ (Figure 3) -/

/-- Four-element carrier $\{0, a, b, c\}$ of the partial lattice $\mathbf{L}_1$ depicted in
Figure 2 of Example 3.4 (`zero < a`, `zero < b < c`, with `a` incomparable to `b` and `c`). -/
inductive Ex34L1 : Type
  /-- Bottom element $0$. -/
  | zero : Ex34L1
  /-- Isolated atom $a$ incomparable with $b$ and `c`. -/
  | a : Ex34L1
  /-- Lower element $b$ of the right chain $0 < b < c$. -/
  | b : Ex34L1
  /-- Upper element $c$ of the right chain $0 < b < c$. -/
  | c : Ex34L1
  deriving DecidableEq

namespace Ex34L1

/-- Equivalence between `Ex34L1` and `Fin 4`. -/
def equivFin4 : Ex34L1 ≃ Fin 4 where
  toFun
    | .zero => 0
    | .a => 1
    | .b => 2
    | .c => 3
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .a
    | ⟨2, _⟩ => .b
    | ⟨3, _⟩ => .c
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Ex34L1`. -/
instance instFintype : Fintype Ex34L1 :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

/-- `Ex34L1` has cardinality `4`. -/
@[simp, grind =]
theorem card_eq : Fintype.card Ex34L1 = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

/-- Partial join operation on `Ex34L1`: defined on all pairs except `{a, b}` and `{a, c}`. -/
def psupFun : Ex34L1 → Ex34L1 → Option Ex34L1
  | .zero, x | x, .zero => some x
  | .a, .a => some .a
  | .b, .b => some .b
  | .b, .c | .c, .b | .c, .c => some .c
  | _, _ => none

/-- Partial meet operation on `Ex34L1`: everywhere defined with `pinf a b = pinf a c = some zero`.
-/
def pinfFun : Ex34L1 → Ex34L1 → Option Ex34L1
  | .zero, _ | _, .zero => some .zero
  | .a, .a => some .a
  | .b, .b | .b, .c | .c, .b => some .b
  | .c, .c => some .c
  | .a, .b | .b, .a | .a, .c | .c, .a => some .zero

/-- `PartialLattice` instance on `Ex34L1` realizing Figure 2. -/
instance instPartialLattice : PartialLattice Ex34L1 where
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

/-- Definitional evaluation of `PartialLattice.psup` on `Ex34L1`. -/
@[simp, grind =]
theorem psup_eq (x y : Ex34L1) : PartialLattice.psup x y = psupFun x y := rfl

/-- Definitional evaluation of `PartialLattice.pinf` on `Ex34L1`. -/
@[simp, grind =]
theorem pinf_eq (x y : Ex34L1) : PartialLattice.pinf x y = pinfFun x y := rfl

/-- Partial meet is everywhere defined on `Ex34L1`. -/
theorem isTotalInf : PartialLattice.IsTotalInf Ex34L1 := fun x y ↦ by
  cases x <;> cases y <;> rfl

/-- Partial join is not everywhere defined on `Ex34L1` (for example, `psup a b = none`). -/
theorem not_isTotalSup : ¬ PartialLattice.IsTotalSup Ex34L1 := by
  intro htot
  have hab := htot .a .b
  simp only [psup_eq] at hab
  cases hab

/-- Kernel decidability of `PartialLattice.IsTotalInf Ex34L1`. -/
instance instDecidableIsTotalInf : Decidable (PartialLattice.IsTotalInf Ex34L1) :=
  isTrue isTotalInf

/-- Kernel decidability of `PartialLattice.IsTotalSup Ex34L1`. -/
instance instDecidableIsTotalSup : Decidable (PartialLattice.IsTotalSup Ex34L1) :=
  isFalse not_isTotalSup

end Ex34L1

/-- Four-element carrier $\{0, a, b, c\}$ of the lattice $\mathbf{L}_2$ depicted in Figure 3 of
Example 3.4 (`zero < a, b < c`). -/
inductive Ex34L2 : Type
  /-- Bottom element $0$. -/
  | zero : Ex34L2
  /-- Left atom $a$. -/
  | a : Ex34L2
  /-- Right atom $b$. -/
  | b : Ex34L2
  /-- Top element $c$. -/
  | c : Ex34L2
  deriving DecidableEq

namespace Ex34L2

/-- Equivalence between `Ex34L2` and `Fin 4`. -/
def equivFin4 : Ex34L2 ≃ Fin 4 where
  toFun
    | .zero => 0
    | .a => 1
    | .b => 2
    | .c => 3
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .a
    | ⟨2, _⟩ => .b
    | ⟨3, _⟩ => .c
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `Ex34L2`. -/
instance instFintype : Fintype Ex34L2 :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

/-- `Ex34L2` has cardinality `4`. -/
@[simp, grind =]
theorem card_eq : Fintype.card Ex34L2 = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

/-- Binary join operation on `Ex34L2`. -/
def supFun : Ex34L2 → Ex34L2 → Ex34L2
  | .zero, x | x, .zero => x
  | .c, _ | _, .c => .c
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b | .b, .a => .c

/-- Binary meet operation on `Ex34L2`. -/
def infFun : Ex34L2 → Ex34L2 → Ex34L2
  | .c, x | x, .c => x
  | .zero, _ | _, .zero => .zero
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b | .b, .a => .zero

/-- Four-element diamond lattice structure on `Ex34L2` realizing Figure 3. -/
instance instLattice : Lattice Ex34L2 where
  sup := supFun
  inf := infFun
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Canonical `PartialLattice` instance on `Ex34L2` induced by `Ex34L2.instLattice`. -/
instance instPartialLattice : PartialLattice Ex34L2 :=
  PartialLattice.ofLattice Ex34L2

/-- Partial join is everywhere defined on `Ex34L2`. -/
theorem isTotalSup : PartialLattice.IsTotalSup Ex34L2 :=
  PartialLattice.isTotalSup_ofLattice Ex34L2

/-- Partial meet is everywhere defined on `Ex34L2`. -/
theorem isTotalInf : PartialLattice.IsTotalInf Ex34L2 :=
  PartialLattice.isTotalInf_ofLattice Ex34L2

/-- Kernel decidability of `PartialLattice.IsTotalInf Ex34L2`. -/
instance instDecidableIsTotalInf : Decidable (PartialLattice.IsTotalInf Ex34L2) :=
  isTrue isTotalInf

/-- Kernel decidability of `PartialLattice.IsTotalSup Ex34L2`. -/
instance instDecidableIsTotalSup : Decidable (PartialLattice.IsTotalSup Ex34L2) :=
  isTrue isTotalSup

end Ex34L2

/-- Canonical set-theoretic identification $\mathrm{id}_{L_1} : L_1 \to L_2$ identifying the
four elements `{zero, a, b, c}` of `Ex34L1` and `Ex34L2`. -/
def ex34Incl : Ex34L1 → Ex34L2
  | .zero => .zero
  | .a => .a
  | .b => .b
  | .c => .c

/-- Definitional unfolding of `ex34Incl`. -/
theorem ex34Incl_def :
    ex34Incl = fun
      | .zero => .zero
      | .a => .a
      | .b => .b
      | .c => .c := rfl

/-- `ex34Incl` maps `Ex34L1.zero` to `Ex34L2.zero`. -/
@[simp, grind =]
theorem ex34Incl_zero : ex34Incl .zero = .zero := rfl

/-- `ex34Incl` maps `Ex34L1.a` to `Ex34L2.a`. -/
@[simp, grind =]
theorem ex34Incl_a : ex34Incl .a = .a := rfl

/-- `ex34Incl` maps `Ex34L1.b` to `Ex34L2.b`. -/
@[simp, grind =]
theorem ex34Incl_b : ex34Incl .b = .b := rfl

/-- `ex34Incl` maps `Ex34L1.c` to `Ex34L2.c`. -/
@[simp, grind =]
theorem ex34Incl_c : ex34Incl .c = .c := rfl

/-- `ex34Incl` is injective. -/
theorem ex34Incl_injective : Function.Injective ex34Incl := by
  intro x y h
  cases x <;> cases y <;> first | rfl | exact (nomatch h)

/-- `ex34Incl` is surjective. -/
theorem ex34Incl_surjective : Function.Surjective ex34Incl
  | .zero => ⟨.zero, rfl⟩
  | .a => ⟨.a, rfl⟩
  | .b => ⟨.b, rfl⟩
  | .c => ⟨.c, rfl⟩

/-- `ex34Incl` is a bijection between `Ex34L1` and `Ex34L2`. -/
theorem ex34Incl_bijective : Function.Bijective ex34Incl :=
  ⟨ex34Incl_injective, ex34Incl_surjective⟩

/-- The image of `ex34Incl` is all of `Ex34L2`. -/
theorem range_ex34Incl : Set.range ex34Incl = Set.univ :=
  ex34Incl_surjective.range_eq

/-- `ex34Incl` preserves every defined partial join from `Ex34L1` to `Ex34L2`. -/
theorem ex34Incl_map_psup {u v w : Ex34L1} (huv : PartialLattice.psup u v = some w) :
    PartialLattice.psup (ex34Incl u) (ex34Incl v) = some (ex34Incl w) := by
  cases u <;> cases v <;> cases w <;> cases huv <;> rfl

/-- Bijection between `Ex34L1` and `Set.range ex34Incl`. -/
noncomputable def ex34InclRangeEquiv : Ex34L1 ≃ Set.range ex34Incl :=
  Equiv.ofInjective ex34Incl ex34Incl_injective

/-- Transported `PartialLattice` structure on `Set.range ex34Incl` induced by `Ex34L1`. -/
@[instance_reducible]
noncomputable def partialLatticeRangeEx34Incl : PartialLattice (Set.range ex34Incl) where
  psup x y := (PartialLattice.psup (ex34InclRangeEquiv.symm x)
    (ex34InclRangeEquiv.symm y)).map ex34InclRangeEquiv
  pinf x y := (PartialLattice.pinf (ex34InclRangeEquiv.symm x)
    (ex34InclRangeEquiv.symm y)).map ex34InclRangeEquiv
  psup_idem x := by simp
  pinf_idem x := by simp
  psup_comm x y := congrArg (Option.map ex34InclRangeEquiv)
    (PartialLattice.psup_comm (ex34InclRangeEquiv.symm x) (ex34InclRangeEquiv.symm y))
  pinf_comm x y := congrArg (Option.map ex34InclRangeEquiv)
    (PartialLattice.pinf_comm (ex34InclRangeEquiv.symm x) (ex34InclRangeEquiv.symm y))
  psup_assoc x y z := by
    generalize ex34InclRangeEquiv.symm x = u, ex34InclRangeEquiv.symm y = v,
      ex34InclRangeEquiv.symm z = w
    cases u <;> cases v <;> cases w <;>
      simp only [Ex34L1.psup_eq, Ex34L1.psupFun, Option.map_some, Option.map_none,
        Option.bind_some, Option.bind_none, Equiv.symm_apply_apply]
  pinf_assoc x y z := by
    generalize ex34InclRangeEquiv.symm x = u, ex34InclRangeEquiv.symm y = v,
      ex34InclRangeEquiv.symm z = w
    cases u <;> cases v <;> cases w <;>
      simp only [Ex34L1.pinf_eq, Ex34L1.pinfFun, Option.map_some,
        Option.bind_some, Equiv.symm_apply_apply]
  pinf_of_psup_eq_left {x y} h := by
    rw [Option.map_eq_some_iff] at h ⊢
    rcases h with ⟨w, hw, hwEq⟩
    have hw' : w = ex34InclRangeEquiv.symm x :=
      ex34InclRangeEquiv.injective (hwEq.trans (ex34InclRangeEquiv.apply_symm_apply x).symm)
    subst hw'
    exact ⟨ex34InclRangeEquiv.symm y, PartialLattice.pinf_of_psup_eq_left hw,
      ex34InclRangeEquiv.apply_symm_apply y⟩
  psup_of_pinf_eq_left {x y} h := by
    rw [Option.map_eq_some_iff] at h ⊢
    rcases h with ⟨w, hw, hwEq⟩
    have hw' : w = ex34InclRangeEquiv.symm x :=
      ex34InclRangeEquiv.injective (hwEq.trans (ex34InclRangeEquiv.apply_symm_apply x).symm)
    subst hw'
    exact ⟨ex34InclRangeEquiv.symm y, PartialLattice.psup_of_pinf_eq_left hw,
      ex34InclRangeEquiv.apply_symm_apply y⟩

/-- Because `pinf a c = some zero` in `Ex34L1` (Figure 2) whereas `pinf (ex34Incl a) (ex34Incl c) =
some a` in `Ex34L2` (Figure 3), `ex34Incl` is not the underlying function of any partial lattice
homomorphism `Ex34L1 → Ex34L2`. -/
theorem not_exists_hom_ex34Incl :
    ¬ ∃ h : PartialLatticeHom Ex34L1 Ex34L2, (h : Ex34L1 → Ex34L2) = ex34Incl := by
  rintro ⟨h, hh⟩
  have hmap := h.map_pinf (a := Ex34L1.a) (b := Ex34L1.c) (d := Ex34L1.zero) rfl
  have ha : h .a = .a := congrFun hh .a
  have hc : h .c = .c := congrFun hh .c
  have hz : h .zero = .zero := congrFun hh .zero
  rw [ha, hc, hz] at hmap
  cases hmap

/-- Consequently, `Set.range ex34Incl` equipped with the transported `Ex34L1` structure is not a
partial sublattice of `Ex34L2`. -/
theorem not_isPartialSublattice_range_ex34Incl :
    ¬ @PartialLattice.IsPartialSublattice Ex34L2 _
      (Set.range ex34Incl) partialLatticeRangeEx34Incl := by
  intro hsub
  rw [@PartialLattice.isPartialSublattice_iff_exists_hom Ex34L2 _
    (Set.range ex34Incl) partialLatticeRangeEx34Incl] at hsub
  rcases hsub with ⟨h, hh⟩
  let emb : @PartialLatticeHom Ex34L1 (Set.range ex34Incl) _ partialLatticeRangeEx34Incl :=
    @PartialLatticeHom.mk Ex34L1 (Set.range ex34Incl) _ partialLatticeRangeEx34Incl
      ex34InclRangeEquiv
      (fun {u v w} hab ↦ by
        change (PartialLattice.psup (ex34InclRangeEquiv.symm (ex34InclRangeEquiv u))
          (ex34InclRangeEquiv.symm (ex34InclRangeEquiv v))).map ex34InclRangeEquiv =
          some (ex34InclRangeEquiv w)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hab]
        rfl)
      (fun {u v w} hab ↦ by
        change (PartialLattice.pinf (ex34InclRangeEquiv.symm (ex34InclRangeEquiv u))
          (ex34InclRangeEquiv.symm (ex34InclRangeEquiv v))).map ex34InclRangeEquiv =
          some (ex34InclRangeEquiv w)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hab]
        rfl)
  refine not_exists_hom_ex34Incl
    ⟨@PartialLatticeHom.comp Ex34L1 (Set.range ex34Incl) Ex34L2 _
      partialLatticeRangeEx34Incl _ h emb, ?_⟩
  funext u
  exact congrFun hh (ex34InclRangeEquiv u)

private lemma pentagonN5_le_top (u : PentagonN5) : u ≤ .top := by
  rw [← sup_eq_right]
  cases u <;> rfl

private lemma pentagonN5_not_top_le_of_ne_top {u : PentagonN5} (hu : u ≠ .top) :
    ¬ (PentagonN5.top ≤ u) := by
  rw [← sup_eq_right]
  cases u with
  | top => exact (hu rfl).elim
  | bot | a | b | c => intro h; cases h

/-- Canonical order isomorphism $\mathbf{L}_1^* \simeq_o \mathbf{N}_5$ between the two-point
extension of `Ex34L1` and the five-element pentagon lattice `PentagonN5`. -/
def twoPointExtEx34L1OrderIsoPentagonN5 : TwoPointExt Ex34L1 ≃o PentagonN5 where
  toFun
    | .coe .zero => .bot
    | .coe .b => .a
    | .coe .c => .b
    | .coe .a => .c
    | .bot h => (h Ex34L1.isTotalInf).elim
    | .top _ => .top
  invFun
    | .bot => .coe .zero
    | .a => .coe .b
    | .b => .coe .c
    | .c => .coe .a
    | .top => .top Ex34L1.not_isTotalSup
  left_inv x := by
    cases x with
    | coe u => cases u <;> rfl
    | bot h => exact (h Ex34L1.isTotalInf).elim
    | top _ => rfl
  right_inv y := by cases y <;> rfl
  map_rel_iff' {x y} := by
    cases x with
    | bot h => exact (h Ex34L1.isTotalInf).elim
    | top hx =>
      cases y with
      | bot h => exact (h Ex34L1.isTotalInf).elim
      | top hy =>
        have heq : TwoPointExt.top hx = TwoPointExt.top hy := rfl
        simp [heq]
      | coe v =>
        simp only [TwoPointExt.not_top_le_coe, iff_false]
        apply pentagonN5_not_top_le_of_ne_top
        cases v <;> intro h <;> cases h
    | coe u =>
      cases y with
      | bot h => exact (h Ex34L1.isTotalInf).elim
      | top hy =>
        simp only [TwoPointExt.le_top, iff_true]
        exact pentagonN5_le_top _
      | coe v =>
        rw [TwoPointExt.coe_le_coe, PartialLattice.le_iff_psup, ← sup_eq_right]
        cases u <;> cases v <;> decide

/-- `twoPointExtEx34L1OrderIsoPentagonN5` maps `coe zero` to `PentagonN5.bot`. -/
@[simp, grind =]
theorem twoPointExtEx34L1OrderIsoPentagonN5_coe_zero :
    twoPointExtEx34L1OrderIsoPentagonN5 (.coe .zero) = .bot := rfl

/-- `twoPointExtEx34L1OrderIsoPentagonN5` maps `coe b` to `PentagonN5.a`. -/
@[simp, grind =]
theorem twoPointExtEx34L1OrderIsoPentagonN5_coe_b :
    twoPointExtEx34L1OrderIsoPentagonN5 (.coe .b) = .a := rfl

/-- `twoPointExtEx34L1OrderIsoPentagonN5` maps `coe c` to `PentagonN5.b`. -/
@[simp, grind =]
theorem twoPointExtEx34L1OrderIsoPentagonN5_coe_c :
    twoPointExtEx34L1OrderIsoPentagonN5 (.coe .c) = .b := rfl

/-- `twoPointExtEx34L1OrderIsoPentagonN5` maps `coe a` to `PentagonN5.c`. -/
@[simp, grind =]
theorem twoPointExtEx34L1OrderIsoPentagonN5_coe_a :
    twoPointExtEx34L1OrderIsoPentagonN5 (.coe .a) = .c := rfl

/-- `twoPointExtEx34L1OrderIsoPentagonN5` maps `top _` to `PentagonN5.top`. -/
@[simp, grind =]
theorem twoPointExtEx34L1OrderIsoPentagonN5_top (h : ¬ PartialLattice.IsTotalSup Ex34L1) :
    twoPointExtEx34L1OrderIsoPentagonN5 (.top h) = .top := rfl

/-- Since `Ex34L2` is already a lattice, it is isomorphic as a partial lattice to
`TwoPointExt Ex34L2`. -/
def twoPointExtEx34L2IsoSelf :
    @PartialLatticeIso Ex34L2 (TwoPointExt Ex34L2) _
      (PartialLattice.ofLattice (TwoPointExt Ex34L2)) :=
  TwoPointExt.isoSelf Ex34L2.isTotalSup Ex34L2.isTotalInf

/-- Canonical order isomorphism $\mathbf{L}_2^* \simeq_o \mathbf{L}_2$. -/
def twoPointExtEx34L2OrderIsoSelf : TwoPointExt Ex34L2 ≃o Ex34L2 where
  toFun
    | .coe x => x
    | .bot h => (h Ex34L2.isTotalInf).elim
    | .top h => (h Ex34L2.isTotalSup).elim
  invFun := TwoPointExt.coe
  left_inv x := by
    cases x with
    | coe _ => rfl
    | bot h => exact (h Ex34L2.isTotalInf).elim
    | top h => exact (h Ex34L2.isTotalSup).elim
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    cases x with
    | bot h => exact (h Ex34L2.isTotalInf).elim
    | top h => exact (h Ex34L2.isTotalSup).elim
    | coe u =>
      cases y with
      | bot h => exact (h Ex34L2.isTotalInf).elim
      | top h => exact (h Ex34L2.isTotalSup).elim
      | coe v => exact TwoPointExt.coe_le_coe

/-- Pointwise evaluation of `twoPointExtEx34L2OrderIsoSelf` on `TwoPointExt.coe x`. -/
@[simp, grind =]
theorem twoPointExtEx34L2OrderIsoSelf_apply_coe (x : Ex34L2) :
    twoPointExtEx34L2OrderIsoSelf (.coe x) = x := rfl

/-- Pointwise evaluation of `twoPointExtEx34L2OrderIsoSelf.symm`. -/
@[simp, grind =]
theorem twoPointExtEx34L2OrderIsoSelf_symm_apply (x : Ex34L2) :
    twoPointExtEx34L2OrderIsoSelf.symm x = .coe x := rfl

/-- The two-point extension $\mathbf{L}_1^*$ has cardinality `5`. -/
@[simp, grind =]
theorem card_twoPointExt_ex34L1 : Fintype.card (TwoPointExt Ex34L1) = 5 := by
  rw [TwoPointExt.card_eq_of_totalInf_not_totalSup Ex34L1.isTotalInf Ex34L1.not_isTotalSup,
    Ex34L1.card_eq]

/-- The two-point extension $\mathbf{L}_2^*$ has cardinality `4`. -/
@[simp, grind =]
theorem card_twoPointExt_ex34L2 : Fintype.card (TwoPointExt Ex34L2) = 4 := by
  rw [TwoPointExt.card_eq_of_total Ex34L2.isTotalSup Ex34L2.isTotalInf, Ex34L2.card_eq]

/-- Although `Ex34L1` embeds into `Ex34L2` as a partial sublattice, there is no injective map
from `TwoPointExt Ex34L1` (of cardinality `5`) into `TwoPointExt Ex34L2` (of cardinality `4`);
hence $L_1^* \not\subseteq L_2^*$ and $\mathbf{L}_1^*$ is not the smallest lattice containing
$\mathbf{L}_1$ as a partial sublattice. -/
theorem not_exists_injective_twoPointExt_ex34 :
    ¬ ∃ f : TwoPointExt Ex34L1 → TwoPointExt Ex34L2, Function.Injective f := by
  rintro ⟨f, hf⟩
  have hle := Fintype.card_le_of_injective f hf
  rw [card_twoPointExt_ex34L1, card_twoPointExt_ex34L2] at hle
  omega

/-! ### 2. Section 6 Conclusion: Antichain partial lattices and two disjoint two-chains -/

/-- Discrete antichain wrapper around a carrier `α`, carrying the trivial partial lattice structure
in which `psup x y` and `pinf x y` are defined only when `x = y`. Using a dedicated wrapper type
avoids global `PartialLattice α` typeclass pollution. -/
structure Antichain (α : Type*) where
  /-- Underlying element of `α`. -/
  val : α

namespace Antichain

/-- Two elements of `Antichain α` are equal iff their underlying values in `α` are equal. -/
@[ext]
theorem ext {α : Type*} {x y : Antichain α} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Decidable equality on `Antichain α` when `α` has decidable equality. -/
instance instDecidableEq {α : Type*} [DecidableEq α] : DecidableEq (Antichain α)
  | ⟨x⟩, ⟨y⟩ => decidable_of_iff (x = y) ⟨congrArg mk, fun h ↦ by injection h⟩

/-- Canonical equivalence `Antichain α ≃ α`. -/
def equiv (α : Type*) : Antichain α ≃ α where
  toFun := Antichain.val
  invFun := Antichain.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `Antichain α` when `α` is finite. -/
instance instFintype {α : Type*} [Fintype α] : Fintype (Antichain α) :=
  Fintype.ofEquiv α (equiv α).symm

/-- `Antichain α` has the same cardinality as `α`. -/
@[simp, grind =]
theorem card_eq (α : Type*) [Fintype α] : Fintype.card (Antichain α) = Fintype.card α :=
  Fintype.card_congr (equiv α)

/-- Discrete partial lattice structure on `Antichain α`: `psup x y` and `pinf x y` equal
`some x` when `x = y` and `none` otherwise. -/
noncomputable instance instPartialLattice (α : Type*) : PartialLattice (Antichain α) where
  psup x y := @ite _ (x = y) (Classical.decEq _ x y) (some x) none
  pinf x y := @ite _ (x = y) (Classical.decEq _ x y) (some x) none
  psup_idem _ := by split_ifs <;> simp_all
  pinf_idem _ := by split_ifs <;> simp_all
  psup_comm x y := by split_ifs <;> subst_vars <;> simp_all
  pinf_comm x y := by split_ifs <;> subst_vars <;> simp_all
  psup_assoc x y z := by split_ifs <;> subst_vars <;> simp_all
  pinf_assoc x y z := by split_ifs <;> subst_vars <;> simp_all
  pinf_of_psup_eq_left {x y} h := by
    split_ifs at h ⊢
    subst_vars
    rfl
  psup_of_pinf_eq_left {x y} h := by
    split_ifs at h ⊢
    subst_vars
    rfl

/-- Definitional formula for `PartialLattice.psup` on `Antichain α`. -/
theorem psup_eq_ite {α : Type*} (x y : Antichain α) :
    PartialLattice.psup x y = @ite _ (x = y) (Classical.decEq _ x y) (some x) none := rfl

/-- Definitional formula for `PartialLattice.pinf` on `Antichain α`. -/
theorem pinf_eq_ite {α : Type*} (x y : Antichain α) :
    PartialLattice.pinf x y = @ite _ (x = y) (Classical.decEq _ x y) (some x) none := rfl

/-- In `Antichain α`, the partial join of distinct elements is `none`. -/
@[simp, grind =]
theorem psup_of_ne {α : Type*} {x y : Antichain α} (h : x ≠ y) :
    PartialLattice.psup x y = none := by
  rw [psup_eq_ite]
  split_ifs with hxy
  · exact (h hxy).elim
  · rfl

/-- In `Antichain α`, the partial meet of distinct elements is `none`. -/
@[simp, grind =]
theorem pinf_of_ne {α : Type*} {x y : Antichain α} (h : x ≠ y) :
    PartialLattice.pinf x y = none := by
  rw [pinf_eq_ite]
  split_ifs with hxy
  · exact (h hxy).elim
  · rfl

/-- The induced partial order on `Antichain α` is discrete (`x ≤ y ↔ x = y`). -/
@[simp, grind =]
theorem le_iff_eq {α : Type*} {x y : Antichain α} : x ≤ y ↔ x = y := by
  rw [PartialLattice.le_iff_psup]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

end Antichain

/-- Every antichain partial lattice `Antichain α` is strongly distributive. -/
theorem isStronglyDistributive_antichain (α : Type*) :
    PartialLattice.IsStronglyDistributive (Antichain α) := by
  rw [PartialLattice.isStronglyDistributive_iff]
  intro x y z
  by_cases hyz : y = z
  · subst hyz
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  · by_cases hxy : x = y
    · subst hxy; simp [hyz]
    · simp [hxy, hyz]

/-- Every antichain partial lattice `Antichain α` is strongly modular. -/
theorem isStronglyModular_antichain (α : Type*) :
    PartialLattice.IsStronglyModular (Antichain α) := by
  rw [PartialLattice.isStronglyModular_iff]
  intro x y z
  by_cases hxz : x = z
  · subst hxz
    by_cases hyz : y = x
    · subst hyz; simp
    · have hxy : x ≠ y := Ne.symm hyz
      simp [hyz, hxy]
  · simp [hxz]

/-- The two-point extension `TwoPointExt (Antichain α)` (the diamond lattice $\mathbf{M}_\alpha$)
is modular for every carrier `α`. -/
theorem isModularLattice_twoPointExt_antichain (α : Type*) :
    IsModularLattice (TwoPointExt (Antichain α)) where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    cases x with
    | bot _ => simp
    | top hsup =>
      have hz : z = TwoPointExt.top hsup := le_antisymm (TwoPointExt.le_top z hsup) hxz
      subst hz; simp
    | coe u =>
      cases z with
      | bot hinf => exact (TwoPointExt.not_coe_le_bot u hinf hxz).elim
      | top _ => simp
      | coe w =>
        have huw : u = w := Antichain.le_iff_eq.mp (TwoPointExt.coe_le_coe.mp hxz)
        subst huw
        simp

/-- Whenever `α` has at least three distinct elements, `TwoPointExt (Antichain α)` exhibits a
concrete failure of the distributive identity $x \wedge (y \vee z) = (x \wedge y) \vee
(x \wedge z)$. -/
theorem exists_not_inf_sup_left_twoPointExt_antichain {α : Type*}
    (h3 : ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ x y z : TwoPointExt (Antichain α), x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) := by
  rcases h3 with ⟨u, v, w, huv, huw, hvw⟩
  have huv' : (⟨u⟩ : Antichain α) ≠ ⟨v⟩ := fun h ↦ huv (congrArg Antichain.val h)
  have huw' : (⟨u⟩ : Antichain α) ≠ ⟨w⟩ := fun h ↦ huw (congrArg Antichain.val h)
  have hvw' : (⟨v⟩ : Antichain α) ≠ ⟨w⟩ := fun h ↦ hvw (congrArg Antichain.val h)
  refine ⟨.coe ⟨u⟩, .coe ⟨v⟩, .coe ⟨w⟩, ?_⟩
  rw [TwoPointExt.sup_coe_coe_of_psup_eq_none (Antichain.psup_of_ne hvw'),
    TwoPointExt.inf_top_right,
    TwoPointExt.inf_coe_coe_of_pinf_eq_none (Antichain.pinf_of_ne huv'),
    TwoPointExt.inf_coe_coe_of_pinf_eq_none (Antichain.pinf_of_ne huw'),
    TwoPointExt.sup_bot_left]
  exact TwoPointExt.coe_ne_bot _ _

/-- Whenever `α` has at least three distinct elements, `TwoPointExt (Antichain α)` cannot be
equipped with a `DistribLattice` structure extending `TwoPointExt.instLattice`. -/
theorem not_distribLattice_twoPointExt_antichain {α : Type*}
    (h3 : ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (inst : DistribLattice (TwoPointExt (Antichain α)))
    (hlat : inst.toLattice = TwoPointExt.instLattice) : False := by
  rcases exists_not_inf_sup_left_twoPointExt_antichain h3 with ⟨x, y, z, hne⟩
  have hdist := @inf_sup_left (TwoPointExt (Antichain α)) inst x y z
  rw [hlat] at hdist
  exact hne hdist

/-- For every `n ≥ 3`, the two-point extension $\mathbf{M}_n$ of the $n$-element antichain
`Antichain (Fin n)` fails to be a distributive lattice. -/
theorem not_distribLattice_twoPointExt_antichain_fin (n : ℕ) (hn : 3 ≤ n)
    (inst : DistribLattice (TwoPointExt (Antichain (Fin n))))
    (hlat : inst.toLattice = TwoPointExt.instLattice) : False := by
  refine not_distribLattice_twoPointExt_antichain ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
    ?_, ?_, ?_⟩ inst hlat <;> intro h <;> injection h with h' <;> omega

/-- Four-element partial lattice consisting of two disjoint two-element chains $a_0 < a_1$ and
$b_0 < b_1$, providing a strongly modular partial lattice whose two-point extension is
non-modular. -/
inductive TwoChainsPartialLattice : Type
  /-- Bottom element $a_0$ of the first two-chain. -/
  | a₀ : TwoChainsPartialLattice
  /-- Top element $a_1$ of the first two-chain. -/
  | a₁ : TwoChainsPartialLattice
  /-- Bottom element $b_0$ of the second two-chain. -/
  | b₀ : TwoChainsPartialLattice
  /-- Top element $b_1$ of the second two-chain. -/
  | b₁ : TwoChainsPartialLattice
  deriving DecidableEq

namespace TwoChainsPartialLattice

/-- Equivalence between `TwoChainsPartialLattice` and `Fin 4`. -/
def equivFin4 : TwoChainsPartialLattice ≃ Fin 4 where
  toFun
    | .a₀ => 0
    | .a₁ => 1
    | .b₀ => 2
    | .b₁ => 3
  invFun
    | ⟨0, _⟩ => .a₀
    | ⟨1, _⟩ => .a₁
    | ⟨2, _⟩ => .b₀
    | ⟨3, _⟩ => .b₁
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `TwoChainsPartialLattice`. -/
instance instFintype : Fintype TwoChainsPartialLattice :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

/-- `TwoChainsPartialLattice` has cardinality `4`. -/
@[simp, grind =]
theorem card_eq : Fintype.card TwoChainsPartialLattice = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

/-- Partial join on `TwoChainsPartialLattice`: defined within each two-chain and `none` across
the two chains. -/
def psupFun : TwoChainsPartialLattice → TwoChainsPartialLattice → Option TwoChainsPartialLattice
  | .a₀, .a₀ => some .a₀
  | .a₀, .a₁ | .a₁, .a₀ | .a₁, .a₁ => some .a₁
  | .b₀, .b₀ => some .b₀
  | .b₀, .b₁ | .b₁, .b₀ | .b₁, .b₁ => some .b₁
  | _, _ => none

/-- Partial meet on `TwoChainsPartialLattice`: defined within each two-chain and `none` across
the two chains. -/
def pinfFun : TwoChainsPartialLattice → TwoChainsPartialLattice → Option TwoChainsPartialLattice
  | .a₀, .a₀ | .a₀, .a₁ | .a₁, .a₀ => some .a₀
  | .a₁, .a₁ => some .a₁
  | .b₀, .b₀ | .b₀, .b₁ | .b₁, .b₀ => some .b₀
  | .b₁, .b₁ => some .b₁
  | _, _ => none

/-- `PartialLattice` instance on `TwoChainsPartialLattice`. -/
instance instPartialLattice : PartialLattice TwoChainsPartialLattice where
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

/-- Definitional evaluation of `PartialLattice.psup` on `TwoChainsPartialLattice`. -/
@[simp, grind =]
theorem psup_eq (x y : TwoChainsPartialLattice) :
    PartialLattice.psup x y = psupFun x y := rfl

/-- Definitional evaluation of `PartialLattice.pinf` on `TwoChainsPartialLattice`. -/
@[simp, grind =]
theorem pinf_eq (x y : TwoChainsPartialLattice) :
    PartialLattice.pinf x y = pinfFun x y := rfl

/-- Partial join is not everywhere defined on `TwoChainsPartialLattice` (`psup a₀ b₀ = none`). -/
theorem not_isTotalSup : ¬ PartialLattice.IsTotalSup TwoChainsPartialLattice := by
  intro htot
  have hab := htot .a₀ .b₀
  simp only [psup_eq] at hab
  cases hab

/-- Partial meet is not everywhere defined on `TwoChainsPartialLattice` (`pinf a₀ b₀ = none`). -/
theorem not_isTotalInf : ¬ PartialLattice.IsTotalInf TwoChainsPartialLattice := by
  intro htot
  have hab := htot .a₀ .b₀
  simp only [pinf_eq] at hab
  cases hab

/-- Kernel decidability of `PartialLattice.IsTotalSup TwoChainsPartialLattice`. -/
instance instDecidableIsTotalSup :
    Decidable (PartialLattice.IsTotalSup TwoChainsPartialLattice) :=
  isFalse not_isTotalSup

/-- Kernel decidability of `PartialLattice.IsTotalInf TwoChainsPartialLattice`. -/
instance instDecidableIsTotalInf :
    Decidable (PartialLattice.IsTotalInf TwoChainsPartialLattice) :=
  isFalse not_isTotalInf

end TwoChainsPartialLattice

/-- The two-point extension of `TwoChainsPartialLattice` has cardinality `6`. -/
@[simp, grind =]
theorem card_twoPointExt_twoChainsPartialLattice :
    Fintype.card (TwoPointExt TwoChainsPartialLattice) = 6 := by
  rw [TwoPointExt.card_eq_of_not_total TwoChainsPartialLattice.not_isTotalInf
    TwoChainsPartialLattice.not_isTotalSup, TwoChainsPartialLattice.card_eq]

/-- The partial lattice `TwoChainsPartialLattice` of two disjoint two-chains is strongly modular.
-/
theorem isStronglyModular_twoChainsPartialLattice :
    PartialLattice.IsStronglyModular TwoChainsPartialLattice := by
  rw [PartialLattice.isStronglyModular_iff]
  intro x y z
  cases x <;> cases y <;> cases z <;> rfl

/-- The two-point extension `TwoPointExt TwoChainsPartialLattice` fails to be a modular lattice
(witnessed by `x = coe a₀ ≤ coe a₁ = z` and `y = coe b₀`, which span a pentagon $\mathbf{N}_5$),
confirming that strong modularity is not preserved by two-point extensions. -/
theorem not_isModularLattice_twoPointExt_twoChains :
    ¬ IsModularLattice (TwoPointExt TwoChainsPartialLattice) := by
  intro hmod
  have hxz : (TwoPointExt.coe TwoChainsPartialLattice.a₀ :
      TwoPointExt TwoChainsPartialLattice) ≤ .coe .a₁ :=
    TwoPointExt.coe_le_coe.mpr rfl
  have hle := hmod.sup_inf_le_assoc_of_le (TwoPointExt.coe TwoChainsPartialLattice.b₀) hxz
  have hsup : (TwoPointExt.coe TwoChainsPartialLattice.a₀ :
      TwoPointExt TwoChainsPartialLattice) ⊔ .coe .b₀ =
      .top TwoChainsPartialLattice.not_isTotalSup :=
    TwoPointExt.sup_coe_coe_of_psup_eq_none rfl
  have hinf : (TwoPointExt.coe TwoChainsPartialLattice.b₀ :
      TwoPointExt TwoChainsPartialLattice) ⊓ .coe .a₁ =
      .bot TwoChainsPartialLattice.not_isTotalInf :=
    TwoPointExt.inf_coe_coe_of_pinf_eq_none rfl
  rw [hsup, TwoPointExt.inf_top_left, hinf, TwoPointExt.sup_bot_right,
    TwoPointExt.coe_le_coe] at hle
  exact (nomatch hle)

end Papers.arxiv_2201_06046
