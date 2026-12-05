module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki, "The
   $\mathcal{X}$-series of a $p$-group and complements of abelian subgroups", arXiv:2212.02217,
   https://arxiv.org/abs/2212.02217, DOI: https://doi.org/10.1007/s00025-023-01927-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Papers.arxiv_2212_02217.Defs
public import Papers.arxiv_2212_02217.PureSubgroups
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import PaperLib.GroupTheory.PGroup.Frattini

/-!
# Pure Subgroups, Good Backing Series, and Frattini-Free Normal Complements

This module formalizes the pure-subgroup complementation bridges, the odd-prime Heisenberg
counterexample to literal agemo purity, the concrete good backing series constructions and
statement-discrepancy witnesses, and the normal direct-factor complementation theorem for
Frattini-free normal subgroups of finite nilpotent groups and finite $p$-groups from Stefanos
Aivazidis and Maria Loukaki, *The $\mathcal{X}$-series of a $p$-group and complements of abelian
subgroups* (`arXiv:2212.02217v1`, *Results in Mathematics* 78, 161, 2023), in Lean with standard
axioms.

## Main declarations

- **Pure subgroups, power-image identity $(\dagger)$, and agemo identity $(\ddag)$**:
  `exists_isComplement'_iff_forall_pow_image_eq`,
  `exists_isComplement'_iff_forall_map_powMonoidHom_eq`,
  `isPGroup_complement_pure_pow_agemo_tfae`,
  `isPGroup_complement_pure_powMonoidHom_agemo_tfae`,
  `isPGroup_exists_isComplement'_iff_forall_agemo_eq`.
- **Odd-prime Heisenberg exponent-$p$ counterexample to literal agemo complementation**:
  `inf_top_agemo_eq_agemo_of_forall_pow_eq_one`,
  `natCard_heisenbergGroup_zmod`,
  `not_isMulCommutative_heisenbergGroup_zmod`,
  `pow_eq_one_heisenbergGroup_zmod`, `exponent_heisenbergGroup_zmod`,
  `inf_top_agemo_eq_agemo_heisenbergGroup_zmod`,
  `frattini_heisenbergGroup_zmod_eq_zAxis`,
  `top_xSeries_one_heisenbergGroup_zmod_eq_zAxis`,
  `natCard_frattini_heisenbergGroup_zmod`,
  `frattini_heisenbergGroup_zmod_ne_bot`,
  `isMulCommutative_frattini_heisenbergGroup_zmod`,
  `not_exists_isComplement'_frattini_heisenbergGroup_zmod`,
  `exists_abelian_forall_agemo_eq_not_complemented_heisenbergGroup`.
- **Direct-product laws, intersection closure, and concrete good backing series**:
  `top_agemo_prod`, `top_ohm_prod`, `IsGoodBackingSeries.inf`,
  `IsLiteralGoodBackingSeries.inf`, `topBackingSeries`,
  `isGoodBackingSeries_topBackingSeries`, `goodSeries_topBackingSeries`,
  `ohmOneBackingSeries`, `isGoodBackingSeries_ohmOneBackingSeries`,
  `goodSeries_ohmOneBackingSeries`, `agemoPredBackingSeries`,
  `isGoodBackingSeries_agemoPredBackingSeries`,
  `goodSeries_agemoPredBackingSeries`, `agemoPredInfOhmOneBackingSeries`,
  `isGoodBackingSeries_agemoPredInfOhmOneBackingSeries`,
  `goodSeries_agemoPredInfOhmOneBackingSeries`, `cutoffOneBackingSeries`,
  `isLiteralGoodBackingSeries_cutoffOneBackingSeries`,
  `not_isGoodBackingSeries_cutoffOneBackingSeries`,
  `top_ohm_one_multiplicative_zmod`,
  `top_goodSeries_topBackingSeries_one_multiplicative_zmod`,
  `not_top_ohm_one_le_top_goodSeries_multiplicative_zmod`.
- **Frattini-free normal subgroups and normal complements in nilpotent and $p$-groups**:
  `isComplement'_prodMulEquiv`, `isComplement'_prodMulEquiv_def`,
  `isComplement'_prodMulEquiv_apply`, `isComplement'_frattini_eq_sup_map`,
  `commutator_le_frattini_of_isNilpotent`,
  `isMulCommutative_of_frattini_eq_bot_of_isNilpotent`,
  `frattini_eq_bot_of_normal_of_inf_frattini_eq_bot`,
  `isMulCommutative_of_normal_of_inf_frattini_eq_bot_of_isNilpotent`,
  `exists_normal_isComplement'_of_inf_frattini_eq_bot_of_isNilpotent`,
  `isPGroup_isElemAbelian_of_normal_of_inf_frattini_eq_bot`,
  `isPGroup_exists_normal_isComplement'_of_inf_frattini_eq_bot`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Definition 3.1 and `\label{thm:pure}` (lines 899–938), together with
  equations $(\dagger)$ and $(\ddag)$ (lines 940–962): Prüfer's pure-subgroup complementation
  theorem (`IsPure`, `isPure_iff_pow_image_eq`, `exists_isComplement'_iff_isPure`) and the
  four-way finite abelian $p$-group equivalences `isPGroup_complement_pure_pow_agemo_tfae`,
  `isPGroup_complement_pure_powMonoidHom_agemo_tfae`,
  `exists_isComplement'_iff_forall_pow_image_eq`, and
  `isPGroup_exists_isComplement'_iff_forall_agemo_eq`.
- Section 3, Remark 3.5 (lines 1056–1075): odd-prime non-abelian exponent-$p$ counterexample
  realized on `TauCeti.HeisenbergGroup (ZMod p)` for `2 < p`, where every subgroup satisfies
  $A \cap \mho_i(G) = \mho_i(A)$ for all $i \ge 0$ while the abelian subgroup
  $\mathcal{X}_1(G) = \Phi(G)$ of order $p$ admits no complement.
- Section 3, Definition 3.7 and good-series examples (1)–(3) (lines 1099–1120):
  `topBackingSeries`, `ohmOneBackingSeries`, `agemoPredBackingSeries`, and
  `agemoPredInfOhmOneBackingSeries`, closed under intersection via `IsGoodBackingSeries.inf`.
- Section 3, `\label{Prop:NormalComplement}` and its nilpotent generalization (lines 1261–1314):
  `exists_normal_isComplement'_of_inf_frattini_eq_bot_of_isNilpotent`,
  `isPGroup_isElemAbelian_of_normal_of_inf_frattini_eq_bot`, and
  `isPGroup_exists_normal_isComplement'_of_inf_frattini_eq_bot`.

## Formalization Notes

- In `arXiv:2212.02217v1`, Section 3, Definition 3.7(iv) (line 1110) states that for cyclic $C$,
  $\Omega_1(C) \le \mathcal{B}_1(C)$ "(and thus $\Omega_1(C) \le \mathcal{W}_1(C)$ as well)". Two
  formalization notes apply:
  1. For $\mathcal{B}_i(G) = \mho_{i-1}(G)$ (line 1117) and `\label{Thm:mainw}` (lines 1123–1131),
     condition (iv) requires the degree-indexed inclusion $\Omega_1(C) \le \mathcal{B}_n(C)$ when
     $|C| = p^n$ ($n \ge 1$): `cutoffOneBackingSeries` satisfies
     `IsLiteralGoodBackingSeries` (`isLiteralGoodBackingSeries_cutoffOneBackingSeries`) yet
     fails `IsGoodBackingSeries` on $C = C_{p^2}$ at $n = 2$
     (`not_isGoodBackingSeries_cutoffOneBackingSeries`).
  2. At $|C| = p$ (`C = Multiplicative (ZMod p)`), $\Omega_1(C) = C$ while
     $\mathcal{W}_1(C) = \mathcal{X}_1(C) = \Phi(C) = 1$, so the parenthetical inclusion
     $\Omega_1(C) \le \mathcal{W}_1(C)$ does not hold for cyclic groups of prime order
     (`not_top_ohm_one_le_top_goodSeries_multiplicative_zmod`).
-/

public section

namespace Papers.arxiv_2212_02217

open Subgroup
open scoped IsMulCommutative commutatorElement

/-! ### 1. Pure Subgroups, Power Images $(\dagger)$, and Agemo Intersections $(\ddag)$ -/

section PureBridges

/-- In a finite commutative group `G`, a subgroup `A ≤ G` admits a complement if and only if
`A ^ n = A ∩ G ^ n` at the set level for all `n : ℕ`. -/
theorem exists_isComplement'_iff_forall_pow_image_eq {G : Type*} [Group G] [IsMulCommutative G]
    [Finite G] {A : Subgroup G} :
    (∃ K : Subgroup G, A.IsComplement' K) ↔
      ∀ n : ℕ, (fun a : G ↦ a ^ n) '' (A : Set G) =
        (A : Set G) ∩ Set.range (fun g : G ↦ g ^ n) :=
  exists_isComplement'_iff_isPure.trans isPure_iff_pow_image_eq

/-- In a finite `CommGroup` `G`, a subgroup `A ≤ G` admits a complement if and only if
`A.map (powMonoidHom n) = A ⊓ (⊤ : Subgroup G).map (powMonoidHom n)` for all `n : ℕ`. -/
theorem exists_isComplement'_iff_forall_map_powMonoidHom_eq {G : Type*} [CommGroup G] [Finite G]
    {A : Subgroup G} :
    (∃ K : Subgroup G, A.IsComplement' K) ↔
      ∀ n : ℕ, A.map (powMonoidHom n) = A ⊓ (⊤ : Subgroup G).map (powMonoidHom n) :=
  exists_isComplement'_iff_isPure.trans isPure_iff_forall_map_powMonoidHom_eq

/-- **Four-way pure-complementation equivalence on finite commutative `p`-groups**: for a subgroup
`A` of a finite commutative `p`-group `G` (`p` prime), complementation of `A`, Prüfer purity
`IsPure A`, the set-level power identity $(\dagger)$ for all `n : ℕ`, and the agemo intersection
identity $(\ddag)$ `A.agemo p i = A ⊓ (⊤ : Subgroup G).agemo p i` for all `i : ℕ` are equivalent.
-/
theorem isPGroup_complement_pure_pow_agemo_tfae {G : Type*} [Group G] [IsMulCommutative G]
    [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (A : Subgroup G) :
    List.TFAE [
      ∃ K : Subgroup G, A.IsComplement' K,
      IsPure A,
      ∀ n : ℕ, (fun a : G ↦ a ^ n) '' (A : Set G) =
        (A : Set G) ∩ Set.range (fun g : G ↦ g ^ n),
      ∀ i : ℕ, A.agemo p i = A ⊓ (⊤ : Subgroup G).agemo p i] := by
  tfae_have 1 ↔ 2 := exists_isComplement'_iff_isPure
  tfae_have 2 ↔ 3 := isPure_iff_pow_image_eq
  tfae_have 2 ↔ 4 := isPGroup_isPure_iff_forall_agemo_eq hG
  tfae_finish

/-- `CommGroup` formulation of `isPGroup_complement_pure_pow_agemo_tfae` expressing $(\dagger)$ via
`powMonoidHom`. -/
theorem isPGroup_complement_pure_powMonoidHom_agemo_tfae {G : Type*} [CommGroup G]
    [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (A : Subgroup G) :
    List.TFAE [
      ∃ K : Subgroup G, A.IsComplement' K,
      IsPure A,
      ∀ n : ℕ, A.map (powMonoidHom n) = A ⊓ (⊤ : Subgroup G).map (powMonoidHom n),
      ∀ i : ℕ, A.agemo p i = A ⊓ (⊤ : Subgroup G).agemo p i] := by
  tfae_have 1 ↔ 2 := exists_isComplement'_iff_isPure
  tfae_have 2 ↔ 3 := isPure_iff_forall_map_powMonoidHom_eq
  tfae_have 2 ↔ 4 := isPGroup_isPure_iff_forall_agemo_eq hG
  tfae_finish

/-- In a finite commutative `p`-group `G` (`p` prime), a subgroup `A ≤ G` admits a complement if and
only if `A.agemo p i = A ⊓ (⊤ : Subgroup G).agemo p i` for every `i : ℕ`. -/
theorem isPGroup_exists_isComplement'_iff_forall_agemo_eq {G : Type*} [Group G]
    [IsMulCommutative G] [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {A : Subgroup G} :
    (∃ K : Subgroup G, A.IsComplement' K) ↔
      ∀ i : ℕ, A.agemo p i = A ⊓ (⊤ : Subgroup G).agemo p i :=
  (isPGroup_complement_pure_pow_agemo_tfae hG A).out 1 4

end PureBridges

/-! ### 2. Odd-Prime Heisenberg Exponent-`p` Counterexample to Literal Agemo Complementation -/

section HeisenbergCounterexample

/-- In any group `G` whose elements all satisfy `g ^ p = 1`, every subgroup `A ≤ G` satisfies the
literal agemo equality `A ⊓ (⊤ : Subgroup G).agemo p i = A.agemo p i` for all `i : ℕ`. -/
theorem inf_top_agemo_eq_agemo_of_forall_pow_eq_one {G : Type*} [Group G] {p : ℕ}
    (hexp : ∀ g : G, g ^ p = 1) (A : Subgroup G) (i : ℕ) :
    A ⊓ (⊤ : Subgroup G).agemo p i = A.agemo p i := by
  cases i with
  | zero => simp
  | succ k =>
    have hbot (H : Subgroup G) : H.agemo p (k + 1) = ⊥ :=
      le_bot_iff.mp <| agemo_le_iff.mpr fun x _ ↦
        mem_bot.mpr (by rw [pow_succ', pow_mul, hexp x, one_pow])
    rw [hbot ⊤, hbot A, inf_bot_eq]

/-- For every `p : ℕ`, `TauCeti.HeisenbergGroup (ZMod p)` has cardinality `p ^ 3`. -/
theorem natCard_heisenbergGroup_zmod (p : ℕ) :
    Nat.card (TauCeti.HeisenbergGroup (ZMod p)) = p ^ 3 := by
  rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]

/-- For every prime `p`, `TauCeti.HeisenbergGroup (ZMod p)` is non-commutative. -/
theorem not_isMulCommutative_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod p)) := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  intro hcomm
  have hab := congrArg TauCeti.HeisenbergGroup.z
    (mul_comm' (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)) ⟨0, 1, 0⟩)
  simp only [TauCeti.HeisenbergGroup.mul_z, zero_add, mul_one, mul_zero, add_zero] at hab
  exact one_ne_zero hab

/-- For every odd prime `p` (`2 < p`), every element `g` of `TauCeti.HeisenbergGroup (ZMod p)`
satisfies `g ^ p = 1`. -/
theorem pow_eq_one_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (g : TauCeti.HeisenbergGroup (ZMod p)) : g ^ p = 1 := by
  obtain ⟨k, hk⟩ : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hchoose : p.choose 2 = p * k := by
    rw [Nat.choose_two_right, show p - 1 = 2 * k by omega,
      show p * (2 * k) = (p * k) * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]
  rw [TauCeti.HeisenbergGroup.pow_eq, hchoose]
  ext <;> simp [nsmul_eq_mul]

/-- For every odd prime `p` (`2 < p`), `TauCeti.HeisenbergGroup (ZMod p)` has exponent `p`. -/
theorem exponent_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    Monoid.exponent (TauCeti.HeisenbergGroup (ZMod p)) = p := by
  have hp_prime : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  have hdvd := Monoid.exponent_dvd_of_forall_pow_eq_one (pow_eq_one_heisenbergGroup_zmod hp)
  refine (hp_prime.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦ ?_
  have hg := Monoid.pow_exponent_eq_one (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod p))
  rw [h1, pow_one] at hg
  exact one_ne_zero (congrArg TauCeti.HeisenbergGroup.x hg)

/-- For every odd prime `p` (`2 < p`), every subgroup `A` of `TauCeti.HeisenbergGroup (ZMod p)`
satisfies `A ⊓ (⊤).agemo p i = A.agemo p i` for all `i : ℕ`. -/
theorem inf_top_agemo_eq_agemo_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (A : Subgroup (TauCeti.HeisenbergGroup (ZMod p))) (i : ℕ) :
    A ⊓ (⊤ : Subgroup (TauCeti.HeisenbergGroup (ZMod p))).agemo p i = A.agemo p i :=
  inf_top_agemo_eq_agemo_of_forall_pow_eq_one (pow_eq_one_heisenbergGroup_zmod hp) A i

/-- For every odd prime `p` (`2 < p`), the Frattini subgroup of `TauCeti.HeisenbergGroup (ZMod p)`
equals its central `z`-axis `TauCeti.HeisenbergGroup.zAxis`. -/
theorem frattini_heisenbergGroup_zmod_eq_zAxis {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    frattini (TauCeti.HeisenbergGroup (ZMod p)) = TauCeti.HeisenbergGroup.zAxis := by
  have hG := TauCeti.HeisenbergGroup.isPGroup_zmod p
  have hagemo : (⊤ : Subgroup (TauCeti.HeisenbergGroup (ZMod p))).agemo p 1 = ⊥ :=
    le_bot_iff.mp <| agemo_le_iff.mpr fun g _ ↦
      mem_bot.mpr (by rw [pow_one, pow_eq_one_heisenbergGroup_zmod hp g])
  rw [hG.frattini_eq_top_agemo_sup_commutator, hagemo, bot_sup_eq,
    TauCeti.HeisenbergGroup.commutator_eq_zAxis]

/-- For every odd prime `p` (`2 < p`),
`xSeries p 1 (⊤ : Subgroup (TauCeti.HeisenbergGroup (ZMod p)))` equals
`TauCeti.HeisenbergGroup.zAxis`. -/
theorem top_xSeries_one_heisenbergGroup_zmod_eq_zAxis {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    xSeries p 1 (⊤ : Subgroup (TauCeti.HeisenbergGroup (ZMod p))) =
      TauCeti.HeisenbergGroup.zAxis := by
  rw [isPGroup_top_xSeries_one_eq_frattini (TauCeti.HeisenbergGroup.isPGroup_zmod p),
    frattini_heisenbergGroup_zmod_eq_zAxis hp]

/-- For every odd prime `p` (`2 < p`), `frattini (TauCeti.HeisenbergGroup (ZMod p))` has order
`p`. -/
theorem natCard_frattini_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    Nat.card ↥(frattini (TauCeti.HeisenbergGroup (ZMod p))) = p := by
  rw [frattini_heisenbergGroup_zmod_eq_zAxis hp]
  let e : ↥(TauCeti.HeisenbergGroup.zAxis (R := ZMod p)) ≃ ZMod p :=
    { toFun := fun a ↦ a.1.z
      invFun := fun z ↦ ⟨⟨0, 0, z⟩, TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩
      left_inv := fun a ↦ by
        obtain ⟨hx, hy⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp a.2; ext <;> simp [hx, hy]
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

/-- For every odd prime `p` (`2 < p`), `frattini (TauCeti.HeisenbergGroup (ZMod p))` is
nontrivial. -/
theorem frattini_heisenbergGroup_zmod_ne_bot {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    frattini (TauCeti.HeisenbergGroup (ZMod p)) ≠ ⊥ := fun hbot ↦ by
  have hcard := natCard_frattini_heisenbergGroup_zmod hp
  rw [hbot, card_bot] at hcard; omega

/-- For every odd prime `p` (`2 < p`), `frattini (TauCeti.HeisenbergGroup (ZMod p))` is
commutative. -/
theorem isMulCommutative_frattini_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    IsMulCommutative ↥(frattini (TauCeti.HeisenbergGroup (ZMod p))) :=
  have hle := (frattini_heisenbergGroup_zmod_eq_zAxis hp).trans_le
    TauCeti.HeisenbergGroup.zAxis_le_center
  ⟨⟨fun a b ↦ Subtype.ext ((mem_center_iff.mp (hle a.2) b.1).symm)⟩⟩

/-- For every odd prime `p` (`2 < p`), `frattini (TauCeti.HeisenbergGroup (ZMod p))` admits no
complement in `TauCeti.HeisenbergGroup (ZMod p)`. -/
theorem not_exists_isComplement'_frattini_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) :
    ¬ ∃ K : Subgroup (TauCeti.HeisenbergGroup (ZMod p)),
      (frattini (TauCeti.HeisenbergGroup (ZMod p))).IsComplement' K := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rintro ⟨K, hK⟩
  exact frattini_heisenbergGroup_zmod_ne_bot hp
    (PaperLib.Subgroup.IsComplement'.eq_top_and_eq_bot_of_le_frattini hK le_rfl).2

/-- **Odd-prime counterexample to literal agemo purity complementation**: for every odd prime `p`
(`2 < p`), `G = TauCeti.HeisenbergGroup (ZMod p)` is a non-commutative finite `p`-group of order
`p ^ 3` and exponent `p` whose Frattini subgroup `A = frattini G` is commutative of order `p` and
satisfies `A ⊓ (⊤).agemo p i = A.agemo p i` for all `i : ℕ`, yet `A` has no complement in `G`. -/
theorem exists_abelian_forall_agemo_eq_not_complemented_heisenbergGroup {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) :
    let G := TauCeti.HeisenbergGroup (ZMod p)
    IsPGroup p G ∧ ¬ IsMulCommutative G ∧ Monoid.exponent G = p ∧
      ∃ A : Subgroup G, IsMulCommutative ↥A ∧ Nat.card ↥A = p ∧
        (∀ i : ℕ, A ⊓ (⊤ : Subgroup G).agemo p i = A.agemo p i) ∧
        ¬ ∃ K : Subgroup G, A.IsComplement' K :=
  ⟨TauCeti.HeisenbergGroup.isPGroup_zmod p, not_isMulCommutative_heisenbergGroup_zmod,
    exponent_heisenbergGroup_zmod hp, frattini (TauCeti.HeisenbergGroup (ZMod p)),
    isMulCommutative_frattini_heisenbergGroup_zmod hp, natCard_frattini_heisenbergGroup_zmod hp,
    inf_top_agemo_eq_agemo_heisenbergGroup_zmod hp _,
    not_exists_isComplement'_frattini_heisenbergGroup_zmod hp⟩

end HeisenbergCounterexample

/-! ### 3. Concrete Good Backing Series, Product Laws, and Intersection Closure -/

section GoodBackingSeriesExamples

/-- On any direct product `H × K` of groups, `(⊤ : Subgroup (H × K)).agemo p k` decomposes as the
direct product of `(⊤ : Subgroup H).agemo p k` and `(⊤ : Subgroup K).agemo p k`. -/
theorem top_agemo_prod (p k : ℕ) (H K : Type*) [Group H] [Group K] :
    (⊤ : Subgroup (H × K)).agemo p k =
      ((⊤ : Subgroup H).agemo p k).prod ((⊤ : Subgroup K).agemo p k) := by
  refine le_antisymm (agemo_le_iff.mpr ?_) ?_
  · rintro ⟨h, g⟩ _; exact ⟨pow_mem_agemo (mem_top h), pow_mem_agemo (mem_top g)⟩
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    let f₁ : H →* H × K := MonoidHom.inl H K
    let f₂ : K →* H × K := MonoidHom.inr H K
    have hu' : f₁ u ∈ (⊤ : Subgroup (H × K)).agemo p k :=
      agemo_mono le_top (by simpa only [map_agemo] using mem_map_of_mem f₁ hu)
    have hv' : f₂ v ∈ (⊤ : Subgroup (H × K)).agemo p k :=
      agemo_mono le_top (by simpa only [map_agemo] using mem_map_of_mem f₂ hv)
    simpa [f₁, f₂] using ((⊤ : Subgroup (H × K)).agemo p k).mul_mem hu' hv'

/-- On any direct product `H × K` of groups, `(⊤ : Subgroup (H × K)).ohm p k` decomposes as the
direct product of `(⊤ : Subgroup H).ohm p k` and `(⊤ : Subgroup K).ohm p k`. -/
theorem top_ohm_prod (p k : ℕ) (H K : Type*) [Group H] [Group K] :
    (⊤ : Subgroup (H × K)).ohm p k =
      ((⊤ : Subgroup H).ohm p k).prod ((⊤ : Subgroup K).ohm p k) := by
  refine le_antisymm (ohm_le_iff.mpr ?_) ?_
  · rintro ⟨h, g⟩ _ hpow
    exact ⟨mem_ohm_of_pow_eq_one (mem_top h) (congrArg Prod.fst hpow),
      mem_ohm_of_pow_eq_one (mem_top g) (congrArg Prod.snd hpow)⟩
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    let f₁ : H →* H × K := MonoidHom.inl H K
    let f₂ : K →* H × K := MonoidHom.inr H K
    have hu' : f₁ u ∈ (⊤ : Subgroup (H × K)).ohm p k :=
      ohm_mono le_top (map_ohm_le f₁ (mem_map_of_mem f₁ hu))
    have hv' : f₂ v ∈ (⊤ : Subgroup (H × K)).ohm p k :=
      ohm_mono le_top (map_ohm_le f₂ (mem_map_of_mem f₂ hv))
    simpa [f₁, f₂] using ((⊤ : Subgroup (H × K)).ohm p k).mul_mem hu' hv'

/-- Pointwise intersection of two `IsGoodBackingSeries` families is again a
`IsGoodBackingSeries`. -/
theorem IsGoodBackingSeries.inf.{u} {p : ℕ} {B₁ B₂ : ∀ (K : Type u) [Group K], ℕ → Subgroup K}
    (h₁ : IsGoodBackingSeries.{u} p B₁) (h₂ : IsGoodBackingSeries.{u} p B₂) :
    IsGoodBackingSeries.{u} p (fun K _ i ↦ B₁ K i ⊓ B₂ K i) := by
  rw [isGoodBackingSeries_def] at h₁ h₂ ⊢
  refine ⟨fun K _ _ hK ↦ ⟨fun i hi ↦ ?_, fun i j hi hij ↦ ?_⟩,
    fun hH hK f hf i hi ↦ ?_, fun H K _ _ _ _ hH hK i hi ↦ ?_,
    fun C _ _ n hC hcyc hn hcard ↦ le_inf (h₁.2.2.2 C n hC hcyc hn hcard)
      (h₂.2.2.2 C n hC hcyc hn hcard)⟩
  · have := (h₁.1 K hK).1 i hi; have := (h₂.1 K hK).1 i hi; infer_instance
  · exact inf_le_inf ((h₁.1 K hK).2 hi hij) ((h₂.1 K hK).2 hi hij)
  · exact (map_inf_le (B₁ _ i) (B₂ _ i) f).trans
      (inf_le_inf (h₁.2.1 hH hK f hf i hi) (h₂.2.1 hH hK f hf i hi))
  · rw [h₁.2.2.1 H K hH hK i hi, h₂.2.2.1 H K hH hK i hi]
    ext ⟨x, y⟩; simp only [mem_inf, mem_prod]; tauto

/-- Pointwise intersection of two `IsLiteralGoodBackingSeries` families is again a
`IsLiteralGoodBackingSeries`. -/
theorem IsLiteralGoodBackingSeries.inf.{u} {p : ℕ}
    {B₁ B₂ : ∀ (K : Type u) [Group K], ℕ → Subgroup K}
    (h₁ : IsLiteralGoodBackingSeries.{u} p B₁) (h₂ : IsLiteralGoodBackingSeries.{u} p B₂) :
    IsLiteralGoodBackingSeries.{u} p (fun K _ i ↦ B₁ K i ⊓ B₂ K i) := by
  rw [isLiteralGoodBackingSeries_def] at h₁ h₂ ⊢
  refine ⟨fun K _ _ hK ↦ ⟨fun i hi ↦ ?_, fun i j hi hij ↦ ?_⟩,
    fun hH hK f hf i hi ↦ ?_, fun H K _ _ _ _ hH hK i hi ↦ ?_,
    fun C _ _ hC hcyc ↦ le_inf (h₁.2.2.2 C hC hcyc) (h₂.2.2.2 C hC hcyc)⟩
  · have := (h₁.1 K hK).1 i hi; have := (h₂.1 K hK).1 i hi; infer_instance
  · exact inf_le_inf ((h₁.1 K hK).2 hi hij) ((h₂.1 K hK).2 hi hij)
  · exact (map_inf_le (B₁ _ i) (B₂ _ i) f).trans
      (inf_le_inf (h₁.2.1 hH hK f hf i hi) (h₂.2.1 hH hK f hf i hi))
  · rw [h₁.2.2.1 H K hH hK i hi, h₂.2.2.1 H K hH hK i hi]
    ext ⟨x, y⟩; simp only [mem_inf, mem_prod]; tauto

section ConcreteSeries

universe u

/-- Trivial top backing series $\mathcal{B}_i(K) = K$, realizing $\mathcal{W}_i(H) =
\mathcal{X}_i(H)$ as a good series. -/
def topBackingSeries (K : Type u) [Group K] : ℕ → Subgroup K := fun _ ↦ ⊤

/-- Definitional unfolding of `topBackingSeries`. -/
theorem topBackingSeries_def (K : Type u) [Group K] : topBackingSeries K = fun _ ↦ ⊤ := by rfl

@[simp, grind =]
theorem topBackingSeries_apply (K : Type u) [Group K] (i : ℕ) : topBackingSeries K i = ⊤ := by rfl

/-- `topBackingSeries` satisfies `IsGoodBackingSeries` for every `p : ℕ` (showing that the
$\mathcal{X}$-series itself is a good series). -/
theorem isGoodBackingSeries_topBackingSeries (p : ℕ) :
    IsGoodBackingSeries.{u} p topBackingSeries := by
  rw [isGoodBackingSeries_def]
  refine ⟨fun K _ _ _ ↦ ⟨fun i _ ↦ by rw [topBackingSeries_apply]; infer_instance,
      fun _ _ _ _ ↦ le_rfl⟩,
    fun _ _ _ _ _ _ ↦ le_top, fun _ _ _ _ _ _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ _ _ ↦ le_top⟩
  ext ⟨x, y⟩; simp

/-- Intersecting `xSeries p i H` with `topBackingSeries` recovers `xSeries p i H`. -/
@[simp]
theorem goodSeries_topBackingSeries {G : Type u} [Group G] (H : Subgroup G) (p i : ℕ) :
    goodSeries p topBackingSeries i H = xSeries p i H := by
  rw [goodSeries_def, topBackingSeries_apply, ← MonoidHom.range_eq_map, H.range_subtype,
    inf_eq_left]
  exact xSeries_le_self H

/-- Constant $\Omega_1$-backing series $\mathcal{B}_i(K) = \Omega_1(K)$, realizing
$\mathcal{W}_i(H) = \mathcal{X}_i(H) \cap \Omega_1(H)$. -/
def ohmOneBackingSeries (p : ℕ) (K : Type u) [Group K] : ℕ → Subgroup K :=
  fun _ ↦ (⊤ : Subgroup K).ohm p 1

/-- Definitional unfolding of `ohmOneBackingSeries`. -/
theorem ohmOneBackingSeries_def (p : ℕ) (K : Type u) [Group K] :
    ohmOneBackingSeries p K = fun _ ↦ (⊤ : Subgroup K).ohm p 1 := by rfl

@[simp, grind =]
theorem ohmOneBackingSeries_apply (p : ℕ) (K : Type u) [Group K] (i : ℕ) :
    ohmOneBackingSeries p K i = (⊤ : Subgroup K).ohm p 1 := by rfl

/-- `ohmOneBackingSeries p` satisfies `IsGoodBackingSeries` for every `p : ℕ`. -/
theorem isGoodBackingSeries_ohmOneBackingSeries (p : ℕ) :
    IsGoodBackingSeries.{u} p (ohmOneBackingSeries p) := by
  rw [isGoodBackingSeries_def]
  exact ⟨fun _ _ _ _ ↦ ⟨fun i _ ↦ by rw [ohmOneBackingSeries_apply]; infer_instance,
      fun _ _ _ _ ↦ le_rfl⟩,
    fun _ _ f _ _ _ ↦ (map_ohm_le f).trans (ohm_mono le_top),
    fun H K _ _ _ _ _ _ _ _ ↦ top_ohm_prod p 1 H K, fun _ _ _ _ _ _ _ _ ↦ le_rfl⟩

/-- Evaluating `goodSeries` on `ohmOneBackingSeries p` yields `xSeries p i H ⊓ H.ohm p 1`. -/
@[simp]
theorem goodSeries_ohmOneBackingSeries {G : Type u} [Group G] (H : Subgroup G) (p i : ℕ) :
    goodSeries p (ohmOneBackingSeries p) i H = xSeries p i H ⊓ H.ohm p 1 := by
  rw [goodSeries_def, ohmOneBackingSeries_apply, map_ohm_of_injective H.subtype_injective,
    ← MonoidHom.range_eq_map, H.range_subtype]

/-- Shifted agemo backing series $\mathcal{B}_i(K) = \mho_{i-1}(K)$ (evaluated for $i \ge 1$ in
`IsGoodBackingSeries`, with $0 - 1 = 0$ giving $\mho_0(K) = K$ at $i = 0$). -/
def agemoPredBackingSeries (p : ℕ) (K : Type u) [Group K] (i : ℕ) : Subgroup K :=
  (⊤ : Subgroup K).agemo p (i - 1)

/-- Definitional unfolding of `agemoPredBackingSeries`. -/
theorem agemoPredBackingSeries_def (p : ℕ) (K : Type u) [Group K] :
    agemoPredBackingSeries p K = fun i ↦ (⊤ : Subgroup K).agemo p (i - 1) := by rfl

@[simp, grind =]
theorem agemoPredBackingSeries_apply (p : ℕ) (K : Type u) [Group K] (i : ℕ) :
    agemoPredBackingSeries p K i = (⊤ : Subgroup K).agemo p (i - 1) := by rfl

/-- For prime `p`, `agemoPredBackingSeries p` satisfies `IsGoodBackingSeries`. -/
theorem isGoodBackingSeries_agemoPredBackingSeries (p : ℕ) [Fact p.Prime] :
    IsGoodBackingSeries.{u} p (agemoPredBackingSeries p) := by
  have hp : p.Prime := Fact.out
  rw [isGoodBackingSeries_def]
  refine ⟨fun _ _ _ _ ↦ ⟨fun i _ ↦ by rw [agemoPredBackingSeries_apply]; infer_instance,
      fun _ _ _ hij ↦ agemo_le_agemo_of_le (Nat.sub_le_sub_right hij 1)⟩,
    fun _ _ f _ _ _ ↦ by rw [agemoPredBackingSeries_apply, map_agemo]; exact agemo_mono le_top,
    fun H K _ _ _ _ _ _ i _ ↦ top_agemo_prod p (i - 1) H K,
    fun C _ _ n _ hcyc hn hcard ↦ ?_⟩
  rw [agemoPredBackingSeries_apply]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  have hg_ord : orderOf g = p ^ n := hg.trans hcard
  have hpow_eq : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  let z : C := g ^ (p ^ (n - 1))
  have hz_mem : z ∈ (⊤ : Subgroup C).agemo p (n - 1) := pow_mem_agemo (mem_top g)
  have hz_ord : orderOf z = p := by
    have hdiv : orderOf g / p = p ^ (n - 1) := by
      rw [hg_ord, hpow_eq, Nat.mul_div_cancel _ hp.pos]
    rw [show z = g ^ (orderOf g / p) by rw [hdiv]]
    exact orderOf_pow_orderOf_div (hg_ord ▸ (pow_pos hp.pos n).ne')
      (hg_ord ▸ hpow_eq ▸ dvd_mul_left p _)
  refine ohm_le_iff.mpr fun x _ hx ↦ ?_
  rw [pow_one] at hx
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hx) with h1 | hp'
  · exact (orderOf_eq_one_iff.mp h1) ▸ ((⊤ : Subgroup C).agemo p (n - 1)).one_mem
  · have hsub : zpowers x = zpowers z :=
      IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [Nat.card_zpowers, Nat.card_zpowers, hp', hz_ord])
    exact zpowers_le.mp (hsub ▸ zpowers_le.mpr hz_mem)

/-- Evaluating `goodSeries` on `agemoPredBackingSeries p` yields
`xSeries p i H ⊓ H.agemo p (i - 1)`. -/
@[simp]
theorem goodSeries_agemoPredBackingSeries {G : Type u} [Group G] (H : Subgroup G) (p i : ℕ) :
    goodSeries p (agemoPredBackingSeries p) i H = xSeries p i H ⊓ H.agemo p (i - 1) := by
  rw [goodSeries_def, agemoPredBackingSeries_apply, map_agemo, ← MonoidHom.range_eq_map,
    H.range_subtype]

/-- Combined backing series $\mathcal{B}_i(K) = \mho_{i-1}(K) \cap \Omega_1(K)$, realizing
$\mathcal{W}_i(H) = \mathcal{X}_i(H) \cap \mho_{i-1}(H) \cap \Omega_1(H)$. -/
def agemoPredInfOhmOneBackingSeries (p : ℕ) (K : Type u) [Group K] (i : ℕ) : Subgroup K :=
  (⊤ : Subgroup K).agemo p (i - 1) ⊓ (⊤ : Subgroup K).ohm p 1

/-- Definitional unfolding of `agemoPredInfOhmOneBackingSeries`. -/
theorem agemoPredInfOhmOneBackingSeries_def (p : ℕ) (K : Type u) [Group K] :
    agemoPredInfOhmOneBackingSeries p K =
      fun i ↦ (⊤ : Subgroup K).agemo p (i - 1) ⊓ (⊤ : Subgroup K).ohm p 1 := by rfl

@[simp, grind =]
theorem agemoPredInfOhmOneBackingSeries_apply (p : ℕ) (K : Type u) [Group K] (i : ℕ) :
    agemoPredInfOhmOneBackingSeries p K i =
      (⊤ : Subgroup K).agemo p (i - 1) ⊓ (⊤ : Subgroup K).ohm p 1 := by rfl

/-- For prime `p`, `agemoPredInfOhmOneBackingSeries p` satisfies `IsGoodBackingSeries`. -/
theorem isGoodBackingSeries_agemoPredInfOhmOneBackingSeries (p : ℕ) [Fact p.Prime] :
    IsGoodBackingSeries.{u} p (agemoPredInfOhmOneBackingSeries p) :=
  (isGoodBackingSeries_agemoPredBackingSeries p).inf (isGoodBackingSeries_ohmOneBackingSeries p)

/-- Evaluating `goodSeries` on `agemoPredInfOhmOneBackingSeries p` yields
`xSeries p i H ⊓ H.agemo p (i - 1) ⊓ H.ohm p 1`. -/
@[simp]
theorem goodSeries_agemoPredInfOhmOneBackingSeries {G : Type u} [Group G] (H : Subgroup G)
    (p i : ℕ) :
    goodSeries p (agemoPredInfOhmOneBackingSeries p) i H =
      xSeries p i H ⊓ H.agemo p (i - 1) ⊓ H.ohm p 1 := by
  rw [goodSeries_def, agemoPredInfOhmOneBackingSeries_apply,
    Subgroup.map_inf _ _ H.subtype H.subtype_injective, map_agemo,
    map_ohm_of_injective H.subtype_injective, ← MonoidHom.range_eq_map, H.range_subtype, inf_assoc]

/-- Cutoff backing series equal to `⊤` for `i ≤ 1` and `⊥` for `i ≥ 2`, separating
`IsLiteralGoodBackingSeries` from `IsGoodBackingSeries`. -/
def cutoffOneBackingSeries (K : Type u) [Group K] (i : ℕ) : Subgroup K :=
  match i with | 0 => ⊤ | 1 => ⊤ | _ + 2 => ⊥

/-- Definitional unfolding of `cutoffOneBackingSeries`. -/
theorem cutoffOneBackingSeries_def (K : Type u) [Group K] (i : ℕ) :
    cutoffOneBackingSeries K i = match i with | 0 => ⊤ | 1 => ⊤ | _ + 2 => ⊥ := by rfl

@[simp, grind =]
theorem cutoffOneBackingSeries_zero (K : Type u) [Group K] :
    cutoffOneBackingSeries K 0 = ⊤ := by rfl

@[simp, grind =]
theorem cutoffOneBackingSeries_one (K : Type u) [Group K] :
    cutoffOneBackingSeries K 1 = ⊤ := by rfl

@[simp, grind =]
theorem cutoffOneBackingSeries_add_two (K : Type u) [Group K] (i : ℕ) :
    cutoffOneBackingSeries K (i + 2) = ⊥ := by rfl

/-- `cutoffOneBackingSeries` satisfies `IsLiteralGoodBackingSeries` for every `p : ℕ`. -/
theorem isLiteralGoodBackingSeries_cutoffOneBackingSeries (p : ℕ) :
    IsLiteralGoodBackingSeries.{u} p cutoffOneBackingSeries := by
  rw [isLiteralGoodBackingSeries_def]
  refine ⟨fun K _ _ _ ↦ ⟨fun i hi ↦ ?_, fun i j hi hij ↦ ?_⟩,
    fun _ _ f _ i hi ↦ ?_, fun H K _ _ _ _ _ _ i hi ↦ ?_, fun _ _ _ _ _ ↦ le_top⟩
  · rcases i with _ | _ | m
    · omega
    · exact inferInstanceAs (⊤ : Subgroup K).Normal
    · exact inferInstanceAs (⊥ : Subgroup K).Normal
  · rcases j with _ | _ | m
    · omega
    · obtain rfl : i = 1 := by omega
      exact le_rfl
    · exact bot_le
  · rcases i with _ | _ | m; · omega
    · exact le_top
    · simp
  · rcases i with _ | _ | m; · omega
    · ext ⟨x, y⟩; simp
    · ext ⟨x, y⟩; simp

end ConcreteSeries

/-- For every prime `p`, `cutoffOneBackingSeries` fails `IsGoodBackingSeries`, witnessed on the
cyclic group `Multiplicative (ZMod (p ^ 2))` at `n = 2`. -/
theorem not_isGoodBackingSeries_cutoffOneBackingSeries (p : ℕ) [Fact p.Prime] :
    ¬ IsGoodBackingSeries.{0} p cutoffOneBackingSeries := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  intro hgood
  let C := Multiplicative (ZMod (p ^ 2))
  have hcard : Nat.card C = p ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hC : IsPGroup p C := IsPGroup.of_card (n := 2) hcard
  have hcyc : IsCyclic C := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨Multiplicative.ofAdd 1, (eq_top_iff' _).mpr fun x ↦ mem_zpowers_iff.mpr ⟨x.toAdd.val, by
      rw [zpow_natCast, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]⟩⟩
  have hle := ((isGoodBackingSeries_def p cutoffOneBackingSeries).mp hgood).2.2.2
    C 2 hC hcyc (by norm_num) hcard
  rw [cutoffOneBackingSeries_add_two] at hle
  let c : C := Multiplicative.ofAdd (p : ZMod (p ^ 2))
  have hc_pow : c ^ (p ^ 1) = 1 := by
    rw [pow_one, ← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ← sq, ZMod.natCast_self, ofAdd_zero]
  have hc_bot : c = 1 := mem_bot.mp (hle (mem_ohm_of_pow_eq_one (mem_top c) hc_pow))
  have hp_zero : (p : ZMod (p ^ 2)) = 0 := congrArg Multiplicative.toAdd hc_bot
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp_zero
  have hle_p : p * p ≤ p * 1 := by simpa [sq] using Nat.le_of_dvd hp.pos hdvd
  have hp_le_one : p ≤ 1 := Nat.le_of_mul_le_mul_left hle_p hp.pos
  exact absurd hp_le_one (not_le_of_gt hp.one_lt)

/-- On the cyclic group `Multiplicative (ZMod p)` of prime order `p`, `(⊤).ohm p 1 = ⊤`. -/
theorem top_ohm_one_multiplicative_zmod (p : ℕ) [Fact p.Prime] :
    (⊤ : Subgroup (Multiplicative (ZMod p))).ohm p 1 = ⊤ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine eq_top_iff.mpr fun x _ ↦ mem_ohm_of_pow_eq_one (mem_top x) ?_
  rw [pow_one, ← ofAdd_toAdd x, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    ofAdd_zero]

/-- On the cyclic group `Multiplicative (ZMod p)` of prime order `p`,
`goodSeries p topBackingSeries 1 ⊤ = ⊥`. -/
theorem top_goodSeries_topBackingSeries_one_multiplicative_zmod (p : ℕ) [Fact p.Prime] :
    goodSeries p topBackingSeries 1 (⊤ : Subgroup (Multiplicative (ZMod p))) = ⊥ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hP : IsPGroup p (Multiplicative (ZMod p)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one])
  rw [goodSeries_topBackingSeries, isPGroup_top_xSeries_one_eq_frattini hP]
  exact hP.frattini_eq_bot_iff.mpr ⟨inferInstance, fun x ↦ by
    rw [← ofAdd_toAdd x, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]⟩

/-- On the cyclic group `C = Multiplicative (ZMod p)` of prime order `p`,
`¬ ((⊤ : Subgroup C).ohm p 1 ≤ goodSeries p topBackingSeries 1 (⊤ : Subgroup C))`, witnessing
that the parenthetical inclusion $\Omega_1(C) \le \mathcal{W}_1(C)$ fails at $|C| = p$. -/
theorem not_top_ohm_one_le_top_goodSeries_multiplicative_zmod (p : ℕ) [Fact p.Prime] :
    ¬ (⊤ : Subgroup (Multiplicative (ZMod p))).ohm p 1 ≤
      goodSeries p topBackingSeries 1 (⊤ : Subgroup (Multiplicative (ZMod p))) := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [top_ohm_one_multiplicative_zmod, top_goodSeries_topBackingSeries_one_multiplicative_zmod,
    le_bot_iff]
  intro htop
  have hmem : Multiplicative.ofAdd (1 : ZMod p) ∈ (⊥ : Subgroup (Multiplicative (ZMod p))) :=
    htop ▸ mem_top _
  exact one_ne_zero (congrArg (Multiplicative.toAdd : Multiplicative (ZMod p) → ZMod p)
    (mem_bot.mp hmem))

end GoodBackingSeriesExamples

/-! ### 4. Frattini-Free Normal Subgroups and Direct-Factor Complements -/

section NormalComplement

/-- Internal direct-product isomorphism `↥D × ↥K ≃* G` associated to a pair of mutually normal
complementary subgroups `D, K ◁ G`. -/
noncomputable def isComplement'_prodMulEquiv {G : Type*} [Group G] {D K : Subgroup G} [D.Normal]
    [K.Normal] (hDK : D.IsComplement' K) : ↥D × ↥K ≃* G :=
  let f : ↥D × ↥K →* G :=
    { toFun := fun p ↦ (p.1 : G) * (p.2 : G)
      map_one' := mul_one 1
      map_mul' := fun p₁ p₂ ↦ by
        have hcomm : Commute (p₂.1 : G) (p₁.2 : G) :=
          commute_of_normal_of_disjoint D K inferInstance inferInstance hDK.disjoint
            p₂.1.1 p₁.2.1 p₂.1.2 p₁.2.2
        calc (p₁.1 : G) * (p₂.1 : G) * ((p₁.2 : G) * (p₂.2 : G))
            = (p₁.1 : G) * ((p₂.1 : G) * (p₁.2 : G)) * (p₂.2 : G) := by group
          _ = (p₁.1 : G) * ((p₁.2 : G) * (p₂.1 : G)) * (p₂.2 : G) := by rw [hcomm.eq]
          _ = (p₁.1 : G) * (p₁.2 : G) * ((p₂.1 : G) * (p₂.2 : G)) := by group }
  MulEquiv.ofBijective f hDK

/-- Definitional unfolding of `isComplement'_prodMulEquiv` on pairs. -/
theorem isComplement'_prodMulEquiv_def {G : Type*} [Group G] {D K : Subgroup G} [D.Normal]
    [K.Normal] (hDK : D.IsComplement' K) (p : ↥D × ↥K) :
    isComplement'_prodMulEquiv hDK p = (p.1 : G) * (p.2 : G) := by rfl

@[simp, grind =]
theorem isComplement'_prodMulEquiv_apply {G : Type*} [Group G] {D K : Subgroup G} [D.Normal]
    [K.Normal] (hDK : D.IsComplement' K) (d : ↥D) (k : ↥K) :
    isComplement'_prodMulEquiv hDK (d, k) = (d : G) * (k : G) := by rfl

/-- If `D` and `K` are mutually normal complementary subgroups of `G` with coatomic subgroup
lattices, then `frattini G` decomposes as `(frattini ↥D).map D.subtype ⊔
(frattini ↥K).map K.subtype`. -/
theorem isComplement'_frattini_eq_sup_map {G : Type*} [Group G] {D K : Subgroup G} [D.Normal]
    [K.Normal] [IsCoatomic (Subgroup ↥D)] [IsCoatomic (Subgroup ↥K)] (hDK : D.IsComplement' K) :
    frattini G = (frattini ↥D).map D.subtype ⊔ (frattini ↥K).map K.subtype := by
  refine le_antisymm ?_
    (sup_le (PaperLib.Subgroup.map_frattini_le_frattini_of_normal D)
      (PaperLib.Subgroup.map_frattini_le_frattini_of_normal K))
  let e : ↥D × ↥K ≃* G := isComplement'_prodMulEquiv hDK
  let π₁ : G →* ↥D := (MonoidHom.fst ↥D ↥K).comp e.symm.toMonoidHom
  let π₂ : G →* ↥K := (MonoidHom.snd ↥D ↥K).comp e.symm.toMonoidHom
  have hπ₁ : Function.Surjective π₁ := Prod.fst_surjective.comp e.symm.surjective
  have hπ₂ : Function.Surjective π₂ := Prod.snd_surjective.comp e.symm.surjective
  intro g hg
  have hd : π₁ g ∈ frattini ↥D := frattini_le_comap_frattini_of_surjective hπ₁ hg
  have hk : π₂ g ∈ frattini ↥K := frattini_le_comap_frattini_of_surjective hπ₂ hg
  have hg_eq : g = (π₁ g : G) * (π₂ g : G) := by
    rw [← isComplement'_prodMulEquiv_apply hDK (π₁ g) (π₂ g)]
    exact (e.apply_symm_apply g).symm
  rw [hg_eq]
  exact mul_mem_sup (mem_map_of_mem D.subtype hd) (mem_map_of_mem K.subtype hk)

/-- In any nilpotent group `G`, the commutator subgroup `_root_.commutator G` lies in `frattini G`.
-/
theorem commutator_le_frattini_of_isNilpotent {G : Type*} [Group G] [Group.IsNilpotent G] :
    _root_.commutator G ≤ frattini G := by
  rw [frattini, Order.radical]
  refine le_iInf₂ fun M hM ↦ ?_
  have : M.Normal := NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent
    hM
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
  obtain ⟨q, hq⟩ := exists_ne (1 : G ⧸ M)
  let π : G →* G ⧸ M := QuotientGroup.mk' M
  have hlt : M < (zpowers q).comap π := by
    refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · intro x hx
      rw [mem_comap, show π x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
      exact (zpowers q).one_mem
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hgM : g ∈ M := heq ▸ mem_comap.mpr (mem_zpowers (π g))
      exact hq ((QuotientGroup.eq_one_iff g).mpr hgM)
  have htop_comap : (zpowers q).comap π = ⊤ := hM.2 _ hlt
  have htop_zpow : zpowers q = ⊤ := by
    rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) (zpowers q),
      htop_comap, map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
  have hcyc : IsCyclic (G ⧸ M) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨q, htop_zpow⟩
  have : IsMulCommutative (G ⧸ M) := ⟨⟨(IsCyclic.commGroup (α := G ⧸ M)).mul_comm⟩⟩
  exact (Group.Abelianization.commutator_le_ker π).trans_eq (QuotientGroup.ker_mk' M)

/-- Every nilpotent group `G` with `frattini G = ⊥` is commutative. -/
theorem isMulCommutative_of_frattini_eq_bot_of_isNilpotent {G : Type*} [Group G]
    [Group.IsNilpotent G] (hΦ : frattini G = ⊥) : IsMulCommutative G := by
  have hcomm_bot : _root_.commutator G = ⊥ :=
    le_bot_iff.mp (commutator_le_frattini_of_isNilpotent.trans_eq hΦ)
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  have hab : ⁅a, b⁆ = 1 :=
    mem_bot.mp (hcomm_bot ▸ commutator_mem_commutator (mem_top a) (mem_top b))
  exact commutatorElement_eq_one_iff_mul_comm.mp hab

/-- If `A` is a normal subgroup of a finite group `G` satisfying `A ⊓ frattini G = ⊥`, then
`frattini ↥A = ⊥`. -/
theorem frattini_eq_bot_of_normal_of_inf_frattini_eq_bot {G : Type*} [Group G] [Finite G]
    {A : Subgroup G} [A.Normal] (hA : A ⊓ frattini G = ⊥) : frattini ↥A = ⊥ := by
  have hle : (frattini ↥A).map A.subtype ≤ ⊥ :=
    (le_inf (map_subtype_le _)
      (PaperLib.Subgroup.map_frattini_le_frattini_of_normal A)).trans_eq hA
  exact (map_eq_bot_iff_of_injective _ A.subtype_injective).mp (le_bot_iff.mp hle)

/-- In a finite nilpotent group `G`, every normal subgroup `A ◁ G` satisfying `A ⊓ frattini G = ⊥`
is commutative. -/
theorem isMulCommutative_of_normal_of_inf_frattini_eq_bot_of_isNilpotent {G : Type*} [Group G]
    [Finite G] [Group.IsNilpotent G] {A : Subgroup G} [A.Normal] (hA : A ⊓ frattini G = ⊥) :
    IsMulCommutative ↥A :=
  isMulCommutative_of_frattini_eq_bot_of_isNilpotent
    (frattini_eq_bot_of_normal_of_inf_frattini_eq_bot hA)

private lemma exists_normal_isComplement'_nilpotent_aux.{u} :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G]
      (A : Subgroup G) [A.Normal], Nat.card ↥A = n → A ⊓ frattini G = ⊥ →
      ∃ H : Subgroup G, H.Normal ∧ A.IsComplement' H := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ A _ hn hA
    rcases eq_or_ne A ⊥ with rfl | hAne
    · exact ⟨⊤, inferInstance, isComplement'_bot_top⟩
    · have hnot_le : ¬ A ≤ frattini G := fun hle ↦
        hAne ((inf_eq_left.mpr hle).symm.trans hA)
      have hexM : ∃ M : Subgroup G, IsCoatom M ∧ ¬ A ≤ M := by
        by_contra! hall; exact hnot_le (le_iInf₂ hall)
      obtain ⟨M, hM, hAM⟩ := hexM
      have hM_norm : M.Normal :=
        NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
      have hsup_AM : A ⊔ M = ⊤ :=
        hM.2 (A ⊔ M) (lt_of_le_of_ne le_sup_right fun h ↦ hAM (h ▸ le_sup_left))
      let D : Subgroup G := A ⊓ M
      have hD_norm : D.Normal := inferInstance
      rcases eq_or_ne D ⊥ with hD_bot | hD_ne
      · exact ⟨M, hM_norm, isLocalComplement_top_iff.mp ⟨hD_bot, hsup_AM⟩⟩
      · have hDA_lt : D < A := lt_of_le_of_ne inf_le_left fun h ↦ hAM (inf_eq_left.mp h)
        have hcardD : Nat.card ↥D < n := by
          rw [← hn]; by_contra! hge; exact hDA_lt.ne (eq_of_le_of_card_ge inf_le_left hge)
        have hDΦ : D ⊓ frattini G = ⊥ :=
          le_bot_iff.mp ((inf_le_inf_right _ inf_le_left).trans_eq hA)
        obtain ⟨K, hK_norm, hDK⟩ := ih (Nat.card ↥D) hcardD G D rfl hDΦ
        have hΦD : frattini ↥D = ⊥ := frattini_eq_bot_of_normal_of_inf_frattini_eq_bot hDΦ
        have hΦG : frattini G = (frattini ↥K).map K.subtype := by
          rw [isComplement'_frattini_eq_sup_map hDK, hΦD, Subgroup.map_bot, bot_sup_eq]
        let A' : Subgroup ↥K := A.subgroupOf K
        have hA'_map : A'.map K.subtype = A ⊓ K :=
          le_antisymm (le_inf (by rintro _ ⟨y, hy, rfl⟩; exact hy) (map_subtype_le _))
            fun x ⟨hxA, hxK⟩ ↦ ⟨⟨x, hxK⟩, hxA, rfl⟩
        have hAK_lt : A ⊓ K < A := lt_of_le_of_ne inf_le_left fun hAK ↦
          hD_ne ((inf_eq_left.mpr (inf_le_left.trans (inf_eq_left.mp hAK))).symm.trans
            (disjoint_iff.mp hDK.disjoint))
        have hcardA' : Nat.card ↥A' < n := by
          rw [← hn, ← card_map_of_injective K.subtype_injective, hA'_map]
          by_contra! hge; exact hAK_lt.ne (eq_of_le_of_card_ge inf_le_left hge)
        have hA'Φ : A' ⊓ frattini ↥K = ⊥ := by
          refine (map_eq_bot_iff_of_injective _ K.subtype_injective).mp (le_bot_iff.mp ?_)
          rw [Subgroup.map_inf _ _ K.subtype K.subtype_injective, hA'_map, ← hΦG]
          exact (inf_le_inf_right _ inf_le_left).trans_eq hA
        obtain ⟨H₀, hH₀_norm, hA'H₀⟩ := ih (Nat.card ↥A') hcardA' ↥K A' rfl hA'Φ
        let H : Subgroup G := H₀.map K.subtype
        have hHK : H ≤ K := map_subtype_le H₀
        have hH_norm : H.Normal := ⟨fun h hh g ↦ by
          obtain ⟨⟨d, k⟩, rfl⟩ := hDK.2 g
          obtain ⟨h₀, hh₀, rfl⟩ := mem_map.mp hh
          have hkh : (k : G) * (h₀ : G) * (k : G)⁻¹ ∈ H :=
            ⟨k * h₀ * k⁻¹, hH₀_norm.conj_mem h₀ hh₀ k, rfl⟩
          have hcomm : Commute (d : G) ((k : G) * (h₀ : G) * (k : G)⁻¹) :=
            commute_of_normal_of_disjoint D K inferInstance hK_norm hDK.disjoint d.1 _ d.2 (hHK hkh)
          have heq : ((d : G) * (k : G)) * (h₀ : G) * ((d : G) * (k : G))⁻¹ =
              (k : G) * (h₀ : G) * (k : G)⁻¹ := by
            calc ((d : G) * (k : G)) * (h₀ : G) * ((d : G) * (k : G))⁻¹
                = (d : G) * ((k : G) * (h₀ : G) * (k : G)⁻¹) * (d : G)⁻¹ := by group
              _ = ((k : G) * (h₀ : G) * (k : G)⁻¹) * (d : G) * (d : G)⁻¹ := by rw [hcomm.eq]
              _ = (k : G) * (h₀ : G) * (k : G)⁻¹ := by group
          exact heq ▸ hkh⟩
        have hAH_inf : A ⊓ H = ⊥ := by
          have heq : A ⊓ H = (A' ⊓ H₀).map K.subtype := by
            rw [Subgroup.map_inf _ _ K.subtype K.subtype_injective, hA'_map]
            exact (inf_of_le_right hHK).symm ▸ (inf_assoc A K H).symm
          rw [heq, disjoint_iff.mp hA'H₀.disjoint, Subgroup.map_bot]
        have hAH_sup : A ⊔ H = ⊤ := eq_top_iff.mpr <| by
          have hK_eq : (A ⊓ K) ⊔ H = K := by
            rw [← hA'_map, ← Subgroup.map_sup, hA'H₀.sup_eq_top, ← MonoidHom.range_eq_map,
              K.range_subtype]
          calc (⊤ : Subgroup G) = D ⊔ K := hDK.sup_eq_top.symm
            _ = D ⊔ ((A ⊓ K) ⊔ H) := by rw [hK_eq]
            _ = (D ⊔ (A ⊓ K)) ⊔ H := by rw [sup_assoc]
            _ ≤ A ⊔ H := sup_le_sup_right (sup_le inf_le_left inf_le_left) H
        exact ⟨H, hH_norm, isLocalComplement_top_iff.mp ⟨hAH_inf, hAH_sup⟩⟩

/-- **Frattini-free normal direct-factor theorem for finite nilpotent groups**: if `G` is a finite
nilpotent group and `A ◁ G` satisfies `A ⊓ frattini G = ⊥`, then `A` admits a normal complement
`H ◁ G` and `↥A × ↥H ≃* G`. -/
theorem exists_normal_isComplement'_of_inf_frattini_eq_bot_of_isNilpotent {G : Type*} [Group G]
    [Finite G] [Group.IsNilpotent G] {A : Subgroup G} [A.Normal] (hA : A ⊓ frattini G = ⊥) :
    ∃ H : Subgroup G, H.Normal ∧ A.IsComplement' H ∧ Nonempty (↥A × ↥H ≃* G) := by
  obtain ⟨H, hH_norm, hAH⟩ :=
    exists_normal_isComplement'_nilpotent_aux (Nat.card ↥A) G A rfl hA
  exact ⟨H, hH_norm, hAH, ⟨isComplement'_prodMulEquiv hAH⟩⟩

/-- In a finite `p`-group `G` (`p` prime), every normal subgroup `A ◁ G` satisfying
`A ⊓ frattini G = ⊥` is an elementary abelian `p`-subgroup (`A.IsElemAbelian p`). -/
theorem isPGroup_isElemAbelian_of_normal_of_inf_frattini_eq_bot {G : Type*} [Group G]
    [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {A : Subgroup G} [A.Normal]
    (hA : A ⊓ frattini G = ⊥) : A.IsElemAbelian p := by
  have hΦA : frattini ↥A = ⊥ := frattini_eq_bot_of_normal_of_inf_frattini_eq_bot hA
  obtain ⟨hcomm, hpow⟩ := (hG.to_subgroup A).frattini_eq_bot_iff.mp hΦA
  exact isElemAbelian_iff.mpr ⟨hcomm, fun x hx ↦ congrArg Subtype.val (hpow ⟨x, hx⟩)⟩

/-- **Frattini-free normal direct-factor theorem for finite `p`-groups**: if `G` is a finite
`p`-group (`p` prime) and `A ◁ G` satisfies `A ⊓ frattini G = ⊥`, then `A` admits a normal
complement `H ◁ G` and is a direct factor of `G` (`Nonempty (↥A × ↥H ≃* G)`). -/
theorem isPGroup_exists_normal_isComplement'_of_inf_frattini_eq_bot {G : Type*} [Group G]
    [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {A : Subgroup G} [A.Normal]
    (hA : A ⊓ frattini G = ⊥) :
    ∃ H : Subgroup G, H.Normal ∧ A.IsComplement' H ∧ Nonempty (↥A × ↥H ≃* G) := by
  have : Group.IsNilpotent G := hG.isNilpotent
  exact exists_normal_isComplement'_of_inf_frattini_eq_bot_of_isNilpotent hA

end NormalComplement

end Papers.arxiv_2212_02217

end
