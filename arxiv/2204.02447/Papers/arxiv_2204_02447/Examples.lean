module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri,
   "Aperiodic subshifts of finite type on groups which are not finitely generated",
   arXiv:2204.02447 (v2; Proc. Amer. Math. Soc. 151 (2023), 3539-3543,
   https://doi.org/10.1090/proc/16379), https://arxiv.org/abs/2204.02447.
   Original paper copyright (c) 2022 Sebastián Barbieri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2204_02447.Characterization
public import PaperLib.Dynamics.SymbolicDynamics.AperiodicZ2
public import PaperLib.GroupTheory.AsymptoticRigidity.OsinEmbedding
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples of Strongly Aperiodic SFTs (`arXiv:2204.02447`, Part 3)

This module formalizes Example 2 (lines 249–252) and Example 6 (lines 333–337) of Sebastián
Barbieri, *Aperiodic subshifts of finite type on groups which are not finitely generated*
(`arXiv:2204.02447v3`, *Proc. Amer. Math. Soc.* 151 (2023), 3539–3543):

1. **Example 2 (Non-finitely generated group $\mathbb{Q}^2$, lines 249–252)**:
   - `Papers.arxiv_2204_02447.not_fg_multiplicative_ratProdRat`: `Multiplicative (ℚ × ℚ)`
     ($\mathbb{Q}^2$) is not finitely generated.
   - `Papers.arxiv_2204_02447.intProdIntSubgroup`: the subgroup $\mathbb{Z}^2 \le \mathbb{Q}^2$
     inside `Multiplicative (ℚ × ℚ)`.
   - `Papers.arxiv_2204_02447.admitsNonemptyStronglyAperiodicSFT_intProdIntSubgroup`:
     $\mathbb{Z}^2$ admits a nonempty strongly aperiodic SFT in `Papers.arxiv_2204_02447`
     (bridged from the explicit Kari Wang tiling `SymbolicDynamics.FullShift.mulKariSubshift` in
     `PaperLib.Dynamics.SymbolicDynamics.AperiodicZ2`, proved under standard Lean axioms).
   - `Papers.arxiv_2204_02447.ratProdRatLiftSFT_nonempty_isSFT_isStronglyAperiodic`: given any
     nonempty SA SFT `Y` on $\mathbb{Z}^2$, the lifted subshift
     $X = \{x \in A^{\mathbb{Q}^2} \mid \forall s \in \mathbb{Q}^2,\; (s x)|_{\mathbb{Z}^2} \in Y\}$
     is a nonempty strongly aperiodic SFT on $\mathbb{Q}^2$.
   - `Papers.arxiv_2204_02447.exists_not_fg_admitsNonemptyStronglyAperiodicSFT` and
     `Papers.arxiv_2204_02447.admitsNonemptyStronglyAperiodicSFT_multiplicative_ratProdRat`:
     unconditional existence (under standard Lean axioms) of a non-finitely generated group
     ($\mathbb{Q}^2$) admitting a nonempty strongly aperiodic SFT.
2. **Example 6 (Salo / Osin two-conjugacy-class example, lines 333–337)**:
   - Given any $2$-generated group `G` with two conjugacy classes and an infinite-order element
     `t ∈ G` ($\langle \{1, t\} \rangle = \langle t \rangle \simeq \mathbb{Z}$,
     `Papers.arxiv_2204_02447.closure_pair_one_eq_cyclicSubgroup` and
     `Papers.arxiv_2204_02447.multiplicativeIntEquivCyclicSubgroup`), define the binary SFT
     $X = \{x \colon G \to \mathrm{Bool} \mid \forall g \in G,\; x(g t) \neq x(g)\}$ with window
     $F = \{1, t\}$ (`Papers.arxiv_2204_02447.alternatingStepSFT G t`).
   - On the subgroup $H = \langle t \rangle$, the induced SFT $Y$ consists of the two alternating
     periodic configurations, has $\mathrm{Free}(Y) = \{t^{2n + 1} \mid n \in \mathbb{Z}\}$, and is
     **not** strongly aperiodic
     (`Papers.arxiv_2204_02447.not_isStronglyAperiodic_cyclicAlternatingSFT`, since $t^2$ fixes
     every $y \in Y$), whereas $X$ **is** a nonempty strongly aperiodic SFT on $G$ by Theorem 4
     (`Papers.arxiv_2204_02447.isStronglyAperiodic_alternatingStepSFT_of_twoConjugacyClasses`).
   - Instantiating with `Group.exists_twoGen_twoConjugacyClasses_infiniteOrder_elem` (from Osin's
     2010 embedding theorem) yields the parameter-free existence statement
     `Papers.arxiv_2204_02447.exists_salo_osin_nonSA_subgroup_example` showing that `X` in
     Theorem 4 can be strongly aperiodic even when `Y` on $H = \langle F \rangle$ is not strongly
     aperiodic.

## Main declarations

- `Papers.arxiv_2204_02447.intProdIntSubgroup`: $\mathbb{Z}^2$ as a subgroup of
  `Multiplicative (ℚ × ℚ)`.
- `Papers.arxiv_2204_02447.not_fg_multiplicative_ratProdRat`:
  `¬ Group.FG (Multiplicative (ℚ × ℚ))`.
- `Papers.arxiv_2204_02447.admitsNonemptyStronglyAperiodicSFT_intProdIntSubgroup`:
  $\mathbb{Z}^2$ admits a nonempty strongly aperiodic SFT.
- `Papers.arxiv_2204_02447.ratProdRatLiftSFT_nonempty_isSFT_isStronglyAperiodic`: lifting any
  nonempty SA SFT from $\mathbb{Z}^2$ to $\mathbb{Q}^2$ (Example 2).
- `Papers.arxiv_2204_02447.admitsNonemptyStronglyAperiodicSFT_multiplicative_ratProdRat` and
  `Papers.arxiv_2204_02447.exists_not_fg_admitsNonemptyStronglyAperiodicSFT`: unconditional
  theorem that $\mathbb{Q}^2$ is non-finitely generated and admits a nonempty strongly aperiodic
  SFT.
- `Papers.arxiv_2204_02447.alternatingStepSFT`,
  `Papers.arxiv_2204_02447.closure_pair_one_eq_cyclicSubgroup`,
  `Papers.arxiv_2204_02447.multiplicativeIntEquivCyclicSubgroup`, and
  `Papers.arxiv_2204_02447.cyclicAlternatingSFT`: the SFTs
  $X \subseteq \{\mathtt{a}, \mathtt{b}\}^G$ and
  $Y \subseteq \{\mathtt{a}, \mathtt{b}\}^{\langle t \rangle}$ of Example 6 together with
  $\langle \{1, t\} \rangle = \langle t \rangle \simeq \mathbb{Z}$.
- `Papers.arxiv_2204_02447.freePart_cyclicAlternatingSFT`:
  $\mathrm{Free}(Y) = \{t^{2n + 1} \mid n \in \mathbb{Z}\}$.
- `Papers.arxiv_2204_02447.not_isStronglyAperiodic_cyclicAlternatingSFT`:
  $Y$ is not strongly aperiodic.
- `Papers.arxiv_2204_02447.isStronglyAperiodic_alternatingStepSFT_of_twoConjugacyClasses`:
  $X$ is strongly aperiodic via Theorem 4.
- `Papers.arxiv_2204_02447.exists_salo_osin_nonSA_subgroup_example`:
  parameter-free Example 6 witness via Osin's embedding theorem.

## Source correspondence

All references are to `CountableAperiodic.tex`
(`arXiv:2204.02447v3`):
- Lines 249–252 (Example 2 on $G = \mathbb{Q}^2$): `intProdIntSubgroup`,
  `not_fg_multiplicative_ratProdRat`,
  `admitsNonemptyStronglyAperiodicSFT_intProdIntSubgroup`,
  `ratProdRatLiftSFT_nonempty_isSFT_isStronglyAperiodic`,
  `admitsNonemptyStronglyAperiodicSFT_multiplicative_ratProdRat`,
  `exists_not_fg_admitsNonemptyStronglyAperiodicSFT`.
- Lines 333–337 (Example 6, Salo / Osin): `alternatingStepSFT`, `cyclicAlternatingSFT`,
  `closure_pair_one_eq_cyclicSubgroup`, `multiplicativeIntEquivCyclicSubgroup`,
  `freePart_cyclicAlternatingSFT`, `not_isStronglyAperiodic_cyclicAlternatingSFT`,
  `isStronglyAperiodic_alternatingStepSFT_of_twoConjugacyClasses`,
  `exists_salo_osin_nonSA_subgroup_example`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2204_02447

/-! ### 1. Example 2: $\mathbb{Q}^2$ Admits a Nonempty Strongly Aperiodic SFT (Lines 249–252) -/

section RationalPlaneExample

/-- The subgroup $\mathbb{Z}^2 \le \mathbb{Q}^2$ inside `Multiplicative (ℚ × ℚ)`, consisting of
pairs whose rational coordinates are both integer casts. -/
@[expose] def intProdIntSubgroup : Subgroup (Multiplicative (ℚ × ℚ)) where
  carrier := {g | (∃ a : ℤ, (Multiplicative.toAdd g).1 = (a : ℚ)) ∧
    (∃ b : ℤ, (Multiplicative.toAdd g).2 = (b : ℚ))}
  mul_mem' := by
    rintro g₁ g₂ ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
    refine ⟨⟨a₁ + a₂, ?_⟩, ⟨b₁ + b₂, ?_⟩⟩
    · change (Multiplicative.toAdd g₁).1 + (Multiplicative.toAdd g₂).1 = ↑(a₁ + a₂)
      rw [ha₁, ha₂]; push_cast; rfl
    · change (Multiplicative.toAdd g₁).2 + (Multiplicative.toAdd g₂).2 = ↑(b₁ + b₂)
      rw [hb₁, hb₂]; push_cast; rfl
  one_mem' := ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  inv_mem' := by
    rintro g ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨-a, ?_⟩, ⟨-b, ?_⟩⟩
    · change -(Multiplicative.toAdd g).1 = ↑(-a)
      rw [ha]; push_cast; rfl
    · change -(Multiplicative.toAdd g).2 = ↑(-b)
      rw [hb]; push_cast; rfl

/-- Carrier characterization of `Papers.arxiv_2204_02447.intProdIntSubgroup`. -/
theorem intProdIntSubgroup_def :
    (intProdIntSubgroup : Set (Multiplicative (ℚ × ℚ))) =
      {g | (∃ a : ℤ, (Multiplicative.toAdd g).1 = (a : ℚ)) ∧
        (∃ b : ℤ, (Multiplicative.toAdd g).2 = (b : ℚ))} := rfl

@[simp, grind =]
theorem mem_intProdIntSubgroup_iff {g : Multiplicative (ℚ × ℚ)} :
    g ∈ intProdIntSubgroup ↔
      (∃ a : ℤ, (Multiplicative.toAdd g).1 = (a : ℚ)) ∧
        (∃ b : ℤ, (Multiplicative.toAdd g).2 = (b : ℚ)) := Iff.rfl

/-- Canonical group isomorphism `Multiplicative (ℤ × ℤ) ≃* intProdIntSubgroup`. -/
@[expose] def mulIntProdIntEquiv : Multiplicative (ℤ × ℤ) ≃* intProdIntSubgroup where
  toFun z :=
    ⟨Multiplicative.ofAdd (((Multiplicative.toAdd z).1 : ℚ),
        ((Multiplicative.toAdd z).2 : ℚ)),
      ⟨⟨(Multiplicative.toAdd z).1, rfl⟩, ⟨(Multiplicative.toAdd z).2, rfl⟩⟩⟩
  invFun h :=
    Multiplicative.ofAdd ((Multiplicative.toAdd h.1).1.num, (Multiplicative.toAdd h.1).2.num)
  left_inv z := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext (Rat.num_intCast _) (Rat.num_intCast _)
  right_inv h := by
    rcases h.2 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    refine Prod.ext ?_ ?_
    · change ((Multiplicative.toAdd h.1).1.num : ℚ) = (Multiplicative.toAdd h.1).1
      rw [ha, Rat.num_intCast]
    · change ((Multiplicative.toAdd h.1).2.num : ℚ) = (Multiplicative.toAdd h.1).2
      rw [hb, Rat.num_intCast]
  map_mul' z₁ z₂ := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    refine Prod.ext ?_ ?_
    · change (((Multiplicative.toAdd z₁).1 + (Multiplicative.toAdd z₂).1 : ℤ) : ℚ) =
        ((Multiplicative.toAdd z₁).1 : ℚ) + ((Multiplicative.toAdd z₂).1 : ℚ)
      push_cast; rfl
    · change (((Multiplicative.toAdd z₁).2 + (Multiplicative.toAdd z₂).2 : ℤ) : ℚ) =
        ((Multiplicative.toAdd z₁).2 : ℚ) + ((Multiplicative.toAdd z₂).2 : ℚ)
      push_cast; rfl

/-- Underlying forward map of `Papers.arxiv_2204_02447.mulIntProdIntEquiv`. -/
theorem mulIntProdIntEquiv_def :
    (mulIntProdIntEquiv : Multiplicative (ℤ × ℤ) → intProdIntSubgroup) =
      fun z ↦
        ⟨Multiplicative.ofAdd (((Multiplicative.toAdd z).1 : ℚ),
            ((Multiplicative.toAdd z).2 : ℚ)),
          ⟨⟨(Multiplicative.toAdd z).1, rfl⟩, ⟨(Multiplicative.toAdd z).2, rfl⟩⟩⟩ := rfl

@[simp, grind =]
theorem mulIntProdIntEquiv_apply (z : Multiplicative (ℤ × ℤ)) :
    mulIntProdIntEquiv z =
      ⟨Multiplicative.ofAdd (((Multiplicative.toAdd z).1 : ℚ),
          ((Multiplicative.toAdd z).2 : ℚ)),
        ⟨⟨(Multiplicative.toAdd z).1, rfl⟩, ⟨(Multiplicative.toAdd z).2, rfl⟩⟩⟩ := rfl

@[simp, grind =]
theorem mulIntProdIntEquiv_symm_apply (h : intProdIntSubgroup) :
    mulIntProdIntEquiv.symm h =
      Multiplicative.ofAdd ((Multiplicative.toAdd h.1).1.num, (Multiplicative.toAdd h.1).2.num) :=
  rfl

/-- `intProdIntSubgroup` ($\mathbb{Z}^2 \le \mathbb{Q}^2$) is finitely generated (generated by
`(1, 0)` and `(0, 1)`). -/
scoped instance instFGIntProdIntSubgroup : Group.FG intProdIntSubgroup := by
  let e₁ : intProdIntSubgroup := mulIntProdIntEquiv (Multiplicative.ofAdd (1, 0))
  let e₂ : intProdIntSubgroup := mulIntProdIntEquiv (Multiplicative.ofAdd (0, 1))
  rw [Group.fg_iff]
  refine ⟨({e₁, e₂} : Set intProdIntSubgroup), eq_top_iff.mpr fun h _ ↦ ?_, by simp⟩
  obtain ⟨z, rfl⟩ := mulIntProdIntEquiv.surjective h
  let a : ℤ := (Multiplicative.toAdd z).1
  let b : ℤ := (Multiplicative.toAdd z).2
  have hz : z = (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) ^ a *
      (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) ^ b := by
    apply Multiplicative.toAdd.injective
    have hrhs : Multiplicative.toAdd ((Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) ^ a *
        (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) ^ b) =
        a • ((1 : ℤ), (0 : ℤ)) + b • ((0 : ℤ), (1 : ℤ)) := by
      rw [toAdd_mul, toAdd_zpow, toAdd_zpow]
      rfl
    rw [hrhs]
    ext
    · change a = a • (1 : ℤ) + b • (0 : ℤ); simp
    · change b = a • (0 : ℤ) + b • (1 : ℤ); simp
  have heq : mulIntProdIntEquiv z = e₁ ^ a * e₂ ^ b := by
    conv_lhs => rw [hz]
    rw [map_mul, map_zpow, map_zpow]
  rw [heq]
  exact Subgroup.mul_mem _
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) a)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) b)

/-- Transport `AdmitsNonemptyStronglyAperiodicSFT` across a group isomorphism `G₁ ≃* G₂`. -/
theorem AdmitsNonemptyStronglyAperiodicSFT.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : AdmitsNonemptyStronglyAperiodicSFT G₁) :
    AdmitsNonemptyStronglyAperiodicSFT G₂ := by
  rcases h with ⟨A, hAfin, X₁, ⟨x₀, hx₀⟩, ⟨F₁, L₁, rfl⟩, hSA₁⟩
  let F₂ : Finset G₂ := F₁.map e.toEquiv.toEmbedding
  let L₂ : Set (F₂ → A) :=
    {w | (fun f : F₁ ↦ w ⟨e f.1, Finset.mem_map.mpr ⟨f.1, f.2, rfl⟩⟩) ∈ L₁}
  let X₂ : Set (G₂ → A) := sftOfRules F₂ L₂
  have hmem : ∀ y : G₂ → A, y ∈ X₂ ↔ (fun g₁ : G₁ ↦ y (e g₁)) ∈ sftOfRules F₁ L₁ := by
    intro y
    rw [mem_sftOfRules_iff, mem_sftOfRules_iff]
    constructor
    · intro hy g₁
      have hg₁ : restrictWindow F₂ (leftShift (e g₁) y) ∈ L₂ := hy (e g₁)
      have heq : (fun f : F₁ ↦ y ((e g₁)⁻¹ * e f.1)) =
          restrictWindow F₁ (leftShift g₁ (fun u ↦ y (e u))) := by
        funext f
        change y ((e g₁)⁻¹ * e f.1) = y (e (g₁⁻¹ * f.1))
        rw [map_mul, map_inv]
      change (fun f : F₁ ↦ y ((e g₁)⁻¹ * e f.1)) ∈ L₁ at hg₁
      rwa [heq] at hg₁
    · intro hy g₂
      obtain ⟨g₁, rfl⟩ := e.surjective g₂
      have hg₁ : restrictWindow F₁ (leftShift g₁ (fun u ↦ y (e u))) ∈ L₁ := hy g₁
      have heq : restrictWindow F₁ (leftShift g₁ (fun u ↦ y (e u))) =
          fun f : F₁ ↦ y ((e g₁)⁻¹ * e f.1) := by
        funext f
        change y (e (g₁⁻¹ * f.1)) = y ((e g₁)⁻¹ * e f.1)
        rw [map_mul, map_inv]
      rwa [heq] at hg₁
  refine ⟨A, hAfin, X₂, ⟨fun g₂ ↦ x₀ (e.symm g₂), ?_⟩, ⟨F₂, L₂, rfl⟩, ?_⟩
  · rw [hmem]
    have heq : (fun g₁ : G₁ ↦ x₀ (e.symm (e g₁))) = x₀ := by funext g₁; simp
    rwa [heq]
  · intro y hy g₂ hfix
    have hy' : (fun g₁ : G₁ ↦ y (e g₁)) ∈ sftOfRules F₁ L₁ := (hmem y).mp hy
    obtain ⟨g₁, rfl⟩ := e.surjective g₂
    have hfix' : leftShift g₁ (fun u ↦ y (e u)) = fun u ↦ y (e u) := by
      funext u
      change y (e (g₁⁻¹ * u)) = y (e u)
      rw [map_mul, map_inv]
      exact congrFun hfix (e u)
    have hg₁ : g₁ = 1 := hSA₁ _ hy' g₁ hfix'
    rw [hg₁, map_one]

/-- Bridge from `PaperLib.Dynamics.SymbolicDynamics.AperiodicZ2` to `Papers.arxiv_2204_02447`:
`Multiplicative (ℤ × ℤ)` admits a nonempty strongly aperiodic SFT in `Papers.arxiv_2204_02447`,
bridged directly from `SymbolicDynamics.FullShift.mulKariSubshift` (proved in Lean with standard
axioms via Kari's 19-tile piecewise-linear Wang tile set). -/
theorem admitsNonemptyStronglyAperiodicSFT_mulIntProdInt :
    AdmitsNonemptyStronglyAperiodicSFT (Multiplicative (ℤ × ℤ)) :=
  ⟨SymbolicDynamics.FullShift.KariTile, inferInstance,
    (SymbolicDynamics.FullShift.mulKariSubshift :
      Set (Multiplicative (ℤ × ℤ) → SymbolicDynamics.FullShift.KariTile)),
    SymbolicDynamics.FullShift.mulKariSubshift_nonempty,
    isSFT_coe_of_mulSubshift_isOfFiniteType
      SymbolicDynamics.FullShift.mulKariSubshift_isOfFiniteType,
    (isStronglyAperiodic_iff_mulShift _).mpr
      fun _ hx _ hfix ↦ SymbolicDynamics.FullShift.mulKariSubshift_stronglyAperiodic hx hfix⟩

/-- `intProdIntSubgroup` ($\mathbb{Z}^2 \le \mathbb{Q}^2$) admits a nonempty strongly aperiodic
SFT. -/
theorem admitsNonemptyStronglyAperiodicSFT_intProdIntSubgroup :
    AdmitsNonemptyStronglyAperiodicSFT intProdIntSubgroup :=
  AdmitsNonemptyStronglyAperiodicSFT.of_mulEquiv mulIntProdIntEquiv
    admitsNonemptyStronglyAperiodicSFT_mulIntProdInt

/-- Every nontrivial element `q ∈ Multiplicative (ℚ × ℚ)` has a positive integer power `q ^ n`
(`n = q₁.den * q₂.den > 0`) lying in `intProdIntSubgroup \ {1}`. -/
theorem mem_rootSet_intProdIntSubgroup_diff_one {q : Multiplicative (ℚ × ℚ)} (hq : q ≠ 1) :
    q ∈ rootSet ((intProdIntSubgroup : Set (Multiplicative (ℚ × ℚ))) \ {1}) := by
  let q₁ : ℚ := (Multiplicative.toAdd q).1
  let q₂ : ℚ := (Multiplicative.toAdd q).2
  let n : ℕ := q₁.den * q₂.den
  have hn_pos : 0 < n := Nat.mul_pos q₁.den_pos q₂.den_pos
  refine ⟨n, hn_pos, ⟨⟨⟨q₁.num * (q₂.den : ℤ), ?_⟩, ⟨q₂.num * (q₁.den : ℤ), ?_⟩⟩, ?_⟩⟩
  · change (n • (Multiplicative.toAdd q)).1 = ↑(q₁.num * (q₂.den : ℤ))
    change (n : ℚ) * q₁ = ↑(q₁.num * (q₂.den : ℤ))
    dsimp only [n]
    push_cast
    have h1 : q₁ * (q₁.den : ℚ) = (q₁.num : ℚ) := Rat.mul_den_eq_num q₁
    calc
      ((q₁.den : ℚ) * (q₂.den : ℚ)) * q₁ = (q₁ * (q₁.den : ℚ)) * (q₂.den : ℚ) := by ring
      _ = (q₁.num : ℚ) * (q₂.den : ℚ) := by rw [h1]
  · change (n • (Multiplicative.toAdd q)).2 = ↑(q₂.num * (q₁.den : ℤ))
    change (n : ℚ) * q₂ = ↑(q₂.num * (q₁.den : ℤ))
    dsimp only [n]
    push_cast
    have h2 : q₂ * (q₂.den : ℚ) = (q₂.num : ℚ) := Rat.mul_den_eq_num q₂
    calc
      ((q₁.den : ℚ) * (q₂.den : ℚ)) * q₂ = (q₂ * (q₂.den : ℚ)) * (q₁.den : ℚ) := by ring
      _ = (q₂.num : ℚ) * (q₁.den : ℚ) := by rw [h2]
  · intro hpow1
    have hadd : n • Multiplicative.toAdd q = 0 :=
      congrArg Multiplicative.toAdd hpow1
    have hq1 : (n : ℚ) * q₁ = 0 := congrArg Prod.fst hadd
    have hq2 : (n : ℚ) * q₂ = 0 := congrArg Prod.snd hadd
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn_pos
    have hz1 : q₁ = 0 := (mul_eq_zero.mp hq1).resolve_left hn_ne
    have hz2 : q₂ = 0 := (mul_eq_zero.mp hq2).resolve_left hn_ne
    exact hq (Multiplicative.toAdd.injective (Prod.ext hz1 hz2))

/-- Lifting a strongly aperiodic SFT from `intProdIntSubgroup` to `Multiplicative (ℚ × ℚ)`:
given any nonempty strongly aperiodic SFT `Y ⊆ intProdIntSubgroup → A` on $\mathbb{Z}^2$, the set
`X = {x : Multiplicative (ℚ × ℚ) → A | ∀ s, (fun z ↦ (leftShift s x) z.1) ∈ Y}` is a nonempty
strongly aperiodic SFT on $\mathbb{Q}^2$. -/
theorem ratProdRatLiftSFT_nonempty_isSFT_isStronglyAperiodic {A : Type*}
    {Y : Set (intProdIntSubgroup → A)} (hYne : Y.Nonempty) (hYSFT : IsSFT Y)
    (hYSA : IsStronglyAperiodic Y) :
    let X : Set (Multiplicative (ℚ × ℚ) → A) :=
      {x | ∀ s : Multiplicative (ℚ × ℚ), (fun z : intProdIntSubgroup ↦ leftShift s x z.1) ∈ Y}
    X.Nonempty ∧ IsSFT X ∧ IsStronglyAperiodic X := by
  intro X
  rcases hYSFT with ⟨F, L, rfl⟩
  have hX_eq : X = sftOfRules (embedWindow intProdIntSubgroup F)
      (embedLocalRules intProdIntSubgroup F L) := by
    ext x
    rw [Set.mem_ofPred_eq, mem_sftOfRules_embedLocalRules_iff]
    constructor
    · intro hx g
      have hg := mem_sftOfRules_iff.mp (hx g) 1
      have heq : restrictWindow F (leftShift (1 : intProdIntSubgroup)
          (fun z : intProdIntSubgroup ↦ leftShift g x z.1)) =
          fun f : F ↦ x (g⁻¹ * f.1.1) := by
        funext f
        simp only [restrictWindow_apply, leftShift_one, leftShift_apply]
      rwa [heq] at hg
    · intro hx s
      rw [mem_sftOfRules_iff]
      intro z
      have hs := hx (z.1 * s)
      have heq : restrictWindow F (leftShift z (fun w : intProdIntSubgroup ↦ leftShift s x w.1)) =
          fun f : F ↦ x ((z.1 * s)⁻¹ * f.1.1) := by
        funext f
        simp only [restrictWindow_apply, leftShift_apply, mul_inv_rev, mul_assoc]
        rfl
      rwa [heq]
  have hXne : X.Nonempty := by
    rw [hX_eq]
    exact (nonempty_sftOfRules_subgroup_iff intProdIntSubgroup F L).mpr hYne
  refine ⟨hXne, ⟨embedWindow intProdIntSubgroup F, embedLocalRules intProdIntSubgroup F L, hX_eq⟩,
    ?_⟩
  intro x hx q hqx
  by_contra hq1
  obtain ⟨n, _, hpow_mem, hpow_ne1⟩ := mem_rootSet_intProdIntSubgroup_diff_one hq1
  have hpow_fix : leftShift (q ^ n) x = x := leftShift_pow_eq_of_eq hqx n
  let y : intProdIntSubgroup → A := fun z ↦ x z.1
  have hy_mem : y ∈ sftOfRules F L := by
    simpa [y] using hx 1
  let qn : intProdIntSubgroup := ⟨q ^ n, hpow_mem⟩
  have hqn_fix : leftShift qn y = y := by
    funext z
    change x ((q ^ n)⁻¹ * z.1) = x z.1
    exact congrFun hpow_fix z.1
  have hqn_eq1 : qn = 1 := hYSA y hy_mem qn hqn_fix
  exact hpow_ne1 (congrArg Subtype.val hqn_eq1)

/-- `Multiplicative (ℚ × ℚ)` ($\mathbb{Q}^2$) is **not** finitely generated: for any finite
generating set `S`, choosing a prime `p` strictly larger than all denominators of first coordinates
of elements of `S` prevents `(1 / p, 0)` from lying in `Subgroup.closure S`. -/
theorem not_fg_multiplicative_ratProdRat : ¬ Group.FG (Multiplicative (ℚ × ℚ)) := by
  intro hfg
  rcases Group.fg_iff.mp hfg with ⟨S_set, hS, hSfin⟩
  classical
  let S : Finset (Multiplicative (ℚ × ℚ)) := hSfin.toFinset
  let D : ℕ := ∏ s ∈ S, (Multiplicative.toAdd s).1.den
  have hD_pos : 0 < D := Finset.prod_pos fun s _ ↦ (Multiplicative.toAdd s).1.den_pos
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (D + 1)
  have hp_ndvd_D : ¬ (p ∣ D) := by
    intro hdvd
    have hle := Nat.le_of_dvd hD_pos hdvd
    omega
  let K : Subgroup (Multiplicative (ℚ × ℚ)) :=
    { carrier := {g | ¬ (p ∣ (Multiplicative.toAdd g).1.den)}
      one_mem' := by
        change ¬ (p ∣ (0 : ℚ).den)
        rw [Rat.den_zero]
        exact hp_prime.not_dvd_one
      inv_mem' := by
        intro g hg
        change ¬ (p ∣ (-(Multiplicative.toAdd g).1).den)
        rwa [Rat.neg_den]
      mul_mem' := by
        intro g₁ g₂ hg₁ hg₂
        change ¬ (p ∣ ((Multiplicative.toAdd g₁).1 + (Multiplicative.toAdd g₂).1).den)
        let r₁ := (Multiplicative.toAdd g₁).1
        let r₂ := (Multiplicative.toAdd g₂).1
        intro hdvd
        have hint : ((r₁.den : ℚ) * (r₂.den : ℚ)) * (r₁ + r₂) =
            (r₁.num : ℚ) * (r₂.den : ℚ) + (r₂.num : ℚ) * (r₁.den : ℚ) := by
          have h1 : r₁ * (r₁.den : ℚ) = (r₁.num : ℚ) := Rat.mul_den_eq_num r₁
          have h2 : r₂ * (r₂.den : ℚ) = (r₂.num : ℚ) := Rat.mul_den_eq_num r₂
          calc
            ((r₁.den : ℚ) * (r₂.den : ℚ)) * (r₁ + r₂)
              = (r₁ * (r₁.den : ℚ)) * (r₂.den : ℚ) +
                  (r₂ * (r₂.den : ℚ)) * (r₁.den : ℚ) := by ring
            _ = (r₁.num : ℚ) * (r₂.den : ℚ) + (r₂.num : ℚ) * (r₁.den : ℚ) := by rw [h1, h2]
        let s := r₁ + r₂
        let M : ℤ := r₁.num * (r₂.den : ℤ) + r₂.num * (r₁.den : ℤ)
        have hmul_eq : ((r₁.den * r₂.den : ℕ) : ℤ) * s.num = M * (s.den : ℤ) := by
          have hq :
              (((r₁.den * r₂.den : ℕ) : ℤ) * s.num : ℚ) = (M * (s.den : ℤ) : ℚ) := by
            have hs : s * (s.den : ℚ) = (s.num : ℚ) := Rat.mul_den_eq_num s
            have hM : (M : ℚ) = (r₁.num : ℚ) * (r₂.den : ℚ) + (r₂.num : ℚ) * (r₁.den : ℚ) := by
              dsimp only [M]; push_cast; rfl
            push_cast
            calc
              (r₁.den : ℚ) * (r₂.den : ℚ) * (s.num : ℚ)
                = (((r₁.den : ℚ) * (r₂.den : ℚ)) * s) * (s.den : ℚ) := by rw [← hs]; ring
              _ = (M : ℚ) * (s.den : ℚ) := by rw [hint, ← hM]
          exact_mod_cast hq
        have hp_dvd_nat : p ∣ (r₁.den * r₂.den) * s.num.natAbs := by
          have habs := congrArg Int.natAbs hmul_eq
          rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at habs
          rw [habs]
          exact dvd_mul_of_dvd_right hdvd M.natAbs
        have hcop_nat : Nat.Coprime p s.num.natAbs :=
          Nat.Coprime.coprime_dvd_left hdvd s.reduced.symm
        have hp_dvd_prod : p ∣ r₁.den * r₂.den :=
          hcop_nat.dvd_of_dvd_mul_right hp_dvd_nat
        rcases hp_prime.dvd_mul.mp hp_dvd_prod with h1 | h2
        · exact hg₁ h1
        · exact hg₂ h2 }
  have hS_le : Subgroup.closure S_set ≤ K := by
    rw [Subgroup.closure_le]
    intro s hs hdvd
    have hsF : s ∈ S := hSfin.mem_toFinset.mpr hs
    exact hp_ndvd_D (dvd_trans hdvd (Finset.dvd_prod_of_mem _ hsF))
  rw [hS] at hS_le
  let bad : Multiplicative (ℚ × ℚ) := Multiplicative.ofAdd ((1 : ℚ) / (p : ℚ), 0)
  have hbad_mem : bad ∈ K := hS_le (Subgroup.mem_top bad)
  have hp_dvd_bad : p ∣ (Multiplicative.toAdd bad).1.den := by
    let r : ℚ := (1 : ℚ) / (p : ℚ)
    change p ∣ r.den
    have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    have hr_mul : (p : ℚ) * r = 1 := mul_one_div_cancel hp_ne
    have hden_eq : (r.den : ℚ) = (p : ℚ) * (r.num : ℚ) := by
      have h1 : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
      calc
        (r.den : ℚ) = (r.den : ℚ) * ((p : ℚ) * r) := by rw [hr_mul, mul_one]
        _ = (p : ℚ) * (r * (r.den : ℚ)) := by ring
        _ = (p : ℚ) * (r.num : ℚ) := by rw [h1]
    have hden_int : (r.den : ℤ) = (p : ℤ) * r.num := by exact_mod_cast hden_eq
    exact Int.natCast_dvd_natCast.mp ⟨r.num, hden_int⟩
  exact hbad_mem hp_dvd_bad

/-- The rational plane `Multiplicative (ℚ × ℚ)` ($\mathbb{Q}^2$) admits a nonempty strongly
aperiodic subshift of finite type, obtained from the finitely generated subgroup
`intProdIntSubgroup` ($\mathbb{Z}^2 \le \mathbb{Q}^2$) and Kari's 19-tile Wang subshift. -/
theorem admitsNonemptyStronglyAperiodicSFT_multiplicative_ratProdRat :
    AdmitsNonemptyStronglyAperiodicSFT (Multiplicative (ℚ × ℚ)) := by
  refine admitsNonemptyStronglyAperiodicSFT_of_fg_subgroup intProdIntSubgroup
    admitsNonemptyStronglyAperiodicSFT_intProdIntSubgroup fun q hq1 ↦ ?_
  exact ⟨q, self_mem_conjClass q, mem_rootSet_intProdIntSubgroup_diff_one hq1⟩

/-- Existence of a non-finitely generated group admitting a nonempty strongly aperiodic subshift of
finite type, witnessed unconditionally by `Multiplicative (ℚ × ℚ)`. -/
theorem exists_not_fg_admitsNonemptyStronglyAperiodicSFT :
    ∃ (G : Type) (_ : Group G), ¬ Group.FG G ∧ AdmitsNonemptyStronglyAperiodicSFT G :=
  ⟨Multiplicative (ℚ × ℚ), inferInstance, not_fg_multiplicative_ratProdRat,
    admitsNonemptyStronglyAperiodicSFT_multiplicative_ratProdRat⟩

end RationalPlaneExample

/-! ### 2. Example 6: Salo / Osin Non-SA Subgroup Example (Lines 333–337) -/

section SaloOsinExample

/-- The binary shift-of-finite-type `X ⊆ (G → Bool)` consisting of all configurations
`x : G → Bool` satisfying `x (g * t) ≠ x g` for every `g : G`. -/
@[expose] def alternatingStepSFT (G : Type*) [Group G] (t : G) : Set (G → Bool) :=
  {x : G → Bool | ∀ g : G, x (g * t) ≠ x g}

/-- Definitional expansion of `Papers.arxiv_2204_02447.alternatingStepSFT`. -/
theorem alternatingStepSFT_def (G : Type*) [Group G] (t : G) :
    alternatingStepSFT G t = {x : G → Bool | ∀ g : G, x (g * t) ≠ x g} := rfl

@[simp, grind =]
theorem mem_alternatingStepSFT_iff {G : Type*} [Group G] {t : G} {x : G → Bool} :
    x ∈ alternatingStepSFT G t ↔ ∀ g : G, x (g * t) ≠ x g := Iff.rfl

/-- `alternatingStepSFT G t` is a subshift of finite type presented on the window `{1, t}` by the
two alternating patterns `(1 ↦ a, t ↦ b)` and `(1 ↦ b, t ↦ a)`. -/
theorem isSFT_alternatingStepSFT (G : Type*) [Group G] (t : G) :
    IsSFT (alternatingStepSFT G t) := by
  classical
  let F : Finset G := {1, t}
  have h1F : (1 : G) ∈ F := by simp [F]
  have htF : t ∈ F := by simp [F]
  let L : Set (F → Bool) := {w | w ⟨t, htF⟩ ≠ w ⟨1, h1F⟩}
  refine ⟨F, L, ?_⟩
  ext x
  rw [mem_alternatingStepSFT_iff, mem_sftOfRules_iff_mul]
  constructor
  · intro hx g
    dsimp only [L]
    simpa using hx g
  · intro hx g
    have hg := hx g
    dsimp only [L] at hg
    simpa using hg

/-- The cyclic subgroup `Subgroup.zpowers t ≤ G` generated by `t : G`. -/
abbrev cyclicSubgroup {G : Type*} [Group G] (t : G) : Subgroup G :=
  Subgroup.zpowers t

/-- The alternating SFT restricted to the cyclic subgroup `⟨t⟩`: configurations on `⟨t⟩` that
alternate under right multiplication by `⟨t, mem_zpowers t⟩`. -/
@[expose] def cyclicAlternatingSFT {G : Type*} [Group G] (t : G) : Set (cyclicSubgroup t → Bool) :=
  alternatingStepSFT (cyclicSubgroup t) ⟨t, Subgroup.mem_zpowers t⟩

/-- Definitional expansion of `Papers.arxiv_2204_02447.cyclicAlternatingSFT`. -/
theorem cyclicAlternatingSFT_def {G : Type*} [Group G] (t : G) :
    cyclicAlternatingSFT t =
      alternatingStepSFT (cyclicSubgroup t) ⟨t, Subgroup.mem_zpowers t⟩ := rfl

/-- `cyclicAlternatingSFT t` is an SFT on `⟨t⟩`. -/
theorem isSFT_cyclicAlternatingSFT {G : Type*} [Group G] (t : G) :
    IsSFT (cyclicAlternatingSFT t) :=
  isSFT_alternatingStepSFT (cyclicSubgroup t) ⟨t, Subgroup.mem_zpowers t⟩

/-- When `t` has infinite order (`¬ IsOfFinOrder t`), the map `n ↦ t ^ n` is injective on `ℤ`. -/
private theorem zpow_injective_of_not_isOfFinOrder {G : Type*} [Group G] {t : G}
    (ht : ¬ IsOfFinOrder t) : Function.Injective (fun n : ℤ ↦ t ^ n) := by
  intro m₁ m₂ (heq : t ^ m₁ = t ^ m₂)
  by_contra hne
  have hdiff_ne : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hne
  have hzpow1 : t ^ (m₁ - m₂) = 1 := by
    rw [zpow_sub, heq, mul_inv_cancel]
  let k : ℕ := (m₁ - m₂).natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr hdiff_ne
  have hpow1 : t ^ k = 1 := by
    rcases Int.natAbs_eq (m₁ - m₂) with hpos | hneg
    · have hc : m₁ - m₂ = (k : ℤ) := hpos
      rw [← zpow_natCast, ← hc]
      exact hzpow1
    · have hc : m₁ - m₂ = -(k : ℤ) := hneg
      rw [hc, zpow_neg, zpow_natCast, inv_eq_one] at hzpow1
      exact hzpow1
  exact ht (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, hpow1⟩)

/-- For `h ∈ cyclicSubgroup t`, choose an integer exponent `zpowExp h : ℤ` with
`t ^ zpowExp h = h.1` (unique whenever `¬ IsOfFinOrder t`). -/
private noncomputable def zpowExp {G : Type*} [Group G] {t : G} (h : cyclicSubgroup t) : ℤ :=
  Classical.choose (Subgroup.mem_zpowers_iff.mp h.2)

private theorem zpowExp_spec {G : Type*} [Group G] {t : G} (h : cyclicSubgroup t) :
    t ^ zpowExp h = h.1 :=
  Classical.choose_spec (Subgroup.mem_zpowers_iff.mp h.2)

private theorem zpowExp_zpow {G : Type*} [Group G] {t : G} (ht : ¬ IsOfFinOrder t) (n : ℤ) :
    zpowExp (⟨t ^ n, Subgroup.zpow_mem_zpowers t n⟩ : cyclicSubgroup t) = n :=
  zpow_injective_of_not_isOfFinOrder ht (zpowExp_spec _)

/-- The subgroup generated by `{1, t}` coincides with `cyclicSubgroup t = Subgroup.zpowers t`. -/
theorem closure_pair_one_eq_cyclicSubgroup {G : Type*} [Group G] (t : G) :
    Subgroup.closure ({1, t} : Set G) = cyclicSubgroup t := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (rfl | hxt)
    · exact Subgroup.one_mem _
    · rw [Set.mem_singleton_iff.mp hxt]
      exact Subgroup.mem_zpowers t
  · rw [cyclicSubgroup, Subgroup.zpowers_le]
    exact Subgroup.subset_closure (by simp)

/-- When `t` has infinite order, `cyclicSubgroup t = ⟨t⟩` is canonically isomorphic to
`Multiplicative ℤ` via `n ↦ t ^ n`. -/
@[expose] noncomputable def multiplicativeIntEquivCyclicSubgroup {G : Type*} [Group G] {t : G}
    (ht : ¬ IsOfFinOrder t) : Multiplicative ℤ ≃* cyclicSubgroup t where
  toFun n := ⟨t ^ Multiplicative.toAdd n, Subgroup.zpow_mem_zpowers t _⟩
  invFun h := Multiplicative.ofAdd (Classical.choose (Subgroup.mem_zpowers_iff.mp h.2))
  left_inv n := by
    apply Multiplicative.toAdd.injective
    exact zpow_injective_of_not_isOfFinOrder ht
      (Classical.choose_spec (Subgroup.mem_zpowers_iff.mp
        (Subgroup.zpow_mem_zpowers t (Multiplicative.toAdd n))))
  right_inv h := Subtype.ext (Classical.choose_spec (Subgroup.mem_zpowers_iff.mp h.2))
  map_mul' n₁ n₂ := by
    apply Subtype.ext
    change t ^ (Multiplicative.toAdd n₁ + Multiplicative.toAdd n₂) =
      t ^ Multiplicative.toAdd n₁ * t ^ Multiplicative.toAdd n₂
    exact zpow_add t _ _

/-- Evaluation formula for `Papers.arxiv_2204_02447.multiplicativeIntEquivCyclicSubgroup`. -/
@[simp, grind =]
theorem multiplicativeIntEquivCyclicSubgroup_apply {G : Type*} [Group G] {t : G}
    (ht : ¬ IsOfFinOrder t) (n : Multiplicative ℤ) :
    (multiplicativeIntEquivCyclicSubgroup ht n).1 = t ^ Multiplicative.toAdd n := rfl

/-- Specification of the inverse of
`Papers.arxiv_2204_02447.multiplicativeIntEquivCyclicSubgroup`. -/
@[simp]
theorem zpow_multiplicativeIntEquivCyclicSubgroup_symm {G : Type*} [Group G] {t : G}
    (ht : ¬ IsOfFinOrder t) (h : cyclicSubgroup t) :
    t ^ Multiplicative.toAdd ((multiplicativeIntEquivCyclicSubgroup ht).symm h) = h.1 :=
  Classical.choose_spec (Subgroup.mem_zpowers_iff.mp h.2)

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- Exact classification of `cyclicAlternatingSFT t`: a configuration on `⟨t⟩` belongs to
`cyclicAlternatingSFT t` if and only if it takes the parity-alternating form
`t^n ↦ y(1) ⊕ (n mod 2 ≠ 0)` (yielding two configurations when `t` has infinite or even order,
and `∅` when `t` has odd finite order). -/
theorem mem_cyclicAlternatingSFT_iff {G : Type*} [Group G] {t : G}
    {y : cyclicSubgroup t → Bool} :
    y ∈ cyclicAlternatingSFT t ↔
      ∀ n : ℤ, y ⟨t ^ n, Subgroup.zpow_mem_zpowers t n⟩ = Bool.xor (y 1) (decide (n % 2 ≠ 0)) := by
  let tH : cyclicSubgroup t := ⟨t, Subgroup.mem_zpowers t⟩
  constructor
  · intro hy
    have hsucc : ∀ n : ℤ,
        y ⟨t ^ (n + 1), Subgroup.zpow_mem_zpowers t (n + 1)⟩ =
          !(y ⟨t ^ n, Subgroup.zpow_mem_zpowers t n⟩) := by
      intro n
      have hne := hy ⟨t ^ n, Subgroup.zpow_mem_zpowers t n⟩
      have hmul : (⟨t ^ n, Subgroup.zpow_mem_zpowers t n⟩ : cyclicSubgroup t) * tH =
          ⟨t ^ (n + 1), Subgroup.zpow_mem_zpowers t (n + 1)⟩ := by
        apply Subtype.ext
        change t ^ n * t = t ^ (n + 1)
        rw [zpow_add, zpow_one]
      rw [hmul] at hne
      exact bool_eq_not_of_ne hne
    have hnat : ∀ k : ℕ,
        y ⟨t ^ (k : ℤ), Subgroup.zpow_mem_zpowers t (k : ℤ)⟩ =
          Bool.xor (y 1) (decide ((k : ℤ) % 2 ≠ 0)) := by
      intro k
      induction k with
      | zero =>
        have h1 : (⟨t ^ ((0 : ℕ) : ℤ),
            Subgroup.zpow_mem_zpowers t ((0 : ℕ) : ℤ)⟩ : cyclicSubgroup t) = 1 := by
          apply Subtype.ext; simp
        rw [h1]
        simp
      | succ k ih =>
        have hcast : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by push_cast; rfl
        have hsub :
            (⟨t ^ (((k + 1 : ℕ) : ℤ)), Subgroup.zpow_mem_zpowers t _⟩ : cyclicSubgroup t) =
              ⟨t ^ ((k : ℤ) + 1), Subgroup.zpow_mem_zpowers t ((k : ℤ) + 1)⟩ := by
          apply Subtype.ext; simp [hcast]
        rw [hsub, hsucc (k : ℤ), ih, hcast]
        have hpar : (((k : ℤ) + 1) % 2 ≠ 0) ↔ ¬ ((k : ℤ) % 2 ≠ 0) := by omega
        cases y 1 <;> by_cases hk : (k : ℤ) % 2 ≠ 0 <;> simp [hpar, hk]
    have hneg : ∀ k : ℕ,
        y ⟨t ^ Int.negSucc k, Subgroup.zpow_mem_zpowers t (Int.negSucc k)⟩ =
          Bool.xor (y 1) (decide (Int.negSucc k % 2 ≠ 0)) := by
      intro k
      induction k with
      | zero =>
        have h0 := hsucc (-1)
        have h1 : (⟨t ^ ((-1 : ℤ) + 1), Subgroup.zpow_mem_zpowers t ((-1 : ℤ) + 1)⟩ :
            cyclicSubgroup t) = 1 := by
          apply Subtype.ext; simp
        rw [h1] at h0
        have hflip : y ⟨t ^ Int.negSucc 0, Subgroup.zpow_mem_zpowers t (Int.negSucc 0)⟩ =
            !(y 1) := by
          have heq : (⟨t ^ Int.negSucc 0, Subgroup.zpow_mem_zpowers t (Int.negSucc 0)⟩ :
              cyclicSubgroup t) = ⟨t ^ (-1 : ℤ), Subgroup.zpow_mem_zpowers t (-1)⟩ := rfl
          rw [heq]
          exact bool_eq_not_of_ne (fun h ↦ by rw [h] at h0; cases y 1 <;> simp at h0)
        rw [hflip]
        cases y 1 <;> decide
      | succ k ih =>
        have h0 := hsucc (Int.negSucc (k + 1))
        have hadd : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
        have heq_sub :
            (⟨t ^ (Int.negSucc (k + 1) + 1),
                Subgroup.zpow_mem_zpowers t (Int.negSucc (k + 1) + 1)⟩ : cyclicSubgroup t) =
              ⟨t ^ Int.negSucc k, Subgroup.zpow_mem_zpowers t (Int.negSucc k)⟩ := by
          apply Subtype.ext
          simp [hadd]
        rw [heq_sub, ih] at h0
        have hflip : y ⟨t ^ Int.negSucc (k + 1),
            Subgroup.zpow_mem_zpowers t (Int.negSucc (k + 1))⟩ =
            !(Bool.xor (y 1) (decide (Int.negSucc k % 2 ≠ 0))) :=
          bool_eq_not_of_ne (fun h ↦ by
            rw [h] at h0
            cases (Bool.xor (y 1) (decide (Int.negSucc k % 2 ≠ 0))) <;> simp at h0)
        rw [hflip]
        have hpar : (Int.negSucc (k + 1) % 2 ≠ 0) ↔ ¬ (Int.negSucc k % 2 ≠ 0) := by omega
        cases y 1 <;> by_cases hk : Int.negSucc k % 2 ≠ 0 <;> simp [hpar, hk]
    intro n
    cases n with
    | ofNat k =>
      simpa [Int.ofNat_eq_natCast] using hnat k
    | negSucc k =>
      exact hneg k
  · intro hy h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h.2
    have hh_eq : h = ⟨t ^ n, Subgroup.zpow_mem_zpowers t n⟩ := Subtype.ext hn.symm
    have hmul_eq : h * tH = ⟨t ^ (n + 1), Subgroup.zpow_mem_zpowers t (n + 1)⟩ := by
      apply Subtype.ext
      change h.1 * t = t ^ (n + 1)
      rw [← hn, zpow_add, zpow_one]
    rw [hmul_eq]
    conv_rhs => rw [hh_eq]
    rw [hy (n + 1), hy n]
    have hpar : ((n + 1) % 2 ≠ 0) ↔ ¬ (n % 2 ≠ 0) := by omega
    cases y 1 <;> by_cases hk : n % 2 ≠ 0 <;> simp [hpar, hk]

/-- `cyclicAlternatingSFT t` is nonempty whenever `t` has infinite order (`¬ IsOfFinOrder t`). -/
theorem nonempty_cyclicAlternatingSFT {G : Type*} [Group G] {t : G} (ht : ¬ IsOfFinOrder t) :
    (cyclicAlternatingSFT t).Nonempty := by
  let y₀ : cyclicSubgroup t → Bool := fun h ↦ decide (zpowExp h % 2 ≠ 0)
  refine ⟨y₀, mem_cyclicAlternatingSFT_iff.mpr fun n ↦ ?_⟩
  have h0 : zpowExp (1 : cyclicSubgroup t) = 0 := by
    have h1 : (1 : cyclicSubgroup t) = ⟨t ^ (0 : ℤ), Subgroup.zpow_mem_zpowers t 0⟩ := by
      apply Subtype.ext; simp
    rw [h1, zpowExp_zpow ht 0]
  have hy1 : y₀ 1 = false := by simp [y₀, h0]
  rw [hy1]
  simp [y₀, zpowExp_zpow ht n]

/-- Exact description of the free part of `cyclicAlternatingSFT t`: for infinite-order `t`,
`(Subtype.val : ⟨t⟩ → G) '' freePart (cyclicAlternatingSFT t)` equals the set of odd powers
`{g : G | ∃ n : ℤ, g = t ^ (2 * n + 1)}`. -/
theorem freePart_cyclicAlternatingSFT {G : Type*} [Group G] {t : G} (ht : ¬ IsOfFinOrder t) :
    (Subtype.val : cyclicSubgroup t → G) '' freePart (cyclicAlternatingSFT t) =
      {g : G | ∃ n : ℤ, g = t ^ (2 * n + 1)} := by
  ext g
  simp only [mem_image, mem_freePart_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hh_free, rfl⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h.2
    rcases nonempty_cyclicAlternatingSFT ht with ⟨y₀, hy₀⟩
    have hne_fix := hh_free y₀ hy₀
    have hy₀_char := mem_cyclicAlternatingSFT_iff.mp hy₀
    by_cases heven : m % 2 = 0
    · exfalso
      apply hne_fix
      funext s
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp s.2
      have hs_eq : s = ⟨t ^ k, Subgroup.zpow_mem_zpowers t k⟩ := Subtype.ext hk.symm
      have hinv_eq : h⁻¹ * s = ⟨t ^ (-m + k), Subgroup.zpow_mem_zpowers t (-m + k)⟩ := by
        apply Subtype.ext
        change h.1⁻¹ * s.1 = t ^ (-m + k)
        rw [← hm, ← hk, zpow_add, zpow_neg]
      rw [leftShift_apply, hinv_eq, hs_eq, hy₀_char (-m + k), hy₀_char k]
      have hpar : ((-m + k) % 2 ≠ 0) ↔ (k % 2 ≠ 0) := by omega
      by_cases hks : k % 2 ≠ 0 <;> simp [hpar, hks]
    · refine ⟨m / 2, ?_⟩
      have hodd : m = 2 * (m / 2) + 1 := by omega
      rw [← hodd]
      exact hm.symm
  · rintro ⟨n, rfl⟩
    let h : cyclicSubgroup t := ⟨t ^ (2 * n + 1), Subgroup.zpow_mem_zpowers t (2 * n + 1)⟩
    refine ⟨h, fun y hy hfix ↦ ?_, rfl⟩
    have hy_char := mem_cyclicAlternatingSFT_iff.mp hy
    have hpt : y (h⁻¹ * h) = y h := congrFun hfix h
    rw [inv_mul_cancel, hy_char (2 * n + 1)] at hpt
    have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
    have hdec : decide ((2 * n + 1) % 2 ≠ 0) = true := decide_eq_true hodd
    rw [hdec] at hpt
    cases y 1 <;> simp at hpt

/-- When `t` has infinite order, `cyclicAlternatingSFT t` is **not** strongly aperiodic (since
`t ^ 2 ≠ 1` fixes every configuration in `cyclicAlternatingSFT t`). -/
theorem not_isStronglyAperiodic_cyclicAlternatingSFT {G : Type*} [Group G] {t : G}
    (ht : ¬ IsOfFinOrder t) : ¬ IsStronglyAperiodic (cyclicAlternatingSFT t) := by
  intro hSA
  have hfree := (isStronglyAperiodic_iff_freePart_eq (nonempty_cyclicAlternatingSFT ht)).mp hSA
  let h₂ : cyclicSubgroup t := ⟨t ^ (2 : ℤ), Subgroup.zpow_mem_zpowers t 2⟩
  have hh₂_ne1 : h₂ ≠ 1 := by
    intro h1
    have hval : t ^ (2 : ℤ) = t ^ (0 : ℤ) := by simpa [h₂] using congrArg Subtype.val h1
    have h20 := zpow_injective_of_not_isOfFinOrder ht hval
    omega
  have hh₂_mem : h₂ ∈ freePart (cyclicAlternatingSFT t) := hfree ▸ ⟨mem_univ h₂, hh₂_ne1⟩
  have himg : h₂.1 ∈ (Subtype.val : cyclicSubgroup t → G) '' freePart (cyclicAlternatingSFT t) :=
    ⟨h₂, hh₂_mem, rfl⟩
  rw [freePart_cyclicAlternatingSFT ht] at himg
  rcases himg with ⟨n, hn⟩
  have heq := zpow_injective_of_not_isOfFinOrder ht (hn : t ^ (2 : ℤ) = t ^ (2 * n + 1))
  omega

/-- If `G` has exactly two conjugacy classes (`Group.HasTwoConjugacyClasses G`) and `t ∈ G` has
infinite order, then `alternatingStepSFT G t` is nonempty, an SFT, and strongly aperiodic. -/
theorem isStronglyAperiodic_alternatingStepSFT_of_twoConjugacyClasses {G : Type*} [Group G]
    (hG : Group.HasTwoConjugacyClasses G) {t : G} (ht : ¬ IsOfFinOrder t) :
    (alternatingStepSFT G t).Nonempty ∧ IsSFT (alternatingStepSFT G t) ∧
      IsStronglyAperiodic (alternatingStepSFT G t) := by
  classical
  let H := cyclicSubgroup t
  let tH : H := ⟨t, Subgroup.mem_zpowers t⟩
  let FH : Finset H := {1, tH}
  have h1FH : (1 : H) ∈ FH := by simp [FH]
  have htFH : tH ∈ FH := by simp [FH]
  let LH : Set (FH → Bool) := {w | w ⟨tH, htFH⟩ ≠ w ⟨1, h1FH⟩}
  have hY_eq : sftOfRules FH LH = cyclicAlternatingSFT t := by
    ext y
    rw [mem_sftOfRules_iff_mul, cyclicAlternatingSFT, mem_alternatingStepSFT_iff]
    constructor
    · intro hy h
      have hh := hy h
      dsimp only [LH] at hh
      simpa using hh
    · intro hy h
      dsimp only [LH]
      simpa using hy h
  have hX_eq : sftOfRules (embedWindow H FH) (embedLocalRules H FH LH) =
      alternatingStepSFT G t := by
    ext x
    rw [mem_sftOfRules_embedLocalRules_iff, mem_alternatingStepSFT_iff]
    constructor
    · intro hx g
      have hg := hx g⁻¹
      dsimp only [LH] at hg
      simpa [tH] using hg
    · intro hx g
      dsimp only [LH]
      simpa [tH] using hx g⁻¹
  have hYne : (sftOfRules FH LH).Nonempty := hY_eq.symm ▸ nonempty_cyclicAlternatingSFT ht
  have hXne : (sftOfRules (embedWindow H FH) (embedLocalRules H FH LH)).Nonempty :=
    (nonempty_sftOfRules_subgroup_iff H FH LH).mpr hYne
  refine ⟨hX_eq ▸ hXne, isSFT_alternatingStepSFT G t, ?_⟩
  rw [← hX_eq, isStronglyAperiodic_iff_freePart_eq hXne]
  refine Subset.antisymm (freePart_subset_compl_one hXne) ?_
  rintro g ⟨_, hg1⟩
  rw [mem_freePart_iff_conjClass_inter_rootSet_nonempty H FH LH hYne g, hY_eq,
    freePart_cyclicAlternatingSFT ht]
  have ht_ne1 : t ≠ 1 := by
    rintro rfl
    exact ht (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩)
  have ht_conj : t ∈ conjClass g := by
    rw [mem_conjClass_iff_isConj]
    exact hG.isConj hg1 ht_ne1
  have ht_root : t ∈ rootSet {u : G | ∃ n : ℤ, u = t ^ (2 * n + 1)} :=
    ⟨1, Nat.one_pos, ⟨0, by simp⟩⟩
  exact ⟨t, ht_conj, ht_root⟩

/-- Existence of a finitely generated group `G` with two conjugacy classes and an infinite-order
element `t ∈ G` (supplied via `Group.exists_twoGen_twoConjugacyClasses_infiniteOrder_elem`) such
that `X = alternatingStepSFT G t` is nonempty, an SFT, and **strongly aperiodic**, whereas the
restricted SFT `Y = cyclicAlternatingSFT t` on `⟨t⟩` with the same rule `{1, t}` is nonempty, an
SFT, and **not** strongly aperiodic. -/
theorem exists_salo_osin_nonSA_subgroup_example :
    ∃ (G : Type) (_ : Group G) (t : G),
      Group.IsGeneratedByAtMost G 2 ∧ Group.HasTwoConjugacyClasses G ∧ ¬ IsOfFinOrder t ∧
        (alternatingStepSFT G t).Nonempty ∧ IsSFT (alternatingStepSFT G t) ∧
          IsStronglyAperiodic (alternatingStepSFT G t) ∧
          (cyclicAlternatingSFT t).Nonempty ∧ IsSFT (cyclicAlternatingSFT t) ∧
          ¬ IsStronglyAperiodic (cyclicAlternatingSFT t) := by
  rcases Group.exists_twoGen_twoConjugacyClasses_infiniteOrder_elem with
    ⟨G, _, t, hgen, _, htwo, ht⟩
  rcases isStronglyAperiodic_alternatingStepSFT_of_twoConjugacyClasses htwo ht with
    ⟨hXne, hXSFT, hXSA⟩
  exact ⟨G, inferInstance, t, hgen, htwo, ht, hXne, hXSFT, hXSA,
    nonempty_cyclicAlternatingSFT ht, isSFT_cyclicAlternatingSFT t,
    not_isStronglyAperiodic_cyclicAlternatingSFT ht⟩

end SaloOsinExample

end Papers.arxiv_2204_02447
