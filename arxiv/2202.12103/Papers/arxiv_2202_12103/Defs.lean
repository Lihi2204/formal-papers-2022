module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Sam
Hopkins, "A note on Möbius functions of upho posets", arXiv:2202.12103,
https://arxiv.org/abs/2202.12103 (Electron. J. Combin., 2022, https://doi.org/10.37236/11084).
Original paper copyright (c) 2022 Sam Hopkins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Combinatorics.Enumerative.IsFiniteTypeGraded.Basic

/-!
# Finite-Type Graded Posets, Upho Posets, and Rank/Characteristic Generating Functions

This module provides the foundational order-theoretic and formal-power-series notions for Sam
Hopkins, *A note on Möbius functions of upho posets* (`arXiv:2202.12103`), isolated inside
`namespace Papers.arxiv_2202_12103` by transparently re-exporting the general textbook library
from `PaperLib.Combinatorics.Enumerative.IsFiniteTypeGraded.Basic`:

- Rank levels `rankLevel`, finite-type `ℕ`-graded posets `IsFiniteTypeGraded`, finite level sets
  `rankLevelFinset`, and noncomputable `LocallyFiniteOrder` / `LocallyFiniteOrderBot` constructors
  from finite-type gradings.
- Upper homogeneous (upho) posets `IsUpho`, existence and uniqueness of a bottom element,
  infinitude of nontrivial upho posets, grade-shift invariance along order isomorphisms, the
  inherited grading `iciGradeOrder` on principal order filters `Set.Ici p`, and the
  principal-filter level bijection and sum identities.
- Rank generating function `rankGenFun`, characteristic generating function `charGenFun`, and
  finite characteristic polynomial `charPoly`, together with coefficient evaluation, constant-term
  and unit criteria, ring-homomorphism functoriality, and order-isomorphism invariance.

## Main declarations

- `Papers.arxiv_2202_12103.rankLevel`, `Papers.arxiv_2202_12103.IsFiniteTypeGraded`,
  `Papers.arxiv_2202_12103.rankLevelFinset`,
  `Papers.arxiv_2202_12103.finite_Icc_of_isFiniteTypeGraded`,
  `Papers.arxiv_2202_12103.finite_Iic_of_isFiniteTypeGraded`,
  `Papers.arxiv_2202_12103.locallyFiniteOrderOfFiniteTypeGraded`,
  `Papers.arxiv_2202_12103.locallyFiniteOrderBotOfFiniteTypeGraded`,
  `Papers.arxiv_2202_12103.rankLevel_zero_eq_singleton_bot`,
  `Papers.arxiv_2202_12103.rankLevelFinset_zero_eq_singleton_bot`.
- `Papers.arxiv_2202_12103.IsUpho`, `Papers.arxiv_2202_12103.IsUpho.exists_isBot`,
  `Papers.arxiv_2202_12103.IsUpho.existsUnique_isBot`,
  `Papers.arxiv_2202_12103.IsUpho.infinite`, `Papers.arxiv_2202_12103.grade_map_add_eq`,
  `Papers.arxiv_2202_12103.grade_map_eq`, `Papers.arxiv_2202_12103.iciGradeOrder`,
  `Papers.arxiv_2202_12103.IsUpho.grade_orderIso_Ici`,
  `Papers.arxiv_2202_12103.IsUpho.grade_orderIso_Ici_symm`,
  `Papers.arxiv_2202_12103.IsUpho.card_filter_le_rankLevelFinset_eq`,
  `Papers.arxiv_2202_12103.IsUpho.sum_filter_le_rankLevelFinset_eq`.
- `Papers.arxiv_2202_12103.rankGenFun`, `Papers.arxiv_2202_12103.charGenFun`,
  `Papers.arxiv_2202_12103.charPoly`,
  `Papers.arxiv_2202_12103.toPowerSeries_charPoly_eq_charGenFun`,
  `Papers.arxiv_2202_12103.rankGenFun_eq_of_orderIso`,
  `Papers.arxiv_2202_12103.charGenFun_eq_of_orderIso`,
  `Papers.arxiv_2202_12103.charPoly_eq_of_orderIso`.

## Source correspondence

- `upho_moebius.tex`:
  - Finite-type `ℕ`-graded posets, rank function, rank generating function $F_P(x)$, characteristic
    generating function $\chi_P(x)$, and finite characteristic polynomial (ll. 65–70):
    `rankLevel`, `IsFiniteTypeGraded`, `rankLevelFinset`, `rankGenFun`, `charGenFun`, `charPoly`,
    `toPowerSeries_charPoly_eq_charGenFun`.
  - Upper homogeneous (upho) posets and remarks on minimum element and infinitude (l. 75):
    `IsUpho`, `IsUpho.exists_isBot`, `IsUpho.existsUnique_isBot`, `IsUpho.infinite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_12103

open Finset PowerSeries

/-! ### 1. Rank levels and finite-type `ℕ`-graded posets -/

section RankLevel

/-- The `i`-th rank level `{p : P | grade ℕ p = i}` of an `ℕ`-graded preorder `P`. -/
abbrev rankLevel (P : Type*) [Preorder P] [GradeOrder ℕ P] (i : ℕ) : Set P :=
  Order.rankLevel P i

/-- An `ℕ`-graded preorder `P` has *finite type* if every rank level `{p : P | grade ℕ p = i}`
is finite. -/
abbrev IsFiniteTypeGraded (P : Type*) [Preorder P] [GradeOrder ℕ P] : Prop :=
  Order.IsFiniteTypeGraded P

/-- The `i`-th rank level of a finite-type `ℕ`-graded preorder `P`, bundled as a `Finset P`. -/
noncomputable abbrev rankLevelFinset (P : Type*) [Preorder P] [GradeOrder ℕ P]
    [IsFiniteTypeGraded P] (i : ℕ) : Finset P :=
  Order.rankLevelFinset P i

variable {P : Type*} [Preorder P] [GradeOrder ℕ P]

/-- Every rank level of a finite-type `ℕ`-graded preorder is finite. -/
theorem IsFiniteTypeGraded.finite_rankLevel [IsFiniteTypeGraded P] (i : ℕ) :
    (rankLevel P i).Finite :=
  Order.IsFiniteTypeGraded.finite_rankLevel (P := P) i

/-- Definitional unfolding of `rankLevel`. -/
theorem rankLevel_def (i : ℕ) : rankLevel P i = {p : P | grade ℕ p = i} :=
  Order.rankLevel_def i

/-- Membership characterization for `rankLevel`. -/
theorem mem_rankLevel {i : ℕ} {p : P} : p ∈ rankLevel P i ↔ grade ℕ p = i :=
  Order.mem_rankLevel

/-- Characterization of `IsFiniteTypeGraded` by finiteness of all rank levels. -/
theorem isFiniteTypeGraded_iff :
    IsFiniteTypeGraded P ↔ ∀ i : ℕ, (rankLevel P i).Finite :=
  Order.isFiniteTypeGraded_iff

/-- Every finite `ℕ`-graded preorder has finite type. -/
theorem instIsFiniteTypeGradedOfFinite [Finite P] : IsFiniteTypeGraded P :=
  Order.instIsFiniteTypeGradedOfFinite

/-- `ℕ` under its standard grading `grade ℕ n = n` has finite type. -/
theorem instIsFiniteTypeGradedNat : IsFiniteTypeGraded ℕ :=
  Order.instIsFiniteTypeGradedNat

/-- Definitional unfolding of `rankLevelFinset`. -/
theorem rankLevelFinset_def [IsFiniteTypeGraded P] (i : ℕ) :
    rankLevelFinset P i = (Order.IsFiniteTypeGraded.finite_rankLevel (P := P) i).toFinset :=
  Order.rankLevelFinset_def i

/-- Membership characterization for `rankLevelFinset`. -/
theorem mem_rankLevelFinset [IsFiniteTypeGraded P] {i : ℕ} {p : P} :
    p ∈ rankLevelFinset P i ↔ grade ℕ p = i :=
  Order.mem_rankLevelFinset

/-- Coercion of `rankLevelFinset` to `Set P` recovers `rankLevel`. -/
theorem coe_rankLevelFinset [IsFiniteTypeGraded P] (i : ℕ) :
    (rankLevelFinset P i : Set P) = rankLevel P i :=
  Order.coe_rankLevelFinset i

end RankLevel

section FiniteIntervals

variable {P : Type*} [PartialOrder P] [GradeOrder ℕ P]

/-- Every closed interval `Set.Icc a b` in a finite-type `ℕ`-graded partial order is finite. -/
theorem finite_Icc_of_isFiniteTypeGraded [IsFiniteTypeGraded P] (a b : P) :
    (Set.Icc a b).Finite :=
  Order.finite_Icc_of_isFiniteTypeGraded a b

/-- Every principal order ideal `Set.Iic b` in a finite-type `ℕ`-graded partial order is finite. -/
theorem finite_Iic_of_isFiniteTypeGraded [IsFiniteTypeGraded P] (b : P) :
    (Set.Iic b).Finite :=
  Order.finite_Iic_of_isFiniteTypeGraded b

/-- Noncomputable `LocallyFiniteOrder` constructor for a finite-type `ℕ`-graded partial order. -/
noncomputable abbrev locallyFiniteOrderOfFiniteTypeGraded [IsFiniteTypeGraded P] :
    LocallyFiniteOrder P :=
  Order.locallyFiniteOrderOfFiniteTypeGraded

/-- Noncomputable `LocallyFiniteOrderBot` constructor for a finite-type `ℕ`-graded partial
order. -/
noncomputable abbrev locallyFiniteOrderBotOfFiniteTypeGraded [IsFiniteTypeGraded P] :
    LocallyFiniteOrderBot P :=
  Order.locallyFiniteOrderBotOfFiniteTypeGraded

end FiniteIntervals

section RankLevelZero

variable {P : Type*} [PartialOrder P] [OrderBot P] [GradeMinOrder ℕ P]

/-- In an `ℕ`-graded partial order with minimum `⊥` and `GradeMinOrder`, the rank-`0` level is the
singleton `{⊥}`. -/
theorem rankLevel_zero_eq_singleton_bot : rankLevel P 0 = {⊥} :=
  Order.rankLevel_zero_eq_singleton_bot

/-- In a finite-type `ℕ`-graded partial order with minimum `⊥` and `GradeMinOrder`, the rank-`0`
level finset is `{⊥}`. -/
theorem rankLevelFinset_zero_eq_singleton_bot [IsFiniteTypeGraded P] :
    rankLevelFinset P 0 = {⊥} :=
  Order.rankLevelFinset_zero_eq_singleton_bot

end RankLevelZero

/-! ### 2. Upper homogeneous (upho) posets and grade shifts -/

section Upho

/-- A preorder `P` is *upper homogeneous* (*upho*) if every principal order filter `Set.Ici p`
is order-isomorphic to `P`. -/
abbrev IsUpho (P : Type*) [Preorder P] : Prop :=
  Order.IsUpho P

/-- Every principal order filter `Set.Ici p` of an upho preorder is order-isomorphic to `P`. -/
theorem IsUpho.nonempty_orderIso_Ici {P : Type*} [Preorder P] [IsUpho P] (p : P) :
    Nonempty (Set.Ici p ≃o P) :=
  Order.IsUpho.nonempty_orderIso_Ici (P := P) p

/-- Characterization of `IsUpho` by existence of order isomorphisms `Set.Ici p ≃o P`. -/
theorem isUpho_iff {P : Type*} [Preorder P] :
    IsUpho P ↔ ∀ p : P, Nonempty (Set.Ici p ≃o P) :=
  Order.isUpho_iff

/-- Extract an order isomorphism `Set.Ici p ≃o P` from `IsUpho P`. -/
theorem IsUpho.exists_orderIso_Ici {P : Type*} [Preorder P] [IsUpho P] (p : P) :
    Nonempty (Set.Ici p ≃o P) :=
  Order.IsUpho.exists_orderIso_Ici p

/-- Every nonempty upho partial order has a minimum element. -/
theorem IsUpho.exists_isBot {P : Type*} [PartialOrder P] [Nonempty P] [IsUpho P] :
    ∃ b : P, IsBot b :=
  Order.IsUpho.exists_isBot

/-- Every nonempty upho partial order has a unique minimum element. -/
theorem IsUpho.existsUnique_isBot {P : Type*} [PartialOrder P] [Nonempty P] [IsUpho P] :
    ∃! b : P, IsBot b :=
  Order.IsUpho.existsUnique_isBot

/-- Every upho partial order with more than one element is infinite. -/
theorem IsUpho.infinite {P : Type*} [PartialOrder P] [Nontrivial P] [IsUpho P] :
    Infinite P :=
  Order.IsUpho.infinite

/-- `ℕ` is upper homogeneous via `q ↦ q - p` on `Set.Ici p`. -/
theorem instIsUphoNat : IsUpho ℕ :=
  Order.instIsUphoNat

end Upho

section GradeIso

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Every order isomorphism `e : P ≃o Q` between `ℕ`-graded partial orders preserves grade
differences on comparable pairs. -/
theorem grade_map_add_eq [GradeOrder ℕ P] [GradeOrder ℕ Q] (e : P ≃o Q)
    {x y : P} (hxy : x ≤ y) :
    grade ℕ (e y) + grade ℕ x = grade ℕ (e x) + grade ℕ y :=
  Order.grade_map_add_eq e hxy

/-- Every order isomorphism `e : P ≃o Q` between `ℕ`-graded partial orders with minimum elements
and `GradeMinOrder` preserves grades identically. -/
theorem grade_map_eq [OrderBot P] [OrderBot Q] [GradeMinOrder ℕ P] [GradeMinOrder ℕ Q]
    (e : P ≃o Q) (x : P) :
    grade ℕ (e x) = grade ℕ x :=
  Order.grade_map_eq e x

end GradeIso

section GradeShift

variable {P : Type*} [PartialOrder P]

/-- The inherited `ℕ`-grading on a principal order filter `Set.Ici p` of an `ℕ`-graded partial
order `P`, given by the ambient grade `q ↦ grade ℕ (q : P)`. -/
abbrev iciGradeOrder [GradeOrder ℕ P] (p : P) : GradeOrder ℕ (Set.Ici p) :=
  Order.gradeOrderIci p

/-- The `ℕ`-grade on `Set.Ici p` defined by `iciGradeOrder` equals the ambient grade in `P`. -/
theorem iciGradeOrder_grade [GradeOrder ℕ P] (p : P) (q : Set.Ici p) :
    @grade ℕ (Set.Ici p) _ _ (iciGradeOrder p) q = grade ℕ (q : P) :=
  Order.gradeOrderIci_grade p q

/-- Along any order isomorphism `e : Set.Ici p ≃o P` in a `GradeMinOrder ℕ P`, the ambient grade
of `q ∈ Set.Ici p` shifts by `grade ℕ p`. -/
theorem IsUpho.grade_orderIso_Ici [GradeMinOrder ℕ P] {p : P} (e : Set.Ici p ≃o P)
    (q : Set.Ici p) :
    grade ℕ (q : P) = grade ℕ p + grade ℕ (e q) :=
  Order.IsUpho.grade_orderIso_Ici e q

/-- Inverse form of the upho grade shift. -/
theorem IsUpho.grade_orderIso_Ici_symm [GradeMinOrder ℕ P] {p : P} (e : Set.Ici p ≃o P) (y : P) :
    grade ℕ (e.symm y : P) = grade ℕ p + grade ℕ y :=
  Order.IsUpho.grade_orderIso_Ici_symm e y

/-- Sum identity between elements above `p` at grade `grade ℕ p + k` and elements of grade `k`. -/
theorem IsUpho.sum_filter_le_rankLevelFinset_eq {M : Type*} [AddCommMonoid M]
    [DecidableLE P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] {p : P} (e : Set.Ici p ≃o P) (k : ℕ)
    (f : P → M) :
    ∑ q ∈ (rankLevelFinset P (grade ℕ p + k)).filter (p ≤ ·), f q =
      ∑ y ∈ rankLevelFinset P k, f (e.symm y : P) :=
  Order.IsUpho.sum_filter_le_rankLevelFinset_eq e k f

/-- Cardinality identity between elements above `p` at grade `grade ℕ p + k` and level `k`. -/
theorem IsUpho.card_filter_le_rankLevelFinset_eq [DecidableLE P] [GradeMinOrder ℕ P]
    [IsFiniteTypeGraded P] [IsUpho P] (p : P) (k : ℕ) :
    ((rankLevelFinset P (grade ℕ p + k)).filter (p ≤ ·)).card = (rankLevelFinset P k).card :=
  Order.IsUpho.card_filter_le_rankLevelFinset_eq p k

end GradeShift

/-! ### 3. Rank generating function, characteristic generating function, and polynomial -/

section RankGenFun

variable {R S P : Type*}

/-- The rank generating function $F_P(x) = \sum_{i \ge 0} \#P_i \, x^i \in R⟦X⟧$ of a finite-type
`ℕ`-graded preorder `P`. -/
noncomputable abbrev rankGenFun (R : Type*) [Semiring R] (P : Type*) [Preorder P] [GradeOrder ℕ P]
    [IsFiniteTypeGraded P] : R⟦X⟧ :=
  Order.rankGenFun R P

/-- Definitional unfolding of `rankGenFun`. -/
theorem rankGenFun_def [Semiring R] [Preorder P] [GradeOrder ℕ P] [IsFiniteTypeGraded P] :
    rankGenFun R P = PowerSeries.mk fun i ↦ ((rankLevelFinset P i).card : R) :=
  Order.rankGenFun_def

/-- Coefficient evaluation of `rankGenFun`. -/
theorem coeff_rankGenFun [Semiring R] [Preorder P] [GradeOrder ℕ P] [IsFiniteTypeGraded P]
    (i : ℕ) :
    PowerSeries.coeff i (rankGenFun R P) = ((rankLevelFinset P i).card : R) :=
  Order.coeff_rankGenFun i

/-- Constant coefficient of `rankGenFun`. -/
theorem constantCoeff_rankGenFun [Semiring R] [Preorder P] [GradeOrder ℕ P]
    [IsFiniteTypeGraded P] :
    PowerSeries.constantCoeff (rankGenFun R P) = ((rankLevelFinset P 0).card : R) :=
  Order.constantCoeff_rankGenFun

/-- Constant term of `rankGenFun R P` is `1` when `P` has `OrderBot` and `GradeMinOrder`. -/
theorem constantCoeff_rankGenFun_eq_one [Semiring R] [PartialOrder P] [OrderBot P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] :
    PowerSeries.constantCoeff (rankGenFun R P) = 1 :=
  Order.constantCoeff_rankGenFun_eq_one

/-- `rankGenFun R P` is a unit in `R⟦X⟧` when `P` has `OrderBot` and `GradeMinOrder`. -/
theorem isUnit_rankGenFun [Ring R] [PartialOrder P] [OrderBot P] [GradeMinOrder ℕ P]
    [IsFiniteTypeGraded P] :
    IsUnit (rankGenFun R P) :=
  Order.isUnit_rankGenFun

/-- Ring-homomorphism functoriality of `rankGenFun`. -/
theorem map_rankGenFun [Semiring R] [Semiring S] [Preorder P] [GradeOrder ℕ P]
    [IsFiniteTypeGraded P] (f : R →+* S) :
    PowerSeries.map f (rankGenFun R P) = rankGenFun S P :=
  Order.map_rankGenFun f

end RankGenFun

section CharGenFun

variable {R S P : Type*}

/-- The characteristic generating function
$\chi_P(x) = \sum_{i \ge 0} \bigl(\sum_{p \in P_i} \mu(\hat{0}, p)\bigr) x^i \in R⟦X⟧$
of a locally finite, finite-type `ℕ`-graded partial order `P` with minimum element `⊥`. -/
noncomputable abbrev charGenFun (R : Type*) [Ring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [LocallyFiniteOrder P] [GradeOrder ℕ P] [IsFiniteTypeGraded P] : R⟦X⟧ :=
  Order.charGenFun R P

/-- Definitional unfolding of `charGenFun`. -/
theorem charGenFun_def [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeOrder ℕ P] [IsFiniteTypeGraded P] :
    charGenFun R P =
      PowerSeries.mk fun i ↦
        ∑ p ∈ rankLevelFinset P i,
          @IncidenceAlgebra.mu R P _ _ _ _ (Classical.decEq P) (⊥ : P) p :=
  Order.charGenFun_def

/-- Coefficient evaluation of `charGenFun R P` for any `[DecidableEq P]` instance. -/
theorem coeff_charGenFun [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [DecidableEq P] [GradeOrder ℕ P] [IsFiniteTypeGraded P] (i : ℕ) :
    PowerSeries.coeff i (charGenFun R P) =
      ∑ p ∈ rankLevelFinset P i, IncidenceAlgebra.mu R (⊥ : P) p :=
  Order.coeff_charGenFun i

/-- Constant term of `charGenFun R P` is `1` when `P` has `GradeMinOrder`. -/
theorem constantCoeff_charGenFun_eq_one [Ring R] [PartialOrder P] [OrderBot P]
    [LocallyFiniteOrder P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] :
    PowerSeries.constantCoeff (charGenFun R P) = 1 :=
  Order.constantCoeff_charGenFun_eq_one

/-- `charGenFun R P` is a unit in `R⟦X⟧` when `P` has `GradeMinOrder`. -/
theorem isUnit_charGenFun [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] :
    IsUnit (charGenFun R P) :=
  Order.isUnit_charGenFun

/-- Ring-homomorphism functoriality of `charGenFun`. -/
theorem map_charGenFun [Ring R] [Ring S] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeOrder ℕ P] [IsFiniteTypeGraded P] (f : R →+* S) :
    PowerSeries.map f (charGenFun R P) = charGenFun S P :=
  Order.map_charGenFun f

end CharGenFun

section CharPoly

variable {R P : Type*}

/-- The characteristic polynomial $\chi_P(x) = \sum_{p \in P} \mu(\hat{0}, p) x^{\rho(p)} \in R[X]$
of a finite locally finite `ℕ`-graded partial order `P` with minimum element `⊥`. -/
noncomputable abbrev charPoly (R : Type*) [Ring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [LocallyFiniteOrder P] [Fintype P] [GradeOrder ℕ P] : Polynomial R :=
  Order.gradedCharPoly R P

/-- Definitional unfolding of `charPoly`. -/
theorem charPoly_def [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] [Fintype P]
    [GradeOrder ℕ P] :
    charPoly R P =
      ∑ p : P,
        Polynomial.C (@IncidenceAlgebra.mu R P _ _ _ _ (Classical.decEq P) (⊥ : P) p) *
          Polynomial.X ^ (grade ℕ p) :=
  Order.gradedCharPoly_def

/-- Coefficient evaluation of `charPoly R P`. -/
theorem coeff_charPoly [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] [Fintype P]
    [DecidableEq P] [GradeOrder ℕ P] (i : ℕ) :
    (charPoly R P).coeff i =
      ∑ p ∈ rankLevelFinset P i, IncidenceAlgebra.mu R (⊥ : P) p :=
  Order.coeff_gradedCharPoly i

/-- Viewing the characteristic polynomial `charPoly R P` as a formal power series recovers
`charGenFun R P`. -/
theorem toPowerSeries_charPoly_eq_charGenFun [Ring R] [PartialOrder P] [OrderBot P]
    [LocallyFiniteOrder P] [Fintype P] [GradeOrder ℕ P] :
    (charPoly R P : R⟦X⟧) = charGenFun R P :=
  Order.toPowerSeries_gradedCharPoly_eq_charGenFun

end CharPoly

section GenFunIso

variable {R P Q : Type*}

/-- Order-isomorphism invariance of `rankGenFun`. -/
theorem rankGenFun_eq_of_orderIso [Semiring R] [PartialOrder P] [OrderBot P] [GradeMinOrder ℕ P]
    [IsFiniteTypeGraded P] [PartialOrder Q] [OrderBot Q] [GradeMinOrder ℕ Q]
    [IsFiniteTypeGraded Q] (e : P ≃o Q) :
    rankGenFun R P = rankGenFun R Q :=
  Order.rankGenFun_eq_of_orderIso e

/-- Order-isomorphism invariance of `charGenFun`. -/
theorem charGenFun_eq_of_orderIso [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] [PartialOrder Q] [OrderBot Q]
    [LocallyFiniteOrder Q] [GradeMinOrder ℕ Q] [IsFiniteTypeGraded Q] (e : P ≃o Q) :
    charGenFun R P = charGenFun R Q :=
  Order.charGenFun_eq_of_orderIso e

/-- Order-isomorphism invariance of `charPoly`. -/
theorem charPoly_eq_of_orderIso [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [Fintype P] [GradeMinOrder ℕ P] [PartialOrder Q] [OrderBot Q] [LocallyFiniteOrder Q]
    [Fintype Q] [GradeMinOrder ℕ Q] (e : P ≃o Q) :
    charPoly R P = charPoly R Q :=
  Order.gradedCharPoly_eq_of_orderIso e

end GenFunIso

end Papers.arxiv_2202_12103
