module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Sam
Hopkins, "A note on Möbius functions of upho posets", arXiv:2202.12103,
https://arxiv.org/abs/2202.12103 (Electron. J. Combin., 2022, https://doi.org/10.37236/11084).
Original paper copyright (c) 2022 Sam Hopkins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2202_12103.Defs
public import Papers.arxiv_2202_12103.MeetSemilattice
public import Papers.arxiv_2202_12103.Product

import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Abel
import Papers.arxiv_2202_12103.MainTheorem

/-!
# Grid, Infinite Rooted Tree, Claw, and Generalized Bowtie Upho Posets

This module formalizes the grid, infinite rooted $n$-ary tree, claw, and generalized bowtie
examples and their lattice/meet-semilattice classifications from Sam Hopkins, *A note on Möbius
functions of upho posets* (`arXiv:2202.12103`), isolated inside
`namespace Papers.arxiv_2202_12103` and proved under standard Lean axioms:

- **Grid $\mathbb{N}^n$ and Boolean lattice (`Fin n → ℕ`, `Finset (Fin n)`)**: generating
  functions $F_{\mathbb{N}}(x) = (1 - x)^{-1}$ and $\chi_{\mathbb{N}}(x) = 1 - x$, grid
  generating functions $F_{\mathbb{N}^n}(x) = (1 - x)^{-n}$ and
  $\chi_{\mathbb{N}^n}(x) = (1 - x)^n$, explicit identification of
  `atomJoinSubposet (Fin n → ℕ)` with `{0, 1}`-vectors, order isomorphism
  `finsetFinOrderIsoAtomJoinGrid : Finset (Fin n) ≃o ↥(atomJoinSubposet (Fin n → ℕ))`, and
  characteristic polynomial `charPoly R (Finset (Fin n)) = (1 - Polynomial.X) ^ n`.
- **Infinite rooted $n$-ary tree and claw poset (`NAryTreePoset n`, `ClawPoset n`)**: prefix
  order on finite words over `Fin n`, grading by word length with `#P_i = n ^ i`, upper
  homogeneity via prefix dropping, meet-semilattice structure via longest common prefix and
  absence of upper bounds for distinct atoms when `2 ≤ n`, generating functions
  $F_P(x) = (1 - n x)^{-1}$ and $\chi_P(x) = 1 - n x$, order isomorphism
  `clawPosetOrderIsoAtomJoinTree : ClawPoset n ≃o ↥(atomJoinSubposet (NAryTreePoset n))`, and
  `charPoly R (ClawPoset n) = 1 - (n : R) • Polynomial.X`.
- **Generalized bowtie poset (`BowtiePoset n`)**: graded poset with `#P_0 = 1`, `#P_i = n` for
  `i ≥ 1`, and all cover relations between adjacent ranks, upper homogeneity, failure of the
  meet-semilattice property for `2 ≤ n` (including the classical `n = 2` bowtie poset), and
  rational generating functions $F_P(x) = (1 + (n - 1) x) / (1 - x)$ and
  $\chi_P(x) = (1 - x) / (1 + (n - 1) x)$ for `1 ≤ n`.

## Main declarations

- `Papers.arxiv_2202_12103.rankGenFun_nat_mul_one_sub_X`,
  `Papers.arxiv_2202_12103.rankGenFun_nat_eq_invOfUnit`,
  `Papers.arxiv_2202_12103.charGenFun_nat`,
  `Papers.arxiv_2202_12103.rankGenFun_grid_mul_one_sub_X_pow`,
  `Papers.arxiv_2202_12103.rankGenFun_grid_eq_invOfUnit`,
  `Papers.arxiv_2202_12103.rankGenFun_grid_eq_inv`,
  `Papers.arxiv_2202_12103.charGenFun_grid`,
  `Papers.arxiv_2202_12103.atomJoinSubposet_grid_eq`,
  `Papers.arxiv_2202_12103.finsetFinOrderIsoAtomJoinGrid`,
  `Papers.arxiv_2202_12103.charPoly_finset_fin`,
  `Papers.arxiv_2202_12103.toPowerSeries_charPoly_finset_fin_eq_charGenFun_grid`.
- `Papers.arxiv_2202_12103.NAryTreePoset`,
  `Papers.arxiv_2202_12103.instIsUphoNAryTreePoset`,
  `Papers.arxiv_2202_12103.instSemilatticeInfNAryTreePoset`,
  `Papers.arxiv_2202_12103.not_exists_isLUB_atoms_nAryTreePoset`,
  `Papers.arxiv_2202_12103.rankGenFun_nAryTreePoset_mul_one_sub`,
  `Papers.arxiv_2202_12103.rankGenFun_nAryTreePoset_eq_invOfUnit`,
  `Papers.arxiv_2202_12103.rankGenFun_nAryTreePoset_eq_inv`,
  `Papers.arxiv_2202_12103.charGenFun_nAryTreePoset`,
  `Papers.arxiv_2202_12103.ClawPoset`,
  `Papers.arxiv_2202_12103.clawPosetOrderIsoAtomJoinTree`,
  `Papers.arxiv_2202_12103.charPoly_clawPoset`,
  `Papers.arxiv_2202_12103.toPowerSeries_charPoly_clawPoset_eq_charGenFun_nAryTreePoset`.
- `Papers.arxiv_2202_12103.BowtiePoset`,
  `Papers.arxiv_2202_12103.instIsUphoBowtiePoset`,
  `Papers.arxiv_2202_12103.not_exists_isGLB_bowtiePoset`,
  `Papers.arxiv_2202_12103.not_exists_isGLB_bowtiePoset_two`,
  `Papers.arxiv_2202_12103.rankGenFun_bowtiePoset_mul_one_sub_X`,
  `Papers.arxiv_2202_12103.rankGenFun_bowtiePoset_eq_mul_invOfUnit`,
  `Papers.arxiv_2202_12103.rankGenFun_bowtiePoset_eq_mul_inv`,
  `Papers.arxiv_2202_12103.charGenFun_bowtiePoset_mul_one_add`,
  `Papers.arxiv_2202_12103.charGenFun_bowtiePoset_eq_mul_invOfUnit`,
  `Papers.arxiv_2202_12103.charGenFun_bowtiePoset_eq_mul_inv`.

## Source correspondence

- `upho_moebius.tex`:
  - Example 1 (, ll. 83–85, l. 103, and Remark 3 , l. 137):
    `rankGenFun_grid_mul_one_sub_X_pow`, `rankGenFun_grid_eq_invOfUnit`,
    `rankGenFun_grid_eq_inv`, `charGenFun_grid`, `atomJoinSubposet_grid_eq`,
    `finsetFinOrderIsoAtomJoinGrid`, `charPoly_finset_fin`,
    `toPowerSeries_charPoly_finset_fin_eq_charGenFun_grid`.
  - Example 4 (, ll. 95–97 and l. 103):
    `NAryTreePoset`, `instIsUphoNAryTreePoset`, `instSemilatticeInfNAryTreePoset`,
    `not_exists_isLUB_atoms_nAryTreePoset`, `rankGenFun_nAryTreePoset_mul_one_sub`,
    `rankGenFun_nAryTreePoset_eq_invOfUnit`, `rankGenFun_nAryTreePoset_eq_inv`,
    `charGenFun_nAryTreePoset`, `ClawPoset`, `clawPosetOrderIsoAtomJoinTree`,
    `charPoly_clawPoset`, `toPowerSeries_charPoly_clawPoset_eq_charGenFun_nAryTreePoset`.
  - Example 5 (, ll. 99–101 and l. 103):
    `BowtiePoset`, `instIsUphoBowtiePoset`, `not_exists_isGLB_bowtiePoset`,
    `not_exists_isGLB_bowtiePoset_two`, `rankGenFun_bowtiePoset_mul_one_sub_X`,
    `rankGenFun_bowtiePoset_eq_mul_invOfUnit`, `rankGenFun_bowtiePoset_eq_mul_inv`,
    `charGenFun_bowtiePoset_mul_one_add`, `charGenFun_bowtiePoset_eq_mul_invOfUnit`,
    `charGenFun_bowtiePoset_eq_mul_inv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_12103

open Finset PowerSeries

/-! ### 0. Internal power-series unit helpers -/

section PowerSeriesHelpers

private lemma eq_invOfUnit_of_mul_eq_one {R : Type*} [Ring R] {φ ψ : R⟦X⟧}
    (hconst : PowerSeries.constantCoeff ψ = 1) (hmul : φ * ψ = 1) :
    φ = PowerSeries.invOfUnit ψ 1 :=
  calc
    φ = φ * (ψ * PowerSeries.invOfUnit ψ 1) := by
      rw [PowerSeries.mul_invOfUnit ψ 1 hconst, mul_one]
    _ = (φ * ψ) * PowerSeries.invOfUnit ψ 1 := (mul_assoc _ _ _).symm
    _ = PowerSeries.invOfUnit ψ 1 := by rw [hmul, one_mul]

private lemma symm_mul_eq_one_of_constantCoeff_eq_one {R : Type*} [Ring R] {φ ψ : R⟦X⟧}
    (hconst : PowerSeries.constantCoeff ψ = 1) (hmul : φ * ψ = 1) :
    ψ * φ = 1 := by
  rw [eq_invOfUnit_of_mul_eq_one hconst hmul, PowerSeries.mul_invOfUnit ψ 1 hconst]

private lemma charGenFun_eq_of_rankGenFun_mul_eq_one {R P : Type*} [Ring R] [PartialOrder P]
    [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] [IsUpho P]
    {ψ : R⟦X⟧} (hmul : rankGenFun R P * ψ = 1) :
    charGenFun R P = ψ :=
  calc
    charGenFun R P = charGenFun R P * (rankGenFun R P * ψ) := by rw [hmul, mul_one]
    _ = (charGenFun R P * rankGenFun R P) * ψ := (mul_assoc _ _ _).symm
    _ = ψ := by rw [charGenFun_mul_rankGenFun, one_mul]

private lemma constantCoeff_one_sub_smul_X {R : Type*} [Ring R] (r : R) :
    PowerSeries.constantCoeff (1 - r • (PowerSeries.X : R⟦X⟧)) = 1 := by
  simp

private lemma constantCoeff_one_sub_X_pow {R : Type*} [Ring R] (n : ℕ) :
    PowerSeries.constantCoeff ((1 - (PowerSeries.X : R⟦X⟧)) ^ n) = 1 := by
  simp

private lemma constantCoeff_one_add_smul_X {R : Type*} [Ring R] (r : R) :
    PowerSeries.constantCoeff (1 + r • (PowerSeries.X : R⟦X⟧)) = 1 := by
  simp

end PowerSeriesHelpers

/-! ### 1. Base case `ℕ`, the grid `Fin n → ℕ`, and the Boolean lattice `Finset (Fin n)` -/

section GridAndBoolean

/-- Each rank level of `ℕ` under its standard grading has cardinality `1`. -/
@[scoped simp]
theorem card_rankLevelFinset_nat (i : ℕ) : (rankLevelFinset ℕ i).card = 1 :=
  Order.card_rankLevelFinset_nat i

/-- Every coefficient of `rankGenFun R ℕ` equals `1`. -/
theorem coeff_rankGenFun_nat (R : Type*) [Semiring R] (i : ℕ) :
    PowerSeries.coeff i (rankGenFun R ℕ) = 1 := by
  rw [coeff_rankGenFun, card_rankLevelFinset_nat, Nat.cast_one]

/-- Right-inverse identity `rankGenFun R ℕ * (1 - X) = 1` in `R⟦X⟧`. -/
theorem rankGenFun_nat_mul_one_sub_X (R : Type*) [Ring R] :
    rankGenFun R ℕ * (1 - PowerSeries.X) = 1 := by
  ext i
  cases i with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  | succ i =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X, coeff_rankGenFun_nat,
      coeff_rankGenFun_nat, sub_self, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero i))]

/-- Left-inverse identity `(1 - X) * rankGenFun R ℕ = 1` in `R⟦X⟧`. -/
theorem one_sub_X_mul_rankGenFun_nat (R : Type*) [Ring R] :
    (1 - PowerSeries.X) * rankGenFun R ℕ = 1 :=
  symm_mul_eq_one_of_constantCoeff_eq_one (by simp) (rankGenFun_nat_mul_one_sub_X R)

/-- Over any ring `R`, `rankGenFun R ℕ` is the unit inverse of `1 - X` in `R⟦X⟧`. -/
theorem rankGenFun_nat_eq_invOfUnit (R : Type*) [Ring R] :
    rankGenFun R ℕ = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 :=
  eq_invOfUnit_of_mul_eq_one (by simp) (rankGenFun_nat_mul_one_sub_X R)

/-- Over any field `K`, `rankGenFun K ℕ = (1 - X)⁻¹` in `K⟦X⟧`. -/
theorem rankGenFun_nat_eq_inv (K : Type*) [Field K] :
    rankGenFun K ℕ = (1 - PowerSeries.X)⁻¹ := by
  rw [rankGenFun_nat_eq_invOfUnit, PowerSeries.invOfUnit_eq' _ 1 (by simp)]

/-- The characteristic generating function of `ℕ` is `1 - X`. -/
@[scoped simp]
theorem charGenFun_nat (R : Type*) [Ring R] :
    charGenFun R ℕ = 1 - PowerSeries.X :=
  charGenFun_eq_of_rankGenFun_mul_eq_one (rankGenFun_nat_mul_one_sub_X R)

/-- The characteristic generating function of the grid `Fin n → ℕ` is `(1 - X) ^ n`. -/
theorem charGenFun_grid (R : Type*) [Ring R] (n : ℕ) :
    charGenFun R (Fin n → ℕ) = (1 - PowerSeries.X) ^ n := by
  rw [charGenFun_pi, charGenFun_nat]

/-- Right-inverse identity `rankGenFun R (Fin n → ℕ) * (1 - X) ^ n = 1` for the grid `Fin n → ℕ`. -/
theorem rankGenFun_grid_mul_one_sub_X_pow (R : Type*) [Ring R] (n : ℕ) :
    rankGenFun R (Fin n → ℕ) * (1 - PowerSeries.X) ^ n = 1 := by
  rw [← charGenFun_grid]
  exact rankGenFun_mul_charGenFun R

/-- Left-inverse identity `(1 - X) ^ n * rankGenFun R (Fin n → ℕ) = 1` for the grid `Fin n → ℕ`. -/
theorem one_sub_X_pow_mul_rankGenFun_grid (R : Type*) [Ring R] (n : ℕ) :
    (1 - PowerSeries.X) ^ n * rankGenFun R (Fin n → ℕ) = 1 := by
  rw [← charGenFun_grid]
  exact charGenFun_mul_rankGenFun R

/-- Over any ring `R`, `rankGenFun R (Fin n → ℕ)` is the unit inverse of `(1 - X) ^ n` in
`R⟦X⟧`. -/
theorem rankGenFun_grid_eq_invOfUnit (R : Type*) [Ring R] (n : ℕ) :
    rankGenFun R (Fin n → ℕ) = PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ n) 1 :=
  eq_invOfUnit_of_mul_eq_one (constantCoeff_one_sub_X_pow n)
    (rankGenFun_grid_mul_one_sub_X_pow R n)

/-- Over any field `K`, `rankGenFun K (Fin n → ℕ) = ((1 - X) ^ n)⁻¹` in `K⟦X⟧`. -/
theorem rankGenFun_grid_eq_inv (K : Type*) [Field K] (n : ℕ) :
    rankGenFun K (Fin n → ℕ) = ((1 - PowerSeries.X) ^ n)⁻¹ := by
  rw [rankGenFun_grid_eq_invOfUnit,
    PowerSeries.invOfUnit_eq' _ 1 (constantCoeff_one_sub_X_pow n)]

/-- Atoms of the grid `Fin n → ℕ` are precisely the standard basis vectors `Pi.single i 1`. -/
theorem isAtom_grid_iff {n : ℕ} {a : Fin n → ℕ} :
    IsAtom a ↔ ∃ i : Fin n, a = Pi.single i 1 := by
  constructor
  · intro ha
    have hex : ∃ i : Fin n, a i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha.ne_bot (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hle : Pi.single i 1 ≤ a := by
      intro j
      by_cases hji : j = i
      · subst j
        rw [Pi.single_eq_same]
        exact Nat.pos_of_ne_zero hi
      · rw [Pi.single_eq_of_ne hji]
        exact Nat.zero_le _
    have hne : (Pi.single i 1 : Fin n → ℕ) ≠ ⊥ := by
      intro hbot
      have h10 : (Pi.single i 1 : Fin n → ℕ) i = 0 := congrFun hbot i
      rw [Pi.single_eq_same] at h10
      exact one_ne_zero h10
    rcases ha.le_iff.mp hle with hbot | heq
    · exact (hne hbot).elim
    · exact ⟨i, heq.symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨?_, fun b hba ↦ ?_⟩
    · intro hbot
      have h10 : (Pi.single i 1 : Fin n → ℕ) i = 0 := congrFun hbot i
      rw [Pi.single_eq_same] at h10
      exact one_ne_zero h10
    · ext j
      change b j = 0
      have hle : b j ≤ (Pi.single i 1 : Fin n → ℕ) j := hba.le j
      by_cases hji : j = i
      · subst j
        rw [Pi.single_eq_same] at hle
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · exact h0
        · exfalso
          apply hba.ne
          ext k
          by_cases hki : k = i
          · subst k
            rw [Pi.single_eq_same]
            exact h1
          · have hlek : b k ≤ (Pi.single i 1 : Fin n → ℕ) k := hba.le k
            rw [Pi.single_eq_of_ne hki] at hlek ⊢
            omega
      · rw [Pi.single_eq_of_ne hji] at hle
        omega

/-- Membership in `atomJoinSubposet (Fin n → ℕ)` holds if and only if all coordinates are at most
`1`. -/
theorem mem_atomJoinSubposet_grid_iff {n : ℕ} {f : Fin n → ℕ} :
    f ∈ atomJoinSubposet (Fin n → ℕ) ↔ ∀ i : Fin n, f i ≤ 1 := by
  constructor
  · intro hf i
    obtain ⟨S, hS, u, hu, hfu⟩ := mem_atomJoinSubposet.mp hf
    have hub : (fun _ : Fin n ↦ (1 : ℕ)) ∈ upperBounds (S : Set (Fin n → ℕ)) := by
      intro a ha j
      obtain ⟨k, rfl⟩ := isAtom_grid_iff.mp (hS a ha)
      by_cases hjk : j = k
      · subst j; simp
      · simp [hjk]
    exact (hfu i).trans (hu.2 hub i)
  · intro hf
    let T : Finset (Fin n) := Finset.univ.filter fun i ↦ f i = 1
    let S : Finset (Fin n → ℕ) := T.image fun i ↦ Pi.single i 1
    let u : Fin n → ℕ := fun i ↦ if i ∈ T then 1 else 0
    refine mem_atomJoinSubposet.mpr ⟨S, ?_, u, ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact isAtom_grid_iff.mpr ⟨i, rfl⟩
    · intro a ha j
      obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp ha
      by_cases hji : j = i
      · subst j; simp [u, hiT]
      · simp [u, hji]
    · intro g hg j
      by_cases hjT : j ∈ T
      · have hmem : (Pi.single j 1 : Fin n → ℕ) ∈ (S : Set (Fin n → ℕ)) :=
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hjT, rfl⟩)
        simpa [u, hjT] using hg hmem j
      · simp [u, hjT]
    · intro i
      have hfi := hf i
      by_cases h1 : f i = 1
      · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        simp [u, hiT, h1]
      · simp [u]
        omega

/-- The atom-join subposet of the grid `Fin n → ℕ` is the set of `{0, 1}`-valued functions. -/
theorem atomJoinSubposet_grid_eq (n : ℕ) :
    atomJoinSubposet (Fin n → ℕ) = {f : Fin n → ℕ | ∀ i : Fin n, f i ≤ 1} := by
  ext f
  exact mem_atomJoinSubposet_grid_iff

/-- Explicit order isomorphism between the rank-`n` Boolean lattice `Finset (Fin n)` and the
atom-join subposet `↥(atomJoinSubposet (Fin n → ℕ))` of the grid, sending `S` to its `{0, 1}`
indicator vector. -/
def finsetFinOrderIsoAtomJoinGrid (n : ℕ) :
    Finset (Fin n) ≃o ↥(atomJoinSubposet (Fin n → ℕ)) where
  toFun S :=
    ⟨fun i ↦ if i ∈ S then 1 else 0,
      mem_atomJoinSubposet_grid_iff.mpr fun i ↦ by split_ifs <;> omega⟩
  invFun f := Finset.univ.filter fun i ↦ f.1 i = 1
  left_inv S := by
    ext i
    simp
  right_inv f := by
    ext i
    have hi : f.1 i ≤ 1 := mem_atomJoinSubposet_grid_iff.mp f.2 i
    change (if i ∈ Finset.univ.filter (fun j ↦ f.1 j = 1) then 1 else 0) = f.1 i
    by_cases h1 : f.1 i = 1
    · simp [h1]
    · simp [h1]
      omega
  map_rel_iff' := by
    intro S₁ S₂
    change (∀ i : Fin n, (if i ∈ S₁ then 1 else 0) ≤ (if i ∈ S₂ then 1 else 0)) ↔ S₁ ⊆ S₂
    constructor
    · intro h i hi₁
      have hi := h i
      by_cases hi₂ : i ∈ S₂
      · exact hi₂
      · simp [hi₁, hi₂] at hi
    · intro h i
      by_cases hi₁ : i ∈ S₁
      · have hi₂ : i ∈ S₂ := h hi₁
        simp [hi₁, hi₂]
      · simp [hi₁]

/-- Definitional unfolding of `finsetFinOrderIsoAtomJoinGrid` on coordinates. -/
theorem finsetFinOrderIsoAtomJoinGrid_def (n : ℕ) :
    (finsetFinOrderIsoAtomJoinGrid n : Finset (Fin n) → ↥(atomJoinSubposet (Fin n → ℕ))) =
      fun S ↦ ⟨fun i ↦ if i ∈ S then 1 else 0,
        mem_atomJoinSubposet_grid_iff.mpr fun i ↦ by split_ifs <;> omega⟩ := by
  rfl

@[simp, grind =]
theorem coe_finsetFinOrderIsoAtomJoinGrid_apply (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    (finsetFinOrderIsoAtomJoinGrid n S : Fin n → ℕ) i = if i ∈ S then 1 else 0 := by
  rfl

@[simp, grind =]
theorem mem_finsetFinOrderIsoAtomJoinGrid_symm_iff (n : ℕ)
    (f : ↥(atomJoinSubposet (Fin n → ℕ))) (i : Fin n) :
    i ∈ (finsetFinOrderIsoAtomJoinGrid n).symm f ↔ (f : Fin n → ℕ) i = 1 := by
  change i ∈ Finset.univ.filter (fun j ↦ f.1 j = 1) ↔ f.1 i = 1
  simp

/-- Viewing the characteristic polynomial of the rank-`n` Boolean lattice `Finset (Fin n)` as a
formal power series yields `charGenFun R (Fin n → ℕ)`. -/
theorem toPowerSeries_charPoly_finset_fin_eq_charGenFun_grid (R : Type*) [Ring R] (n : ℕ) :
    (charPoly R (Finset (Fin n)) : R⟦X⟧) = charGenFun R (Fin n → ℕ) := by
  rw [charPoly_eq_of_orderIso (finsetFinOrderIsoAtomJoinGrid n),
    ← charGenFun_eq_charPoly_atomJoinSubposet]

/-- The characteristic polynomial of the rank-`n` Boolean lattice `Finset (Fin n)` over any ring
`R` is `(1 - Polynomial.X) ^ n`. -/
@[scoped simp]
theorem charPoly_finset_fin (R : Type*) [Ring R] (n : ℕ) :
    charPoly R (Finset (Fin n)) = (1 - Polynomial.X) ^ n := by
  apply Polynomial.coe_injective R
  rw [toPowerSeries_charPoly_finset_fin_eq_charGenFun_grid, charGenFun_grid, Polynomial.coe_pow]
  congr 1
  ext i
  rw [Polynomial.coeff_coe]
  cases i with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  | succ i =>
    cases i <;> simp [PowerSeries.coeff_one, PowerSeries.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_X]

end GridAndBoolean

/-! ### 2. Infinite rooted `n`-ary tree poset and the claw poset -/

section NAryTreeAndClaw

/-- Elements of the infinite rooted `n`-ary tree poset, represented as finite words over `Fin n`
ordered by prefix (`List.IsPrefix`). -/
@[ext]
structure NAryTreePoset (n : ℕ) where
  /-- The underlying word over `Fin n` recording the path from the root. -/
  toList : List (Fin n)

/-- Decidable equality on `NAryTreePoset n`. -/
instance instDecidableEqNAryTreePoset (n : ℕ) : DecidableEq (NAryTreePoset n) :=
  fun x y ↦ decidable_of_iff (x.toList = y.toList) NAryTreePoset.ext_iff.symm

/-- Prefix partial order on `NAryTreePoset n`. -/
instance instPartialOrderNAryTreePoset (n : ℕ) : PartialOrder (NAryTreePoset n) where
  le x y := x.toList <+: y.toList
  le_refl x := List.prefix_refl x.toList
  le_trans _ _ _ hxy hyz := hxy.trans hyz
  le_antisymm _ _ hxy hyx :=
    NAryTreePoset.ext (hxy.eq_of_length (le_antisymm hxy.length_le hyx.length_le))

@[simp, grind =]
theorem nAryTreePoset_le_iff {n : ℕ} {x y : NAryTreePoset n} :
    x ≤ y ↔ x.toList <+: y.toList :=
  Iff.rfl

/-- Strict inequality in `NAryTreePoset n` holds if and only if `x.toList` is a prefix of
`y.toList` of strictly smaller length. -/
@[simp, grind =]
theorem nAryTreePoset_lt_iff {n : ℕ} {x y : NAryTreePoset n} :
    x < y ↔ x.toList <+: y.toList ∧ x.toList.length < y.toList.length := by
  rw [lt_iff_le_and_ne, nAryTreePoset_le_iff]
  constructor
  · rintro ⟨hpref, hne⟩
    refine ⟨hpref, lt_of_le_of_ne hpref.length_le fun hlen ↦ hne ?_⟩
    exact NAryTreePoset.ext (hpref.eq_of_length hlen)
  · rintro ⟨hpref, hlt⟩
    refine ⟨hpref, fun hEq ↦ ?_⟩
    rw [hEq] at hlt
    exact lt_irrefl _ hlt

/-- Decidable `≤` on `NAryTreePoset n`. -/
instance instDecidableLENAryTreePoset (n : ℕ) : DecidableLE (NAryTreePoset n) :=
  fun x y ↦ inferInstanceAs (Decidable (x.toList <+: y.toList))

/-- Decidable `<` on `NAryTreePoset n`. -/
instance instDecidableLTNAryTreePoset (n : ℕ) : DecidableLT (NAryTreePoset n) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- The root `⟨[]⟩` is the minimum element of `NAryTreePoset n`. -/
instance instOrderBotNAryTreePoset (n : ℕ) : OrderBot (NAryTreePoset n) where
  bot := ⟨[]⟩
  bot_le _ := List.nil_prefix

@[simp, grind =]
theorem toList_bot_nAryTreePoset (n : ℕ) : (⊥ : NAryTreePoset n).toList = [] :=
  rfl

/-- Cover relations in `NAryTreePoset n` correspond to appending a single letter in `Fin n`. -/
theorem nAryTreePoset_covBy_iff {n : ℕ} {x y : NAryTreePoset n} :
    x ⋖ y ↔ ∃ a : Fin n, y.toList = x.toList ++ [a] := by
  constructor
  · intro hcov
    obtain ⟨hpref, hlen⟩ := nAryTreePoset_lt_iff.mp hcov.lt
    let a : Fin n := y.toList.get ⟨x.toList.length, hlen⟩
    let z : NAryTreePoset n := ⟨x.toList ++ [a]⟩
    have hxz : x < z := by
      rw [nAryTreePoset_lt_iff]
      exact ⟨⟨[a], rfl⟩, by simp [z]⟩
    have hzy : z ≤ y := List.concat_get_prefix hpref hlen
    rcases eq_or_lt_of_le hzy with hEq | hlt
    · exact ⟨a, congrArg NAryTreePoset.toList hEq.symm⟩
    · exact (hcov.2 hxz hlt).elim
  · rintro ⟨a, ha⟩
    refine ⟨nAryTreePoset_lt_iff.mpr ⟨⟨[a], ha.symm⟩, by simp [ha]⟩, fun c hxc hcy ↦ ?_⟩
    have h1 := (nAryTreePoset_lt_iff.mp hxc).2
    have h2 := (nAryTreePoset_lt_iff.mp hcy).2
    rw [ha, List.length_append, List.length_singleton] at h2
    omega

/-- Word-length `GradeMinOrder ℕ` structure on `NAryTreePoset n`. -/
instance instGradeMinOrderNAryTreePoset (n : ℕ) : GradeMinOrder ℕ (NAryTreePoset n) where
  grade x := x.toList.length
  grade_strictMono _ _ h := (nAryTreePoset_lt_iff.mp h).2
  covBy_grade x y h := by
    obtain ⟨a, ha⟩ := nAryTreePoset_covBy_iff.mp h
    change x.toList.length ⋖ y.toList.length
    rw [Nat.covBy_iff_add_one_eq, ha, List.length_append, List.length_singleton]
  isMin_grade x hx := by
    have hxbot : x = ⊥ := le_antisymm (hx bot_le) bot_le
    change IsMin x.toList.length
    rw [hxbot, toList_bot_nAryTreePoset, List.length_nil]
    exact isMin_bot

@[simp, grind =]
theorem grade_nAryTreePoset {n : ℕ} (x : NAryTreePoset n) : grade ℕ x = x.toList.length :=
  rfl

/-- Atoms of `NAryTreePoset n` are single-letter words `⟨[a]⟩` for `a : Fin n`. -/
theorem isAtom_nAryTreePoset_iff {n : ℕ} {x : NAryTreePoset n} :
    IsAtom x ↔ ∃ a : Fin n, x = ⟨[a]⟩ := by
  rw [← bot_covBy_iff, nAryTreePoset_covBy_iff, toList_bot_nAryTreePoset]
  simp only [List.nil_append]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, NAryTreePoset.ext ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, congrArg NAryTreePoset.toList ha⟩⟩

private def nAryTreeRankLevelEquiv (n i : ℕ) :
    (Fin i → Fin n) ≃ rankLevel (NAryTreePoset n) i where
  toFun f := ⟨⟨List.ofFn f⟩, by simp⟩
  invFun x := fun j ↦ x.1.toList.get (Fin.cast (mem_rankLevel.mp x.2).symm j)
  left_inv f := by
    funext j
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    congr 1
  right_inv := fun ⟨⟨l⟩, hl⟩ ↦ by
    have hlen : l.length = i := hl
    subst hlen
    exact Subtype.ext (NAryTreePoset.ext (List.ofFn_get l))

/-- `NAryTreePoset n` has finite type under its word-length grading. -/
instance instIsFiniteTypeGradedNAryTreePoset (n : ℕ) :
    IsFiniteTypeGraded (NAryTreePoset n) :=
  ⟨fun i ↦ Finite.of_equiv (Fin i → Fin n) (nAryTreeRankLevelEquiv n i)⟩

/-- Noncomputable `LocallyFiniteOrder` instance on `NAryTreePoset n`. -/
noncomputable instance instLocallyFiniteOrderNAryTreePoset (n : ℕ) :
    LocallyFiniteOrder (NAryTreePoset n) :=
  locallyFiniteOrderOfFiniteTypeGraded

/-- The `i`-th rank level of `NAryTreePoset n` has cardinality `n ^ i`. -/
@[simp]
theorem card_rankLevelFinset_nAryTreePoset (n i : ℕ) :
    (rankLevelFinset (NAryTreePoset n) i).card = n ^ i := by
  have hcard :
      (rankLevelFinset (NAryTreePoset n) i).card = (Finset.univ : Finset (Fin i → Fin n)).card := by
    symm
    refine Finset.card_bij (fun (f : Fin i → Fin n) _ ↦ (⟨List.ofFn f⟩ : NAryTreePoset n))
      ?_ ?_ ?_
    · intro f _
      rw [mem_rankLevelFinset, grade_nAryTreePoset, List.length_ofFn]
    · intro f₁ _ f₂ _ hEq
      exact List.ofFn_injective (congrArg NAryTreePoset.toList hEq)
    · intro x hx
      have hlen : x.toList.length = i := mem_rankLevelFinset.mp hx
      refine ⟨fun j ↦ x.toList.get (Fin.cast hlen.symm j), Finset.mem_univ _, ?_⟩
      ext1
      cases hlen
      exact List.ofFn_get x.toList
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Principal-filter order isomorphism `Set.Ici p ≃o NAryTreePoset n` obtained by dropping
the prefix `p.toList`. -/
def nAryTreeIciOrderIso {n : ℕ} (p : NAryTreePoset n) :
    Set.Ici p ≃o NAryTreePoset n where
  toFun q := ⟨q.1.toList.drop p.toList.length⟩
  invFun r := ⟨⟨p.toList ++ r.toList⟩, ⟨r.toList, rfl⟩⟩
  left_inv q := Subtype.ext (NAryTreePoset.ext (List.prefix_append_drop q.2).symm)
  right_inv r := NAryTreePoset.ext (by simp)
  map_rel_iff' := by
    intro q₁ q₂
    change q₁.1.toList.drop p.toList.length <+: q₂.1.toList.drop p.toList.length ↔
      q₁.1.toList <+: q₂.1.toList
    conv_rhs => rw [List.prefix_append_drop q₁.2, List.prefix_append_drop q₂.2]
    exact List.prefix_append_right_inj p.toList |>.symm

/-- Unfolding of `nAryTreeIciOrderIso`. -/
theorem nAryTreeIciOrderIso_def {n : ℕ} (p : NAryTreePoset n) :
    (nAryTreeIciOrderIso p : Set.Ici p → NAryTreePoset n) =
      fun q ↦ ⟨q.1.toList.drop p.toList.length⟩ := by
  rfl

@[simp, grind =]
theorem toList_nAryTreeIciOrderIso_apply {n : ℕ} (p : NAryTreePoset n)
    (q : Set.Ici p) :
    (nAryTreeIciOrderIso p q).toList = q.1.toList.drop p.toList.length := by
  rfl

@[simp, grind =]
theorem toList_coe_nAryTreeIciOrderIso_symm_apply {n : ℕ} (p r : NAryTreePoset n) :
    ((nAryTreeIciOrderIso p).symm r : NAryTreePoset n).toList = p.toList ++ r.toList := by
  rfl

/-- The infinite rooted `n`-ary tree poset `NAryTreePoset n` is upper homogeneous. -/
instance instIsUphoNAryTreePoset (n : ℕ) : IsUpho (NAryTreePoset n) where
  nonempty_orderIso_Ici p := ⟨nAryTreeIciOrderIso p⟩

/-- Longest common prefix of two words over `α`. -/
def listLcp {α : Type*} [DecidableEq α] : List α → List α → List α
  | a :: xs, b :: ys => if a = b then a :: listLcp xs ys else []
  | _, _ => []

@[simp, grind =]
theorem listLcp_nil_left {α : Type*} [DecidableEq α] (y : List α) :
    listLcp [] y = [] := by
  cases y <;> rfl

@[simp, grind =]
theorem listLcp_nil_right {α : Type*} [DecidableEq α] (x : List α) :
    listLcp x [] = [] := by
  cases x <;> rfl

@[simp, grind =]
theorem listLcp_cons_cons {α : Type*} [DecidableEq α] (a b : α) (xs ys : List α) :
    listLcp (a :: xs) (b :: ys) = if a = b then a :: listLcp xs ys else [] := by
  rfl

private lemma listLcp_isPrefix_left {α : Type*} [DecidableEq α] :
    ∀ x y : List α, listLcp x y <+: x
  | a :: xs, b :: ys => by
    dsimp [listLcp]
    split_ifs with h
    · exact List.cons_prefix_cons.mpr ⟨rfl, listLcp_isPrefix_left xs ys⟩
    · exact List.nil_prefix
  | [], _ => List.nil_prefix
  | _ :: _, [] => List.nil_prefix

private lemma listLcp_isPrefix_right {α : Type*} [DecidableEq α] :
    ∀ x y : List α, listLcp x y <+: y
  | a :: xs, b :: ys => by
    dsimp [listLcp]
    split_ifs with h
    · exact List.cons_prefix_cons.mpr ⟨h, listLcp_isPrefix_right xs ys⟩
    · exact List.nil_prefix
  | [], _ => List.nil_prefix
  | _ :: _, [] => List.nil_prefix

private lemma isPrefix_listLcp {α : Type*} [DecidableEq α] :
    ∀ {z x y : List α}, z <+: x → z <+: y → z <+: listLcp x y
  | [], _, _, _, _ => List.nil_prefix
  | _ :: _, [], _, ⟨_, ht⟩, _ => by simp at ht
  | _ :: _, _ :: _, [], _, ⟨_, ht⟩ => by simp at ht
  | c :: zs, a :: xs, b :: ys, hzx, hzy => by
    obtain ⟨rfl, hzx'⟩ := List.cons_prefix_cons.mp hzx
    obtain ⟨hcb, hzy'⟩ := List.cons_prefix_cons.mp hzy
    subst hcb
    simp only [listLcp, ↓reduceIte]
    exact List.cons_prefix_cons.mpr ⟨rfl, isPrefix_listLcp hzx' hzy'⟩

/-- A word `z` is a prefix of `listLcp x y` if and only if `z` is a prefix of both `x` and `y`. -/
@[simp, grind =]
theorem isPrefix_listLcp_iff {α : Type*} [DecidableEq α] {z x y : List α} :
    z <+: listLcp x y ↔ z <+: x ∧ z <+: y :=
  ⟨fun hz ↦ ⟨hz.trans (listLcp_isPrefix_left x y), hz.trans (listLcp_isPrefix_right x y)⟩,
    fun ⟨hzx, hzy⟩ ↦ isPrefix_listLcp hzx hzy⟩

/-- Meet-semilattice structure on `NAryTreePoset n` given by longest common prefix. -/
instance instSemilatticeInfNAryTreePoset (n : ℕ) : SemilatticeInf (NAryTreePoset n) where
  inf x y := ⟨listLcp x.toList y.toList⟩
  inf_le_left x y := by exact listLcp_isPrefix_left x.toList y.toList
  inf_le_right x y := by exact listLcp_isPrefix_right x.toList y.toList
  le_inf _ _ _ hzx hzy := by exact isPrefix_listLcp hzx hzy

/-- For `2 ≤ n`, the distinct atoms `⟨[0]⟩` and `⟨[1]⟩` in `NAryTreePoset n` have no common upper
bound, and in particular no least upper bound (so `NAryTreePoset n` is not a lattice). -/
theorem not_exists_upperBound_atoms_nAryTreePoset {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ u : NAryTreePoset n,
      (⟨[⟨0, by omega⟩]⟩ : NAryTreePoset n) ≤ u ∧
        (⟨[⟨1, by omega⟩]⟩ : NAryTreePoset n) ≤ u := by
  rintro ⟨⟨l⟩, h0, h1⟩
  rw [nAryTreePoset_le_iff] at h0 h1
  obtain ⟨t₀, ht₀⟩ := h0
  obtain ⟨t₁, ht₁⟩ := h1
  have hEq : (⟨0, by omega⟩ : Fin n) :: t₀ = ⟨1, by omega⟩ :: t₁ := ht₀.trans ht₁.symm
  have hhead : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := List.cons.inj hEq |>.1
  exact Nat.zero_ne_one (congrArg Fin.val hhead)

/-- For `2 ≤ n`, the pair of distinct atoms `⟨[0]⟩` and `⟨[1]⟩` in `NAryTreePoset n` has no least
upper bound. -/
theorem not_exists_isLUB_atoms_nAryTreePoset {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ u : NAryTreePoset n,
      IsLUB ({(⟨[⟨0, by omega⟩]⟩ : NAryTreePoset n), ⟨[⟨1, by omega⟩]⟩} :
        Set (NAryTreePoset n)) u := by
  rintro ⟨u, hu⟩
  exact not_exists_upperBound_atoms_nAryTreePoset hn
    ⟨u, hu.1 (Set.mem_insert _ _), hu.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- Coefficient evaluation `coeff i (rankGenFun R (NAryTreePoset n)) = (n : R) ^ i`. -/
theorem coeff_rankGenFun_nAryTreePoset (R : Type*) [Semiring R] (n i : ℕ) :
    PowerSeries.coeff i (rankGenFun R (NAryTreePoset n)) = (n : R) ^ i := by
  rw [coeff_rankGenFun, card_rankLevelFinset_nAryTreePoset, Nat.cast_pow]

/-- Right-inverse identity `rankGenFun R (NAryTreePoset n) * (1 - (n : R) • X) = 1`. -/
theorem rankGenFun_nAryTreePoset_mul_one_sub (R : Type*) [Ring R] (n : ℕ) :
    rankGenFun R (NAryTreePoset n) * (1 - (n : R) • PowerSeries.X) = 1 := by
  rw [Nat.cast_smul_eq_nsmul R n PowerSeries.X]
  ext i
  cases i with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  | succ i =>
    rw [mul_sub, mul_one, mul_smul_comm, map_sub, map_nsmul, PowerSeries.coeff_succ_mul_X,
      coeff_rankGenFun_nAryTreePoset, coeff_rankGenFun_nAryTreePoset,
      ← Nat.cast_smul_eq_nsmul R n ((n : R) ^ i), smul_eq_mul, ← pow_succ', sub_self,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero i))]

/-- Left-inverse identity `(1 - (n : R) • X) * rankGenFun R (NAryTreePoset n) = 1`. -/
theorem one_sub_mul_rankGenFun_nAryTreePoset (R : Type*) [Ring R] (n : ℕ) :
    (1 - (n : R) • PowerSeries.X) * rankGenFun R (NAryTreePoset n) = 1 :=
  symm_mul_eq_one_of_constantCoeff_eq_one (constantCoeff_one_sub_smul_X (n : R))
    (rankGenFun_nAryTreePoset_mul_one_sub R n)

/-- Over any ring `R`, `rankGenFun R (NAryTreePoset n)` is the unit inverse of
`1 - (n : R) • X` in `R⟦X⟧`. -/
theorem rankGenFun_nAryTreePoset_eq_invOfUnit (R : Type*) [Ring R] (n : ℕ) :
    rankGenFun R (NAryTreePoset n) = PowerSeries.invOfUnit (1 - (n : R) • PowerSeries.X) 1 :=
  eq_invOfUnit_of_mul_eq_one (constantCoeff_one_sub_smul_X (n : R))
    (rankGenFun_nAryTreePoset_mul_one_sub R n)

/-- Over any field `K`, `rankGenFun K (NAryTreePoset n) = (1 - (n : K) • X)⁻¹` in `K⟦X⟧`. -/
theorem rankGenFun_nAryTreePoset_eq_inv (K : Type*) [Field K] (n : ℕ) :
    rankGenFun K (NAryTreePoset n) = (1 - (n : K) • PowerSeries.X)⁻¹ := by
  rw [rankGenFun_nAryTreePoset_eq_invOfUnit,
    PowerSeries.invOfUnit_eq' _ 1 (constantCoeff_one_sub_smul_X (n : K))]

/-- The characteristic generating function of `NAryTreePoset n` is `1 - (n : R) • X`. -/
@[simp]
theorem charGenFun_nAryTreePoset (R : Type*) [Ring R] (n : ℕ) :
    charGenFun R (NAryTreePoset n) = 1 - (n : R) • PowerSeries.X :=
  charGenFun_eq_of_rankGenFun_mul_eq_one (rankGenFun_nAryTreePoset_mul_one_sub R n)

/-- Membership in `atomJoinSubposet (NAryTreePoset n)` holds if and only if the word has length at
most `1` (the root and the `n` atoms). -/
theorem mem_atomJoinSubposet_nAryTreePoset_iff {n : ℕ} {x : NAryTreePoset n} :
    x ∈ atomJoinSubposet (NAryTreePoset n) ↔ x.toList.length ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨S, hS, u, hu, hxu⟩ := mem_atomJoinSubposet.mp hx
    rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · have hubot : u = ⊥ := by simpa [isLUB_empty_iff] using hu
      have hxbot : x = ⊥ := le_bot_iff.mp (hubot ▸ hxu)
      simp [hxbot]
    · obtain ⟨i₀, rfl⟩ := isAtom_nAryTreePoset_iff.mp (hS a₀ ha₀)
      have hS_sub : (S : Set (NAryTreePoset n)) = {(⟨[i₀]⟩ : NAryTreePoset n)} := by
        ext b
        simp only [Finset.mem_coe, Set.mem_singleton_iff]
        refine ⟨fun hb ↦ ?_, fun hEq ↦ hEq ▸ ha₀⟩
        obtain ⟨i₁, rfl⟩ := isAtom_nAryTreePoset_iff.mp (hS b hb)
        have h0u : [i₀] <+: u.toList := hu.1 (Finset.mem_coe.mpr ha₀)
        have h1u : [i₁] <+: u.toList := hu.1 (Finset.mem_coe.mpr hb)
        obtain ⟨t₀, ht₀⟩ := h0u
        obtain ⟨t₁, ht₁⟩ := h1u
        have hcons : i₀ :: t₀ = i₁ :: t₁ := ht₀.trans ht₁.symm
        rw [List.cons.inj hcons |>.1]
      rw [hS_sub] at hu
      have hu_eq : u = ⟨[i₀]⟩ := hu.unique isLUB_singleton
      subst hu_eq
      exact hxu.length_le
  · intro hlen
    rcases hx_eq : x.toList with _ | ⟨a, _ | _⟩
    · have hxbot : x = ⊥ := NAryTreePoset.ext hx_eq
      rw [hxbot]
      exact bot_mem_atomJoinSubposet
    · have hxa : x = ⟨[a]⟩ := NAryTreePoset.ext hx_eq
      rw [hxa]
      refine mem_atomJoinSubposet.mpr ⟨{⟨[a]⟩}, fun b hb ↦ ?_, ⟨[a]⟩, ?_, le_rfl⟩
      · rw [Finset.mem_singleton.mp hb]
        exact isAtom_nAryTreePoset_iff.mpr ⟨a, rfl⟩
      · simp
    · rw [hx_eq] at hlen
      simp at hlen

/-- The claw poset with minimum element `⊥` (`none`) and `n` pairwise incomparable atoms
(`some i` for `i : Fin n`). -/
@[ext]
structure ClawPoset (n : ℕ) where
  /-- Underlying `Option (Fin n)` (`none` for the root `⊥`, `some i` for the `i`-th atom). -/
  toOption : Option (Fin n)

/-- The `i`-th atom of `ClawPoset n`. -/
def ClawPoset.atom {n : ℕ} (i : Fin n) : ClawPoset n :=
  ⟨some i⟩

/-- Definitional unfolding of `ClawPoset.atom`. -/
theorem ClawPoset.atom_def {n : ℕ} (i : Fin n) : ClawPoset.atom i = ⟨some i⟩ := by
  rfl

@[simp, grind =]
theorem ClawPoset.toOption_atom {n : ℕ} (i : Fin n) : (ClawPoset.atom i).toOption = some i := by
  rfl

/-- Decidable equality on `ClawPoset n`. -/
instance instDecidableEqClawPoset (n : ℕ) : DecidableEq (ClawPoset n) :=
  fun x y ↦ decidable_of_iff (x.toOption = y.toOption) ClawPoset.ext_iff.symm

/-- Canonical equivalence `ClawPoset n ≃ Option (Fin n)`. -/
def clawPosetEquivOption (n : ℕ) : ClawPoset n ≃ Option (Fin n) where
  toFun := ClawPoset.toOption
  invFun o := ⟨o⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `clawPosetEquivOption`. -/
theorem clawPosetEquivOption_def (n : ℕ) :
    (clawPosetEquivOption n : ClawPoset n → Option (Fin n)) = ClawPoset.toOption := by
  rfl

@[simp, grind =]
theorem clawPosetEquivOption_apply {n : ℕ} (x : ClawPoset n) :
    clawPosetEquivOption n x = x.toOption := by
  rfl

/-- Finite type instance on `ClawPoset n`. -/
instance instFintypeClawPoset (n : ℕ) : Fintype (ClawPoset n) :=
  Fintype.ofEquiv (Option (Fin n)) (clawPosetEquivOption n).symm

/-- Partial order on `ClawPoset n` with `⟨none⟩` below all elements and `⟨some i⟩` pairwise
incomparable. -/
instance instPartialOrderClawPoset (n : ℕ) : PartialOrder (ClawPoset n) where
  le x y := x.toOption = none ∨ x.toOption = y.toOption
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with hnone | heq
    · exact Or.inl hnone
    · rw [heq]
      exact hyz
  le_antisymm x y hxy hyx := by
    rcases hxy with hx | heq
    · rcases hyx with hy | heq
      · exact ClawPoset.ext (hx.trans hy.symm)
      · exact ClawPoset.ext heq.symm
    · exact ClawPoset.ext heq

@[simp, grind =]
theorem clawPoset_le_iff {n : ℕ} {x y : ClawPoset n} :
    x ≤ y ↔ x.toOption = none ∨ x.toOption = y.toOption :=
  Iff.rfl

/-- `OrderBot` structure on `ClawPoset n` with `⊥ = ⟨none⟩`. -/
instance instOrderBotClawPoset (n : ℕ) : OrderBot (ClawPoset n) where
  bot := ⟨none⟩
  bot_le _ := Or.inl rfl

@[simp, grind =]
theorem toOption_bot_clawPoset (n : ℕ) : (⊥ : ClawPoset n).toOption = none :=
  rfl

@[simp, grind =]
theorem clawPoset_lt_iff {n : ℕ} {x y : ClawPoset n} :
    x < y ↔ x.toOption = none ∧ ∃ i : Fin n, y.toOption = some i := by
  rw [lt_iff_le_and_ne, clawPoset_le_iff]
  constructor
  · rintro ⟨hx | heq, hne⟩
    · cases hy : y.toOption with
      | none => exact (hne (ClawPoset.ext (hx.trans hy.symm))).elim
      | some i => exact ⟨hx, i, rfl⟩
    · exact (hne (ClawPoset.ext heq)).elim
  · rintro ⟨hx, i, hy⟩
    refine ⟨Or.inl hx, fun hEq ↦ ?_⟩
    rw [hEq, hy] at hx
    cases hx

/-- Rank `0`/`1` `GradeMinOrder ℕ` structure on `ClawPoset n`. -/
instance instGradeMinOrderClawPoset (n : ℕ) : GradeMinOrder ℕ (ClawPoset n) where
  grade x := match x.toOption with | none => 0 | some _ => 1
  grade_strictMono x y h := by
    obtain ⟨hx, i, hy⟩ := clawPoset_lt_iff.mp h
    dsimp only
    rw [hx, hy]
    exact Nat.zero_lt_one
  covBy_grade x y h := by
    obtain ⟨hx, i, hy⟩ := clawPoset_lt_iff.mp h.lt
    change (match x.toOption with | none => 0 | some _ => 1) ⋖
      (match y.toOption with | none => 0 | some _ => 1)
    rw [hx, hy]
    exact Nat.covBy_iff_add_one_eq.mpr rfl
  isMin_grade x hx := by
    have hxbot : x = ⊥ := le_antisymm (hx bot_le) bot_le
    change IsMin (match x.toOption with | none => 0 | some _ => 1)
    rw [hxbot, toOption_bot_clawPoset]
    exact isMin_bot

@[simp, grind =]
theorem grade_bot_clawPoset (n : ℕ) : grade ℕ (⊥ : ClawPoset n) = 0 :=
  rfl

@[simp, grind =]
theorem grade_atom_clawPoset {n : ℕ} (i : Fin n) : grade ℕ (ClawPoset.atom i) = 1 := by
  change (match (ClawPoset.atom i).toOption with | none => 0 | some _ => 1) = 1
  rw [ClawPoset.toOption_atom]

/-- Noncomputable `LocallyFiniteOrder` instance on `ClawPoset n`. -/
noncomputable instance instLocallyFiniteOrderClawPoset (n : ℕ) :
    LocallyFiniteOrder (ClawPoset n) :=
  locallyFiniteOrderOfFiniteTypeGraded

/-- Explicit order isomorphism between `ClawPoset n` and the atom-join subposet
`↥(atomJoinSubposet (NAryTreePoset n))` of the infinite `n`-ary tree. -/
def clawPosetOrderIsoAtomJoinTree (n : ℕ) :
    ClawPoset n ≃o ↥(atomJoinSubposet (NAryTreePoset n)) where
  toFun c :=
    match c.toOption with
    | none => ⟨⟨[]⟩, mem_atomJoinSubposet_nAryTreePoset_iff.mpr (by simp)⟩
    | some i => ⟨⟨[i]⟩, mem_atomJoinSubposet_nAryTreePoset_iff.mpr (by simp)⟩
  invFun x :=
    match x.1.toList with
    | [] => ⟨none⟩
    | i :: _ => ⟨some i⟩
  left_inv c := by
    rcases c with ⟨_ | i⟩ <;> rfl
  right_inv x := by
    rcases x with ⟨⟨l⟩, hx⟩
    have hlen : l.length ≤ 1 := mem_atomJoinSubposet_nAryTreePoset_iff.mp hx
    rcases l with _ | ⟨i, _ | _⟩
    · rfl
    · rfl
    · simp at hlen
  map_rel_iff' := by
    rintro ⟨_ | i⟩ ⟨_ | j⟩ <;> simp

/-- Unfolding of `clawPosetOrderIsoAtomJoinTree` on `⊥`. -/
@[simp, grind =]
theorem coe_clawPosetOrderIsoAtomJoinTree_bot (n : ℕ) :
    (clawPosetOrderIsoAtomJoinTree n ⊥ : NAryTreePoset n) = ⊥ := by
  rfl

/-- Unfolding of `clawPosetOrderIsoAtomJoinTree` on atoms. -/
@[simp, grind =]
theorem coe_clawPosetOrderIsoAtomJoinTree_atom {n : ℕ} (i : Fin n) :
    (clawPosetOrderIsoAtomJoinTree n (ClawPoset.atom i) : NAryTreePoset n) = ⟨[i]⟩ := by
  rfl

/-- Viewing the characteristic polynomial of `ClawPoset n` as a formal power series recovers
`charGenFun R (NAryTreePoset n)`. -/
theorem toPowerSeries_charPoly_clawPoset_eq_charGenFun_nAryTreePoset (R : Type*) [Ring R]
    (n : ℕ) :
    (charPoly R (ClawPoset n) : R⟦X⟧) = charGenFun R (NAryTreePoset n) := by
  rw [charPoly_eq_of_orderIso (clawPosetOrderIsoAtomJoinTree n),
    ← charGenFun_eq_charPoly_atomJoinSubposet]

/-- The characteristic polynomial of the `n`-atom claw poset `ClawPoset n` over any ring `R` is
`1 - (n : R) • Polynomial.X`. -/
@[simp]
theorem charPoly_clawPoset (R : Type*) [Ring R] (n : ℕ) :
    charPoly R (ClawPoset n) = 1 - (n : R) • Polynomial.X := by
  apply Polynomial.coe_injective R
  rw [toPowerSeries_charPoly_clawPoset_eq_charGenFun_nAryTreePoset, charGenFun_nAryTreePoset]
  ext i
  rw [Polynomial.coeff_coe]
  cases i with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  | succ i =>
    cases i <;> simp [PowerSeries.coeff_one, PowerSeries.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_X]

end NAryTreeAndClaw

/-! ### 3. Generalized bowtie poset `BowtiePoset n` -/

section Bowtie

/-- The generalized bowtie poset of width `n`, with a unique minimum element `bot` at rank `0` and
`n` elements `node r a` (`a : Fin n`) at each positive rank `r + 1`. -/
inductive BowtiePoset (n : ℕ) : Type
  /-- The unique minimum element at rank `0`. -/
  | bot : BowtiePoset n
  /-- The `idx`-th element (`idx : Fin n`) at positive rank `rank + 1`. -/
  | node (rank : ℕ) (idx : Fin n) : BowtiePoset n

/-- Decidable equality on `BowtiePoset n`. -/
instance instDecidableEqBowtiePoset (n : ℕ) : DecidableEq (BowtiePoset n)
  | .bot, .bot => isTrue rfl
  | .bot, .node _ _ => isFalse (fun h ↦ by cases h)
  | .node _ _, .bot => isFalse (fun h ↦ by cases h)
  | .node r₁ a, .node r₂ b =>
    if hr : r₁ = r₂ then
      if ha : a = b then isTrue (by rw [hr, ha])
      else isFalse (fun h ↦ ha (BowtiePoset.node.inj h).2)
    else isFalse (fun h ↦ hr (BowtiePoset.node.inj h).1)

/-- Partial order on `BowtiePoset n` in which every element at rank `i` is strictly below every
element at rank `j` whenever `i < j`. -/
instance instPartialOrderBowtiePoset (n : ℕ) : PartialOrder (BowtiePoset n) where
  le
    | .bot, _ => True
    | .node _ _, .bot => False
    | .node r₁ a, .node r₂ b => r₁ = r₂ ∧ a = b ∨ r₁ < r₂
  le_refl
    | .bot => trivial
    | .node _ _ => Or.inl ⟨rfl, rfl⟩
  le_trans
    | .bot, _, _, _, _ => trivial
    | .node _ _, .bot, _, hxy, _ => False.elim hxy
    | .node _ _, .node _ _, .bot, _, hyz => False.elim hyz
    | .node _ _, .node _ _, .node _ _, hxy, hyz => by
      rcases hxy with ⟨rfl, rfl⟩ | h12
      · exact hyz
      · rcases hyz with ⟨rfl, rfl⟩ | h23
        · exact Or.inr h12
        · exact Or.inr (h12.trans h23)
  le_antisymm
    | .bot, .bot, _, _ => rfl
    | .bot, .node _ _, _, hyx => False.elim hyx
    | .node _ _, .bot, hxy, _ => False.elim hxy
    | .node _ _, .node _ _, hxy, hyx => by
      rcases hxy with ⟨rfl, rfl⟩ | h12
      · rfl
      · rcases hyx with ⟨rfl, rfl⟩ | h21 <;> omega

/-- `OrderBot` structure on `BowtiePoset n` with `⊥ = .bot`. -/
instance instOrderBotBowtiePoset (n : ℕ) : OrderBot (BowtiePoset n) where
  bot := .bot
  bot_le _ := trivial

@[simp, grind =]
theorem bot_bowtiePoset_eq (n : ℕ) : (⊥ : BowtiePoset n) = .bot :=
  rfl

@[simp, grind =]
theorem node_le_bot_bowtiePoset_iff {n r : ℕ} {a : Fin n} :
    BowtiePoset.node r a ≤ .bot ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem node_le_node_bowtiePoset_iff {n r₁ r₂ : ℕ} {a b : Fin n} :
    BowtiePoset.node r₁ a ≤ .node r₂ b ↔ r₁ = r₂ ∧ a = b ∨ r₁ < r₂ :=
  Iff.rfl

@[simp]
theorem bot_lt_node_bowtiePoset {n r : ℕ} (a : Fin n) :
    (.bot : BowtiePoset n) < .node r a :=
  ⟨trivial, id⟩

@[simp, grind =]
theorem node_lt_node_bowtiePoset_iff {n r₁ r₂ : ℕ} {a b : Fin n} :
    BowtiePoset.node r₁ a < .node r₂ b ↔ r₁ < r₂ := by
  rw [lt_iff_le_not_ge, node_le_node_bowtiePoset_iff, node_le_node_bowtiePoset_iff]
  constructor
  · rintro ⟨⟨rfl, rfl⟩ | h12, hnot⟩
    · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
    · exact h12
  · intro h12
    refine ⟨Or.inr h12, ?_⟩
    rintro (⟨rfl, _⟩ | h21) <;> omega

/-- Decidable `≤` on `BowtiePoset n`. -/
instance instDecidableLEBowtiePoset (n : ℕ) : DecidableLE (BowtiePoset n)
  | .bot, _ => isTrue trivial
  | .node _ _, .bot => isFalse id
  | .node r₁ a, .node r₂ b =>
    inferInstanceAs (Decidable (r₁ = r₂ ∧ a = b ∨ r₁ < r₂))

/-- `GradeMinOrder ℕ` structure on `BowtiePoset n` with `grade .bot = 0` and
`grade (.node r a) = r + 1`. -/
instance instGradeMinOrderBowtiePoset (n : ℕ) : GradeMinOrder ℕ (BowtiePoset n) where
  grade
    | .bot => 0
    | .node r _ => r + 1
  grade_strictMono
    | .bot, .bot, h => (lt_irrefl _ h).elim
    | .bot, .node r _, _ => Nat.succ_pos r
    | .node _ _, .bot, h => False.elim (lt_iff_le_not_ge.mp h).1
    | .node r₁ a, .node r₂ b, h => Nat.succ_lt_succ (node_lt_node_bowtiePoset_iff.mp h)
  covBy_grade
    | .bot, .bot, h => (lt_irrefl _ h.lt).elim
    | .bot, .node r b, h => by
      change 0 ⋖ r + 1
      rw [Nat.covBy_iff_add_one_eq]
      by_contra hne
      have hr : 0 < r := by omega
      exact h.2 (c := .node 0 b) (bot_lt_node_bowtiePoset b)
        (node_lt_node_bowtiePoset_iff.mpr hr)
    | .node _ _, .bot, h => False.elim (lt_iff_le_not_ge.mp h.lt).1
    | .node r₁ a, .node r₂ b, h => by
      have hlt : r₁ < r₂ := node_lt_node_bowtiePoset_iff.mp h.lt
      change r₁ + 1 ⋖ r₂ + 1
      rw [Nat.covBy_iff_add_one_eq]
      by_contra hne
      have hmid : r₁ + 1 < r₂ := by omega
      exact h.2 (c := .node (r₁ + 1) a)
        (node_lt_node_bowtiePoset_iff.mpr (Nat.lt_succ_self r₁))
        (node_lt_node_bowtiePoset_iff.mpr hmid)
  isMin_grade x hx := by
    have hxbot : x = .bot := le_antisymm (hx (bot_le : (.bot : BowtiePoset n) ≤ x)) bot_le
    subst hxbot
    exact isMin_bot

@[simp, grind =]
theorem grade_bot_bowtiePoset (n : ℕ) : grade ℕ (.bot : BowtiePoset n) = 0 :=
  rfl

@[simp, grind =]
theorem grade_node_bowtiePoset {n : ℕ} (r : ℕ) (a : Fin n) :
    grade ℕ (BowtiePoset.node r a) = r + 1 :=
  rfl

/-- `BowtiePoset n` has finite type under its grading. -/
instance instIsFiniteTypeGradedBowtiePoset (n : ℕ) :
    IsFiniteTypeGraded (BowtiePoset n) where
  finite_rankLevel
    | 0 => by
      rw [Order.rankLevel_zero_eq_singleton_bot]
      exact Set.finite_singleton _
    | r + 1 => by
      have hEq : rankLevel (BowtiePoset n) (r + 1) = Set.range (BowtiePoset.node r) := by
        ext x
        cases x with
        | bot => simp
        | node r' a =>
          simp only [mem_rankLevel, grade_node_bowtiePoset, Set.mem_range]
          constructor
          · intro h
            have hr : r' = r := by omega
            subst hr
            exact ⟨a, rfl⟩
          · rintro ⟨b, h⟩
            cases h
            rfl
      change (rankLevel (BowtiePoset n) (r + 1)).Finite
      rw [hEq]
      exact Set.finite_range _

/-- Noncomputable `LocallyFiniteOrder` instance on `BowtiePoset n`. -/
noncomputable instance instLocallyFiniteOrderBowtiePoset (n : ℕ) :
    LocallyFiniteOrder (BowtiePoset n) :=
  locallyFiniteOrderOfFiniteTypeGraded

/-- Rank `0` of `BowtiePoset n` has cardinality `1`. -/
theorem card_rankLevelFinset_bowtiePoset_zero (n : ℕ) :
    (rankLevelFinset (BowtiePoset n) 0).card = 1 := by
  rw [rankLevelFinset_zero_eq_singleton_bot, Finset.card_singleton]

/-- Every positive rank `r + 1` of `BowtiePoset n` has cardinality `n`. -/
@[simp]
theorem card_rankLevelFinset_bowtiePoset_succ (n r : ℕ) :
    (rankLevelFinset (BowtiePoset n) (r + 1)).card = n := by
  have hcard :
      (rankLevelFinset (BowtiePoset n) (r + 1)).card = (Finset.univ : Finset (Fin n)).card := by
    symm
    refine Finset.card_bij (fun (a : Fin n) _ ↦ BowtiePoset.node r a) ?_ ?_ ?_
    · intro a _
      rw [mem_rankLevelFinset, grade_node_bowtiePoset]
    · intro a₁ _ a₂ _ hEq
      exact (BowtiePoset.node.inj hEq).2
    · intro x hx
      rw [mem_rankLevelFinset] at hx
      cases x with
      | bot => simp at hx
      | node r' a =>
        rw [grade_node_bowtiePoset] at hx
        have hr : r' = r := by omega
        subst hr
        exact ⟨a, Finset.mem_univ a, rfl⟩
  rw [hcard, Finset.card_univ, Fintype.card_fin]

private def bowtieIciBotOrderIso (n : ℕ) :
    Set.Ici (.bot : BowtiePoset n) ≃o BowtiePoset n where
  toFun q := q.1
  invFun y := ⟨y, Set.mem_Ici.mpr (bot_le : (⊥ : BowtiePoset n) ≤ y)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def bowtieIciNodeOrderIso {n : ℕ} (r₀ : ℕ) (a₀ : Fin n) :
    Set.Ici (BowtiePoset.node r₀ a₀) ≃o BowtiePoset n :=
  OrderIso.symm
    { toFun := fun
        | .bot => ⟨.node r₀ a₀, Set.mem_Ici.mpr le_rfl⟩
        | .node d b => ⟨.node (r₀ + 1 + d) b, Set.mem_Ici.mpr (Or.inr (by omega))⟩
      invFun := fun q ↦
        match hq : q.1 with
        | .bot => False.elim (by have h := q.2; rw [hq] at h; exact h)
        | .node r b => if r = r₀ then .bot else .node (r - (r₀ + 1)) b
      left_inv := fun
        | .bot => by simp
        | .node d b => by
          dsimp only
          have hne : r₀ + 1 + d ≠ r₀ := by omega
          have hsub : r₀ + 1 + d - (r₀ + 1) = d := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), hsub]
      right_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | bot => exact False.elim hx
        | node r b =>
          dsimp only
          by_cases hr : r = r₀
          · subst hr
            rcases hx with ⟨_, rfl⟩ | hlt
            · simp
            · omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
            rcases hx with ⟨rfl, _⟩ | hlt
            · exact (hr rfl).elim
            · ext1
              change BowtiePoset.node (r₀ + 1 + (r - (r₀ + 1))) b = BowtiePoset.node r b
              congr 1
              omega
      map_rel_iff' := by
        intro y₁ y₂
        cases y₁ with
        | bot =>
          cases y₂ with
          | bot => simp
          | node d₂ b₂ =>
            change BowtiePoset.node r₀ a₀ ≤ BowtiePoset.node (r₀ + 1 + d₂) b₂ ↔
              (.bot : BowtiePoset n) ≤ BowtiePoset.node d₂ b₂
            simp only [node_le_node_bowtiePoset_iff]
            exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr (by omega)⟩
        | node d₁ b₁ =>
          cases y₂ with
          | bot =>
            change BowtiePoset.node (r₀ + 1 + d₁) b₁ ≤ BowtiePoset.node r₀ a₀ ↔
              BowtiePoset.node d₁ b₁ ≤ .bot
            simp only [node_le_node_bowtiePoset_iff, node_le_bot_bowtiePoset_iff, iff_false]
            rintro (⟨hEq, _⟩ | hlt) <;> omega
          | node d₂ b₂ =>
            change BowtiePoset.node (r₀ + 1 + d₁) b₁ ≤ BowtiePoset.node (r₀ + 1 + d₂) b₂ ↔
              BowtiePoset.node d₁ b₁ ≤ BowtiePoset.node d₂ b₂
            simp only [node_le_node_bowtiePoset_iff]
            omega }

/-- The generalized bowtie poset `BowtiePoset n` is upper homogeneous. -/
instance instIsUphoBowtiePoset (n : ℕ) : IsUpho (BowtiePoset n) where
  nonempty_orderIso_Ici
    | .bot => ⟨bowtieIciBotOrderIso n⟩
    | .node r₀ a₀ => ⟨bowtieIciNodeOrderIso r₀ a₀⟩

/-- For `2 ≤ n`, the rank-`2` elements `node 1 0` and `node 1 1` in `BowtiePoset n` have no
greatest lower bound, so `BowtiePoset n` is not a meet-semilattice. -/
theorem not_exists_isGLB_bowtiePoset {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ m : BowtiePoset n,
      IsGLB ({BowtiePoset.node 1 ⟨0, by omega⟩, BowtiePoset.node 1 ⟨1, by omega⟩} :
        Set (BowtiePoset n)) m := by
  rintro ⟨m, hm⟩
  let a₀ : BowtiePoset n := .node 0 ⟨0, by omega⟩
  let a₁ : BowtiePoset n := .node 0 ⟨1, by omega⟩
  have ha₀ : a₀ ∈ lowerBounds ({.node 1 ⟨0, by omega⟩, .node 1 ⟨1, by omega⟩} :
      Set (BowtiePoset n)) := by
    rintro x (rfl | rfl) <;> exact Or.inr Nat.zero_lt_one
  have ha₁ : a₁ ∈ lowerBounds ({.node 1 ⟨0, by omega⟩, .node 1 ⟨1, by omega⟩} :
      Set (BowtiePoset n)) := by
    rintro x (rfl | rfl) <;> exact Or.inr Nat.zero_lt_one
  have h0m : a₀ ≤ m := hm.2 ha₀
  have h1m : a₁ ≤ m := hm.2 ha₁
  have hmp₀ : m ≤ .node 1 ⟨0, by omega⟩ := hm.1 (Set.mem_insert _ _)
  have hmp₁ : m ≤ .node 1 ⟨1, by omega⟩ :=
    hm.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  cases m with
  | bot => exact h0m
  | node r c =>
    rcases hmp₀ with ⟨rfl, hc0⟩ | hr1
    · rcases hmp₁ with ⟨_, hc1⟩ | hr1'
      · exact Nat.zero_ne_one (congrArg Fin.val (hc0.symm.trans hc1))
      · omega
    · have hr0 : r = 0 := by omega
      subst hr0
      rcases h0m with ⟨_, hc0⟩ | hlt0
      · rcases h1m with ⟨_, hc1⟩ | hlt1
        · exact Nat.zero_ne_one (congrArg Fin.val (hc0.trans hc1.symm))
        · omega
      · omega

/-- Specialization to `n = 2`: the classical bowtie poset `BowtiePoset 2` is not a
meet-semilattice. -/
theorem not_exists_isGLB_bowtiePoset_two :
    ¬ ∃ m : BowtiePoset 2,
      IsGLB ({BowtiePoset.node 1 0, BowtiePoset.node 1 1} : Set (BowtiePoset 2)) m :=
  not_exists_isGLB_bowtiePoset (n := 2) (by decide)

private lemma bowtie_num_commute_denom {R : Type*} [Ring R] (k : ℕ) :
    (1 + (k : R) • (PowerSeries.X : R⟦X⟧)) * (1 - PowerSeries.X) =
      (1 - PowerSeries.X) * (1 + (k : R) • PowerSeries.X) := by
  rw [Nat.cast_smul_eq_nsmul R k PowerSeries.X]
  simp only [mul_sub, sub_mul, add_mul, mul_add, smul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one]
  abel

/-- Clearing the denominator `1 - X` of `rankGenFun R (BowtiePoset n)` for `1 ≤ n`:
`rankGenFun R (BowtiePoset n) * (1 - X) = 1 + ((n - 1 : ℕ) : R) • X`. -/
theorem rankGenFun_bowtiePoset_mul_one_sub_X (R : Type*) [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    rankGenFun R (BowtiePoset n) * (1 - PowerSeries.X) =
      1 + ((n - 1 : ℕ) : R) • PowerSeries.X := by
  ext i
  cases i with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  | succ i =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X]
    cases i with
    | zero =>
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X, Nat.cast_sub hn]
    | succ i =>
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X]

/-- Ring-subtraction form `rankGenFun R (BowtiePoset n) * (1 - X) = 1 + ((n : R) - 1) • X`,
valid for every `n : ℕ`. -/
theorem rankGenFun_bowtiePoset_mul_one_sub_X' (R : Type*) [Ring R] (n : ℕ) :
    rankGenFun R (BowtiePoset n) * (1 - PowerSeries.X) =
      1 + ((n : R) - 1) • PowerSeries.X := by
  ext i
  cases i with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  | succ i =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X]
    cases i with
    | zero =>
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
    | succ i =>
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X]

/-- Left-multiplied form `(1 - X) * rankGenFun R (BowtiePoset n) = 1 + ((n - 1 : ℕ) : R) • X`
for `1 ≤ n`. -/
theorem one_sub_X_mul_rankGenFun_bowtiePoset (R : Type*) [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X) * rankGenFun R (BowtiePoset n) =
      1 + ((n - 1 : ℕ) : R) • PowerSeries.X := by
  ext i
  cases i with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  | succ i =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
    cases i with
    | zero =>
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X, Nat.cast_sub hn]
    | succ i =>
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X]

/-- Over any ring `R` and `1 ≤ n`,
`rankGenFun R (BowtiePoset n) = (1 + ((n - 1 : ℕ) : R) • X) * invOfUnit (1 - X) 1`. -/
theorem rankGenFun_bowtiePoset_eq_mul_invOfUnit (R : Type*) [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    rankGenFun R (BowtiePoset n) =
      (1 + ((n - 1 : ℕ) : R) • PowerSeries.X) * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
  calc
    rankGenFun R (BowtiePoset n)
        = rankGenFun R (BowtiePoset n) *
            ((1 - PowerSeries.X) * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) := by
      rw [PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one]
    _ = (rankGenFun R (BowtiePoset n) * (1 - PowerSeries.X)) *
          PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := (mul_assoc _ _ _).symm
    _ = (1 + ((n - 1 : ℕ) : R) • PowerSeries.X) * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
      rw [rankGenFun_bowtiePoset_mul_one_sub_X R hn]

/-- Over any field `K` and `1 ≤ n`,
`rankGenFun K (BowtiePoset n) = (1 + ((n - 1 : ℕ) : K) • X) * (1 - X)⁻¹`. -/
theorem rankGenFun_bowtiePoset_eq_mul_inv (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    rankGenFun K (BowtiePoset n) =
      (1 + ((n - 1 : ℕ) : K) • PowerSeries.X) * (1 - PowerSeries.X)⁻¹ := by
  rw [rankGenFun_bowtiePoset_eq_mul_invOfUnit K hn, PowerSeries.invOfUnit_eq' _ 1 (by simp)]

/-- Over any ring `R` and `1 ≤ n`,
`charGenFun R (BowtiePoset n) = (1 - X) * invOfUnit (1 + ((n - 1 : ℕ) : R) • X) 1`. -/
theorem charGenFun_bowtiePoset_eq_mul_invOfUnit (R : Type*) [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    charGenFun R (BowtiePoset n) =
      (1 - PowerSeries.X) *
        PowerSeries.invOfUnit (1 + ((n - 1 : ℕ) : R) • PowerSeries.X) 1 := by
  let A : R⟦X⟧ := 1 + ((n - 1 : ℕ) : R) • PowerSeries.X
  let B : R⟦X⟧ := 1 - PowerSeries.X
  have hconstA : PowerSeries.constantCoeff A = 1 :=
    constantCoeff_one_add_smul_X ((n - 1 : ℕ) : R)
  have hAg : A * charGenFun R (BowtiePoset n) = B := by
    calc
      A * charGenFun R (BowtiePoset n)
          = (B * rankGenFun R (BowtiePoset n)) * charGenFun R (BowtiePoset n) := by
        rw [one_sub_X_mul_rankGenFun_bowtiePoset R hn]
      _ = B * (rankGenFun R (BowtiePoset n) * charGenFun R (BowtiePoset n)) := mul_assoc _ _ _
      _ = B := by rw [rankGenFun_mul_charGenFun, mul_one]
  have hg_left : charGenFun R (BowtiePoset n) = PowerSeries.invOfUnit A 1 * B := by
    calc
      charGenFun R (BowtiePoset n)
          = (PowerSeries.invOfUnit A 1 * A) * charGenFun R (BowtiePoset n) := by
        rw [PowerSeries.invOfUnit_mul A 1 hconstA, one_mul]
      _ = PowerSeries.invOfUnit A 1 * (A * charGenFun R (BowtiePoset n)) := mul_assoc _ _ _
      _ = PowerSeries.invOfUnit A 1 * B := by rw [hAg]
  have hcomm_inv : PowerSeries.invOfUnit A 1 * B = B * PowerSeries.invOfUnit A 1 := by
    calc
      PowerSeries.invOfUnit A 1 * B
          = (PowerSeries.invOfUnit A 1 * B) * (A * PowerSeries.invOfUnit A 1) := by
        rw [PowerSeries.mul_invOfUnit A 1 hconstA, mul_one]
      _ = PowerSeries.invOfUnit A 1 * (B * A) * PowerSeries.invOfUnit A 1 := by
        simp only [mul_assoc]
      _ = PowerSeries.invOfUnit A 1 * (A * B) * PowerSeries.invOfUnit A 1 := by
        rw [← bowtie_num_commute_denom (n - 1)]
      _ = (PowerSeries.invOfUnit A 1 * A) * (B * PowerSeries.invOfUnit A 1) := by
        simp only [mul_assoc]
      _ = B * PowerSeries.invOfUnit A 1 := by
        rw [PowerSeries.invOfUnit_mul A 1 hconstA, one_mul]
  exact hg_left.trans hcomm_inv

/-- Clearing the denominator `1 + ((n - 1 : ℕ) : R) • X` of `charGenFun R (BowtiePoset n)` for
`1 ≤ n`: `charGenFun R (BowtiePoset n) * (1 + ((n - 1 : ℕ) : R) • X) = 1 - X`. -/
theorem charGenFun_bowtiePoset_mul_one_add (R : Type*) [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    charGenFun R (BowtiePoset n) * (1 + ((n - 1 : ℕ) : R) • PowerSeries.X) =
      1 - PowerSeries.X := by
  have hconstA :
      PowerSeries.constantCoeff (1 + ((n - 1 : ℕ) : R) • (PowerSeries.X : R⟦X⟧)) = 1 :=
    constantCoeff_one_add_smul_X ((n - 1 : ℕ) : R)
  rw [charGenFun_bowtiePoset_eq_mul_invOfUnit R hn, mul_assoc,
    PowerSeries.invOfUnit_mul _ 1 hconstA, mul_one]

/-- Over any field `K` and `1 ≤ n`,
`charGenFun K (BowtiePoset n) = (1 - X) * (1 + ((n - 1 : ℕ) : K) • X)⁻¹`. -/
theorem charGenFun_bowtiePoset_eq_mul_inv (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    charGenFun K (BowtiePoset n) =
      (1 - PowerSeries.X) * (1 + ((n - 1 : ℕ) : K) • PowerSeries.X)⁻¹ := by
  rw [charGenFun_bowtiePoset_eq_mul_invOfUnit K hn,
    PowerSeries.invOfUnit_eq' _ 1 (constantCoeff_one_add_smul_X ((n - 1 : ℕ) : K))]

end Bowtie

end Papers.arxiv_2202_12103
