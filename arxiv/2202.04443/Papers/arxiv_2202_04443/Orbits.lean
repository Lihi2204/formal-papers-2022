module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hines, "From a conjecture of Collatz
   to Thompson's group F, via a conjunction of Girard", arXiv:2202.04443,
   https://arxiv.org/abs/2202.04443. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04443.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Orbits of the Associator and Congruential Functions

This module formalizes Lemma `assocOrbits-lem` (Section 1.2) and Section 2.1 (`cf-def`,
congruentiality of $\rho, \lambda, \alpha$ and closure under composition, inverses, and Girard's
conjunction) of Peter M. Hines, *"From a conjecture of Collatz to Thompson's group $\mathcal{F}$,
via a conjunction of Girard"* (`arXiv:2202.04443`). All results are proved under standard Lean
axioms.

## Main declarations

- `alpha_fixedPoint_iff`, `alpha_inv_fixedPoint_iff`: unique fixed point `0` of `alpha` and
  `alpha⁻¹`, deduced via `lambda_eq_rho_iff`.
- `IsOrbitLocalMin`, `IsOrbitLocalMax`, `IsTwoSidedOrbitLocalMin`, `IsTwoSidedOrbitLocalMax`:
  local extremum predicates on one-sided (`ℕ`-indexed) and two-sided (`ℤ`-indexed) orbits.
- `assocOrbits_forward_literal_disproof`, `assocOrbits_forward_nonneg_min_disproof`:
  disproofs of the literal forward-`alpha` local-minimum equivalence (`Even n`) in Lemma
  `assocOrbits-lem`.
- `alpha_forward_strictMono_of_ne_three_mod_four`, `alpha_forward_localMin_iff`,
  `alpha_forward_no_localMax`, `alpha_forward_orbit_infinite`: sharp forward `alpha`-orbit
  characterization (`n % 4 = 3`).
- `alphaInv_forward_strictMono_of_odd`, `alphaInv_forward_localMin_iff`,
  `alphaInv_forward_no_localMax`, `alphaInv_forward_orbit_infinite`: faithful forward
  `alpha⁻¹`-orbit characterization (`Even n`).
- `alpha_zpow_unique_localMin`, `alpha_zpow_no_localMax`, `alpha_zpow_orbit_infinite`,
  `perm_nat_orbit_infinite_iff_zpow`, `originalCollatzConjecture_iff_zpow`: two-sided `ℤ`-orbit
  characterization and equivalence between one-sided and two-sided orbit infinitude.
- `IsCongruentialLiteral`, `not_isCongruentialLiteral_of_injective`: disproof of the literal
  `< K` coefficient bound in Definition `cf-def` for every injective function on `ℕ`.
- `IsCongruential`, `IsCongruential.comp`, `IsCongruential.perm_inv`,
  `IsCongruential.girardStar`, `IsCongruential.starThree`, `congruentialPermSubgroup`: repaired
  Conway congruentiality, closure under composition, permutation inverses, `⋆`, and `starThree`,
  and the subgroup of congruential permutations.

## Source correspondence

- `arXiv_version.tex`:
  - Lemma `assocOrbits-lem` (`L235-244`): `alpha_fixedPoint_iff`, `alpha_inv_fixedPoint_iff`,
    `assocOrbits_forward_literal_disproof`, `alpha_forward_localMin_iff`,
    `alphaInv_forward_localMin_iff`, `alpha_zpow_unique_localMin`,
    `alpha_forward_orbit_infinite`, `alphaInv_forward_orbit_infinite`,
    `alpha_zpow_orbit_infinite`
  - Definition `cf-def` (`L303-307`): `IsCongruentialLiteral`,
    `not_isCongruentialLiteral_of_injective`, `IsCongruential`
  - Closure of congruential bijections (`L310`): `isCongruential_rho`, `isCongruential_lambda`,
    `isCongruential_alpha`, `IsCongruential.comp`, `IsCongruential.perm_inv`,
    `IsCongruential.girardStar`, `IsCongruential.starThree`, `congruentialPermSubgroup`

## Formalization Notes

- Lemma `assocOrbits-lem` (`arXiv_version.tex:236`): states that the orbit of `n > 0` under
  `alpha` has a single local minimum iff `n` is even, whereas the proof proves this for the
  forward `alpha⁻¹`-orbit (`alphaInv_forward_localMin_iff`). For the forward `alpha`-orbit, the
  exact condition is `n % 4 = 3` (`alpha_forward_localMin_iff`); counterexample `n = 2` (and
  `n = 1` for the boundary-inclusive variant).
- Definition `cf-def` (`arXiv_version.tex:304`): imposes `x_j, y_j < K`, under which no
  injective function `ℕ → ℕ` is congruential (`not_isCongruentialLiteral_of_injective`). Dropping
  the `< K` bound recovers Conway's definition (`IsCongruential`).
-/

public section

namespace Papers.arxiv_2202_04443

/-! ### 1. Fixed Points and Local Extrema on Orbits -/

/-- `0` is the unique fixed point of `alpha⁻¹`, deduced via `alpha⁻¹ = rho * lambda⁻¹` and the
no-coincidence lemma `lambda_eq_rho_iff`. -/
theorem alpha_inv_fixedPoint_iff (n : ℕ) : alpha⁻¹ n = n ↔ n = 0 := by
  rw [alpha_inv_def, Equiv.Perm.mul_apply]
  have hlam : lambda (lambda⁻¹ n) = n := by
    rw [Equiv.Perm.inv_def]; exact lambda.apply_symm_apply n
  constructor
  · intro h
    have h0 : lambda⁻¹ n = 0 := (lambda_eq_rho_iff (lambda⁻¹ n)).mp (hlam.trans h.symm)
    rw [← hlam, h0, lambda_zero]
  · rintro rfl
    have h0 : lambda⁻¹ 0 = 0 :=
      lambda.injective (by rw [Equiv.Perm.inv_def, lambda.apply_symm_apply, lambda_zero])
    rw [h0, rho_zero]

/-- `0` is the unique fixed point of `alpha`. -/
theorem alpha_fixedPoint_iff (n : ℕ) : alpha n = n ↔ n = 0 := by
  have h : alpha n = n ↔ alpha⁻¹ n = n := by
    constructor
    · intro ha
      have h1 := congrArg (fun x ↦ alpha⁻¹ x) ha
      simpa using h1.symm
    · intro ha
      have h1 := congrArg (fun x ↦ alpha x) ha
      simpa using h1.symm
  exact h.trans (alpha_inv_fixedPoint_iff n)

/-- Strict interior local minimum of a one-sided sequence `s : ℕ → ℕ` at index `k`. -/
def IsOrbitLocalMin (s : ℕ → ℕ) (k : ℕ) : Prop :=
  0 < k ∧ s k < s (k - 1) ∧ s k < s (k + 1)

/-- Strict interior local maximum of a one-sided sequence `s : ℕ → ℕ` at index `k`. -/
def IsOrbitLocalMax (s : ℕ → ℕ) (k : ℕ) : Prop :=
  0 < k ∧ s (k - 1) < s k ∧ s (k + 1) < s k

/-- Strict local minimum of a two-sided sequence `s : ℤ → ℕ` at index `k`. -/
def IsTwoSidedOrbitLocalMin (s : ℤ → ℕ) (k : ℤ) : Prop :=
  s k < s (k - 1) ∧ s k < s (k + 1)

/-- Strict local maximum of a two-sided sequence `s : ℤ → ℕ` at index `k`. -/
def IsTwoSidedOrbitLocalMax (s : ℤ → ℕ) (k : ℤ) : Prop :=
  s (k - 1) < s k ∧ s (k + 1) < s k

/-- Characterization of `IsOrbitLocalMin`. -/
@[simp] theorem isOrbitLocalMin_iff (s : ℕ → ℕ) (k : ℕ) :
    IsOrbitLocalMin s k ↔ 0 < k ∧ s k < s (k - 1) ∧ s k < s (k + 1) :=
  Iff.rfl

/-- Characterization of `IsOrbitLocalMax`. -/
@[simp] theorem isOrbitLocalMax_iff (s : ℕ → ℕ) (k : ℕ) :
    IsOrbitLocalMax s k ↔ 0 < k ∧ s (k - 1) < s k ∧ s (k + 1) < s k :=
  Iff.rfl

/-- Characterization of `IsTwoSidedOrbitLocalMin`. -/
@[simp] theorem isTwoSidedOrbitLocalMin_iff (s : ℤ → ℕ) (k : ℤ) :
    IsTwoSidedOrbitLocalMin s k ↔ s k < s (k - 1) ∧ s k < s (k + 1) :=
  Iff.rfl

/-- Characterization of `IsTwoSidedOrbitLocalMax`. -/
@[simp] theorem isTwoSidedOrbitLocalMax_iff (s : ℤ → ℕ) (k : ℤ) :
    IsTwoSidedOrbitLocalMax s k ↔ s (k - 1) < s k ∧ s (k + 1) < s k :=
  Iff.rfl

private lemma unique_localMin_of_dec_then_inc {s : ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    (hdec : ∀ j < k, s (j + 1) < s j) (hinc : ∀ r : ℕ, s (k + r) < s (k + r + 1)) :
    ∃! i : ℕ, IsOrbitLocalMin s i := by
  refine ⟨k, ⟨hk, ?_, by simpa using hinc 0⟩, ?_⟩
  · have hprev := hdec (k - 1) (by omega)
    rwa [Nat.sub_add_cancel hk] at hprev
  · intro j hj
    rw [isOrbitLocalMin_iff] at hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hdec j hlt; omega
    · have hstep := hinc (j - 1 - k)
      rw [show k + (j - 1 - k) = j - 1 by omega, show j - 1 + 1 = j by omega] at hstep
      omega

private lemma no_localMin_of_strictMono {s : ℕ → ℕ} (hsm : StrictMono s) (k : ℕ) :
    ¬ IsOrbitLocalMin s k := by
  rw [isOrbitLocalMin_iff]
  rintro ⟨hk, hprev, _⟩
  have hlt : s (k - 1) < s k := hsm (by omega)
  omega

/-! ### 2. Forward Orbits of `alpha` -/

private lemma alpha_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < alpha n := by
  by_contra h
  have h0 : alpha n = alpha 0 := by rw [alpha_zero]; omega
  exact absurd (alpha.injective h0) (by omega)

private lemma alpha_pow_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < (alpha ^ k) n := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact alpha_pos_of_pos ih

private lemma alpha_step_of_ne_three_mod_four {n : ℕ} (hn : 0 < n) (hmod : n % 4 ≠ 3) :
    n < alpha n ∧ (alpha n) % 2 = 0 := by
  rw [alpha_apply_formula]; split_ifs <;> omega

private lemma alpha_step_of_three_mod_four {n : ℕ} (hmod : n % 4 = 3) :
    alpha n < n ∧ 0 < alpha n ∧ (alpha n) % 2 = 1 := by
  rw [alpha_apply_formula]; split_ifs <;> omega

private lemma alpha_pow_step_of_ne_three_mod_four {n : ℕ} (hn : 0 < n) (hmod : n % 4 ≠ 3) :
    ∀ k : ℕ, (alpha ^ k) n < (alpha ^ (k + 1)) n ∧ ((alpha ^ k) n) % 4 ≠ 3 := by
  intro k
  induction k with
  | zero => simpa using And.intro (alpha_step_of_ne_three_mod_four hn hmod).1 hmod
  | succ k ih =>
    have hprev := alpha_step_of_ne_three_mod_four (alpha_pow_pos hn k) ih.2
    have hmod' : ((alpha ^ (k + 1)) n) % 4 ≠ 3 := by
      rw [pow_succ', Equiv.Perm.mul_apply]; omega
    refine ⟨?_, hmod'⟩
    conv_rhs => rw [pow_succ', Equiv.Perm.mul_apply]
    exact (alpha_step_of_ne_three_mod_four (alpha_pow_pos hn (k + 1)) hmod').1

/-- For `0 < n` with `n % 4 ≠ 3`, the forward `alpha`-orbit of `n` is strictly increasing. -/
theorem alpha_forward_strictMono_of_ne_three_mod_four {n : ℕ} (hn : 0 < n) (hmod : n % 4 ≠ 3) :
    StrictMono (fun k : ℕ ↦ (alpha ^ k) n) :=
  strictMono_nat_of_lt_succ fun k ↦ (alpha_pow_step_of_ne_three_mod_four hn hmod k).1

private lemma alpha_exists_mod_four_eq_one {n : ℕ} (hn : 0 < n) (hmod : n % 4 = 3) :
    ∃ k : ℕ, 0 < k ∧
      (∀ j < k, (alpha ^ (j + 1)) n < (alpha ^ j) n) ∧
      ((alpha ^ k) n) % 4 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hs := alpha_step_of_three_mod_four hmod
    by_cases hm : (alpha n) % 4 = 1
    · refine ⟨1, Nat.one_pos, ?_, by simpa using hm⟩
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0; simpa using hs.1
    · rcases ih (alpha n) hs.1 hs.2.1 (by omega) with ⟨k', hk', hdec, h1⟩
      refine ⟨k' + 1, Nat.succ_pos k', ?_, by simpa [pow_succ, Equiv.Perm.mul_apply] using h1⟩
      intro j hj
      cases j with
      | zero => simpa using hs.1
      | succ j' => simpa [pow_succ, Equiv.Perm.mul_apply] using hdec j' (by omega)

/-- Sharp characterization of local minima on forward `alpha`-orbits: for `0 < n`, the forward
orbit `k ↦ (alpha ^ k) n` has a unique interior local minimum iff `n % 4 = 3`. -/
theorem alpha_forward_localMin_iff {n : ℕ} (hn : 0 < n) :
    (∃! k : ℕ, IsOrbitLocalMin (fun i ↦ (alpha ^ i) n) k) ↔ n % 4 = 3 := by
  constructor
  · rintro ⟨k, hk, _⟩
    by_contra hmod
    exact no_localMin_of_strictMono (alpha_forward_strictMono_of_ne_three_mod_four hn hmod) k hk
  · intro hmod
    rcases alpha_exists_mod_four_eq_one hn hmod with ⟨k, hkpos, hdec, h1⟩
    refine unique_localMin_of_dec_then_inc hkpos hdec fun r ↦ ?_
    have hstep := (alpha_pow_step_of_ne_three_mod_four (alpha_pow_pos hn k) (by omega) r).1
    have h1eq : (alpha ^ (k + r)) n = (alpha ^ r) ((alpha ^ k) n) := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply]
    have h2eq : (alpha ^ (k + r + 1)) n = (alpha ^ (r + 1)) ((alpha ^ k) n) := by
      rw [show k + r + 1 = (r + 1) + k by omega, pow_add, Equiv.Perm.mul_apply]
    rw [h1eq, h2eq]
    exact hstep

/-- Existence form of `alpha_forward_localMin_iff`: for `0 < n`, the forward `alpha`-orbit has an
interior local minimum iff `n % 4 = 3`. -/
theorem alpha_forward_exists_localMin_iff {n : ℕ} (hn : 0 < n) :
    (∃ k : ℕ, IsOrbitLocalMin (fun i ↦ (alpha ^ i) n) k) ↔ n % 4 = 3 := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra hmod
    exact no_localMin_of_strictMono (alpha_forward_strictMono_of_ne_three_mod_four hn hmod) k hk
  · intro hmod
    rcases (alpha_forward_localMin_iff hn).mpr hmod with ⟨k, hk, _⟩
    exact ⟨k, hk⟩

/-- Disproof of the literal forward-`alpha` local-minimum equivalence (`Even n`): for `n = 2`,
the forward `alpha`-orbit is strictly increasing and has no interior local minimum. -/
theorem assocOrbits_forward_literal_disproof :
    ¬ (∀ n : ℕ, 0 < n →
      ((∃! k : ℕ, IsOrbitLocalMin (fun i ↦ (alpha ^ i) n) k) ↔ Even n)) := by
  intro h
  have hmod : (2 : ℕ) % 4 = 3 :=
    (alpha_forward_localMin_iff (by omega)).mp ((h 2 (by omega)).mpr ⟨1, rfl⟩)
  omega

/-- Disproof of the boundary-inclusive (`k ≥ 0`) forward-`alpha` local-minimum equivalence: for
odd `n = 1`, the orbit `1 < 2 < 4 < ...` attains a unique local minimum at `k = 0`. -/
theorem assocOrbits_forward_nonneg_min_disproof :
    ¬ (∀ n : ℕ, 0 < n →
      ((∃! k : ℕ, (0 < k → (alpha ^ k) n < (alpha ^ (k - 1)) n) ∧
        (alpha ^ k) n < (alpha ^ (k + 1)) n) ↔ Even n)) := by
  intro h
  have hsm := alpha_forward_strictMono_of_ne_three_mod_four (n := 1) (by omega) (by omega)
  have huniq : ∃! k : ℕ,
      (0 < k → (alpha ^ k) 1 < (alpha ^ (k - 1)) 1) ∧
      (alpha ^ k) 1 < (alpha ^ (k + 1)) 1 := by
    refine ⟨0, ⟨fun h0 ↦ absurd h0 (by omega), hsm (by omega)⟩, fun k hk ↦ ?_⟩
    by_contra hne
    have hlt1 : (alpha ^ k) 1 < (alpha ^ (k - 1)) 1 := hk.1 (by omega)
    have hlt2 : (alpha ^ (k - 1)) 1 < (alpha ^ k) 1 := hsm (by omega)
    omega
  rcases (h 1 (by omega)).mp huniq with ⟨r, hr⟩
  omega

/-- No forward `alpha`-orbit of a positive integer has an interior local maximum. -/
theorem alpha_forward_no_localMax {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ¬ IsOrbitLocalMax (fun i ↦ (alpha ^ i) n) k := by
  rw [isOrbitLocalMax_iff]
  rintro ⟨hk, hprev, hnext⟩
  set m := (alpha ^ (k - 1)) n
  have hmpos : 0 < m := alpha_pow_pos hn (k - 1)
  have hsk : (alpha ^ k) n = alpha m := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
  have hsk1 : (alpha ^ (k + 1)) n = alpha (alpha m) := by
    rw [pow_succ', Equiv.Perm.mul_apply, hsk]
  rw [hsk] at hprev hnext
  rw [hsk1] at hnext
  have hmne : m % 4 ≠ 3 := fun h3 ↦ by
    have := (alpha_step_of_three_mod_four h3).1; omega
  have hstep1 := alpha_step_of_ne_three_mod_four hmpos hmne
  have hstep2 := alpha_step_of_ne_three_mod_four (alpha_pos_of_pos hmpos) (by omega)
  omega

/-- Every positive integer has an infinite forward `alpha`-orbit. -/
theorem alpha_forward_orbit_infinite {n : ℕ} (hn : 0 < n) :
    (Set.range fun k : ℕ ↦ (alpha ^ k) n).Infinite := by
  by_cases hmod : n % 4 = 3
  · rcases alpha_exists_mod_four_eq_one hn hmod with ⟨k, _, _, h1⟩
    have hsm := alpha_forward_strictMono_of_ne_three_mod_four (alpha_pow_pos hn k) (by omega)
    refine (Set.infinite_range_of_injective hsm.injective).mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨r + k, by dsimp only; rw [pow_add, Equiv.Perm.mul_apply]⟩
  · exact Set.infinite_range_of_injective
      (alpha_forward_strictMono_of_ne_three_mod_four hn hmod).injective

/-! ### 3. Forward Orbits of `alpha⁻¹` -/

private lemma alphaInv_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < alpha⁻¹ n := by
  by_contra h
  have h0 : alpha⁻¹ n = alpha⁻¹ 0 := by rw [alpha_inv_zero]; omega
  exact absurd (alpha⁻¹.injective h0) (by omega)

private lemma alphaInv_pow_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < (alpha⁻¹ ^ k) n := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact alphaInv_pos_of_pos ih

private lemma alphaInv_step_of_odd {n : ℕ} (hodd : n % 2 = 1) :
    n < alpha⁻¹ n ∧ (alpha⁻¹ n) % 4 = 3 := by
  rw [alpha_inv_apply_formula]; split_ifs <;> omega

private lemma alphaInv_step_of_even {n : ℕ} (hn : 0 < n) (heven : n % 2 = 0) :
    alpha⁻¹ n < n ∧ 0 < alpha⁻¹ n := by
  rw [alpha_inv_apply_formula]; split_ifs <;> omega

private lemma alphaInv_pow_step_of_odd {n : ℕ} (hodd : n % 2 = 1) :
    ∀ k : ℕ, (alpha⁻¹ ^ k) n < (alpha⁻¹ ^ (k + 1)) n ∧ ((alpha⁻¹ ^ k) n) % 2 = 1 := by
  intro k
  induction k with
  | zero => simpa using And.intro (alphaInv_step_of_odd hodd).1 hodd
  | succ k ih =>
    have hprev := alphaInv_step_of_odd ih.2
    have hodd' : ((alpha⁻¹ ^ (k + 1)) n) % 2 = 1 := by
      rw [pow_succ', Equiv.Perm.mul_apply]; omega
    refine ⟨?_, hodd'⟩
    conv_rhs => rw [pow_succ', Equiv.Perm.mul_apply]
    exact (alphaInv_step_of_odd hodd').1

/-- For odd `n`, the forward `alpha⁻¹`-orbit of `n` is strictly increasing. -/
theorem alphaInv_forward_strictMono_of_odd {n : ℕ} (hn : n % 2 = 1) :
    StrictMono (fun k : ℕ ↦ (alpha⁻¹ ^ k) n) :=
  strictMono_nat_of_lt_succ fun k ↦ (alphaInv_pow_step_of_odd hn k).1

private lemma alphaInv_exists_mod_four_eq_one {n : ℕ} (hn : 0 < n) (heven : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧
      (∀ j < k, (alpha⁻¹ ^ (j + 1)) n < (alpha⁻¹ ^ j) n) ∧
      ((alpha⁻¹ ^ k) n) % 4 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hs := alphaInv_step_of_even hn heven
    by_cases h4 : n % 4 = 2
    · have hm1 : (alpha⁻¹ n) % 4 = 1 := by
        rw [alpha_inv_apply_formula]; split_ifs <;> omega
      refine ⟨1, Nat.one_pos, ?_, by simpa using hm1⟩
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0; simpa using hs.1
    · have hm_even : (alpha⁻¹ n) % 2 = 0 := by
        rw [alpha_inv_apply_formula]; split_ifs <;> omega
      rcases ih (alpha⁻¹ n) hs.1 hs.2 hm_even with ⟨k', hk', hdec, h1⟩
      refine ⟨k' + 1, Nat.succ_pos k', ?_, by simpa [pow_succ, Equiv.Perm.mul_apply] using h1⟩
      intro j hj
      cases j with
      | zero => simpa using hs.1
      | succ j' => simpa [pow_succ, Equiv.Perm.mul_apply] using hdec j' (by omega)

/-- Faithful forward `alpha⁻¹`-orbit characterization: for `0 < n`, the forward orbit
`k ↦ (alpha⁻¹ ^ k) n` has a unique interior local minimum iff `Even n`. -/
theorem alphaInv_forward_localMin_iff {n : ℕ} (hn : 0 < n) :
    (∃! k : ℕ, IsOrbitLocalMin (fun i ↦ (alpha⁻¹ ^ i) n) k) ↔ Even n := by
  rw [Nat.even_iff]
  constructor
  · rintro ⟨k, hk, _⟩
    by_contra heven
    exact no_localMin_of_strictMono (alphaInv_forward_strictMono_of_odd (n := n) (by omega)) k hk
  · intro heven
    rcases alphaInv_exists_mod_four_eq_one hn heven with ⟨k, hkpos, hdec, h1⟩
    refine unique_localMin_of_dec_then_inc hkpos hdec fun r ↦ ?_
    have hstep := (alphaInv_pow_step_of_odd (n := (alpha⁻¹ ^ k) n) (by omega) r).1
    have h1eq : (alpha⁻¹ ^ (k + r)) n = (alpha⁻¹ ^ r) ((alpha⁻¹ ^ k) n) := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply]
    have h2eq : (alpha⁻¹ ^ (k + r + 1)) n = (alpha⁻¹ ^ (r + 1)) ((alpha⁻¹ ^ k) n) := by
      rw [show k + r + 1 = (r + 1) + k by omega, pow_add, Equiv.Perm.mul_apply]
    rw [h1eq, h2eq]
    exact hstep

/-- Existence form of `alphaInv_forward_localMin_iff`: for `0 < n`, the forward `alpha⁻¹`-orbit
has an interior local minimum iff `Even n`. -/
theorem alphaInv_forward_exists_localMin_iff {n : ℕ} (hn : 0 < n) :
    (∃ k : ℕ, IsOrbitLocalMin (fun i ↦ (alpha⁻¹ ^ i) n) k) ↔ Even n := by
  constructor
  · rintro ⟨k, hk⟩
    rw [Nat.even_iff]
    by_contra heven
    exact no_localMin_of_strictMono (alphaInv_forward_strictMono_of_odd (n := n) (by omega)) k hk
  · intro hev
    rcases (alphaInv_forward_localMin_iff hn).mpr hev with ⟨k, hk, _⟩
    exact ⟨k, hk⟩

/-- No forward `alpha⁻¹`-orbit of a positive integer has an interior local maximum. -/
theorem alphaInv_forward_no_localMax {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ¬ IsOrbitLocalMax (fun i ↦ (alpha⁻¹ ^ i) n) k := by
  rw [isOrbitLocalMax_iff]
  rintro ⟨hk, hprev, hnext⟩
  set m := (alpha⁻¹ ^ (k - 1)) n
  have hmpos : 0 < m := alphaInv_pow_pos hn (k - 1)
  have hsk : (alpha⁻¹ ^ k) n = alpha⁻¹ m := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
  have hsk1 : (alpha⁻¹ ^ (k + 1)) n = alpha⁻¹ (alpha⁻¹ m) := by
    rw [pow_succ', Equiv.Perm.mul_apply, hsk]
  rw [hsk] at hprev hnext
  rw [hsk1] at hnext
  have hmodd : m % 2 = 1 := by
    by_contra heven
    have := (alphaInv_step_of_even hmpos (by omega)).1; omega
  have hstep1 := alphaInv_step_of_odd hmodd
  have hstep2 := alphaInv_step_of_odd (by omega : (alpha⁻¹ m) % 2 = 1)
  omega

/-- Every positive integer has an infinite forward `alpha⁻¹`-orbit. -/
theorem alphaInv_forward_orbit_infinite {n : ℕ} (hn : 0 < n) :
    (Set.range fun k : ℕ ↦ (alpha⁻¹ ^ k) n).Infinite := by
  by_cases heven : n % 2 = 0
  · rcases alphaInv_exists_mod_four_eq_one hn heven with ⟨k, _, _, h1⟩
    have hsm := alphaInv_forward_strictMono_of_odd (n := (alpha⁻¹ ^ k) n) (by omega)
    refine (Set.infinite_range_of_injective hsm.injective).mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨r + k, by dsimp only; rw [pow_add, Equiv.Perm.mul_apply]⟩
  · exact Set.infinite_range_of_injective
      (alphaInv_forward_strictMono_of_odd (n := n) (by omega)).injective

/-! ### 4. Two-Sided `ℤ`-Orbits and Equivalence with One-Sided Orbits -/

private lemma perm_zpow_add_one {α : Type*} (f : Equiv.Perm α) (k : ℤ) (x : α) :
    (f ^ (k + 1)) x = f ((f ^ k) x) := by
  rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

private lemma perm_zpow_sub_one {α : Type*} (f : Equiv.Perm α) (k : ℤ) (x : α) :
    (f ^ (k - 1)) x = f⁻¹ ((f ^ k) x) := by
  rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]

private lemma alpha_zpow_pos {n : ℕ} (hn : 0 < n) (k : ℤ) : 0 < (alpha ^ k) n := by
  cases k with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact alpha_pow_pos hn m
  | negSucc m => rw [zpow_negSucc, ← inv_pow]; exact alphaInv_pow_pos hn (m + 1)

private lemma alpha_twoSided_localMin_iff_mod_four {m : ℕ} (hm : 0 < m) :
    (m < alpha⁻¹ m ∧ m < alpha m) ↔ m % 4 = 1 := by
  rw [alpha_apply_formula, alpha_inv_apply_formula]; split_ifs <;> omega

private lemma alpha_pow_pos_even_of_mod_four_eq_one {m : ℕ} (hm : 0 < m) (h1 : m % 4 = 1)
    {r : ℕ} (hr : 0 < r) : ((alpha ^ r) m) % 2 = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (alpha_step_of_ne_three_mod_four (alpha_pow_pos hm r)
      (alpha_pow_step_of_ne_three_mod_four hm (by omega) r).2).2

private lemma alphaInv_pow_pos_mod_four_three_of_odd {m : ℕ} (hodd : m % 2 = 1)
    {r : ℕ} (hr : 0 < r) : ((alpha⁻¹ ^ r) m) % 4 = 3 := by
  cases r with
  | zero => omega
  | succ r =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (alphaInv_step_of_odd (alphaInv_pow_step_of_odd hodd r).2).2

/-- Every positive integer has a unique local minimum on its two-sided `ℤ`-orbit under `alpha`,
occurring at the unique index `k : ℤ` with `((alpha ^ k) n) % 4 = 1`. -/
theorem alpha_zpow_unique_localMin {n : ℕ} (hn : 0 < n) :
    ∃! k : ℤ, IsTwoSidedOrbitLocalMin (fun i : ℤ ↦ (alpha ^ i) n) k := by
  have hchar : ∀ i : ℤ,
      IsTwoSidedOrbitLocalMin (fun j : ℤ ↦ (alpha ^ j) n) i ↔ ((alpha ^ i) n) % 4 = 1 := by
    intro i
    rw [isTwoSidedOrbitLocalMin_iff, perm_zpow_sub_one, perm_zpow_add_one]
    exact alpha_twoSided_localMin_iff_mod_four (alpha_zpow_pos hn i)
  have hex : ∃ k : ℤ, ((alpha ^ k) n) % 4 = 1 := by
    by_cases h1 : n % 4 = 1
    · exact ⟨0, by simpa using h1⟩
    · by_cases h3 : n % 4 = 3
      · rcases alpha_exists_mod_four_eq_one hn h3 with ⟨k, _, _, hk1⟩
        exact ⟨(k : ℤ), by simpa [zpow_natCast] using hk1⟩
      · rcases alphaInv_exists_mod_four_eq_one hn (by omega) with ⟨k, _, _, hk1⟩
        exact ⟨-(k : ℤ), by rwa [zpow_neg, zpow_natCast, ← inv_pow]⟩
  rcases hex with ⟨k, hk1⟩
  refine ⟨k, (hchar k).mpr hk1, fun j hj ↦ ?_⟩
  dsimp only at hj
  rw [hchar j] at hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set r : ℕ := (k - j).toNat
    have hval : (alpha ^ j) n = (alpha⁻¹ ^ r) ((alpha ^ k) n) := by
      rw [show j = -(r : ℤ) + k by omega, zpow_add, zpow_neg, zpow_natCast, ← inv_pow,
        Equiv.Perm.mul_apply]
    have h3 := alphaInv_pow_pos_mod_four_three_of_odd
      (m := (alpha ^ k) n) (r := r) (by omega) (by omega)
    rw [← hval] at h3; omega
  · set r : ℕ := (j - k).toNat
    have hval : (alpha ^ j) n = (alpha ^ r) ((alpha ^ k) n) := by
      rw [show j = (r : ℤ) + k by omega, zpow_add, zpow_natCast, Equiv.Perm.mul_apply]
    have h0 := alpha_pow_pos_even_of_mod_four_eq_one
      (alpha_zpow_pos hn k) hk1 (r := r) (by omega)
    rw [← hval] at h0; omega

/-- No two-sided `ℤ`-orbit of a positive integer under `alpha` has a local maximum. -/
theorem alpha_zpow_no_localMax {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ¬ IsTwoSidedOrbitLocalMax (fun i : ℤ ↦ (alpha ^ i) n) k := by
  rw [isTwoSidedOrbitLocalMax_iff, perm_zpow_sub_one, perm_zpow_add_one]
  rintro ⟨hprev, hnext⟩
  set m := (alpha ^ k) n
  have hmpos : 0 < m := alpha_zpow_pos hn k
  rw [alpha_apply_formula] at hnext
  rw [alpha_inv_apply_formula] at hprev
  split_ifs at hnext hprev <;> omega

/-- Every positive integer has an infinite two-sided `ℤ`-orbit under `alpha`. -/
theorem alpha_zpow_orbit_infinite {n : ℕ} (hn : 0 < n) :
    (Set.range fun k : ℤ ↦ (alpha ^ k) n).Infinite := by
  refine (alpha_forward_orbit_infinite hn).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨(k : ℤ), by dsimp only; rw [zpow_natCast]⟩

private lemma perm_zpow_mul_eq_self {α : Type*} (f : Equiv.Perm α) {x : α} {p : ℕ}
    (hfp : (f ^ p) x = x) (q : ℤ) : (f ^ ((p : ℤ) * q)) x = x := by
  have hfpz : (f ^ (p : ℤ)) x = x := by simpa [zpow_natCast] using hfp
  have hfpz_inv : (f ^ (-(p : ℤ))) x = x := by
    have h := congrArg (fun y ↦ (f ^ (-(p : ℤ))) y) hfpz
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Equiv.Perm.one_apply] at h
    exact h.symm
  cases q with
  | ofNat m =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Int.ofNat_eq_natCast, Nat.cast_succ, mul_add, mul_one, zpow_add,
        Equiv.Perm.mul_apply, hfpz]
      simpa using ih
  | negSucc m =>
    induction m with
    | zero =>
      rw [show (p : ℤ) * Int.negSucc 0 = -(p : ℤ) by omega]
      exact hfpz_inv
    | succ m ih =>
      have hmul : (p : ℤ) * Int.negSucc (m + 1) = (p : ℤ) * Int.negSucc m + -(p : ℤ) := by
        rw [show Int.negSucc (m + 1) = Int.negSucc m + (-1) by omega, mul_add, mul_neg_one]
      rw [hmul, zpow_add, Equiv.Perm.mul_apply, hfpz_inv]
      exact ih

/-- For any permutation `f` and point `x`, the forward `ℕ`-orbit of `x` is infinite iff the
two-sided `ℤ`-orbit of `x` is infinite. -/
theorem perm_nat_orbit_infinite_iff_zpow {α : Type*} (f : Equiv.Perm α) (x : α) :
    (Set.range fun k : ℕ ↦ (f ^ k) x).Infinite ↔
      (Set.range fun k : ℤ ↦ (f ^ k) x).Infinite := by
  constructor
  · intro hinf
    refine hinf.mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨(k : ℤ), by dsimp only; rw [zpow_natCast]⟩
  · intro hinf
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hnotinj : ¬ Function.Injective fun k : ℕ ↦ (f ^ k) x := fun hinj ↦
      hfin.not_infinite (Set.infinite_range_of_injective hinj)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨i, j, hij, hne⟩
    have hper : ∃ p : ℕ, 0 < p ∧ (f ^ p) x = x := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨j - i, by omega, ?_⟩
        rw [show j = i + (j - i) by omega, pow_add, Equiv.Perm.mul_apply] at hij
        exact (f ^ i).injective hij.symm
      · refine ⟨i - j, by omega, ?_⟩
        rw [show i = j + (i - j) by omega, pow_add, Equiv.Perm.mul_apply] at hij
        exact (f ^ j).injective hij
    rcases hper with ⟨p, hp, hfp⟩
    have hsub : (Set.range fun k : ℤ ↦ (f ^ k) x) ⊆ Set.range fun k : ℕ ↦ (f ^ k) x := by
      rintro _ ⟨k, rfl⟩
      set r : ℕ := (k % (p : ℤ)).toNat
      set q : ℤ := k / (p : ℤ)
      have hrem_nonneg : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by omega)
      have hk : k = (r : ℤ) + (p : ℤ) * q := by
        have hdiv : (p : ℤ) * q + k % (p : ℤ) = k := Int.mul_ediv_add_emod k (p : ℤ)
        have hr : (r : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hrem_nonneg
        omega
      refine ⟨r, ?_⟩
      dsimp only
      conv_rhs => rw [hk, zpow_add, Equiv.Perm.mul_apply, perm_zpow_mul_eq_self f hfp q,
        zpow_natCast]
    exact hinf (hfin.subset hsub)

/-- The Original Collatz Conjecture is equivalent to the infinitude of the two-sided `ℤ`-orbit
of `8` under `rho`. -/
theorem originalCollatzConjecture_iff_zpow :
    OriginalCollatzConjecture ↔ (Set.range fun k : ℤ ↦ (rho ^ k) 8).Infinite := by
  rw [originalCollatzConjecture_def, perm_nat_orbit_infinite_iff_zpow]

/-! ### 5. Congruential Functions: Disproof of the `< K` Bound and Repaired Theory -/

/-- Literal version of the congruential function definition imposing `x j < K` and `y j < K`. -/
def IsCongruentialLiteral (f : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ x y : ℕ → ℕ,
    (∀ j < K, x j < K ∧ y j < K) ∧
    ∀ m i : ℕ, i < K → f (K * m + i) = x i * m + y i

/-- Definitional expansion of `IsCongruentialLiteral`. -/
theorem isCongruentialLiteral_def :
    IsCongruentialLiteral = fun f : ℕ → ℕ ↦
      ∃ K : ℕ, 0 < K ∧ ∃ x y : ℕ → ℕ,
        (∀ j < K, x j < K ∧ y j < K) ∧
        ∀ m i : ℕ, i < K → f (K * m + i) = x i * m + y i := by
  funext f; rw [IsCongruentialLiteral]

/-- Characterization of `IsCongruentialLiteral`. -/
@[simp] theorem isCongruentialLiteral_iff (f : ℕ → ℕ) :
    IsCongruentialLiteral f ↔
      ∃ K : ℕ, 0 < K ∧ ∃ x y : ℕ → ℕ,
        (∀ j < K, x j < K ∧ y j < K) ∧
        ∀ m i : ℕ, i < K → f (K * m + i) = x i * m + y i :=
  Iff.rfl

/-- No injective function `f : ℕ → ℕ` satisfies the literal `< K` coefficient bound
`IsCongruentialLiteral`: by pigeonhole, `f` would inject `Finset.range (2 * K)` into
`Finset.range (2 * K - 1)`. -/
theorem not_isCongruentialLiteral_of_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    ¬ IsCongruentialLiteral f := by
  rintro ⟨K, hK, x, y, hlt, hform⟩
  have hmaps : Set.MapsTo f ↑(Finset.range (2 * K)) ↑(Finset.range (2 * K - 1)) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_range] at hn ⊢
    have hi : n % K < K := Nat.mod_lt n hK
    have hm : n / K ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hK).mpr (by omega))
    have hval : f n = x (n % K) * (n / K) + y (n % K) := by
      conv_lhs => rw [← Nat.div_add_mod n K]
      exact hform (n / K) (n % K) hi
    have hxi : x (n % K) < K := (hlt (n % K) hi).1
    have hyi : y (n % K) < K := (hlt (n % K) hi).2
    have hmul : x (n % K) * (n / K) ≤ x (n % K) := by
      calc x (n % K) * (n / K) ≤ x (n % K) * 1 := Nat.mul_le_mul_left _ hm
      _ = x (n % K) := Nat.mul_one _
    rw [hval]; omega
  have hcard : (Finset.range (2 * K)).card ≤ (Finset.range (2 * K - 1)).card :=
    Finset.card_le_card_of_injOn f hmaps hf.injOn
  simp only [Finset.card_range] at hcard
  omega

/-- `rho` does not satisfy the literal `< K` congruential bound. -/
theorem not_isCongruentialLiteral_rho : ¬ IsCongruentialLiteral rho :=
  not_isCongruentialLiteral_of_injective rho.injective

/-- `lambda` does not satisfy the literal `< K` congruential bound. -/
theorem not_isCongruentialLiteral_lambda : ¬ IsCongruentialLiteral lambda :=
  not_isCongruentialLiteral_of_injective lambda.injective

/-- `alpha` does not satisfy the literal `< K` congruential bound. -/
theorem not_isCongruentialLiteral_alpha : ¬ IsCongruentialLiteral alpha :=
  not_isCongruentialLiteral_of_injective alpha.injective

/-- Conway's congruentiality predicate: `f : ℕ → ℕ` is piecewise affine on residue classes
modulo some positive integer `K`. -/
def IsCongruential (f : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ x y : ℕ → ℕ,
    ∀ m i : ℕ, i < K → f (K * m + i) = x i * m + y i

/-- Definitional expansion of `IsCongruential`. -/
theorem isCongruential_def :
    IsCongruential = fun f : ℕ → ℕ ↦
      ∃ K : ℕ, 0 < K ∧ ∃ x y : ℕ → ℕ,
        ∀ m i : ℕ, i < K → f (K * m + i) = x i * m + y i := by
  funext f; rw [IsCongruential]

/-- Characterization of `IsCongruential`. -/
@[simp] theorem isCongruential_iff (f : ℕ → ℕ) :
    IsCongruential f ↔
      ∃ K : ℕ, 0 < K ∧ ∃ x y : ℕ → ℕ,
        ∀ m i : ℕ, i < K → f (K * m + i) = x i * m + y i :=
  Iff.rfl

/-- Congruentiality is preserved by pointwise equality of functions. -/
theorem isCongruential_of_congr {f g : ℕ → ℕ} (h : ∀ n, f n = g n) (hf : IsCongruential f) :
    IsCongruential g := by
  rcases hf with ⟨K, hK, x, y, hform⟩
  exact ⟨K, hK, x, y, fun m i hi ↦ (h _).symm.trans (hform m i hi)⟩

/-- The identity function on `ℕ` is congruential. -/
theorem isCongruential_id : IsCongruential id := by
  refine ⟨1, Nat.one_pos, fun _ ↦ 1, fun _ ↦ 0, fun m i hi ↦ ?_⟩
  have hi0 : i = 0 := by omega
  subst hi0; simp

/-- Congruential functions are closed under composition. -/
theorem IsCongruential.comp {f g : ℕ → ℕ} (hf : IsCongruential f) (hg : IsCongruential g) :
    IsCongruential (f ∘ g) := by
  rcases hf with ⟨K₁, hK₁, x₁, y₁, hff⟩
  rcases hg with ⟨K₂, hK₂, x₂, y₂, hgg⟩
  let u : ℕ → ℕ := fun i ↦ (x₂ (i % K₂) * (i / K₂) + y₂ (i % K₂)) / K₁
  let v : ℕ → ℕ := fun i ↦ (x₂ (i % K₂) * (i / K₂) + y₂ (i % K₂)) % K₁
  refine ⟨K₁ * K₂, Nat.mul_pos hK₁ hK₂,
    fun i ↦ x₁ (v i) * x₂ (i % K₂),
    fun i ↦ x₁ (v i) * u i + y₁ (v i), fun m i _ ↦ ?_⟩
  have harg : K₁ * K₂ * m + i = K₂ * (K₁ * m + i / K₂) + i % K₂ := by
    have hdiv := Nat.div_add_mod i K₂
    calc K₁ * K₂ * m + i = K₁ * K₂ * m + (K₂ * (i / K₂) + i % K₂) := by rw [hdiv]
      _ = K₂ * (K₁ * m + i / K₂) + i % K₂ := by ring
  have hgval : g (K₁ * K₂ * m + i) = K₁ * (x₂ (i % K₂) * m + u i) + v i := by
    rw [harg, hgg (K₁ * m + i / K₂) (i % K₂) (Nat.mod_lt i hK₂)]
    have hdiv := Nat.div_add_mod (x₂ (i % K₂) * (i / K₂) + y₂ (i % K₂)) K₁
    calc x₂ (i % K₂) * (K₁ * m + i / K₂) + y₂ (i % K₂)
        = K₁ * (x₂ (i % K₂) * m) + (x₂ (i % K₂) * (i / K₂) + y₂ (i % K₂)) := by ring
      _ = K₁ * (x₂ (i % K₂) * m) + (K₁ * u i + v i) := by rw [← hdiv]
      _ = K₁ * (x₂ (i % K₂) * m + u i) + v i := by ring
  change f (g (K₁ * K₂ * m + i)) = _
  rw [hgval, hff (x₂ (i % K₂) * m + u i) (v i) (Nat.mod_lt _ hK₁)]
  ring

private def prefixProd (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prefixProd x k * x k

private lemma prefixProd_pos {x : ℕ → ℕ} {K : ℕ} (hx : ∀ i < K, 0 < x i) :
    0 < prefixProd x K := by
  induction K with
  | zero => exact Nat.one_pos
  | succ K ih =>
    exact Nat.mul_pos (ih fun i hi ↦ hx i (by omega)) (hx K (by omega))

private lemma dvd_prefixProd (x : ℕ → ℕ) {i K : ℕ} (hi : i < K) :
    x i ∣ prefixProd x K := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact dvd_mul_of_dvd_left (ih hlt) (x K)
    · exact dvd_mul_left (x i) (prefixProd x i)

/-- The inverse of any congruential permutation of `ℕ` is congruential. -/
theorem IsCongruential.perm_inv {f : Equiv.Perm ℕ} (hf : IsCongruential f) :
    IsCongruential (f⁻¹ : Equiv.Perm ℕ) := by
  rcases hf with ⟨K, hK, x, y, hform⟩
  have hx_pos : ∀ i < K, 0 < x i := by
    intro i hi
    by_contra h0
    have hxi : x i = 0 := by omega
    have h0' := hform 0 i hi
    have h1' := hform 1 i hi
    rw [hxi, zero_mul, zero_add] at h0' h1'
    have heq : K * 0 + i = K * 1 + i := f.injective (h0'.trans h1'.symm)
    omega
  set M : ℕ := prefixProd x K
  refine ⟨M, prefixProd_pos hx_pos, fun j ↦ K * (M / x (f⁻¹ j % K)), fun j ↦ f⁻¹ j, ?_⟩
  intro m j _
  set u := f⁻¹ j
  set i₀ := u % K
  set m₀ := u / K
  have hi₀ : i₀ < K := Nat.mod_lt u hK
  have hdiv : K * m₀ + i₀ = u := Nat.div_add_mod u K
  have hfj : x i₀ * m₀ + y i₀ = j := by
    calc x i₀ * m₀ + y i₀ = f (K * m₀ + i₀) := (hform m₀ i₀ hi₀).symm
      _ = f (f⁻¹ j) := by rw [hdiv]
      _ = j := by rw [Equiv.Perm.inv_def]; exact f.apply_symm_apply j
  have hmul : x i₀ * (M / x i₀) = M := Nat.mul_div_cancel' (dvd_prefixProd x hi₀)
  have hfwd : f (K * (M / x i₀) * m + u) = M * m + j := by
    have harg : K * (M / x i₀) * m + u = K * ((M / x i₀) * m + m₀) + i₀ := by
      rw [← hdiv]; ring
    rw [harg, hform ((M / x i₀) * m + m₀) i₀ hi₀]
    calc x i₀ * ((M / x i₀) * m + m₀) + y i₀
        = (x i₀ * (M / x i₀)) * m + (x i₀ * m₀ + y i₀) := by ring
      _ = M * m + j := by rw [hmul, hfj]
  rw [← hfwd, Equiv.Perm.inv_def]
  exact f.symm_apply_apply _

/-- Congruential permutations are closed under Girard's conjunction `⋆`. -/
theorem IsCongruential.girardStar {f g : Equiv.Perm ℕ}
    (hf : IsCongruential f) (hg : IsCongruential g) :
    IsCongruential (f ⋆ g) := by
  rcases hf with ⟨K₁, hK₁, x₁, y₁, hff⟩
  rcases hg with ⟨K₂, hK₂, x₂, y₂, hgg⟩
  refine ⟨2 * K₁ * K₂, Nat.mul_pos (Nat.mul_pos (by omega) hK₁) hK₂,
    fun i ↦ if i % 2 = 0 then 2 * x₁ ((i / 2) % K₁) * K₂
      else 2 * x₂ ((i / 2) % K₂) * K₁,
    fun i ↦ if i % 2 = 0 then 2 * x₁ ((i / 2) % K₁) * ((i / 2) / K₁) + 2 * y₁ ((i / 2) % K₁)
      else 2 * x₂ ((i / 2) % K₂) * ((i / 2) / K₂) + 2 * y₂ ((i / 2) % K₂) + 1, fun m i _ ↦ ?_⟩
  by_cases hi : i % 2 = 0
  · simp only [hi, ↓reduceIte]
    have harg : 2 * K₁ * K₂ * m + i = 2 * (K₁ * (K₂ * m + (i / 2) / K₁) + (i / 2) % K₁) := by
      have hdiv := Nat.div_add_mod (i / 2) K₁
      calc 2 * K₁ * K₂ * m + i = 2 * K₁ * K₂ * m + 2 * (i / 2) := by omega
        _ = 2 * (K₁ * K₂ * m + (K₁ * ((i / 2) / K₁) + (i / 2) % K₁)) := by rw [hdiv]; ring
        _ = 2 * (K₁ * (K₂ * m + (i / 2) / K₁) + (i / 2) % K₁) := by ring
    rw [harg, girardStar_two_mul, hff (K₂ * m + (i / 2) / K₁) ((i / 2) % K₁) (Nat.mod_lt _ hK₁)]
    ring
  · simp only [hi, ↓reduceIte]
    have harg :
        2 * K₁ * K₂ * m + i = 2 * (K₂ * (K₁ * m + (i / 2) / K₂) + (i / 2) % K₂) + 1 := by
      have hdiv := Nat.div_add_mod (i / 2) K₂
      calc 2 * K₁ * K₂ * m + i = 2 * K₁ * K₂ * m + (2 * (i / 2) + 1) := by omega
        _ = 2 * (K₁ * K₂ * m + (K₂ * ((i / 2) / K₂) + (i / 2) % K₂)) + 1 := by rw [hdiv]; ring
        _ = 2 * (K₂ * (K₁ * m + (i / 2) / K₂) + (i / 2) % K₂) + 1 := by ring
    rw [harg, girardStar_two_mul_add_one,
      hgg (K₁ * m + (i / 2) / K₂) ((i / 2) % K₂) (Nat.mod_lt _ hK₂)]
    ring

/-- Congruential permutations are closed under the ternary conjunction `starThree`. -/
theorem IsCongruential.starThree {f g h : Equiv.Perm ℕ}
    (hf : IsCongruential f) (hg : IsCongruential g) (hh : IsCongruential h) :
    IsCongruential (starThree f g h) := by
  rcases hf with ⟨K₁, hK₁, x₁, y₁, hff⟩
  rcases hg with ⟨K₂, hK₂, x₂, y₂, hgg⟩
  rcases hh with ⟨K₃, hK₃, x₃, y₃, hhh⟩
  refine ⟨3 * K₁ * K₂ * K₃, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hK₁) hK₂) hK₃,
    fun i ↦
      if i % 3 = 0 then 3 * x₁ ((i / 3) % K₁) * K₂ * K₃
      else if i % 3 = 1 then 3 * x₂ ((i / 3) % K₂) * K₁ * K₃
      else 3 * x₃ ((i / 3) % K₃) * K₁ * K₂,
    fun i ↦
      if i % 3 = 0 then 3 * x₁ ((i / 3) % K₁) * ((i / 3) / K₁) + 3 * y₁ ((i / 3) % K₁)
      else if i % 3 = 1 then 3 * x₂ ((i / 3) % K₂) * ((i / 3) / K₂) + 3 * y₂ ((i / 3) % K₂) + 1
      else 3 * x₃ ((i / 3) % K₃) * ((i / 3) / K₃) + 3 * y₃ ((i / 3) % K₃) + 2, fun m i _ ↦ ?_⟩
  by_cases h0 : i % 3 = 0
  · simp only [h0, ↓reduceIte]
    have harg :
        3 * K₁ * K₂ * K₃ * m + i =
          3 * (K₁ * (K₂ * K₃ * m + (i / 3) / K₁) + (i / 3) % K₁) := by
      have hdiv := Nat.div_add_mod (i / 3) K₁
      calc 3 * K₁ * K₂ * K₃ * m + i = 3 * K₁ * K₂ * K₃ * m + 3 * (i / 3) := by omega
        _ = 3 * (K₁ * K₂ * K₃ * m + (K₁ * ((i / 3) / K₁) + (i / 3) % K₁)) := by rw [hdiv]; ring
        _ = 3 * (K₁ * (K₂ * K₃ * m + (i / 3) / K₁) + (i / 3) % K₁) := by ring
    rw [harg, starThree_three_mul,
      hff (K₂ * K₃ * m + (i / 3) / K₁) ((i / 3) % K₁) (Nat.mod_lt _ hK₁)]
    ring
  · by_cases h1 : i % 3 = 1
    · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
      have harg :
          3 * K₁ * K₂ * K₃ * m + i =
            3 * (K₂ * (K₁ * K₃ * m + (i / 3) / K₂) + (i / 3) % K₂) + 1 := by
        have hdiv := Nat.div_add_mod (i / 3) K₂
        calc 3 * K₁ * K₂ * K₃ * m + i = 3 * K₁ * K₂ * K₃ * m + (3 * (i / 3) + 1) := by omega
          _ = 3 * (K₁ * K₂ * K₃ * m + (K₂ * ((i / 3) / K₂) + (i / 3) % K₂)) + 1 := by
                rw [hdiv]; ring
          _ = 3 * (K₂ * (K₁ * K₃ * m + (i / 3) / K₂) + (i / 3) % K₂) + 1 := by ring
      rw [harg, starThree_three_mul_add_one,
        hgg (K₁ * K₃ * m + (i / 3) / K₂) ((i / 3) % K₂) (Nat.mod_lt _ hK₂)]
      ring
    · simp only [h0, h1, ↓reduceIte]
      have harg :
          3 * K₁ * K₂ * K₃ * m + i =
            3 * (K₃ * (K₁ * K₂ * m + (i / 3) / K₃) + (i / 3) % K₃) + 2 := by
        have hdiv := Nat.div_add_mod (i / 3) K₃
        calc 3 * K₁ * K₂ * K₃ * m + i = 3 * K₁ * K₂ * K₃ * m + (3 * (i / 3) + 2) := by omega
          _ = 3 * (K₁ * K₂ * K₃ * m + (K₃ * ((i / 3) / K₃) + (i / 3) % K₃)) + 2 := by
                rw [hdiv]; ring
          _ = 3 * (K₃ * (K₁ * K₂ * m + (i / 3) / K₃) + (i / 3) % K₃) + 2 := by ring
      rw [harg, starThree_three_mul_add_two,
        hhh (K₁ * K₂ * m + (i / 3) / K₃) ((i / 3) % K₃) (Nat.mod_lt _ hK₃)]
      ring

/-- The original Collatz bijection `rho` is congruential (modulus `3`). -/
theorem isCongruential_rho : IsCongruential rho := by
  refine ⟨3, by omega,
    fun i ↦ if i = 0 then 2 else 4,
    fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 3, fun m i hi ↦ ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp

/-- The inverse original Collatz bijection `rho⁻¹` is congruential. -/
theorem isCongruential_rho_inv : IsCongruential (rho⁻¹ : Equiv.Perm ℕ) :=
  isCongruential_rho.perm_inv

/-- The reduced Collatz bijection `lambda` is congruential (modulus `3`). -/
theorem isCongruential_lambda : IsCongruential lambda := by
  refine ⟨3, by omega,
    fun i ↦ if i = 2 then 2 else 4,
    fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 1, fun m i hi ↦ ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp

/-- The inverse reduced Collatz bijection `lambda⁻¹` is congruential. -/
theorem isCongruential_lambda_inv : IsCongruential (lambda⁻¹ : Equiv.Perm ℕ) :=
  isCongruential_lambda.perm_inv

/-- The associator `alpha = lambda * rho⁻¹` is congruential. -/
theorem isCongruential_alpha : IsCongruential alpha := by
  rw [alpha_def]
  exact isCongruential_lambda.comp isCongruential_rho_inv

/-- The inverse associator `alpha⁻¹` is congruential. -/
theorem isCongruential_alpha_inv : IsCongruential (alpha⁻¹ : Equiv.Perm ℕ) :=
  isCongruential_alpha.perm_inv

/-- The subgroup of `Equiv.Perm ℕ` consisting of all congruential permutations. -/
def congruentialPermSubgroup : Subgroup (Equiv.Perm ℕ) where
  carrier := {f : Equiv.Perm ℕ | IsCongruential f}
  mul_mem' hf hg := hf.comp hg
  one_mem' := isCongruential_id
  inv_mem' hf := hf.perm_inv

/-- Membership characterization for `congruentialPermSubgroup`. -/
@[simp] theorem mem_congruentialPermSubgroup_iff (f : Equiv.Perm ℕ) :
    f ∈ congruentialPermSubgroup ↔ IsCongruential f :=
  Iff.rfl

/-- `congruentialPermSubgroup` is closed under Girard's conjunction `⋆`. -/
theorem girardStar_mem_congruentialPermSubgroup {f g : Equiv.Perm ℕ}
    (hf : f ∈ congruentialPermSubgroup) (hg : g ∈ congruentialPermSubgroup) :
    f ⋆ g ∈ congruentialPermSubgroup :=
  hf.girardStar hg

/-- `congruentialPermSubgroup` is closed under the ternary conjunction `starThree`. -/
theorem starThree_mem_congruentialPermSubgroup {f g h : Equiv.Perm ℕ}
    (hf : f ∈ congruentialPermSubgroup) (hg : g ∈ congruentialPermSubgroup)
    (hh : h ∈ congruentialPermSubgroup) :
    starThree f g h ∈ congruentialPermSubgroup :=
  hf.starThree hg hh

end Papers.arxiv_2202_04443
