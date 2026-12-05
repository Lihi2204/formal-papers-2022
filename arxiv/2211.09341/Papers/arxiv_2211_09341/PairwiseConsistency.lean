module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Minzer, Kai Zheng, "Approaching the
   Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test", arXiv:2211.09341,
   https://arxiv.org/abs/2211.09341. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2211_09341.Pruning

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise Agreeing Cubes, Uneven Pairs, and Local Polynomial Consistency

Formalizes Lemmas `lm: uneven F` (`main4.tex:806-840`) and `lm: equal g` (`main4.tex:881-891`) of
`arXiv:2211.09341` unconditionally under standard Lean axioms:

1. `agreeCubesPair` ($\mathcal{F}_{x,\sigma;y,\tau}$) and `isUneven` (the unevenness predicate
   $\mu_{x,y}(\mathcal{F}_{x,\sigma;y,\tau}) > 2 \mu_x(\mathcal{F}_{x,\sigma})$).
2. **Lemma `lm: uneven F`** (`uneven_F`): dyadic bucketing with `bump_up` shows that uneven
   excellent pairs contribute at most `400 * Real.log (5 / ε) / q^2` to the pairwise squared
   density `E_{x ≠ y}[∑_{σ, τ} μ_{x,y}(F_{x,σ;y,τ})^2]`.
3. **Lemma `lm: equal g`** (`equal_g`): whenever two excellent pairs `(x, σ)` and `(y, τ)`
   (`x ≠ y`) satisfy `μ_{x,y}(F_{x,σ;y,τ}) ≥ ε / 10`, their local degree-`≤ d` polynomials coincide:
   `localPoly T x σ = localPoly T y τ`.

## Main definitions

- `Papers.arxiv_2211_09341.agreeCubesPair`: the intersection family `F_{x,σ;y,τ} ⊆ C_{x,y}`.
- `Papers.arxiv_2211_09341.isUneven`: unevenness `2 * μ_x(F_{x,σ}) < μ_{x,y}(F_{x,σ;y,τ})`.

## Main results

- `Papers.arxiv_2211_09341.uneven_F` (Lemma `lm: uneven F`)
- `Papers.arxiv_2211_09341.equal_g` (Lemma `lm: equal g`)
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

/-! ### 1. Elementary Logarithm Bounds and Pairwise Agreeing Cubes -/

section UnevenSection

variable {F : Type*} [Field F]

/-- Elementary lower bound `1 / 2 < Real.log 2`, proved directly from `Real.add_one_lt_exp`. -/
theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (- (1 / 2 : ℝ)) + 1 < Real.exp (-(1 / 2 : ℝ)) :=
    Real.add_one_lt_exp (by norm_num)
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hinv : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 1 := by
      have := mul_lt_mul_of_pos_right hinv hpos
      rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at this
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at hlog

/-- Elementary upper bound `1 / Real.log 2 < 2`, derived from `half_lt_log_two`. -/
theorem inv_log_two_lt_two : 1 / Real.log 2 < 2 := by
  have h2 := half_lt_log_two
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- The intersection family $\mathcal{F}_{x,\sigma;y,\tau} = \mathcal{F}_{x,\sigma} \cap
\mathcal{F}_{y,\tau}$ viewed as a finset of cubes containing both `x` and `y`. -/
noncomputable def agreeCubesPair [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (y : Fin n → F) (τ : F) : Finset (cubesThroughPair F x y) := by
  classical
  exact Finset.univ.filter fun C : cubesThroughPair F x y ↦
    ⟨C.1, C.2.1⟩ ∈ agreeCubes T x σ ∧ ⟨C.1, C.2.2⟩ ∈ agreeCubes T y τ

/-- Membership characterization for `agreeCubesPair`. -/
theorem mem_agreeCubesPair [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (y : Fin n → F) (τ : F) (C : cubesThroughPair F x y) :
    C ∈ agreeCubesPair T x σ y τ ↔
      ⟨C.1, C.2.1⟩ ∈ agreeCubes T x σ ∧ ⟨C.1, C.2.2⟩ ∈ agreeCubes T y τ := by
  classical
  unfold agreeCubesPair
  simp

/-- `agreeCubesPair T x σ y τ` is a subset of `restrictCubesThrough (agreeCubes T x σ) y`. -/
theorem agreeCubesPair_subset_restrict [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (y : Fin n → F) (τ : F) :
    agreeCubesPair T x σ y τ ⊆ restrictCubesThrough (agreeCubes T x σ) y := by
  intro C hC
  rw [mem_restrictCubesThrough]
  exact ((mem_agreeCubesPair T x σ y τ C).mp hC).1

/-- For fixed `(x, σ)` and `y`, `agreeCubesPair T x σ y τ` is empty unless
`τ = localPoly T x σ y`. -/
theorem agreeCubesPair_eq_empty_of_ne_localPoly [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (y : Fin n → F) {τ : F} (hτ : τ ≠ localPoly T x σ y) :
    agreeCubesPair T x σ y τ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨h1, h2⟩ := (mem_agreeCubesPair T x σ y τ C).mp hC
  have hg := ((mem_agreeCubes T x σ ⟨C.1, C.2.1⟩).mp h1).2 ⟨y, C.2.2⟩
  have hval := (mem_cubesWithVal T y τ ⟨C.1, C.2.2⟩).mp (agreeCubes_subset T y τ h2)
  exact hτ (hval.symm.trans hg)

/-- Symmetry of `muThroughPair` under swapping `(x, σ) ↔ (y, τ)`. -/
theorem muThroughPair_agreeCubesPair_swap [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (y : Fin n → F) (τ : F) :
    muThroughPair x y (agreeCubesPair T x σ y τ) =
      muThroughPair y x (agreeCubesPair T y τ x σ) := by
  classical
  rw [muThroughPair_eq, muThroughPair_eq]
  let e : cubesThroughPair F x y ≃ cubesThroughPair F y x :=
    { toFun := fun C ↦ ⟨C.1, C.2.2, C.2.1⟩
      invFun := fun C ↦ ⟨C.1, C.2.2, C.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (agreeCubesPair T x σ y τ).card = (agreeCubesPair T y τ x σ).card := by
    refine Finset.card_bij (fun C _ ↦ e C)
      (fun C hC ↦ (mem_agreeCubesPair T y τ x σ (e C)).mpr
        ((mem_agreeCubesPair T x σ y τ C).mp hC).symm)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun C hC ↦ ⟨e.symm C, (mem_agreeCubesPair T x σ y τ (e.symm C)).mpr
        ((mem_agreeCubesPair T y τ x σ C).mp hC).symm, rfl⟩)
  rw [hcard, Fintype.card_congr e]

/-- Unevenness predicate (`main4.tex:792`): `μ_{x,y}(F_{x,σ;y,τ}) > 2 * μ_x(F_{x,σ})`. -/
def isUneven [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (y : Fin n → F) (τ : F) : Prop :=
  2 * muThrough x (agreeCubes T x σ) < muThroughPair x y (agreeCubesPair T x σ y τ)

/-- Characterization of `isUneven`. -/
theorem isUneven_iff [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (y : Fin n → F) (τ : F) :
    isUneven T x σ y τ ↔
      2 * muThrough x (agreeCubes T x σ) < muThroughPair x y (agreeCubesPair T x σ y τ) := by
  rfl

/-- Helper: for a fixed excellent `(x, σ)`, the average over `y ≠ x` of the uneven squared
pair-density is at most `64 * μ_x(F_{x,σ}) * Real.log (5 / ε) / q^2`. -/
private lemma uneven_F_fixed_x_sigma [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 6 ≤ n)
    (hd : 1 ≤ d) (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε) (hε1 : ε ≤ 1)
    (x : Fin n → F) (σ : F) (hex : IsExcellent T ε x σ)
    [∀ (y : Fin n → F) (τ : F), Decidable (isUneven T x σ y τ)] :
    (∑ y ∈ Finset.univ.erase x, ∑ τ : F,
        if isUneven T x σ y τ then (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
      ((Fintype.card F ^ n - 1 : ℕ) : ℝ) ≤
    64 * muThrough x (agreeCubes T x σ) * Real.log (5 / ε) / (Fintype.card F : ℝ) ^ 2 := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqn_gt1 : 1 < q ^ n := one_lt_pow₀ (by omega) (by omega)
  have hqn_sub_pos : (0 : ℝ) < ((q ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  have hεpos : 0 < ε := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact lt_of_lt_of_le (by positivity) hε
  set Fx := agreeCubes T x σ
  set η := muThrough x Fx
  have hη_ge : ε / 6 ≤ η := by
    have h1 := (localPoly_spec hn hd hq T hε x σ hex).2
    have h2 : ε / 5 ≤ muThrough x (cubesWithVal T x σ) := ((isExcellent_iff T ε x σ).mp hex).1
    have hsqγ : Real.sqrt (gamma d) ≤ 1 / 30 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
      rw [gamma_eq, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hd)
      nlinarith
    have h14 : (5 / 6 : ℝ) ≤ 1 - 2 * Real.sqrt (gamma d) := by linarith
    have hmul : (5 / 6 : ℝ) * (ε / 5) ≤
        (1 - 2 * Real.sqrt (gamma d)) * muThrough x (cubesWithVal T x σ) :=
      mul_le_mul h14 h2 (by positivity) (by linarith)
    linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_ge
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_lt_log_two]
  let r : (Fin n → F) → ℝ := fun y ↦ muThroughPair x y (restrictCubesThrough Fx y)
  have hr_le1 : ∀ y : Fin n → F, r y ≤ 1 := fun y ↦ by
    dsimp only [r]; rw [muThroughPair_eq]
    by_cases h0 : Fintype.card (cubesThroughPair F x y) = 0
    · simp [h0]
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)]
      exact_mod_cast Finset.card_le_univ _
  have hy_bound : ∀ y ∈ Finset.univ.erase x,
      (∑ τ : F, if isUneven T x σ y τ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) ≤
        if 2 * η < r y then (r y) ^ 2 else 0 := fun y _ ↦ by
    have hsingle : (∑ τ : F, if isUneven T x σ y τ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) =
        if isUneven T x σ y (localPoly T x σ y) then
          (muThroughPair x y (agreeCubesPair T x σ y (localPoly T x σ y))) ^ 2 else 0 := by
      refine Finset.sum_eq_single (localPoly T x σ y) (fun τ _ hne ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)
      have hemp := agreeCubesPair_eq_empty_of_ne_localPoly T x σ y hne
      have hnot : ¬ isUneven T x σ y τ := by
        rw [isUneven_iff, hemp, muThroughPair_eq, Finset.card_empty, Nat.cast_zero, zero_div]
        linarith
      simp [hnot]
    rw [hsingle]
    have hle_r : muThroughPair x y (agreeCubesPair T x σ y (localPoly T x σ y)) ≤ r y := by
      dsimp only [r]; rw [muThroughPair_eq, muThroughPair_eq]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (agreeCubesPair_subset_restrict T x σ y _))
        (Nat.cast_nonneg _)
    have hnn : 0 ≤ muThroughPair x y (agreeCubesPair T x σ y (localPoly T x σ y)) := by
      rw [muThroughPair_eq]; positivity
    split_ifs with h1 h2
    · exact pow_le_pow_left₀ hnn hle_r 2
    · rw [isUneven_iff] at h1; exact (h2 (lt_of_lt_of_le h1 hle_r)).elim
    · positivity
    · exact le_rfl
  set K := Nat.floor (Real.log (1 / η) / Real.log 2)
  have hshell : ∀ y ∈ Finset.univ.erase x,
      (if 2 * η < r y then (r y) ^ 2 else 0) ≤
        ∑ j ∈ Finset.Icc 1 K,
          if (2 : ℝ) ^ j * η ≤ r y then ((2 : ℝ) ^ (j + 1) * η) ^ 2 else 0 := fun y _ ↦ by
    by_cases hgt : 2 * η < r y
    · simp only [hgt, ↓reduceIte]
      have hr_pos : 0 < r y := by linarith
      set u : ℝ := r y / η
      have hu_gt2 : 2 < u := by dsimp only [u]; rw [lt_div_iff₀ hη_pos]; exact hgt
      have hlog_u_gt1 : 1 < Real.log u / Real.log 2 := by
        rw [lt_div_iff₀ hlog2_pos, one_mul]
        exact Real.log_lt_log (by norm_num) hu_gt2
      set j := Nat.floor (Real.log u / Real.log 2)
      have hj1 : 1 ≤ j := Nat.le_floor (by simpa using le_of_lt hlog_u_gt1)
      have hjK : j ≤ K := by
        refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ (le_of_lt hlog2_pos))
        refine Real.log_le_log (by positivity) ?_
        dsimp only [u]
        exact div_le_div_of_nonneg_right (hr_le1 y) (le_of_lt hη_pos)
      have hj_mem : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hj1, hjK⟩
      have hj_lo : (2 : ℝ) ^ j * η ≤ r y := by
        have hfl : (j : ℝ) ≤ Real.log u / Real.log 2 := Nat.floor_le (by linarith)
        have hmul : (j : ℝ) * Real.log 2 ≤ Real.log u := (le_div_iff₀ hlog2_pos).mp hfl
        have hexp : (2 : ℝ) ^ j ≤ u := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ j),
            ← Real.exp_log (by linarith : (0 : ℝ) < u), Real.exp_le_exp, Real.log_pow]
          exact hmul
        exact (le_div_iff₀ hη_pos).mp hexp
      have hj_hi : r y ≤ (2 : ℝ) ^ (j + 1) * η := by
        have hlt : Real.log u / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmul : Real.log u < ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
          push_cast; exact (div_lt_iff₀ hlog2_pos).mp hlt
        have hexp : u ≤ (2 : ℝ) ^ (j + 1) := by
          rw [← Real.exp_log (by linarith : (0 : ℝ) < u),
            ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1)),
            Real.exp_le_exp, Real.log_pow]
          exact le_of_lt hmul
        exact (div_le_iff₀ hη_pos).mp hexp
      have hsingle : ((2 : ℝ) ^ (j + 1) * η) ^ 2 ≤
          ∑ i ∈ Finset.Icc 1 K,
            if (2 : ℝ) ^ i * η ≤ r y then ((2 : ℝ) ^ (i + 1) * η) ^ 2 else 0 := by
        calc
          ((2 : ℝ) ^ (j + 1) * η) ^ 2
              = if (2 : ℝ) ^ j * η ≤ r y then ((2 : ℝ) ^ (j + 1) * η) ^ 2 else 0 := by
                simp [hj_lo]
          _ ≤ _ := Finset.single_le_sum
                (f := fun i ↦ if (2 : ℝ) ^ i * η ≤ r y then ((2 : ℝ) ^ (i + 1) * η) ^ 2 else 0)
                (fun i _ ↦ by split_ifs <;> positivity) hj_mem
      exact (pow_le_pow_left₀ (le_of_lt hr_pos) hj_hi 2).trans hsingle
    · simp only [hgt, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hshell_bound : ∀ j ∈ Finset.Icc 1 K,
      (∑ y ∈ Finset.univ.erase x,
        if (2 : ℝ) ^ j * η ≤ r y then ((2 : ℝ) ^ (j + 1) * η) ^ 2 else 0) /
          ((q ^ n - 1 : ℕ) : ℝ) ≤ 16 * η / (q : ℝ) ^ 2 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h2j_gt1 : (1 : ℝ) < (2 : ℝ) ^ j := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj1
      linarith [pow_one (2 : ℝ)]
    have hbump := (bump_up (by omega) x Fx hη_pos h2j_gt1).1
    have hcast_qn : (q : ℝ) ^ n - 1 = ((q ^ n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.le_of_lt hqn_gt1), Nat.cast_pow, Nat.cast_one]
    rw [hcast_qn] at hbump
    have hrew : (∑ y ∈ Finset.univ.erase x,
          if (2 : ℝ) ^ j * η ≤ r y then ((2 : ℝ) ^ (j + 1) * η) ^ 2 else 0) =
        (#((Finset.univ.erase x).filter fun y ↦ (2 : ℝ) ^ j * η ≤ r y) : ℝ) *
          ((2 : ℝ) ^ (j + 1) * η) ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrew, mul_div_right_comm]
    have h2jm1 : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ j - 1 := by
      have hsplit : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hj1]
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
      linarith
    have hratio : ((2 : ℝ) ^ (j + 1) * η) ^ 2 / (((2 : ℝ) ^ j - 1) ^ 2 * η * (q : ℝ) ^ 2) ≤
        16 * η / (q : ℝ) ^ 2 := by
      have hden_pos : 0 < ((2 : ℝ) ^ j - 1) ^ 2 * η * (q : ℝ) ^ 2 := by
        have : (0 : ℝ) < (2 : ℝ) ^ j - 1 := by linarith
        positivity
      rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hqposR)]
      have hpow_id : (2 : ℝ) ^ (j + 1) = 4 * (2 : ℝ) ^ (j - 1) := by
        have : j + 1 = (j - 1) + 2 := by omega
        rw [this, pow_add]; ring
      have hsq_le : ((2 : ℝ) ^ (j - 1)) ^ 2 ≤ ((2 : ℝ) ^ j - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2jm1 2
      rw [hpow_id]
      have h1 : (4 * (2 : ℝ) ^ (j - 1) * η) ^ 2 * (q : ℝ) ^ 2 =
          16 * η * (((2 : ℝ) ^ (j - 1)) ^ 2 * η * (q : ℝ) ^ 2) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_le (le_of_lt hη_pos))
          (sq_nonneg _)) (by positivity)
    calc
      (#((Finset.univ.erase x).filter fun y ↦ (2 : ℝ) ^ j * η ≤ r y) : ℝ) /
            ((q ^ n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (j + 1) * η) ^ 2
          ≤ (1 / (((2 : ℝ) ^ j - 1) ^ 2 * η * (q : ℝ) ^ 2)) * ((2 : ℝ) ^ (j + 1) * η) ^ 2 :=
            mul_le_mul_of_nonneg_right hbump (sq_nonneg _)
      _ = ((2 : ℝ) ^ (j + 1) * η) ^ 2 / (((2 : ℝ) ^ j - 1) ^ 2 * η * (q : ℝ) ^ 2) := by ring
      _ ≤ 16 * η / (q : ℝ) ^ 2 := hratio
  have hK_le : (K : ℝ) ≤ 4 * Real.log (5 / ε) := by
    have hη_le1 : η ≤ 1 := by
      dsimp only [η]; rw [muThrough_eq]
      have hNCpos : (0 : ℝ) < (Fintype.card (cubesThrough F x) : ℝ) := by
        rw [card_cubesThrough]
        exact_mod_cast card_linSubspace_pos (F := F) (V := Fin n → F) (k := 3)
          (by rw [Module.finrank_fin_fun]; omega)
      rw [div_le_one hNCpos]
      exact_mod_cast Finset.card_le_univ _
    have hnn : 0 ≤ Real.log (1 / η) :=
      Real.log_nonneg (by rw [le_div_iff₀ hη_pos, one_mul]; exact hη_le1)
    have h1 : (K : ℝ) ≤ Real.log (1 / η) / Real.log 2 :=
      Nat.floor_le (div_nonneg hnn (le_of_lt hlog2_pos))
    have h2 : Real.log (1 / η) / Real.log 2 ≤ 2 * Real.log (1 / η) := by
      have hinv := inv_log_two_lt_two
      rw [div_eq_mul_one_div]
      nlinarith
    have h3 : Real.log (1 / η) ≤ Real.log (6 / ε) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hη_pos hεpos]; linarith
    have h4 : Real.log (6 / ε) ≤ 2 * Real.log (5 / ε) := by
      have hsq : 6 / ε ≤ (5 / ε) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hεpos (sq_pos_of_pos hεpos)]
        nlinarith
      have hlog := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at hlog
      simpa using hlog
    linarith
  calc
    (∑ y ∈ Finset.univ.erase x, ∑ τ : F,
        if isUneven T x σ y τ then (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
          ((q ^ n - 1 : ℕ) : ℝ)
        ≤ (∑ y ∈ Finset.univ.erase x,
            ∑ j ∈ Finset.Icc 1 K,
              if (2 : ℝ) ^ j * η ≤ r y then ((2 : ℝ) ^ (j + 1) * η) ^ 2 else 0) /
            ((q ^ n - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun y hy ↦ (hy_bound y hy).trans (hshell y hy))
            (le_of_lt hqn_sub_pos)
    _ = ∑ j ∈ Finset.Icc 1 K,
          (∑ y ∈ Finset.univ.erase x,
            if (2 : ℝ) ^ j * η ≤ r y then ((2 : ℝ) ^ (j + 1) * η) ^ 2 else 0) /
            ((q ^ n - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_comm, Finset.sum_div]
    _ ≤ ∑ _j ∈ Finset.Icc 1 K, 16 * η / (q : ℝ) ^ 2 := Finset.sum_le_sum hshell_bound
    _ = (K : ℝ) * (16 * η / (q : ℝ) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc, (by omega : K + 1 - 1 = K), nsmul_eq_mul]
    _ ≤ (4 * Real.log (5 / ε)) * (16 * η / (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = 64 * η * Real.log (5 / ε) / (q : ℝ) ^ 2 := by ring

/-- **Lemma `lm: uneven F` (`main4.tex:806-840`)**:
the average over distinct pairs `(x, y)` of the squared pair-density of uneven excellent pairs
`(x, σ), (y, τ)` is at most `400 * Real.log (5 / ε) / q^2`. -/
theorem uneven_F [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε) (hε1 : ε ≤ 1)
    [∀ (x : Fin n → F) (σ : F), Decidable (IsExcellent T ε x σ)]
    [∀ (x y : Fin n → F) (σ τ : F), Decidable (isUneven T x σ y τ)] :
    (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
      if IsExcellent T ε x σ ∧ IsExcellent T ε y τ ∧
          (isUneven T x σ y τ ∨ isUneven T y τ x σ) then
        (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2
      else 0) /
      ((Fintype.card F : ℝ) ^ n * ((Fintype.card F ^ n - 1 : ℕ) : ℝ)) ≤
    400 * Real.log (5 / ε) / (Fintype.card F : ℝ) ^ 2 := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqn_gt1 : 1 < q ^ n := one_lt_pow₀ (by omega) (by omega)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hqn_sub_pos : (0 : ℝ) < ((q ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  have hεpos : 0 < ε := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact lt_of_lt_of_le (by positivity) hε
  have hlog_nn : 0 ≤ Real.log (5 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hεpos]; linarith)
  have honeside : (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ isUneven T x σ y τ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) ≤
      64 * Real.log (5 / ε) / (q : ℝ) ^ 2 := by
    have hx_le : ∀ x : Fin n → F,
        (∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
          if IsExcellent T ε x σ ∧ isUneven T x σ y τ then
            (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
          ((q ^ n - 1 : ℕ) : ℝ) ≤
        64 * Real.log (5 / ε) / (q : ℝ) ^ 2 := fun x ↦ by
      have hswap : (∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
            if IsExcellent T ε x σ ∧ isUneven T x σ y τ then
              (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) =
          ∑ σ : F, if IsExcellent T ε x σ then
            ∑ y ∈ Finset.univ.erase x, ∑ τ : F,
              if isUneven T x σ y τ then
                (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hex : IsExcellent T ε x σ
        · simp [hex]
        · simp [hex]
      rw [hswap, Finset.sum_div]
      have hsum_μF : ∑ σ : F, muThrough x (agreeCubes T x σ) ≤ 1 := by
        simp_rw [muThrough_eq, ← Finset.sum_div]
        have hNCpos : (0 : ℝ) < (Fintype.card (cubesThrough F x) : ℝ) := by
          rw [card_cubesThrough]
          exact_mod_cast card_linSubspace_pos (F := F) (V := Fin n → F) (k := 3)
            (by rw [Module.finrank_fin_fun]; omega)
        rw [div_le_one hNCpos]
        have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset F)) (fun σ ↦ agreeCubes T x σ)
          := by
          intro σ₁ _ σ₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro C h1 h2
          exact hne (((mem_cubesWithVal T x σ₁ C).mp (agreeCubes_subset T x σ₁ h1)).symm.trans
            ((mem_cubesWithVal T x σ₂ C).mp (agreeCubes_subset T x σ₂ h2)))
        have hnat : ∑ σ : F, (agreeCubes T x σ).card ≤ Fintype.card (cubesThrough F x) := by
          rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_univ _
        exact_mod_cast hnat
      calc
        ∑ σ : F, (if IsExcellent T ε x σ then
              ∑ y ∈ Finset.univ.erase x, ∑ τ : F,
                if isUneven T x σ y τ then
                  (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0
            else 0) / ((q ^ n - 1 : ℕ) : ℝ)
            ≤ ∑ σ : F, 64 * muThrough x (agreeCubes T x σ) * Real.log (5 / ε) / (q : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              by_cases hex : IsExcellent T ε x σ
              · simp only [hex, ↓reduceIte]
                exact uneven_F_fixed_x_sigma hn hd hq T hε hε1 x σ hex
              · simp only [hex, ↓reduceIte, zero_div]
                have : 0 ≤ muThrough x (agreeCubes T x σ) := by rw [muThrough_eq]; positivity
                positivity
        _ = (∑ σ : F, muThrough x (agreeCubes T x σ)) * (64 * Real.log (5 / ε) / (q : ℝ) ^ 2) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 1 * (64 * Real.log (5 / ε) / (q : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hsum_μF (by positivity)
        _ = 64 * Real.log (5 / ε) / (q : ℝ) ^ 2 := one_mul _
    rw [mul_comm ((q : ℝ) ^ n), ← div_div, Finset.sum_div]
    calc
      (∑ x : Fin n → F,
            (∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
              if IsExcellent T ε x σ ∧ isUneven T x σ y τ then
                (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
              ((q ^ n - 1 : ℕ) : ℝ)) / (q : ℝ) ^ n
          ≤ (∑ _x : Fin n → F, 64 * Real.log (5 / ε) / (q : ℝ) ^ 2) / (q : ℝ) ^ n :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ hx_le x) (le_of_lt hqn_pos)
      _ = 64 * Real.log (5 / ε) / (q : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, mul_div_cancel_left₀ _ (ne_of_gt hqn_pos)]
  have hsymm_eq : (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε y τ ∧ isUneven T y τ x σ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) =
      ∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ isUneven T x σ y τ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0 := by
    have hrew : ∀ x y : Fin n → F,
        (∑ σ : F, ∑ τ : F,
          if IsExcellent T ε y τ ∧ isUneven T y τ x σ then
            (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) =
        ∑ τ : F, ∑ σ : F,
          if IsExcellent T ε y τ ∧ isUneven T y τ x σ then
            (muThroughPair y x (agreeCubesPair T y τ x σ)) ^ 2 else 0 := fun x y ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [muThroughPair_agreeCubesPair_swap T x σ y τ]
    simp_rw [hrew]
    have hexpand : ∀ g : (Fin n → F) → (Fin n → F) → ℝ,
        (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, g x y) =
        ∑ x : Fin n → F, ∑ y : Fin n → F, if y ≠ x then g x y else 0 := fun g ↦ by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1; ext y; simp
    rw [hexpand, hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : x ≠ y
    · simp [h, h.symm]
    · simp [h, ne_comm.not.mp h]
  have hsplit : (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ IsExcellent T ε y τ ∧
            (isUneven T x σ y τ ∨ isUneven T y τ x σ) then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) ≤
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ isUneven T x σ y τ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) +
      (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε y τ ∧ isUneven T y τ x σ then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_
    split_ifs <;> try (nlinarith [sq_nonneg (muThroughPair x y (agreeCubesPair T x σ y τ))])
    tauto
  rw [hsymm_eq] at hsplit
  have h128 : (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
        if IsExcellent T ε x σ ∧ IsExcellent T ε y τ ∧
            (isUneven T x σ y τ ∨ isUneven T y τ x σ) then
          (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
        ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) ≤
      128 * Real.log (5 / ε) / (q : ℝ) ^ 2 := by
    calc
      _ ≤ ((∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
            if IsExcellent T ε x σ ∧ isUneven T x σ y τ then
              (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) +
          (∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
            if IsExcellent T ε x σ ∧ isUneven T x σ y τ then
              (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0)) /
            ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hsplit (by positivity)
      _ = 2 * ((∑ x : Fin n → F, ∑ y ∈ Finset.univ.erase x, ∑ σ : F, ∑ τ : F,
            if IsExcellent T ε x σ ∧ isUneven T x σ y τ then
              (muThroughPair x y (agreeCubesPair T x σ y τ)) ^ 2 else 0) /
            ((q : ℝ) ^ n * ((q ^ n - 1 : ℕ) : ℝ))) := by ring
      _ ≤ 2 * (64 * Real.log (5 / ε) / (q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left honeside (by norm_num)
      _ = 128 * Real.log (5 / ε) / (q : ℝ) ^ 2 := by ring
  refine h128.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

end UnevenSection

/-! ### 2. Lemma `lm: equal g` -/

section EqualGSection

variable {F : Type*} [Field F]

/-- **Lemma `lm: equal g` (`main4.tex:881-891`)**:
if `(x, σ)` and `(y, τ)` (`x ≠ y`) are excellent pairs with
`μ_{x,y}(F_{x,σ;y,τ}) ≥ ε / 10`, then their local degree-`≤ d` polynomials coincide:
`localPoly T x σ = localPoly T y τ`. -/
theorem equal_g [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    {x y : Fin n → F} (hxy : x ≠ y) {σ τ : F}
    (hx : IsExcellent T ε x σ) (hy : IsExcellent T ε y τ)
    (hμ : ε / 10 ≤ muThroughPair x y (agreeCubesPair T x σ y τ)) :
    localPoly T x σ = localPoly T y τ := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  by_contra hne
  set g₁ := localPoly T x σ
  set g₂ := localPoly T y τ
  have hg₁ := (localPoly_spec hn hd hq T hε x σ hx).1
  have hg₂ := (localPoly_spec hn hd hq T hε y τ hy).1
  let ℓ : AffSubspace F (Fin n → F) 1 :=
    ⟨AffineSubspace.mk' x (Submodule.span F {y - x}),
      ⟨x, AffineSubspace.self_mem_mk' x _⟩, by
        rw [AffineSubspace.direction_mk']
        exact finrank_span_singleton (sub_ne_zero.mpr hxy.symm)⟩
  have hxℓ : x ∈ ℓ.carrier := AffineSubspace.self_mem_mk' x _
  have hyℓ : y ∈ ℓ.carrier := by
    change y ∈ AffineSubspace.mk' x (Submodule.span F {y - x})
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hle_iff : ∀ C : AffSubspace F (Fin n → F) 3,
      ℓ.carrier ≤ C.carrier ↔ x ∈ C.carrier ∧ y ∈ C.carrier := fun C ↦ by
    constructor
    · intro h; exact ⟨h hxℓ, h hyℓ⟩
    · rintro ⟨hxC, hyC⟩ z hz
      change z ∈ AffineSubspace.mk' x (Submodule.span F {y - x}) at hz
      rw [AffineSubspace.mem_mk', vsub_eq_sub] at hz
      rw [← AffineSubspace.mk'_eq hxC, AffineSubspace.mem_mk', vsub_eq_sub]
      have hdir : Submodule.span F {y - x} ≤ C.carrier.direction :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (AffineSubspace.vsub_mem_direction hyC hxC))
      exact hdir hz
  let eℓ : cubesThroughPair F x y ≃ {C : AffSubspace F (Fin n → F) 3 // ℓ.carrier ≤ C.carrier} :=
    { toFun := fun C ↦ ⟨C.1, (hle_iff C.1).mpr C.2⟩
      invFun := fun C ↦ ⟨C.1, (hle_iff C.1).mp C.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  obtain ⟨hreg4, _⟩ := secondSingularValue_G4 (F := F) (m := n) (by omega) ℓ
  set dA := qNum q (n - 2)
  set dB := q ^ 3 - q
  have hdA_pos : 0 < dA := qNum_pos (by omega)
  have hdB_pos : 0 < dB := Nat.sub_pos_of_lt (by
    have : 2 * q ≤ q * q * q := by nlinarith
    have : q ^ 3 = q * q * q := by ring
    omega)
  set Fpair := agreeCubesPair T x σ y τ
  set Z := Finset.univ.filter fun z : {z : Fin n → F // z ∉ ℓ.carrier} ↦ g₁ z.1 = g₂ z.1
  have hdouble : Fpair.card * dB ≤ Z.card * dA := by
    have h1 : Fpair.card * dB = ∑ C ∈ Fpair,
        #(Finset.univ.filter fun z : {z : Fin n → F // z ∉ ℓ.carrier} ↦ z.1 ∈ C.1.carrier) := by
      have hdegC : ∀ C ∈ Fpair,
          #(Finset.univ.filter fun z : {z : Fin n → F // z ∉ ℓ.carrier} ↦ z.1 ∈ C.1.carrier) = dB :=
        fun C _ ↦ hreg4.right_deg (eℓ C)
      rw [Finset.sum_congr rfl hdegC, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ C ∈ Fpair,
          #(Finset.univ.filter fun z : {z : Fin n → F // z ∉ ℓ.carrier} ↦ z.1 ∈ C.1.carrier) =
        ∑ z ∈ Z, #(Fpair.filter fun C ↦ z.1 ∈ C.1.carrier) := by
      have hsub : ∀ C ∈ Fpair,
          (Finset.univ.filter fun z : {z : Fin n → F // z ∉ ℓ.carrier} ↦ z.1 ∈ C.1.carrier) =
          Z.filter fun z ↦ z.1 ∈ C.1.carrier := fun C hC ↦ by
        obtain ⟨hC1, hC2⟩ := (mem_agreeCubesPair T x σ y τ C).mp hC
        have hg1C := ((mem_agreeCubes T x σ ⟨C.1, C.2.1⟩).mp hC1).2
        have hg2C := ((mem_agreeCubes T y τ ⟨C.1, C.2.2⟩).mp hC2).2
        ext z; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hz ↦ ⟨(hg1C ⟨z.1, hz⟩).symm.trans (hg2C ⟨z.1, hz⟩), hz⟩, fun h ↦ h.2⟩
      rw [Finset.sum_congr rfl fun C hC ↦ congrArg Finset.card (hsub C hC)]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    have h3 : ∑ z ∈ Z, #(Fpair.filter fun C ↦ z.1 ∈ C.1.carrier) ≤ Z.card * dA := by
      calc
        _ ≤ ∑ _z ∈ Z, dA := Finset.sum_le_sum fun z _ ↦ by
              rw [← hreg4.left_deg z]
              refine Finset.card_le_card_of_injOn eℓ (fun C hC ↦ ?_)
                (fun _ _ _ _ h ↦ eℓ.injective h)
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
              exact hC.2
        _ = Z.card * dA := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hcard_mul : (Fintype.card {z : Fin n → F // z ∉ ℓ.carrier} : ℝ) * (dA : ℝ) =
      (Fintype.card (cubesThroughPair F x y) : ℝ) * (dB : ℝ) := by
    rw [Fintype.card_congr eℓ]
    exact_mod_cast hreg4.card_mul_eq
  have hcardZ_pos : (0 : ℝ) < (Fintype.card {z : Fin n → F // z ∉ ℓ.carrier} : ℝ) := by
    have hne : Nonempty {C : AffSubspace F (Fin n → F) 3 // ℓ.carrier ≤ C.carrier} := by
      rw [← Fintype.card_pos_iff, ← Fintype.card_congr eℓ,
        card_cubesThroughPair_eq (by omega) hxy.symm]
      exact card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
    have hCpos : 0 < Fintype.card {C : AffSubspace F (Fin n → F) 3 // ℓ.carrier ≤ C.carrier} :=
      Fintype.card_pos
    have hmul := hreg4.card_mul_eq
    have hpos : 0 < Fintype.card {z : Fin n → F // z ∉ ℓ.carrier} * dA :=
      hmul ▸ Nat.mul_pos hCpos hdB_pos
    exact_mod_cast Nat.pos_of_mul_pos_right hpos
  have hcardC_pos : (0 : ℝ) < (Fintype.card (cubesThroughPair F x y) : ℝ) := by
    rw [card_cubesThroughPair_eq (by omega) hxy.symm]
    exact_mod_cast card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hμ_le_Z : muThroughPair x y Fpair ≤
      (Z.card : ℝ) / (Fintype.card {z : Fin n → F // z ∉ ℓ.carrier} : ℝ) := by
    rw [muThroughPair_eq, div_le_div_iff₀ hcardC_pos hcardZ_pos]
    have hdoubleR : (Fpair.card : ℝ) * (dB : ℝ) ≤ (Z.card : ℝ) * (dA : ℝ) := by
      exact_mod_cast hdouble
    have hstep : ((Fpair.card : ℝ) * (Fintype.card {z : Fin n → F // z ∉ ℓ.carrier} : ℝ)) *
          ((dA : ℝ) * (dB : ℝ)) ≤
        ((Z.card : ℝ) * (Fintype.card (cubesThroughPair F x y) : ℝ)) *
          ((dA : ℝ) * (dB : ℝ)) := by
      calc
        ((Fpair.card : ℝ) * (Fintype.card {z : Fin n → F // z ∉ ℓ.carrier} : ℝ)) *
              ((dA : ℝ) * (dB : ℝ))
            = ((Fpair.card : ℝ) * (dB : ℝ)) *
                ((Fintype.card {z : Fin n → F // z ∉ ℓ.carrier} : ℝ) * (dA : ℝ)) := by ring
        _ ≤ ((Z.card : ℝ) * (dA : ℝ)) *
              ((Fintype.card {z : Fin n → F // z ∉ ℓ.carrier} : ℝ) * (dA : ℝ)) :=
              mul_le_mul_of_nonneg_right hdoubleR (by positivity)
        _ = ((Z.card : ℝ) * (dA : ℝ)) *
              ((Fintype.card (cubesThroughPair F x y) : ℝ) * (dB : ℝ)) := by rw [hcard_mul]
        _ = ((Z.card : ℝ) * (Fintype.card (cubesThroughPair F x y) : ℝ)) *
              ((dA : ℝ) * (dB : ℝ)) := by ring
    exact le_of_mul_le_mul_right hstep (by positivity)
  have hsz := schwartz_zippel_off_line (by omega : 2 ≤ n) hg₁ hg₂ hne ℓ
  have hμ_le_sz : ε / 10 ≤ 2 * (d : ℝ) / (q : ℝ) := hμ.trans (hμ_le_Z.trans hsz)
  have hd_le_d6 : (d : ℝ) ≤ (d : ℝ) ^ 6 := le_self_pow₀ hdR (by omega)
  have hcontra : 2 * (d : ℝ) / (q : ℝ) < 10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hqposR
  have h10 : 10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ) = (10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ)) / 10 := by ring
  linarith

end EqualGSection

end Papers.arxiv_2211_09341
