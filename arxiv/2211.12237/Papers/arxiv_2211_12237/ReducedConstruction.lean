module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kritzer, Onyekachi Osisiogu, "On a
   reduced digit-by-digit component-by-component construction of lattice point sets",
   arXiv:2211.12237, https://arxiv.org/abs/2211.12237v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12237.QualityFunction

/-!
# Reduced CBC-DBD Construction and Base Target Formula (`arXiv:2211.12237`, Subsect. 3.2–3.3)

Formalization of Algorithm 1, its parity and range invariants, and the
base-coordinate target sum identity of Peter Kritzer and Onyekachi Osisiogu, *"On a reduced
digit-by-digit component-by-component construction of lattice point sets"* (`arXiv:2211.12237`,
`v1`, 2022-11-22), using standard Lean axioms.

## Main declarations

- `redCBCDBDPartial`, `redCBCDBDCoeffVec`, `redCBCDBDCoeff`, `redCBCDBD`: Algorithm 1,
  constructing the digit-by-digit odd coefficients `z_s` and the
  reduced generating vector `(2 ^ w_j * z_j)_{j}`.
- `odd_redCBCDBDPartial`, `odd_redCBCDBDCoeff`, `redCBCDBDCoeff_bounds`,
  `redCBCDBDCoeff_of_le`, `redCBCDBDCoeff_pos`: parity, range (`1 ≤ z_s < 2 ^ (m - w_s)` when
  `w_s < m`), and truncation (`z_s = 1` when `m ≤ w_s`) properties of Algorithm 1.
- `log_inv_sin_sq_nonneg`, `totalTargetH_nonneg`, `totalTargetH_one_eq`: nonnegativity of
  `totalTargetH` and the base-coordinate identity `H_{1, N, γ, w}(z) = γ_0 (2^m - m - 1) log 4`.

## Source correspondence

- `arXiv:2211.12237` `\label{alg:redCBCDBD}` (Algorithm 1): `redCBCDBDPartial`,
  `redCBCDBDCoeff`, and `redCBCDBD` (deterministic tie-breaking selects bit `0` on equality).
- `arXiv:2211.12237` Subsection 3.3 (display for `H_{1, N, γ, w}(z_1)` in the proof of
  Theorem 3): `totalTargetH_one_eq`.

## Formalization Notes

None in Algorithm 1 (note that when `m - w_s = 1`, the inner `v`-loop `2..m - w_s` is empty and
Algorithm 1 leaves `z_s = z_{s, 1} = 1`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2211_12237

/-! ### 1. Reduced CBC-DBD Construction -/

/-- Bit-by-bit partial value `z_{s, k}` constructed by Algorithm 1 for
0-based coordinate `s` given previously fixed components `z : ℕ → ℤ`. For `k ≤ 1`,
`z_{s, k} = 1`; for `k ≥ 2`, `z_{s, k} = z_{s, k - 1} + z* 2 ^ (k - 1)` where `z* ∈ {0, 1}`
minimizes `qualityFunc m γ w s k z`, choosing `0` on ties. -/
noncomputable def redCBCDBDPartial (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) (z : ℕ → ℤ) :
    ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    let prev := redCBCDBDPartial m γ w s z (k + 1)
    let bit : ℤ :=
      if qualityFunc m γ w s (k + 2) z prev ≤
          qualityFunc m γ w s (k + 2) z (prev + (2 : ℤ) ^ (k + 1)) then
        0
      else
        1
    prev + bit * (2 : ℤ) ^ (k + 1)

@[simp]
lemma redCBCDBDPartial_zero (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) (z : ℕ → ℤ) :
    redCBCDBDPartial m γ w s z 0 = 1 := rfl

@[simp]
lemma redCBCDBDPartial_one (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) (z : ℕ → ℤ) :
    redCBCDBDPartial m γ w s z 1 = 1 := rfl

lemma redCBCDBDPartial_succ (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) (z : ℕ → ℤ) {k : ℕ}
    (hk : 1 ≤ k) :
    redCBCDBDPartial m γ w s z (k + 1) =
      redCBCDBDPartial m γ w s z k +
        (if qualityFunc m γ w s (k + 1) z (redCBCDBDPartial m γ w s z k) ≤
            qualityFunc m γ w s (k + 1) z
              (redCBCDBDPartial m γ w s z k + (2 : ℤ) ^ k) then
          (0 : ℤ)
        else 1) * (2 : ℤ) ^ k := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨k', rfl⟩
  rfl

lemma redCBCDBDPartial_congr_lt (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) {z₁ z₂ : ℕ → ℤ}
    (hz : ∀ j < s, z₁ j = z₂ j) (k : ℕ) :
    redCBCDBDPartial m γ w s z₁ k = redCBCDBDPartial m γ w s z₂ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k' + 2 =>
      have hprev := ih (k' + 1) (by omega)
      simp only [redCBCDBDPartial, hprev, qualityFunc_congr_lt m γ w s (k' + 2) hz]

/-- Auxiliary prefix vector building the odd components `z_0, ..., z_s` of Algorithm 1. -/
noncomputable def redCBCDBDCoeffVec (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) :
    ℕ → (ℕ → ℤ)
  | 0 => fun _ ↦ 1
  | s + 1 =>
    let prev := redCBCDBDCoeffVec m γ w s
    Function.update prev (s + 1)
      (if w (s + 1) < m then redCBCDBDPartial m γ w (s + 1) prev (m - w (s + 1)) else 1)

/-- The odd unscaled component sequence `(z_s)_{s ≥ 0}` constructed by Algorithm 1. -/
noncomputable def redCBCDBDCoeff (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) : ℤ :=
  redCBCDBDCoeffVec m γ w s s

private lemma redCBCDBDCoeffVec_eq_of_le (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) :
    ∀ {s j : ℕ}, j ≤ s → redCBCDBDCoeffVec m γ w s j = redCBCDBDCoeff m γ w j
  | 0, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | s + 1, j, hj => by
    rcases eq_or_lt_of_le hj with rfl | hj_lt
    · rfl
    · have hne : j ≠ s + 1 := by omega
      rw [redCBCDBDCoeffVec, Function.update_of_ne hne]
      exact redCBCDBDCoeffVec_eq_of_le m γ w (by omega)

@[simp]
lemma redCBCDBDCoeff_zero (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) :
    redCBCDBDCoeff m γ w 0 = 1 := rfl

lemma redCBCDBDCoeff_succ (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) :
    redCBCDBDCoeff m γ w (s + 1) =
      if w (s + 1) < m then
        redCBCDBDPartial m γ w (s + 1) (redCBCDBDCoeff m γ w) (m - w (s + 1))
      else 1 := by
  dsimp only [redCBCDBDCoeff]
  rw [redCBCDBDCoeffVec, Function.update_self]
  split_ifs
  · exact redCBCDBDPartial_congr_lt m γ w (s + 1)
      (fun j hj ↦ redCBCDBDCoeffVec_eq_of_le m γ w (by omega)) _
  · rfl

lemma redCBCDBDCoeff_of_le (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) {s : ℕ} (hs : m ≤ w s) :
    redCBCDBDCoeff m γ w s = 1 := by
  cases s with
  | zero => simp
  | succ s =>
    rw [redCBCDBDCoeff_succ, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- The `d`-dimensional rank-1 lattice generating vector `z = (2 ^ w_j * z_j)_{j : Fin d}`
constructed by Algorithm 1. -/
noncomputable def redCBCDBD (d m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) : Fin d → ℤ :=
  fun j ↦ (2 ^ w j.1 : ℤ) * redCBCDBDCoeff m γ w j.1

lemma redCBCDBD_def (d m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) :
    redCBCDBD d m γ w = fun j ↦ (2 ^ w j.1 : ℤ) * redCBCDBDCoeff m γ w j.1 := rfl

@[simp, grind =]
lemma redCBCDBD_apply (d m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (j : Fin d) :
    redCBCDBD d m γ w j = (2 ^ w j.1 : ℤ) * redCBCDBDCoeff m γ w j.1 := rfl

lemma odd_redCBCDBDPartial (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) (z : ℕ → ℤ) (k : ℕ) :
    Odd (redCBCDBDPartial m γ w s z k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k' + 2 =>
      rw [redCBCDBDPartial_succ m γ w s z (by omega : 1 ≤ k' + 1)]
      have hprev := ih (k' + 1) (by omega)
      have heven : Even ((if qualityFunc m γ w s (k' + 2) z (redCBCDBDPartial m γ w s z (k' + 1)) ≤
          qualityFunc m γ w s (k' + 2) z
            (redCBCDBDPartial m γ w s z (k' + 1) + (2 : ℤ) ^ (k' + 1)) then
          (0 : ℤ) else 1) * (2 : ℤ) ^ (k' + 1)) := by
        let bit : ℤ :=
          if qualityFunc m γ w s (k' + 2) z (redCBCDBDPartial m γ w s z (k' + 1)) ≤
              qualityFunc m γ w s (k' + 2) z
                (redCBCDBDPartial m γ w s z (k' + 1) + (2 : ℤ) ^ (k' + 1)) then
            0
          else 1
        refine ⟨bit * (2 : ℤ) ^ k', ?_⟩
        change bit * (2 : ℤ) ^ (k' + 1) = bit * (2 : ℤ) ^ k' + bit * (2 : ℤ) ^ k'
        rw [pow_succ']
        ring
      exact hprev.add_even heven

lemma odd_redCBCDBDCoeff (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) :
    Odd (redCBCDBDCoeff m γ w s) := by
  cases s with
  | zero => simp
  | succ s =>
    rw [redCBCDBDCoeff_succ]
    split_ifs
    · exact odd_redCBCDBDPartial m γ w (s + 1) (redCBCDBDCoeff m γ w) _
    · simp

lemma redCBCDBDPartial_bounds (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) (z : ℕ → ℤ) (k : ℕ) :
    1 ≤ redCBCDBDPartial m γ w s z k ∧ redCBCDBDPartial m γ w s z k < (2 : ℤ) ^ max 1 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k' + 2 =>
      obtain ⟨hlo, hhi⟩ := ih (k' + 1) (by omega)
      rw [max_eq_right (by omega : 1 ≤ k' + 1)] at hhi
      rw [max_eq_right (by omega : 1 ≤ k' + 2),
        redCBCDBDPartial_succ m γ w s z (by omega : 1 ≤ k' + 1)]
      have h2k : (0 : ℤ) ≤ (2 : ℤ) ^ (k' + 1) := by positivity
      have hpow : (2 : ℤ) ^ (k' + 2) = 2 * (2 : ℤ) ^ (k' + 1) := by rw [pow_succ']
      split_ifs <;> refine ⟨by omega, ?_⟩
      · omega
      · omega

lemma redCBCDBDCoeff_bounds (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) {s : ℕ} (hs : w s < m) :
    1 ≤ redCBCDBDCoeff m γ w s ∧ redCBCDBDCoeff m γ w s < (2 : ℤ) ^ (m - w s) := by
  cases s with
  | zero =>
    rw [redCBCDBDCoeff_zero]
    have h1 : (2 : ℤ) ≤ (2 : ℤ) ^ (m - w 0) := by
      have : 1 ≤ m - w 0 := by omega
      calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
        _ ≤ (2 : ℤ) ^ (m - w 0) := pow_le_pow_right₀ (by norm_num) this
    omega
  | succ s =>
    rw [redCBCDBDCoeff_succ, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    simpa [max_eq_right (by omega : 1 ≤ m - w (s + 1))] using
      redCBCDBDPartial_bounds m γ w (s + 1) (redCBCDBDCoeff m γ w) (m - w (s + 1))

lemma redCBCDBDCoeff_pos (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) :
    1 ≤ redCBCDBDCoeff m γ w s := by
  by_cases hs : w s < m
  · exact (redCBCDBDCoeff_bounds m γ w hs).1
  · rw [redCBCDBDCoeff_of_le m γ w (by omega)]

/-! ### 2. Nonnegativity and Base-Coordinate Identity -/

lemma log_inv_sin_sq_nonneg (θ : ℝ) :
    0 ≤ Real.log ((Real.sin θ) ^ 2)⁻¹ := by
  rcases eq_or_ne (Real.sin θ) 0 with h0 | hne
  · simp [h0]
  · have hpos : 0 < (Real.sin θ) ^ 2 := sq_pos_of_ne_zero hne
    rw [Real.log_inv, neg_nonneg]
    exact Real.log_nonpos hpos.le (Real.sin_sq_le_one θ)

lemma totalTargetH_nonneg (m : ℕ) {γ : ℕ → ℝ} (hγ : ∀ j, 0 ≤ γ j) (w : ℕ → ℕ) (s : ℕ)
    (z : ℕ → ℤ) :
    0 ≤ totalTargetH m γ w s z := by
  rw [totalTargetH_def]
  refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (productWeight_nonneg hγ u) ?_
  rw [targetBlockSumH_def]
  refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦
    Finset.prod_nonneg fun j _ ↦ log_inv_sin_sq_nonneg _

/-- Exact base-coordinate identity `H_{1, N, γ, w}(z) = γ_0 (2^m - m - 1) log 4` for `w 0 = 0`
and `z 0 = 1`. -/
theorem totalTargetH_one_eq (m : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ} (hw0 : w 0 = 0)
    (z : ℕ → ℤ) (hz0 : z 0 = 1) :
    totalTargetH m γ w 1 z =
      γ 0 * (((2 ^ m : ℝ) - (m : ℝ) - 1) * Real.log 4) := by
  rw [totalTargetH_def]
  have hpowset : ((Finset.univ : Finset (Fin 1)).powerset.erase ∅) = {Finset.univ} := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, _⟩
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
      refine Finset.eq_univ_iff_forall.mpr fun i ↦ ?_
      rwa [Subsingleton.elim i j]
    · rintro rfl
      exact ⟨Finset.univ_nonempty.ne_empty, Finset.Subset.refl _⟩
  rw [hpowset, Finset.sum_singleton]
  have hpw : productWeight γ (Finset.univ : Finset (Fin 1)) = γ 0 := by
    rw [productWeight_def]
    simp
  have hu_le : ∀ j ∈ (Finset.univ : Finset (Fin 1)), w j.1 ≤ m := fun j _ ↦ by
    have hj0 : j.1 = 0 := congrArg Fin.val (Fin.eq_zero j)
    rw [hj0, hw0]; omega
  rw [hpw, targetBlockSumH_eq_sum_filter_not_dvd w (fun j : Fin 1 ↦ z j.1) hu_le]
  have hsup : (Finset.univ : Finset (Fin 1)).sup (fun j ↦ w j.1) = 0 := by
    rw [Finset.univ_unique, Finset.sup_singleton, Fin.default_eq_zero]
    exact hw0
  rw [hsup, Nat.sub_zero]
  have hset : (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ m ∣ k)) =
      Finset.Icc (1 : ℕ) (2 ^ m - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hk, hndvd⟩
      have hk0 : k ≠ 0 := fun h0 ↦ hndvd (by simp [h0])
      omega
    · rintro ⟨h1, hhi⟩
      have hk : k < 2 ^ m := by have := Nat.two_pow_pos m; omega
      exact ⟨hk, fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega⟩
  rw [hset]
  have hsum :
      (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
        ∏ j ∈ (Finset.univ : Finset (Fin 1)),
          Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
            (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) =
      ((2 ^ m : ℝ) - (m : ℝ) - 1) * Real.log 4 := by
    rw [← QMC.sum_Icc_log_inv_sin_sq_dyadic m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero, Fin.val_zero,
      hz0, hw0, Nat.sub_zero]
    congr 4; ring
  rw [hsum]

end Papers.arxiv_2211_12237
