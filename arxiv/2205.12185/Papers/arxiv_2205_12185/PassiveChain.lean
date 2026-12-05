module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Munro Krull, Christoph Börgers, "Why
   strengthening gap junctions may hinder action potential propagation", arXiv:2205.12185,
   https://arxiv.org/abs/2205.12185. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passive Chain Steady-State Difference Equation

Formalization under standard Lean axioms of the Appendix ("Relaxing the assumption of
downstream neighbors at rest") of Erin Munro Krull and Christoph Börgers, *Why strengthening gap
junctions may hinder action potential propagation*, `arXiv:2205.12185`.

## Main declarations
- `Papers.arxiv_2205_12185.IsPassiveChainEq`: steady-state passive chain recurrence
  `g * (v j - v (j + 1)) + g * k * (v (j + 2) - v (j + 1)) - gL * v (j + 1) = 0`.
- `Papers.arxiv_2205_12185.betaParam`, `chainDiscriminant`, `alphaPlus`, `alphaMinus`:
  dimensionless leak parameter `β = 1 + gL / g`, characteristic discriminant
  `(k + β)^2 - 4 * k`, and characteristic roots `α_+` and `α_-`.
- `Papers.arxiv_2205_12185.alphaMinus_pos`, `alphaMinus_lt_one`, `one_lt_alphaPlus`:
  root separation `0 < α_- < 1 < α_+` for `0 < g`, `0 < k`, `0 < gL`.
- `Papers.arxiv_2205_12185.isPassiveChainEq_iff_exists_linearComb`,
  `isPassiveChainEq_bounded_iff`, `succ_eq_alphaMinus_mul_of_bounded`: general and bounded
  solutions of the passive chain difference equation.
- `Papers.arxiv_2205_12185.mul_one_sub_alphaMinus_lt_iff`: equivalence between the modified
  coupling threshold `k * (1 - α_-) < k0` and `k < k0 * (1 + 1 / (k0 + gL / g))`.

## Source correspondence
- Steady-state recurrence: Appendix, displayed equation for `j = 1, 2, 3, ...`.
- Characteristic quadratic and roots `β`, `α_±`, and `0 < α_- < 1 < α_+`: Appendix.
- General solution `v_j = C_+ α_+^j + C_- α_-^j` and bounded solutions `v_j = C α_-^j`,
  `v_{j+1} = α_- v_j`: Appendix.
- Modified threshold inequality `k (1 - α_-) < k_0 ↔ k < k_0 (1 + 1 / (k_0 + g_L / g))`:
  Appendix.

## Formalization Notes
None in the Appendix.
-/

@[expose] public section

namespace Papers.arxiv_2205_12185

/-! ### Steady-state passive chain difference equation -/

/-- Steady-state passive chain difference equation for cell voltages `v : ℕ → ℝ` with upstream
conductance `g`, downstream conductance ratio `k`, and leak conductance `gL`. -/
def IsPassiveChainEq (g k gL : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, g * (v j - v (j + 1)) + g * k * (v (j + 2) - v (j + 1)) - gL * v (j + 1) = 0

/-- Unfolding lemma for `IsPassiveChainEq`. -/
theorem isPassiveChainEq_def (g k gL : ℝ) (v : ℕ → ℝ) :
    IsPassiveChainEq g k gL v ↔
      ∀ j : ℕ, g * (v j - v (j + 1)) + g * k * (v (j + 2) - v (j + 1)) - gL * v (j + 1) = 0 :=
  Iff.rfl

/-- Simplification characterization of `IsPassiveChainEq`. -/
@[simp, grind =]
theorem isPassiveChainEq_iff (g k gL : ℝ) (v : ℕ → ℝ) :
    IsPassiveChainEq g k gL v ↔
      ∀ j : ℕ, g * (v j - v (j + 1)) + g * k * (v (j + 2) - v (j + 1)) - gL * v (j + 1) = 0 :=
  Iff.rfl

/-! ### Characteristic quadratic and roots -/

/-- Dimensionless parameter `β = 1 + gL / g` appearing in the passive chain characteristic
quadratic. -/
noncomputable def betaParam (g gL : ℝ) : ℝ := 1 + gL / g

/-- Unfolding lemma for `betaParam`. -/
theorem betaParam_def (g gL : ℝ) : betaParam g gL = 1 + gL / g := rfl

/-- Characteristic discriminant `(k + β)^2 - 4 * k` of the passive chain quadratic. -/
noncomputable def chainDiscriminant (g k gL : ℝ) : ℝ :=
  (k + betaParam g gL) ^ 2 - 4 * k

/-- Unfolding lemma for `chainDiscriminant`. -/
theorem chainDiscriminant_def (g k gL : ℝ) :
    chainDiscriminant g k gL = (k + betaParam g gL) ^ 2 - 4 * k := rfl

/-- Larger characteristic root `α_+` of the passive chain difference equation. -/
noncomputable def alphaPlus (g k gL : ℝ) : ℝ :=
  (k + betaParam g gL + Real.sqrt (chainDiscriminant g k gL)) / (2 * k)

/-- Unfolding lemma for `alphaPlus`. -/
theorem alphaPlus_def (g k gL : ℝ) :
    alphaPlus g k gL = (k + betaParam g gL + Real.sqrt (chainDiscriminant g k gL)) / (2 * k) :=
  rfl

/-- Smaller characteristic root `α_-` of the passive chain difference equation. -/
noncomputable def alphaMinus (g k gL : ℝ) : ℝ :=
  (k + betaParam g gL - Real.sqrt (chainDiscriminant g k gL)) / (2 * k)

/-- Unfolding lemma for `alphaMinus`. -/
theorem alphaMinus_def (g k gL : ℝ) :
    alphaMinus g k gL = (k + betaParam g gL - Real.sqrt (chainDiscriminant g k gL)) / (2 * k) :=
  rfl

/-- For positive conductances `g` and `gL`, `1 < betaParam g gL`. -/
theorem one_lt_betaParam {g gL : ℝ} (hg : 0 < g) (hgL : 0 < gL) : 1 < betaParam g gL := by
  rw [betaParam_def]
  linarith [div_pos hgL hg]

/-- Completed-square form `(k - β)^2 + 4 * k * (β - 1)` of `chainDiscriminant`. -/
theorem chainDiscriminant_eq (g k gL : ℝ) :
    chainDiscriminant g k gL = (k - betaParam g gL) ^ 2 + 4 * k * (betaParam g gL - 1) := by
  rw [chainDiscriminant_def]
  ring

/-- For `0 < g`, `0 < k`, `0 < gL`, the characteristic discriminant is strictly positive. -/
theorem chainDiscriminant_pos {g k gL : ℝ} (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    0 < chainDiscriminant g k gL := by
  rw [chainDiscriminant_eq]
  have hβ : 0 < betaParam g gL - 1 := sub_pos.mpr (one_lt_betaParam hg hgL)
  positivity

/-- The square root of the discriminant strictly exceeds `|k - betaParam g gL|`. -/
theorem abs_sub_lt_sqrt_chainDiscriminant {g k gL : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    |k - betaParam g gL| < Real.sqrt (chainDiscriminant g k gL) := by
  have hβ : 0 < betaParam g gL - 1 := sub_pos.mpr (one_lt_betaParam hg hgL)
  have hsq : |k - betaParam g gL| ^ 2 < chainDiscriminant g k gL := by
    rw [sq_abs, chainDiscriminant_eq]
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hk) hβ]
  rw [← Real.sqrt_sq (abs_nonneg (k - betaParam g gL))]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- The square root of the discriminant is strictly less than `k + betaParam g gL`. -/
theorem sqrt_chainDiscriminant_lt_add {g k gL : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    Real.sqrt (chainDiscriminant g k gL) < k + betaParam g gL := by
  have hβ : 1 < betaParam g gL := one_lt_betaParam hg hgL
  have hadd : 0 < k + betaParam g gL := by linarith
  rw [Real.sqrt_lt' hadd, chainDiscriminant_def]
  linarith

/-- The root `alphaPlus` satisfies `k * α^2 - (k + β) * α + 1 = 0`. -/
theorem alphaPlus_sq_eq {g k gL : ℝ} (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    k * alphaPlus g k gL ^ 2 - (k + betaParam g gL) * alphaPlus g k gL + 1 = 0 := by
  have hD : 0 ≤ chainDiscriminant g k gL := (chainDiscriminant_pos hg hk hgL).le
  have hsq : Real.sqrt (chainDiscriminant g k gL) ^ 2 = (k + betaParam g gL) ^ 2 - 4 * k := by
    rw [Real.sq_sqrt hD, chainDiscriminant_def]
  rw [alphaPlus_def]
  field_simp [hk.ne']
  calc
    (k + betaParam g gL + Real.sqrt (chainDiscriminant g k gL)) *
          (k + betaParam g gL + Real.sqrt (chainDiscriminant g k gL) - (k + betaParam g gL) * 2) +
        k * 2 ^ 2
      = Real.sqrt (chainDiscriminant g k gL) ^ 2 - (k + betaParam g gL) ^ 2 + 4 * k := by ring
    _ = k * 2 ^ 2 * 0 := by rw [hsq]; ring

/-- The root `alphaMinus` satisfies `k * α^2 - (k + β) * α + 1 = 0`. -/
theorem alphaMinus_sq_eq {g k gL : ℝ} (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    k * alphaMinus g k gL ^ 2 - (k + betaParam g gL) * alphaMinus g k gL + 1 = 0 := by
  have hD : 0 ≤ chainDiscriminant g k gL := (chainDiscriminant_pos hg hk hgL).le
  have hsq : Real.sqrt (chainDiscriminant g k gL) ^ 2 = (k + betaParam g gL) ^ 2 - 4 * k := by
    rw [Real.sq_sqrt hD, chainDiscriminant_def]
  rw [alphaMinus_def]
  field_simp [hk.ne']
  calc
    (k + betaParam g gL - Real.sqrt (chainDiscriminant g k gL)) *
          (k + betaParam g gL - Real.sqrt (chainDiscriminant g k gL) - (k + betaParam g gL) * 2) +
        k * 2 ^ 2
      = Real.sqrt (chainDiscriminant g k gL) ^ 2 - (k + betaParam g gL) ^ 2 + 4 * k := by ring
    _ = k * 2 ^ 2 * 0 := by rw [hsq]; ring

/-- The root `alphaPlus` solves the unnormalized passive chain characteristic equation. -/
theorem alphaPlus_passive_eq {g k gL : ℝ} (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    g * (1 - alphaPlus g k gL) + g * k * (alphaPlus g k gL ^ 2 - alphaPlus g k gL) -
      gL * alphaPlus g k gL = 0 := by
  have hq := alphaPlus_sq_eq hg hk hgL
  rw [betaParam_def] at hq
  have hq' : g * (k * alphaPlus g k gL ^ 2 - (k + (1 + gL / g)) * alphaPlus g k gL + 1) = 0 := by
    rw [hq, mul_zero]
  field_simp [hg.ne'] at hq'
  rw [← hq']
  ring

/-- The root `alphaMinus` solves the unnormalized passive chain characteristic equation. -/
theorem alphaMinus_passive_eq {g k gL : ℝ} (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    g * (1 - alphaMinus g k gL) + g * k * (alphaMinus g k gL ^ 2 - alphaMinus g k gL) -
      gL * alphaMinus g k gL = 0 := by
  have hq := alphaMinus_sq_eq hg hk hgL
  rw [betaParam_def] at hq
  have hq' : g * (k * alphaMinus g k gL ^ 2 - (k + (1 + gL / g)) * alphaMinus g k gL + 1) = 0 := by
    rw [hq, mul_zero]
  field_simp [hg.ne'] at hq'
  rw [← hq']
  ring

/-- Product of characteristic roots: `α_+ * α_- = 1 / k`. -/
theorem alphaPlus_mul_alphaMinus {g k gL : ℝ} (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    alphaPlus g k gL * alphaMinus g k gL = 1 / k := by
  have hD : 0 ≤ chainDiscriminant g k gL := (chainDiscriminant_pos hg hk hgL).le
  have hsq : Real.sqrt (chainDiscriminant g k gL) ^ 2 = (k + betaParam g gL) ^ 2 - 4 * k := by
    rw [Real.sq_sqrt hD, chainDiscriminant_def]
  rw [alphaPlus_def, alphaMinus_def]
  field_simp [hk.ne']
  calc
    (k + betaParam g gL + Real.sqrt (chainDiscriminant g k gL)) *
        (k + betaParam g gL - Real.sqrt (chainDiscriminant g k gL))
      = (k + betaParam g gL) ^ 2 - Real.sqrt (chainDiscriminant g k gL) ^ 2 := by ring
    _ = k * 2 ^ 2 := by rw [hsq]; ring

/-- Sum of characteristic roots: `α_+ + α_- = (k + β) / k`. -/
theorem alphaPlus_add_alphaMinus (g : ℝ) {k : ℝ} (gL : ℝ) (hk : k ≠ 0) :
    alphaPlus g k gL + alphaMinus g k gL = (k + betaParam g gL) / k := by
  rw [alphaPlus_def, alphaMinus_def]
  field_simp [hk]
  ring

/-- Strict root ordering `α_- < α_+`. -/
theorem alphaMinus_lt_alphaPlus {g k gL : ℝ} (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    alphaMinus g k gL < alphaPlus g k gL := by
  have hsqrt : 0 < Real.sqrt (chainDiscriminant g k gL) :=
    Real.sqrt_pos.mpr (chainDiscriminant_pos hg hk hgL)
  rw [alphaMinus_def, alphaPlus_def]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Lower characteristic root positivity: `0 < α_-`. -/
theorem alphaMinus_pos {g k gL : ℝ} (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    0 < alphaMinus g k gL := by
  rw [alphaMinus_def]
  exact div_pos (sub_pos.mpr (sqrt_chainDiscriminant_lt_add hg hk hgL)) (by positivity)

/-- Lower characteristic root upper bound: `α_- < 1`. -/
theorem alphaMinus_lt_one {g k gL : ℝ} (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    alphaMinus g k gL < 1 := by
  have habs := abs_lt.mp (abs_sub_lt_sqrt_chainDiscriminant hg hk hgL)
  rw [alphaMinus_def, div_lt_one (by positivity)]
  linarith [habs.1]

/-- Upper characteristic root lower bound: `1 < α_+`. -/
theorem one_lt_alphaPlus {g k gL : ℝ} (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) :
    1 < alphaPlus g k gL := by
  have habs := abs_lt.mp (abs_sub_lt_sqrt_chainDiscriminant hg hk hgL)
  rw [alphaPlus_def, one_lt_div (by positivity)]
  linarith [habs.2]

/-! ### General and bounded solutions -/

private theorem linearComb_satisfies_passiveChainEq {g k gL : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) (Cplus Cminus : ℝ) :
    IsPassiveChainEq g k gL
      (fun j ↦ Cplus * alphaPlus g k gL ^ j + Cminus * alphaMinus g k gL ^ j) := by
  intro j
  have hp := alphaPlus_passive_eq hg hk hgL
  have hm := alphaMinus_passive_eq hg hk hgL
  have hcalc :
      g * (Cplus * alphaPlus g k gL ^ j + Cminus * alphaMinus g k gL ^ j -
          (Cplus * alphaPlus g k gL ^ (j + 1) + Cminus * alphaMinus g k gL ^ (j + 1))) +
        g * k * (Cplus * alphaPlus g k gL ^ (j + 2) + Cminus * alphaMinus g k gL ^ (j + 2) -
          (Cplus * alphaPlus g k gL ^ (j + 1) + Cminus * alphaMinus g k gL ^ (j + 1))) -
        gL * (Cplus * alphaPlus g k gL ^ (j + 1) + Cminus * alphaMinus g k gL ^ (j + 1)) =
      Cplus * alphaPlus g k gL ^ j *
        (g * (1 - alphaPlus g k gL) + g * k * (alphaPlus g k gL ^ 2 - alphaPlus g k gL) -
          gL * alphaPlus g k gL) +
      Cminus * alphaMinus g k gL ^ j *
        (g * (1 - alphaMinus g k gL) + g * k * (alphaMinus g k gL ^ 2 - alphaMinus g k gL) -
          gL * alphaMinus g k gL) := by
    ring
  rw [hcalc, hp, hm]
  ring

/-- General solution characterization of the passive chain difference equation: a sequence `v`
satisfies `IsPassiveChainEq g k gL v` if and only if `v j = C_+ α_+^j + C_- α_-^j` for some
constants `C_+, C_- : ℝ`. -/
theorem isPassiveChainEq_iff_exists_linearComb {g k gL : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) (v : ℕ → ℝ) :
    IsPassiveChainEq g k gL v ↔
      ∃ Cplus Cminus : ℝ, ∀ j : ℕ,
        v j = Cplus * alphaPlus g k gL ^ j + Cminus * alphaMinus g k gL ^ j := by
  constructor
  · intro hv
    set αp := alphaPlus g k gL
    set αm := alphaMinus g k gL
    have hdiff : αp - αm ≠ 0 := sub_ne_zero.mpr (alphaMinus_lt_alphaPlus hg hk hgL).ne'
    let Cplus := (v 1 - αm * v 0) / (αp - αm)
    let Cminus := (αp * v 0 - v 1) / (αp - αm)
    refine ⟨Cplus, Cminus, ?_⟩
    let w : ℕ → ℝ := fun j ↦ Cplus * αp ^ j + Cminus * αm ^ j
    have hw : IsPassiveChainEq g k gL w :=
      linearComb_satisfies_passiveChainEq hg hk hgL Cplus Cminus
    have hpair : ∀ j : ℕ, v j = w j ∧ v (j + 1) = w (j + 1) := by
      intro j
      induction j with
      | zero =>
        constructor
        · dsimp [w, Cplus, Cminus]
          field_simp [hdiff]
          ring
        · dsimp [w, Cplus, Cminus]
          field_simp [hdiff]
          ring
      | succ j ih =>
        refine ⟨ih.2, ?_⟩
        have hvj := hv j
        have hwj := hw j
        rw [ih.1, ih.2] at hvj
        have hmul : g * k * (v (j + 2) - w (j + 2)) = 0 := by
          calc
            g * k * (v (j + 2) - w (j + 2))
              = (g * (w j - w (j + 1)) + g * k * (v (j + 2) - w (j + 1)) - gL * w (j + 1)) -
                  (g * (w j - w (j + 1)) + g * k * (w (j + 2) - w (j + 1)) -
                    gL * w (j + 1)) := by ring
            _ = 0 := by rw [hvj, hwj, sub_self]
        have hgk : g * k ≠ 0 := (mul_pos hg hk).ne'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hgk)
    exact fun j ↦ (hpair j).1
  · rintro ⟨Cplus, Cminus, hC⟩
    intro j
    have hw := linearComb_satisfies_passiveChainEq hg hk hgL Cplus Cminus j
    simpa only [hC] using hw

/-- Bounded solution characterization of the passive chain difference equation: if `|v j|` is
bounded above, then `IsPassiveChainEq g k gL v` holds if and only if `v j = C * α_-^j` for some
constant `C : ℝ`. -/
theorem isPassiveChainEq_bounded_iff {g k gL : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) {v : ℕ → ℝ}
    (hbdd : BddAbove (Set.range fun j ↦ |v j|)) :
    IsPassiveChainEq g k gL v ↔ ∃ C : ℝ, ∀ j : ℕ, v j = C * alphaMinus g k gL ^ j := by
  constructor
  · intro hv
    obtain ⟨Cplus, Cminus, hC⟩ := (isPassiveChainEq_iff_exists_linearComb hg hk hgL v).mp hv
    have hCplus : Cplus = 0 := by
      by_contra hne
      obtain ⟨M, hM⟩ := hbdd
      have hαp : 1 < alphaPlus g k gL := one_lt_alphaPlus hg hk hgL
      have hαm_pos : 0 < alphaMinus g k gL := alphaMinus_pos hg hk hgL
      have hαm_lt : alphaMinus g k gL < 1 := alphaMinus_lt_one hg hk hgL
      have hCabs : 0 < |Cplus| := abs_pos.mpr hne
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((M + |Cminus|) / |Cplus|) hαp
      have hMj : |v j| ≤ M := hM ⟨j, rfl⟩
      have hαm_pow : alphaMinus g k gL ^ j ≤ 1 := pow_le_one₀ hαm_pos.le hαm_lt.le
      have htri : |Cplus| * alphaPlus g k gL ^ j - |Cminus| * alphaMinus g k gL ^ j ≤ |v j| := by
        rw [hC j]
        have h1 : |Cplus * alphaPlus g k gL ^ j| = |Cplus| * alphaPlus g k gL ^ j := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hαp.le) _)]
        have h2 : |Cminus * alphaMinus g k gL ^ j| = |Cminus| * alphaMinus g k gL ^ j := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hαm_pos.le _)]
        have hadd :
            |Cplus * alphaPlus g k gL ^ j| ≤
              |Cplus * alphaPlus g k gL ^ j + Cminus * alphaMinus g k gL ^ j| +
                |Cminus * alphaMinus g k gL ^ j| := by
          calc
            |Cplus * alphaPlus g k gL ^ j|
              = |(Cplus * alphaPlus g k gL ^ j + Cminus * alphaMinus g k gL ^ j) +
                  -(Cminus * alphaMinus g k gL ^ j)| := by ring_nf
            _ ≤ |Cplus * alphaPlus g k gL ^ j + Cminus * alphaMinus g k gL ^ j| +
                  |-(Cminus * alphaMinus g k gL ^ j)| := abs_add_le _ _
            _ = |Cplus * alphaPlus g k gL ^ j + Cminus * alphaMinus g k gL ^ j| +
                  |Cminus * alphaMinus g k gL ^ j| := by rw [abs_neg]
        linarith
      have hbound : |Cplus| * alphaPlus g k gL ^ j ≤ M + |Cminus| := by
        have : |Cminus| * alphaMinus g k gL ^ j ≤ |Cminus| := by
          simpa using mul_le_mul_of_nonneg_left hαm_pow (abs_nonneg Cminus)
        linarith
      have hcontra : M + |Cminus| < |Cplus| * alphaPlus g k gL ^ j := by
        exact (div_lt_iff₀ hCabs).mp hj |>.trans_eq (mul_comm _ _)
      linarith
    refine ⟨Cminus, fun j ↦ ?_⟩
    rw [hC j, hCplus, zero_mul, zero_add]
  · rintro ⟨C, hC⟩
    exact (isPassiveChainEq_iff_exists_linearComb hg hk hgL v).mpr
      ⟨0, C, fun j ↦ by simp only [hC, zero_mul, zero_add]⟩

/-- For any bounded steady-state passive chain solution, successive voltages satisfy
`v (j + 1) = α_- * v j`. -/
theorem succ_eq_alphaMinus_mul_of_bounded {g k gL : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) {v : ℕ → ℝ}
    (hv : IsPassiveChainEq g k gL v) (hbdd : BddAbove (Set.range fun j ↦ |v j|)) (j : ℕ) :
    v (j + 1) = alphaMinus g k gL * v j := by
  obtain ⟨C, hC⟩ := (isPassiveChainEq_bounded_iff hg hk hgL hbdd).mp hv
  rw [hC (j + 1), hC j, pow_succ']
  ring

/-! ### Modified threshold inequality -/

/-- Exact identity for the modified downstream conductance factor `k * (1 - α_-)`. -/
theorem mul_one_sub_alphaMinus_eq (g k gL : ℝ) (hk : k ≠ 0) :
    k * (1 - alphaMinus g k gL) =
      (k - betaParam g gL + Real.sqrt (chainDiscriminant g k gL)) / 2 := by
  rw [alphaMinus_def]
  field_simp [hk]
  ring

/-- First equivalent form of the modified threshold inequality `k * (1 - α_-) < k0`. -/
theorem mul_one_sub_alphaMinus_lt_sqrt_iff (g k gL k0 : ℝ) (hk : k ≠ 0) :
    k * (1 - alphaMinus g k gL) < k0 ↔
      (k - betaParam g gL + Real.sqrt (chainDiscriminant g k gL)) / 2 < k0 := by
  rw [mul_one_sub_alphaMinus_eq g k gL hk]

/-- Algebraic equivalence between the radical threshold inequality and the rational upper bound
`k < k0 * (1 + 1 / (k0 + gL / g))` for `0 ≤ k0`. -/
theorem sqrt_threshold_lt_iff {g k gL k0 : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) (hk0 : 0 ≤ k0) :
    (k - betaParam g gL + Real.sqrt (chainDiscriminant g k gL)) / 2 < k0 ↔
      k < k0 * (1 + 1 / (k0 + gL / g)) := by
  have hD : 0 < chainDiscriminant g k gL := chainDiscriminant_pos hg hk hgL
  have hsqrt_pos : 0 < Real.sqrt (chainDiscriminant g k gL) := Real.sqrt_pos.mpr hD
  have hden : 0 < k0 + gL / g := by linarith [div_pos hgL hg]
  have hrhs_eq :
      k0 * (1 + 1 / (k0 + gL / g)) = k0 * (k0 + betaParam g gL) / (k0 + gL / g) := by
    rw [betaParam_def]
    field_simp [hden.ne']
    ring
  rw [hrhs_eq, lt_div_iff₀ hden]
  have hdiff :
      (2 * k0 - k + betaParam g gL) ^ 2 - chainDiscriminant g k gL =
        4 * (k0 * (k0 + betaParam g gL) - k * (k0 + gL / g)) := by
    rw [chainDiscriminant_def, betaParam_def]
    ring
  by_cases hR : 0 < 2 * k0 - k + betaParam g gL
  · have h1 :
        (k - betaParam g gL + Real.sqrt (chainDiscriminant g k gL)) / 2 < k0 ↔
          Real.sqrt (chainDiscriminant g k gL) < 2 * k0 - k + betaParam g gL := by
      constructor <;> intro h <;> linarith
    rw [h1, Real.sqrt_lt' hR]
    constructor <;> intro h <;> linarith
  · have hR_le : 2 * k0 - k + betaParam g gL ≤ 0 := le_of_not_gt hR
    have hLfalse : ¬ (k - betaParam g gL + Real.sqrt (chainDiscriminant g k gL)) / 2 < k0 := by
      linarith
    have hk_ge : 2 * k0 + betaParam g gL ≤ k := by linarith
    have hβ_gt : 1 < betaParam g gL := one_lt_betaParam hg hgL
    have hk_gt : k0 + 1 < k := by linarith
    have hRfalse : ¬ k * (k0 + gL / g) < k0 * (k0 + betaParam g gL) := by
      have hmul : k0 * (k0 + betaParam g gL) ≤ (k0 + 1) * (k0 + gL / g) := by
        rw [betaParam_def]
        nlinarith [div_pos hgL hg]
      have hmul2 : (k0 + 1) * (k0 + gL / g) < k * (k0 + gL / g) :=
        mul_lt_mul_of_pos_right hk_gt hden
      linarith
    exact iff_of_false hLfalse hRfalse

/-- Combined modified threshold equivalence: for `0 < g`, `0 < k`, `0 < gL`, and `0 ≤ k0`,
`k * (1 - α_-) < k0` if and only if `k < k0 * (1 + 1 / (k0 + gL / g))`. -/
theorem mul_one_sub_alphaMinus_lt_iff {g k gL k0 : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hgL : 0 < gL) (hk0 : 0 ≤ k0) :
    k * (1 - alphaMinus g k gL) < k0 ↔ k < k0 * (1 + 1 / (k0 + gL / g)) := by
  rw [mul_one_sub_alphaMinus_lt_sqrt_iff g k gL k0 hk.ne', sqrt_threshold_lt_iff hg hk hgL hk0]

/-! ### Benchmark and sharpness witnesses -/

/-- Rational-root benchmark parameter `β = 5/2` at `(g, gL) = (2, 3)`. -/
theorem benchmark_betaParam : betaParam 2 3 = 5 / 2 := by
  rw [betaParam_def]
  norm_num

/-- Rational-root benchmark discriminant `(2 + 5/2)^2 - 8 = 49/4` at `(g, k, gL) = (2, 2, 3)`. -/
theorem benchmark_chainDiscriminant : chainDiscriminant 2 2 3 = 49 / 4 := by
  rw [chainDiscriminant_def, benchmark_betaParam]
  norm_num

private theorem benchmark_sqrt_discriminant : Real.sqrt (49 / 4 : ℝ) = 7 / 2 := by
  rw [show (49 / 4 : ℝ) = (7 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Rational-root benchmark `α_+ = 2` at `(g, k, gL) = (2, 2, 3)`. -/
theorem benchmark_alphaPlus : alphaPlus 2 2 3 = 2 := by
  rw [alphaPlus_def, benchmark_betaParam, benchmark_chainDiscriminant, benchmark_sqrt_discriminant]
  norm_num

/-- Rational-root benchmark `α_- = 1/4` at `(g, k, gL) = (2, 2, 3)`. -/
theorem benchmark_alphaMinus : alphaMinus 2 2 3 = 1 / 4 := by
  rw [alphaMinus_def, benchmark_betaParam, benchmark_chainDiscriminant, benchmark_sqrt_discriminant]
  norm_num

/-- Bounded solution witness `v j = (1/4)^j` for `(g, k, gL) = (2, 2, 3)`. -/
theorem benchmark_bounded_solution :
    IsPassiveChainEq 2 2 3 (fun j ↦ (1 / 4 : ℝ) ^ j) ∧
      BddAbove (Set.range fun j ↦ |(1 / 4 : ℝ) ^ j|) := by
  constructor
  · rw [isPassiveChainEq_iff_exists_linearComb (by norm_num) (by norm_num) (by norm_num)]
    refine ⟨0, 1, fun j ↦ ?_⟩
    rw [benchmark_alphaMinus, zero_mul, zero_add, one_mul]
  · refine ⟨1, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [abs_of_nonneg (pow_nonneg (by norm_num) j)]
    exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Unbounded solution witness `w j = 2^j` for `(g, k, gL) = (2, 2, 3)`, showing sharpness of
the boundedness hypothesis in `isPassiveChainEq_bounded_iff`. -/
theorem benchmark_unbounded_solution :
    IsPassiveChainEq 2 2 3 (fun j ↦ (2 : ℝ) ^ j) ∧
      ¬ BddAbove (Set.range fun j ↦ |(2 : ℝ) ^ j|) := by
  constructor
  · rw [isPassiveChainEq_iff_exists_linearComb (by norm_num) (by norm_num) (by norm_num)]
    refine ⟨1, 0, fun j ↦ ?_⟩
    rw [benchmark_alphaPlus, one_mul, zero_mul, add_zero]
  · rintro ⟨M, hM⟩
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
    have hle : |(2 : ℝ) ^ j| ≤ M := hM ⟨j, rfl⟩
    rw [abs_of_nonneg (pow_nonneg (by norm_num) j)] at hle
    linarith

/-- Positive benchmark for the modified threshold inequality at `(g, k, gL, k0) = (2, 2, 3, 2)`. -/
theorem benchmark_threshold_holds :
    (2 : ℝ) * (1 - alphaMinus 2 2 3) < 2 ∧ (2 : ℝ) < 2 * (1 + 1 / (2 + 3 / 2)) := by
  rw [benchmark_alphaMinus]
  norm_num

/-- Sharpness benchmark where both sides of the modified threshold inequality fail at
`(g, k, gL, k0) = (2, 2, 3, 1)`. -/
theorem benchmark_threshold_fails :
    ¬ ((2 : ℝ) * (1 - alphaMinus 2 2 3) < 1) ∧ ¬ ((2 : ℝ) < 1 * (1 + 1 / (1 + 3 / 2))) := by
  rw [benchmark_alphaMinus]
  norm_num

/-- Sharpness witness for `0 < gL`: at `gL = 0` and `g = k = 1`, the discriminant vanishes and
`α_- = α_+ = 1`. -/
theorem sharpness_gL_zero :
    chainDiscriminant 1 1 0 = 0 ∧ alphaMinus 1 1 0 = 1 ∧ alphaPlus 1 1 0 = 1 := by
  have hD : chainDiscriminant 1 1 0 = 0 := by
    rw [chainDiscriminant_def, betaParam_def]
    norm_num
  refine ⟨hD, ?_, ?_⟩
  · rw [alphaMinus_def, hD, Real.sqrt_zero, betaParam_def]
    norm_num
  · rw [alphaPlus_def, hD, Real.sqrt_zero, betaParam_def]
    norm_num

end Papers.arxiv_2205_12185
