module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Vielma-Leal, Ademir Pastor,
   "Exact Controllability and Stabilization for Linear Dispersive PDE’s on the Two-Dimensional
   Torus", arXiv:2210.09130, https://arxiv.org/abs/2210.09130, DOI:
   https://doi.org/10.1137/22m1529361. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Pairing
public import Papers.arxiv_2210_09130.ModelSpectra

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dispersive Gap Counterexamples and Superlinear Infinite-Gap Witness

Explicit Pell-type and nested-interval spectral gap counterexamples for non-integer exponents
`α > 0` in the dispersion-generalized BOZK model (`dgbozkSymbol`, Subsection 6.4 of
`arXiv:2210.09130`), together with a genuine order-4 superlinear multiplier
(`cantorSuperlinearSymbol`, `r = 5`) witnessing `asymptoticEigenvalueGap = ⊤` for Remark 4.8.

## Main declarations

* Non-integer `dgbozkSymbol` gap counterexamples (Subsection 6.4):
  `Papers.arxiv_2210_09130.pellPair`,
  `Papers.arxiv_2210_09130.pellPair_sq`,
  `Papers.arxiv_2210_09130.asymptoticEigenvalueGap_dgbozkSymbol_le_of_ne`,
  `Papers.arxiv_2210_09130.asymptoticEigenvalueGap_dgbozkSymbol_half`,
  `Papers.arxiv_2210_09130.exists_asymptoticEigenvalueGap_dgbozkSymbol_le`,
  `Papers.arxiv_2210_09130.exists_dgbozkSymbol_time_threshold_violation`,
  `Papers.arxiv_2210_09130.exists_eigenvalueGap_dgbozkSymbol_eq_zero`.
* Superlinear `γ' = ⊤` witness (Remark 4.8):
  `Papers.arxiv_2210_09130.cantorSuperlinearSymbol`,
  `Papers.arxiv_2210_09130.isOrderMultiplier_cantorSuperlinearSymbol`,
  `Papers.arxiv_2210_09130.hypH3_cantorSuperlinearSymbol`,
  `Papers.arxiv_2210_09130.eigenvalueGap_cantorSuperlinearSymbol_pos`,
  `Papers.arxiv_2210_09130.asymptoticEigenvalueGap_cantorSuperlinearSymbol`,
  `Papers.arxiv_2210_09130.two_pi_lt_asymptoticEigenvalueGap_mul_of_top`.

## Source correspondence

* `Control_Stab_2D_BO2022_submitted.tex`: Section 4 Remark 4.8
  (`L1396–1398`) and Subsection 6.4 (`\eqref{DGBOZK}`–`\eqref{key1}`, `L1585–1643`).

## Formalization Notes

* Subsection 6.4 (`L1642–1643`) concludes exact controllability for every `T > 2π` for all `α > 0`
  without verifying the gap hypotheses `γ > 0` and `γ' ≥ 1` on `λ_k = k₁(|k₁|^α + k₂²)`. While
  positive integer exponents `α = m ≥ 1` satisfy `γ = γ' = 1`
  (`eigenvalueGap_dgbozkSymbol_natCast`), for non-integer `α > 0` we prove: (a) at `α = 1/2`,
  `γ' ≤ 3 - 2√2 < 1` and `T = 3π > 2π` violates `T > 2π / γ'`; (b) `γ'` can be arbitrarily small
  across `α > 0`, violating any fixed threshold `T₀ > 0`; and (c) there exists `α ∈ [1/2, 1]` with
  `γ = 0`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2210_09130

/-! ### 1. Non-Integer Dispersion-Generalized BOZK Gap Counterexamples (Subsection 6.4) -/

/-- Recursive Pell-type sequence `(x_n, y_n)` solving `x_n² - 2 y_n² = 2`, used to construct
near-resonant frequency pairs `(2, y_n)` and `(1, x_n)` for `dgbozkSymbol α`. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n + 1 => (3 * (pellPair n).1 + 4 * (pellPair n).2, 2 * (pellPair n).1 + 3 * (pellPair n).2)

theorem pellPair_zero : pellPair 0 = (2, 1) := by rfl

theorem pellPair_succ (n : ℕ) :
    pellPair (n + 1) =
      (3 * (pellPair n).1 + 4 * (pellPair n).2, 2 * (pellPair n).1 + 3 * (pellPair n).2) := by rfl

/-- Generalized Pell identity `x_n² = 2 y_n² + 2` for `pellPair`. -/
theorem pellPair_sq (n : ℕ) : (pellPair n).1 ^ 2 = 2 * (pellPair n).2 ^ 2 + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pellPair_succ]
    dsimp only
    nlinarith [ih]

private theorem pellPair_pos (n : ℕ) : 1 ≤ (pellPair n).1 ∧ 1 ≤ (pellPair n).2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pellPair_succ]; dsimp only; omega

private theorem strictMono_pellPair_fst : StrictMono (fun n : ℕ ↦ (pellPair n).1) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have h := pellPair_pos n; rw [pellPair_succ]; dsimp only; omega

private theorem strictMono_pellPair_snd : StrictMono (fun n : ℕ ↦ (pellPair n).2) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have h := pellPair_pos n; rw [pellPair_succ]; dsimp only; omega

/-- Uniform Pell upper bound `γ'(dgbozkSymbol α) ≤ |2 · 2^α - 3|` whenever `2 · 2^α ≠ 3`. -/
theorem asymptoticEigenvalueGap_dgbozkSymbol_le_of_ne (α : ℝ) (hne : 2 * (2 : ℝ) ^ α ≠ 3) :
    asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)) ≤
      ENNReal.ofReal |2 * (2 : ℝ) ^ α - 3| := by
  let p : ℕ → ℤ × ℤ := fun n ↦ (2, ((pellPair n).2 : ℤ))
  let q : ℕ → ℤ × ℤ := fun n ↦ (1, ((pellPair n).1 : ℤ))
  have hp_val (n : ℕ) : dispersionEigenvalue (dgbozkSymbol α) (p n) =
      2 * (2 : ℝ) ^ α + 2 * ((pellPair n).2 : ℝ) ^ 2 := by
    simp only [p, dispersionEigenvalue_dgbozkSymbol, Int.cast_ofNat, Int.cast_natCast]
    rw [abs_of_pos two_pos]
    ring
  have hq_val (n : ℕ) : dispersionEigenvalue (dgbozkSymbol α) (q n) =
      1 + ((pellPair n).1 : ℝ) ^ 2 := by
    simp [q, dispersionEigenvalue_dgbozkSymbol]
  have hdiff (n : ℕ) : dispersionEigenvalue (dgbozkSymbol α) (p n) -
      dispersionEigenvalue (dgbozkSymbol α) (q n) = 2 * (2 : ℝ) ^ α - 3 := by
    have hsq : ((pellPair n).1 : ℝ) ^ 2 = 2 * ((pellPair n).2 : ℝ) ^ 2 + 2 := by
      exact_mod_cast pellPair_sq n
    rw [hp_val, hq_val, hsq]; ring
  have hp_inj : Function.Injective (fun n : ℕ ↦ dispersionEigenvalue (dgbozkSymbol α) (p n)) := by
    refine StrictMono.injective fun a b hab ↦ ?_
    rw [hp_val, hp_val]
    have hlt : ((pellPair a).2 : ℝ) < ((pellPair b).2 : ℝ) :=
      Nat.cast_lt.2 (strictMono_pellPair_snd hab)
    have hsq : ((pellPair a).2 : ℝ) ^ 2 < ((pellPair b).2 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) two_ne_zero
    linarith
  have hq_inj : Function.Injective (fun n : ℕ ↦ dispersionEigenvalue (dgbozkSymbol α) (q n)) := by
    refine StrictMono.injective fun a b hab ↦ ?_
    rw [hq_val, hq_val]
    have hlt : ((pellPair a).1 : ℝ) < ((pellPair b).1 : ℝ) :=
      Nat.cast_lt.2 (strictMono_pellPair_fst hab)
    have hsq : ((pellPair a).1 : ℝ) ^ 2 < ((pellPair b).1 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) two_ne_zero
    linarith
  exact asymptoticEigenvalueGap_le_of_seq hp_inj hq_inj
    (fun n ↦ sub_ne_zero.1 (by rw [hdiff]; exact sub_ne_zero.2 hne))
    (fun n ↦ by rw [hdiff])

/-- Explicit rational counterexample (`α = 1/2`): `γ'(dgbozkSymbol (1/2)) ≤ 3 - 2√2 < 1`, and the
horizon `T = 3π > 2π` violates the asymptotic gap threshold `2π < γ' T`. -/
theorem asymptoticEigenvalueGap_dgbozkSymbol_half :
    asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol (1 / 2))) ≤
        ENNReal.ofReal (3 - 2 * Real.sqrt 2) ∧
      ENNReal.ofReal (3 - 2 * Real.sqrt 2) < 1 ∧
      ¬ (ENNReal.ofReal (2 * Real.pi) <
        asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol (1 / 2))) *
          ENNReal.ofReal (3 * Real.pi)) := by
  have hrpow : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hlt3 : 2 * Real.sqrt 2 < 3 := by
    by_contra hge
    push Not at hge
    have : (3 : ℝ) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
    linarith
  have hgt28 : (14 / 5 : ℝ) ≤ 2 * Real.sqrt 2 := by
    by_contra hlt
    push Not at hlt
    have hnn : 0 ≤ 2 * Real.sqrt 2 := by positivity
    have : (2 * Real.sqrt 2) ^ 2 < (14 / 5 : ℝ) ^ 2 := pow_lt_pow_left₀ hlt hnn two_ne_zero
    linarith
  have hle : asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol (1 / 2))) ≤
      ENNReal.ofReal (3 - 2 * Real.sqrt 2) := by
    have h := asymptoticEigenvalueGap_dgbozkSymbol_le_of_ne (1 / 2)
      (by rw [hrpow]; linarith)
    rwa [hrpow, abs_of_neg (by linarith), neg_sub] at h
  have hlt_one : ENNReal.ofReal (3 - 2 * Real.sqrt 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 (by linarith)
  refine ⟨hle, hlt_one, ?_⟩
  rw [not_lt]
  calc asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol (1 / 2))) *
        ENNReal.ofReal (3 * Real.pi)
      ≤ ENNReal.ofReal (3 - 2 * Real.sqrt 2) * ENNReal.ofReal (3 * Real.pi) := by gcongr
    _ = ENNReal.ofReal ((3 - 2 * Real.sqrt 2) * (3 * Real.pi)) :=
        (ENNReal.ofReal_mul (by linarith)).symm
    _ ≤ ENNReal.ofReal (2 * Real.pi) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])

/-- For every `ε > 0`, there exists `α > 0` such that `γ'(dgbozkSymbol α) ≤ ε`. -/
theorem exists_asymptoticEigenvalueGap_dgbozkSymbol_le {ε : ℝ} (hε : 0 < ε) :
    ∃ α > 0, asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)) ≤
      ENNReal.ofReal ε := by
  let α : ℝ := Real.log ((3 + ε) / 2) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have harg : 1 < (3 + ε) / 2 := by linarith
  have hα : 0 < α := div_pos (Real.log_pos harg) hlog2
  have hrpow : 2 * (2 : ℝ) ^ α = 3 + ε := by
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ hlog2.ne',
      Real.exp_log (zero_lt_one.trans harg)]
    ring
  refine ⟨α, hα, ?_⟩
  have h := asymptoticEigenvalueGap_dgbozkSymbol_le_of_ne α (by rw [hrpow]; linarith)
  rwa [hrpow, show 3 + ε - 3 = ε by ring, abs_of_pos hε] at h

/-- For every horizon `T₀ > 0`, there exists `α > 0` whose asymptotic eigenvalue gap violates the
exact controllability threshold `2π < γ'(dgbozkSymbol α) · T₀`. -/
theorem exists_dgbozkSymbol_time_threshold_violation {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ α > 0, asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)) *
      ENNReal.ofReal T₀ < ENNReal.ofReal (2 * Real.pi) := by
  obtain ⟨α, hα, hle⟩ := exists_asymptoticEigenvalueGap_dgbozkSymbol_le
    (div_pos Real.pi_pos hT₀)
  refine ⟨α, hα, ?_⟩
  calc asymptoticEigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)) * ENNReal.ofReal T₀
      ≤ ENNReal.ofReal (Real.pi / T₀) * ENNReal.ofReal T₀ := by gcongr
    _ = ENNReal.ofReal (Real.pi / T₀ * T₀) :=
        (ENNReal.ofReal_mul (div_pos Real.pi_pos hT₀).le).symm
    _ = ENNReal.ofReal Real.pi := by rw [div_mul_cancel₀ _ hT₀.ne']
    _ < ENNReal.ofReal (2 * Real.pi) :=
        ENNReal.ofReal_lt_ofReal_iff Real.two_pi_pos |>.2 (by linarith [Real.pi_pos])

private theorem exists_sub_Icc_dgbozk_close {a b ε : ℝ} (ha : 1 / 2 ≤ a) (hab : a < b)
    (hε : 0 < ε) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      ∃ k k' : ℤ × ℤ, ∀ α ∈ Set.Icc a' b',
        dispersionEigenvalue (dgbozkSymbol α) k ≠ dispersionEigenvalue (dgbozkSymbol α) k' ∧
          |dispersionEigenvalue (dgbozkSymbol α) k - dispersionEigenvalue (dgbozkSymbol α) k'| ≤
            ε := by
  have hba : 0 < b - a := sub_pos.2 hab
  let k₁ : ℕ := max 4 (⌈(5 : ℝ) ^ (1 / (b - a))⌉₊ + 1)
  have hk₁_ge4 : (4 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast le_max_left 4 _
  have hk₁_pos : 0 < (k₁ : ℝ) := by linarith
  have hk₁_gt1 : 1 < (k₁ : ℝ) := by linarith
  have hk₁_pow5 : 5 ≤ (k₁ : ℝ) ^ (b - a) := by
    have hle : (5 : ℝ) ^ (1 / (b - a)) ≤ (k₁ : ℝ) := by
      have hceil : (5 : ℝ) ^ (1 / (b - a)) ≤ (⌈(5 : ℝ) ^ (1 / (b - a))⌉₊ : ℝ) := Nat.le_ceil _
      have hmax : (⌈(5 : ℝ) ^ (1 / (b - a))⌉₊ : ℝ) ≤ (k₁ : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (le_max_right 4 _)
      exact hceil.trans hmax
    calc (5 : ℝ) = ((5 : ℝ) ^ (1 / (b - a))) ^ (b - a) := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hba.ne', Real.rpow_one]
      _ ≤ (k₁ : ℝ) ^ (b - a) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hle hba.le
  set X : ℝ := (k₁ : ℝ) ^ (a + 1)
  have hX_ge4 : 4 ≤ X := by
    calc (4 : ℝ) ≤ (k₁ : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hk₁_ge4
      _ ≤ X := Real.rpow_le_rpow_of_exponent_le hk₁_gt1.le (by linarith)
  have hX_nonneg : 0 ≤ X := by linarith
  let k₂ : ℕ := ⌊Real.sqrt X⌋₊ + 1
  have hfa_lt : X < 1 + (k₂ : ℝ) ^ 2 := by
    have hlt : Real.sqrt X < (k₂ : ℝ) := by
      simpa only [k₂, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.sqrt X)
    have hsq : X < (k₂ : ℝ) ^ 2 := by
      rw [← Real.sq_sqrt hX_nonneg]
      exact pow_lt_pow_left₀ hlt (Real.sqrt_nonneg X) two_ne_zero
    linarith
  have hfb_gt : 1 + (k₂ : ℝ) ^ 2 < (k₁ : ℝ) ^ (b + 1) := by
    have hk₂_le : (k₂ : ℝ) ≤ Real.sqrt X + 1 := by
      dsimp only [k₂]
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (Real.sqrt_nonneg X)]
    have hsq_le : (k₂ : ℝ) ^ 2 ≤ (Real.sqrt X + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg k₂) hk₂_le 2
    have hsqrt_le : 2 * Real.sqrt X ≤ X + 1 := by
      nlinarith [sq_nonneg (Real.sqrt X - 1), Real.sq_sqrt hX_nonneg]
    have hprod : X * 5 ≤ (k₁ : ℝ) ^ (b + 1) := by
      rw [show b + 1 = (a + 1) + (b - a) by ring, Real.rpow_add hk₁_pos]
      exact mul_le_mul_of_nonneg_left hk₁_pow5 hX_nonneg
    nlinarith [Real.sq_sqrt hX_nonneg]
  let f : ℝ → ℝ := fun α ↦ (k₁ : ℝ) ^ (α + 1)
  have hf_cont : Continuous f :=
    Continuous.rpow continuous_const (continuous_id.add continuous_const)
      (fun _ ↦ Or.inl hk₁_pos.ne')
  have hf_mono : StrictMono f := fun x y hxy ↦
    Real.rpow_lt_rpow_of_exponent_lt hk₁_gt1 (by linarith)
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := intermediate_value_Icc hab.le hf_cont.continuousOn
    ⟨hfa_lt.le, hfb_gt.le⟩
  have hα₀_lt_b : α₀ < b := lt_of_le_of_ne hα₀_mem.2 fun heq ↦ by
    rw [heq] at hα₀_eq; exact hfb_gt.ne hα₀_eq.symm
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.1 hf_cont.continuousAt ε hε
  let δ : ℝ := min (b - α₀) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (sub_pos.2 hα₀_lt_b) (half_pos hδ₁_pos)
  refine ⟨α₀ + δ / 2, α₀ + δ, by linarith [hα₀_mem.1], by linarith,
    by linarith [min_le_left (b - α₀) (δ₁ / 2)], ((k₁ : ℤ), 0), (1, (k₂ : ℤ)), fun α hα ↦ ?_⟩
  have hlam1 : dispersionEigenvalue (dgbozkSymbol α) ((k₁ : ℤ), 0) = f α := by
    simp only [dispersionEigenvalue_dgbozkSymbol, Int.cast_natCast, Int.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, f]
    rw [abs_of_pos hk₁_pos, Real.rpow_add_one hk₁_pos.ne', mul_comm]
  have hlam2 : dispersionEigenvalue (dgbozkSymbol α) (1, (k₂ : ℤ)) = 1 + (k₂ : ℝ) ^ 2 := by
    simp [dispersionEigenvalue_dgbozkSymbol]
  rw [hlam1, hlam2, ← hα₀_eq]
  have hgt : f α₀ < f α := hf_mono (by linarith [hα.1])
  have hdist : dist α α₀ < δ₁ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hα.1])]
    linarith [hα.2, min_le_right (b - α₀) (δ₁ / 2)]
  have hclose : |f α - f α₀| < ε := by simpa only [Real.dist_eq] using hδ₁ hdist
  exact ⟨hgt.ne', hclose.le⟩

private def dgbozkZeroGapTower :
    ℕ → {p : ℝ × ℝ // 1 / 2 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}
  | 0 => ⟨(1 / 2, 1), le_rfl, by norm_num, le_rfl⟩
  | n + 1 =>
    let cur := dgbozkZeroGapTower n
    let hex := exists_sub_Icc_dgbozk_close cur.2.1 cur.2.2.1
      (by positivity : 0 < 1 / ((n : ℝ) + 1))
    let a' := Classical.choose hex
    let hex2 := Classical.choose_spec hex
    let b' := Classical.choose hex2
    let hb' := Classical.choose_spec hex2
    ⟨(a', b'), cur.2.1.trans hb'.1, hb'.2.1, hb'.2.2.1.trans cur.2.2.2⟩

/-- Uncountable/nested-interval counterexample: there exists `α ∈ [1/2, 1]` for which the uniform
distinct-eigenvalue gap `γ(dgbozkSymbol α)` vanishes identically (`γ = 0`). -/
theorem exists_eigenvalueGap_dgbozkSymbol_eq_zero :
    ∃ α ∈ Set.Icc (1 / 2 : ℝ) 1,
      eigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)) = 0 := by
  let t : ℕ → Set ℝ := fun n ↦ Set.Icc (dgbozkZeroGapTower n).1.1 (dgbozkZeroGapTower n).1.2
  have hnest (n : ℕ) : t (n + 1) ⊆ t n := by
    let cur := dgbozkZeroGapTower n
    let hex := exists_sub_Icc_dgbozk_close cur.2.1 cur.2.2.1
      (by positivity : 0 < 1 / ((n : ℝ) + 1))
    let hb' := Classical.choose_spec (Classical.choose_spec hex)
    exact Set.Icc_subset_Icc hb'.1 hb'.2.2.1
  obtain ⟨α, hα_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    hnest (fun n ↦ Set.nonempty_Icc.2 (dgbozkZeroGapTower n).2.2.1.le)
    isCompact_Icc (fun _ ↦ isClosed_Icc)
  have hα_mem (n : ℕ) : α ∈ t n := Set.mem_iInter.1 hα_inter n
  refine ⟨α, hα_mem 0, nonpos_iff_eq_zero.1 ?_⟩
  have hbound (n : ℕ) : eigenvalueGap (dispersionEigenvalue (dgbozkSymbol α)) ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    let cur := dgbozkZeroGapTower n
    let hex := exists_sub_Icc_dgbozk_close cur.2.1 cur.2.2.1
      (by positivity : 0 < 1 / ((n : ℝ) + 1))
    let hb' := Classical.choose_spec (Classical.choose_spec hex)
    obtain ⟨k, k', hkk'⟩ := hb'.2.2.2
    obtain ⟨hne, hle⟩ := hkk' α (hα_mem (n + 1))
    exact (eigenvalueGap_le_of_lam_ne hne).trans (ENNReal.ofReal_le_ofReal hle)
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

/-! ### 2. Superlinear Witness for Remark 4.8 (`γ' = ⊤`) -/

/-- Superlinear multiplier symbol of order `5 - 1 = 4` encoding Cantor's pairing `(Nat.pair)` so
that distinct off-axis frequencies have quadratically separated integer eigenvalues, witnessing
`asymptoticEigenvalueGap = ⊤`. -/
def cantorSuperlinearSymbol (k : ℤ × ℤ) : ℝ :=
  if k.1 = 0 then 0
  else ((Nat.pair k.1.natAbs k.2.natAbs + 1 : ℕ) : ℝ) ^ 2 / |(k.1 : ℝ)|

theorem cantorSuperlinearSymbol_def (k : ℤ × ℤ) :
    cantorSuperlinearSymbol k =
      if k.1 = 0 then 0
      else ((Nat.pair k.1.natAbs k.2.natAbs + 1 : ℕ) : ℝ) ^ 2 / |(k.1 : ℝ)| := by rfl

private theorem nat_pair_succ_le_sq (a b : ℕ) : Nat.pair a b + 1 ≤ (a + b + 1) ^ 2 := by
  rw [Nat.pair]
  split_ifs with h
  · nlinarith
  · nlinarith

@[simp, grind =] theorem dispersionEigenvalue_cantorSuperlinearSymbol (k : ℤ × ℤ) :
    dispersionEigenvalue cantorSuperlinearSymbol k =
      (Int.sign k.1 : ℝ) * ((Nat.pair k.1.natAbs k.2.natAbs + 1 : ℕ) : ℝ) ^ 2 := by
  rw [dispersionEigenvalue_def, cantorSuperlinearSymbol_def]
  rcases lt_trichotomy k.1 0 with hk | hk | hk
  · have hne : k.1 ≠ 0 := hk.ne
    have hcast : (k.1 : ℝ) < 0 := Int.cast_lt_zero.2 hk
    simp only [hne, ↓reduceIte, Int.sign_eq_neg_one_of_neg hk, Int.cast_neg, Int.cast_one,
      abs_of_neg hcast]
    field_simp [hcast.ne]
  · simp [hk]
  · have hne : k.1 ≠ 0 := hk.ne'
    have hcast : 0 < (k.1 : ℝ) := Int.cast_pos.2 hk
    simp only [hne, ↓reduceIte, Int.sign_eq_one_of_pos hk, Int.cast_one, abs_of_pos hcast, one_mul]
    field_simp [hcast.ne']

private def cantorSignedIndex (k : ℤ × ℤ) : ℤ :=
  Int.sign k.1 * ((Nat.pair k.1.natAbs k.2.natAbs + 1 : ℕ) : ℤ)

private theorem dispersionEigenvalue_cantor_eq_signed_sq (k : ℤ × ℤ) :
    dispersionEigenvalue cantorSuperlinearSymbol k =
      (cantorSignedIndex k : ℝ) * |(cantorSignedIndex k : ℝ)| := by
  rw [dispersionEigenvalue_cantorSuperlinearSymbol, cantorSignedIndex, Int.cast_mul,
    Int.cast_natCast, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Nat.pair _ _ + 1 : ℕ))]
  rcases lt_trichotomy k.1 0 with hk | hk | hk
  · rw [Int.sign_eq_neg_one_of_neg hk]; simp; ring
  · rw [hk]; simp
  · rw [Int.sign_eq_one_of_pos hk]; simp; ring

private theorem strictMono_int_mul_abs : StrictMono (fun z : ℤ ↦ (z : ℝ) * |(z : ℝ)|) :=
  fun a b hab ↦ by
    dsimp only
    have hlt : (a : ℝ) < (b : ℝ) := Int.cast_lt.2 hab
    rcases le_or_gt 0 (a : ℝ) with ha | ha
    · rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hlt.le)]
      exact mul_lt_mul_of_nonneg_of_pos hlt hlt.le ha (ha.trans_lt hlt)
    · rcases le_or_gt 0 (b : ℝ) with hb | hb
      · have hneg : (a : ℝ) * |(a : ℝ)| < 0 :=
          mul_neg_of_neg_of_pos ha (abs_pos.2 ha.ne)
        exact hneg.trans_le (mul_nonneg hb (abs_nonneg _))
      · rw [abs_of_neg ha, abs_of_neg hb]
        nlinarith

/-- `cantorSuperlinearSymbol` is a multiplier symbol of order `5 - 1 = 4`. -/
theorem isOrderMultiplier_cantorSuperlinearSymbol :
    IsOrderMultiplier cantorSuperlinearSymbol 5 := by
  refine ⟨by norm_num, 81, by norm_num, 1, zero_le_one, fun k hk ↦ ?_⟩
  rw [cantorSuperlinearSymbol_def, show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  split_ifs with hk1
  · rw [abs_zero]; positivity
  · have hk1_ge1 : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs hk1
    have hpair_le : ((Nat.pair k.1.natAbs k.2.natAbs + 1 : ℕ) : ℝ) ≤ (3 * freqNorm k) ^ 2 := by
      have hnat : ((Nat.pair k.1.natAbs k.2.natAbs + 1 : ℕ) : ℝ) ≤
          ((k.1.natAbs + k.2.natAbs + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast nat_pair_succ_le_sq k.1.natAbs k.2.natAbs
      have hsum : ((k.1.natAbs + k.2.natAbs + 1 : ℕ) : ℝ) ≤ 3 * freqNorm k := by
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
        linarith [abs_fst_le_freqNorm k, abs_snd_le_freqNorm k, hk]
      exact hnat.trans (pow_le_pow_left₀ (by positivity) hsum 2)
    have hsq_le : ((Nat.pair k.1.natAbs k.2.natAbs + 1 : ℕ) : ℝ) ^ 2 ≤ 81 * freqNorm k ^ 4 := by
      calc ((Nat.pair k.1.natAbs k.2.natAbs + 1 : ℕ) : ℝ) ^ 2
          ≤ ((3 * freqNorm k) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hpair_le 2
        _ = 81 * freqNorm k ^ 4 := by ring
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) hk1_ge1).trans hsq_le

private theorem natAbs_sign_of_ne_zero {z : ℤ} (hz : z ≠ 0) : z.sign.natAbs = 1 := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h]; rfl
  · contradiction
  · rw [Int.sign_eq_one_of_pos h]; rfl

/-- Spectral symmetry and off-axis multiplicity hypothesis `(H3)` for `cantorSuperlinearSymbol`. -/
theorem hypH3_cantorSuperlinearSymbol : HypH3 cantorSuperlinearSymbol := by
  rw [hypH3_def]
  refine
    { odd_fst := fun k₁ k₂ ↦ by simp [dispersionEigenvalue_cantorSuperlinearSymbol]
      even_snd := fun k₁ k₂ ↦ by simp [dispersionEigenvalue_cantorSuperlinearSymbol]
      unique_snd := fun {k₁} k₂ j₂ hk₁ heq ↦ ?_
      unique_fst := fun k₁ {k₂} j₁ hk₂ heq ↦ ?_ }
  · rw [dispersionEigenvalue_cantor_eq_signed_sq, dispersionEigenvalue_cantor_eq_signed_sq] at heq
    have hz : cantorSignedIndex (k₁, j₂) = cantorSignedIndex (k₁, k₂) :=
      strictMono_int_mul_abs.injective heq
    dsimp only [cantorSignedIndex] at hz
    have hsign : Int.sign k₁ ≠ 0 := mt Int.sign_eq_zero_iff_zero.1 hk₁
    have hpair_int := mul_left_cancel₀ hsign hz
    have hpair : Nat.pair k₁.natAbs j₂.natAbs = Nat.pair k₁.natAbs k₂.natAbs := by omega
    exact Int.natAbs_eq_natAbs_iff.1 (Nat.pair_eq_pair.1 hpair).2
  · rw [dispersionEigenvalue_cantor_eq_signed_sq, dispersionEigenvalue_cantor_eq_signed_sq] at heq
    have hz : cantorSignedIndex (j₁, k₂) = cantorSignedIndex (k₁, k₂) :=
      strictMono_int_mul_abs.injective heq
    by_cases hk₁ : k₁ = 0
    · subst hk₁
      have hj0 : Int.sign j₁ = 0 := by
        simp only [cantorSignedIndex, Int.sign_zero, zero_mul, mul_eq_zero] at hz
        exact hz.resolve_right (by omega)
      exact Int.sign_eq_zero_iff_zero.1 hj0
    · have habs : (cantorSignedIndex (j₁, k₂)).natAbs = (cantorSignedIndex (k₁, k₂)).natAbs :=
        congrArg Int.natAbs hz
      have hj₁ : j₁ ≠ 0 := fun h0 ↦ by
        simp only [h0, cantorSignedIndex, Int.sign_zero, zero_mul, zero_eq_mul,
          Int.sign_eq_zero_iff_zero] at hz
        exact hk₁ (hz.resolve_right (by omega))
      have hpair : Nat.pair j₁.natAbs k₂.natAbs + 1 = Nat.pair k₁.natAbs k₂.natAbs + 1 := by
        simpa only [cantorSignedIndex, Int.natAbs_mul, natAbs_sign_of_ne_zero hj₁,
          natAbs_sign_of_ne_zero hk₁, one_mul, Int.natAbs_natCast] using habs
      have hnatAbs : j₁.natAbs = k₁.natAbs := (Nat.pair_eq_pair.1 (Nat.succ.inj hpair)).1
      have hsign : Int.sign j₁ = Int.sign k₁ := by
        rw [cantorSignedIndex, cantorSignedIndex, hnatAbs] at hz
        exact mul_right_cancel₀ (by omega) hz
      rw [← Int.sign_mul_natAbs j₁, ← Int.sign_mul_natAbs k₁, hsign, hnatAbs]

/-- Strictly positive uniform eigenvalue gap (`1 ≤ γ`) for `cantorSuperlinearSymbol`. -/
theorem eigenvalueGap_cantorSuperlinearSymbol_pos :
    0 < eigenvalueGap (dispersionEigenvalue cantorSuperlinearSymbol) := by
  have h1 := (one_le_eigenvalueGap_of_int
    (lam := dispersionEigenvalue cantorSuperlinearSymbol) fun k ↦
      ⟨cantorSignedIndex k * |cantorSignedIndex k|, by
        rw [dispersionEigenvalue_cantor_eq_signed_sq]; push_cast; rfl⟩).1
  exact zero_lt_one.trans_le h1

private theorem int_mul_abs_gap {a b : ℤ} (hab : a ≠ b) {N : ℕ} (ha : (N : ℤ) < |a|)
    (hb : (N : ℤ) < |b|) :
    (N : ℤ) ≤ |a * |a| - (b * |b|)| := by
  have hN1 : (N : ℤ) + 1 ≤ |a| := ha
  have hN2 : (N : ℤ) + 1 ≤ |b| := hb
  rcases lt_trichotomy a 0 with ha0 | rfl | ha0
  · rw [abs_of_neg ha0] at hN1 ⊢
    rcases lt_trichotomy b 0 with hb0 | rfl | hb0
    · rw [abs_of_neg hb0] at hN2 ⊢
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hstep : (-b + 1) ^ 2 ≤ (-a) ^ 2 := by nlinarith
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · have hstep : (-a + 1) ^ 2 ≤ (-b) ^ 2 := by nlinarith
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · simp only [abs_zero] at hN2; omega
    · rw [abs_of_pos hb0] at hN2 ⊢
      rw [abs_of_nonpos (by nlinarith)]; nlinarith
  · simp only [abs_zero] at hN1; omega
  · rw [abs_of_pos ha0] at hN1 ⊢
    rcases lt_trichotomy b 0 with hb0 | rfl | hb0
    · rw [abs_of_neg hb0] at hN2 ⊢
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · simp only [abs_zero] at hN2; omega
    · rw [abs_of_pos hb0] at hN2 ⊢
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hstep : (a + 1) ^ 2 ≤ b ^ 2 := by nlinarith
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · have hstep : (b + 1) ^ 2 ≤ a ^ 2 := by nlinarith
        rw [abs_of_nonneg (by nlinarith)]; nlinarith

/-- `cantorSuperlinearSymbol` achieves infinite asymptotic eigenvalue gap `γ' = ⊤`. -/
theorem asymptoticEigenvalueGap_cantorSuperlinearSymbol :
    asymptoticEigenvalueGap (dispersionEigenvalue cantorSuperlinearSymbol) = ⊤ := by
  classical
  let lam := dispersionEigenvalue cantorSuperlinearSymbol
  let J := canonicalTransversal lam
  have hcan := isEigenvalueTransversal_canonicalTransversal lam
  let f : J → ℤ := fun x ↦ cantorSignedIndex x.1
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    apply Subtype.ext
    apply hcan.injOn x.2 y.2
    dsimp only [lam]
    rw [dispersionEigenvalue_cantor_eq_signed_sq, dispersionEigenvalue_cantor_eq_signed_sq]
    exact congrArg (fun z : ℤ ↦ (z : ℝ) * |(z : ℝ)|) hxy
  have hge_nat (N : ℕ) : ENNReal.ofReal (N : ℝ) ≤ asymptoticEigenvalueGap lam := by
    have hfin : (f ⁻¹' (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)).Finite :=
      (Finset.finite_toSet _).preimage hf_inj.injOn
    let S : Finset J := hfin.toFinset
    rw [asymptoticEigenvalueGap_def, Fourier.asymptoticFreqGap_def]
    refine le_trans ?_
      (le_iSup (fun T : Finset J ↦ Fourier.freqGap (fun i : {x : J // x ∉ T} ↦ lam i.1.1)) S)
    rw [Fourier.ofReal_le_freqGap_iff]
    intro i j hij
    have hne : f i.1 ≠ f j.1 := hf_inj.ne (Subtype.val_injective.ne hij)
    have hi_out : (N : ℤ) < |f i.1| := by
      by_contra hle; push Not at hle
      exact i.2 (hfin.mem_toFinset.2 (Finset.mem_coe.2 (Finset.mem_Icc.2 (abs_le.1 hle))))
    have hj_out : (N : ℤ) < |f j.1| := by
      by_contra hle; push Not at hle
      exact j.2 (hfin.mem_toFinset.2 (Finset.mem_coe.2 (Finset.mem_Icc.2 (abs_le.1 hle))))
    have hgap := int_mul_abs_gap hne hi_out hj_out
    have hgap_real : (N : ℝ) ≤
        |(f i.1 : ℝ) * |(f i.1 : ℝ)| - ((f j.1 : ℝ) * |(f j.1 : ℝ)|)| := by
      exact_mod_cast hgap
    dsimp only [lam, f] at hgap_real ⊢
    rwa [dispersionEigenvalue_cantor_eq_signed_sq, dispersionEigenvalue_cantor_eq_signed_sq]
  by_contra hne_top
  let r : ℝ := (asymptoticEigenvalueGap lam).toReal
  have hr_eq : ENNReal.ofReal r = asymptoticEigenvalueGap lam := ENNReal.ofReal_toReal hne_top
  have hle := hge_nat (⌊r⌋₊ + 1)
  rw [← hr_eq] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hle
  have hgt : r < ((⌊r⌋₊ + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one r
  linarith

/-- Whenever `asymptoticEigenvalueGap lam = ⊤`, the controllability/observability horizon condition
`2π < γ' T` holds for every positive time `T > 0`. -/
theorem two_pi_lt_asymptoticEigenvalueGap_mul_of_top {lam : ℤ × ℤ → ℝ}
    (hγ' : asymptoticEigenvalueGap lam = ⊤) {T : ℝ} (hT : 0 < T) :
    ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T := by
  have hT_ne : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hT).ne'
  rw [hγ', ENNReal.top_mul hT_ne]
  exact ENNReal.ofReal_lt_top

end Papers.arxiv_2210_09130
