module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03385.Process

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Causal Stationary Representation and Autocovariance for Vector Autoregressive Processes

This module formalizes the causal stationary representation, discrete Lyapunov equation,
bi-infinite `L¹` autocovariance summability (fixed-`n` short-memory property), and exact Bochner
integral autocovariance identity from Section 2.1 of Marie Badreau and Frédéric Proïa, *Consistency
and asymptotic normality in a class of nearly unstable processes* (`arXiv:2211.03385v2`).

## Main declarations

* `varAutocov`: stationary matrix autocovariance `Γ(h)` associated to `M` and
  innovation variance `σSq`.
* `varAutocov_natCast`, `varAutocov_neg`: nonnegative evaluation
  and transpose symmetry `Γ(-h) = Γ(h)ᵀ`.
* `summable_pow_mul_single_mul_transpose_pow`,
  `varAutocov_zero_sub_mul_transpose`,
  `summable_norm_varAutocov`: convergence of the Lyapunov series, discrete
  Lyapunov identity `Γ(0) - M Γ(0) Mᵀ = σ² K_p`, and bi-infinite summability `∑_{h ∈ ℤ} ‖Γ(h)‖ < ∞`.
* `causalVarProcess`, `ae_summable_norm_toLp_causalVarSummand`,
  `memLp_two_toLp_causalVarProcess`,
  `causalVarProcess_ae_eq_mulVec_add`,
  `integral_vecMulVec_causalVarProcess`: causal stationary moving-average
  process `Φ_k = ∑_{ℓ ≥ 0} M^ℓ E_{k-ℓ}`, a.s. absolute summability, `L²` membership, a.s.
  stationarity recursion `Φ_k = M Φ_{k-1} + E_k`, and exact Bochner integral identity
  `𝔼[Φ_{k+h} Φ_kᵀ] = Γ(h)`.

## Source correspondence

* Section 2.1 (`\label{ACV}` eq. `(2.4)`, `\label{Prop_Mem}`):
  `varAutocov`, `summable_pow_mul_single_mul_transpose_pow`,
  `varAutocov_zero_sub_mul_transpose`,
  `summable_norm_varAutocov`, `causalVarProcess`,
  `causalVarProcess_ae_eq_mulVec_add`,
  `integral_vecMulVec_causalVarProcess`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2211_03385

/-- Frobenius `ContinuousENorm` aligned with `Matrix`'s default product topology. -/
@[instance_reducible]
private noncomputable def frobeniusContinuousENorm {m n E : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] : ContinuousENorm (Matrix m n E) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n E)
    Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
      Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup)

attribute [local instance] frobeniusContinuousENorm

/-! ### Causal Stationary Representation and Autocovariance (`Sec 2.1`, eq. `(2.4)`) -/

/-- Deterministic stationary matrix autocovariance `Γ(h)` associated to transition matrix `M`
and innovation variance `σSq`: for `h ≥ 0`,
`Γ(h) = σSq • (M ^ h.toNat * ∑' ℓ : ℕ, M ^ ℓ * Matrix.single 0 0 1 * (Mᵀ) ^ ℓ)`, and for `h < 0`,
`Γ(h) = (Γ(-h))ᵀ`. -/
noncomputable def varAutocov {p : ℕ} [NeZero p] (M : Matrix (Fin p) (Fin p) ℝ) (σSq : ℝ)
    (h : ℤ) : Matrix (Fin p) (Fin p) ℝ :=
  if 0 ≤ h then
    σSq • (M ^ h.toNat * ∑' ℓ : ℕ, M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ)
  else
    (σSq • (M ^ (-h).toNat * ∑' ℓ : ℕ, M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ))ᵀ

/-- Definitional expansion of `varAutocov`. -/
theorem varAutocov_def {p : ℕ} [NeZero p] (M : Matrix (Fin p) (Fin p) ℝ) (σSq : ℝ) (h : ℤ) :
    varAutocov M σSq h =
      if 0 ≤ h then
        σSq • (M ^ h.toNat * ∑' ℓ : ℕ, M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ)
      else
        (σSq • (M ^ (-h).toNat * ∑' ℓ : ℕ, M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ))ᵀ := by
  rfl

/-- Evaluation of `varAutocov` at nonnegative integer lags `(h : ℕ)`. -/
@[simp, grind =]
theorem varAutocov_natCast {p : ℕ} [NeZero p] (M : Matrix (Fin p) (Fin p) ℝ) (σSq : ℝ) (h : ℕ) :
    varAutocov M σSq h =
      σSq • (M ^ h * ∑' ℓ : ℕ, M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ) := by
  simp [varAutocov_def]

/-- Symmetry relation `Γ(-h) = Γ(h)ᵀ` for all `h : ℤ`. -/
@[simp, grind =]
theorem varAutocov_neg {p : ℕ} [NeZero p] (M : Matrix (Fin p) (Fin p) ℝ) (σSq : ℝ) (h : ℤ) :
    varAutocov M σSq (-h) = (varAutocov M σSq h)ᵀ := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · have hpos : (0 : ℤ) ≤ -h := by omega
    have hnot : ¬ (0 : ℤ) ≤ h := by omega
    rw [varAutocov_def, varAutocov_def, ite_eq_left hpos, ite_eq_right hnot,
      Matrix.transpose_transpose]
  · have hsymm :
        (∑' ℓ : ℕ, M ^ ℓ * Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ) * (Mᵀ) ^ ℓ)ᵀ =
          ∑' ℓ : ℕ, M ^ ℓ * Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ) * (Mᵀ) ^ ℓ := by
      rw [Matrix.transpose_tsum]
      refine tsum_congr fun ℓ ↦ ?_
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_pow,
        Matrix.transpose_transpose, Matrix.transpose_single, Matrix.mul_assoc]
    simp [varAutocov_def, Matrix.transpose_smul, hsymm]
  · have hnot : ¬ (0 : ℤ) ≤ -h := by omega
    have hpos : (0 : ℤ) ≤ h := by omega
    rw [varAutocov_def, varAutocov_def, ite_eq_right hnot, ite_eq_left hpos]
    simp only [neg_neg]

/-- Under a geometric Frobenius power bound `‖M ^ k‖ ≤ C * r ^ k` with `0 ≤ r < 1`, the matrix
Lyapunov series `∑' ℓ, M ^ ℓ * K_p * (Mᵀ) ^ ℓ` is summable in `Matrix (Fin p) (Fin p) ℝ`. -/
theorem summable_pow_mul_single_mul_transpose_pow {p : ℕ} [NeZero p]
    (M : Matrix (Fin p) (Fin p) ℝ) {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ k : ℕ, ‖M ^ k‖ ≤ C * r ^ k) :
    Summable (fun ℓ : ℕ ↦ M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ) := by
  refine Summable.of_norm_bounded (g := fun ℓ : ℕ ↦ C ^ 2 * (r ^ 2) ^ ℓ) ?_ (fun ℓ ↦ ?_)
  · exact (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left (C ^ 2)
  · calc
      ‖M ^ ℓ * Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ) * (Mᵀ) ^ ℓ‖
        ≤ ‖M ^ ℓ * Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ)‖ * ‖(Mᵀ) ^ ℓ‖ :=
          Matrix.frobenius_norm_mul _ _
      _ ≤ (‖M ^ ℓ‖ * ‖Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ)‖) * ‖(M ^ ℓ)ᵀ‖ := by
          rw [← Matrix.transpose_pow]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ = ‖M ^ ℓ‖ * ‖M ^ ℓ‖ := by
          rw [frobenius_norm_single_zero, mul_one, Matrix.frobenius_norm_transpose]
      _ ≤ (C * r ^ ℓ) * (C * r ^ ℓ) :=
          mul_le_mul (hbound ℓ) (hbound ℓ) (norm_nonneg _)
            (mul_nonneg ((norm_nonneg (M ^ 0)).trans (by simpa using hbound 0)) (pow_nonneg hr0 ℓ))
      _ = C ^ 2 * (r ^ 2) ^ ℓ := by ring

/-- **Discrete Lyapunov equation**: under a geometric Frobenius power bound `‖M ^ k‖ ≤ C * r ^ k`
with `0 ≤ r < 1`, `varAutocov M σSq 0 - M * varAutocov M σSq 0 * Mᵀ = σSq • Matrix.single 0 0 1`.
-/
theorem varAutocov_zero_sub_mul_transpose {p : ℕ} [NeZero p] (M : Matrix (Fin p) (Fin p) ℝ)
    (σSq : ℝ) {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ k : ℕ, ‖M ^ k‖ ≤ C * r ^ k) :
    varAutocov M σSq 0 - M * varAutocov M σSq 0 * Mᵀ = σSq • Matrix.single 0 0 1 := by
  let S : Matrix (Fin p) (Fin p) ℝ := ∑' ℓ : ℕ, M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ
  have hs : Summable (fun ℓ : ℕ ↦ M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ) :=
    summable_pow_mul_single_mul_transpose_pow M hr0 hr1 hbound
  have hshift : M * S * Mᵀ =
      ∑' ℓ : ℕ, M ^ (ℓ + 1) * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ (ℓ + 1) := by
    have hL : M * S = ∑' ℓ : ℕ, M * (M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ) :=
      (hs.tsum_mul_left M).symm
    have hR : (∑' ℓ : ℕ, M * (M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ)) * Mᵀ =
        ∑' ℓ : ℕ, (M * (M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ)) * Mᵀ :=
      ((hs.mul_left M).tsum_mul_right Mᵀ).symm
    rw [hL, hR]
    refine tsum_congr fun ℓ ↦ ?_
    calc
      M * (M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ) * Mᵀ
        = (M * M ^ ℓ) * Matrix.single 0 0 (1 : ℝ) * ((Mᵀ) ^ ℓ * Mᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = M ^ (ℓ + 1) * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ (ℓ + 1) := by
            rw [← pow_succ', ← pow_succ]
  have hsplit : S = M * S * Mᵀ + Matrix.single 0 0 (1 : ℝ) := by
    rw [hshift, add_comm]
    have h0' := hs.tsum_eq_zero_add
    simpa [pow_zero] using h0'
  have h0 : varAutocov M σSq 0 = σSq • S := by simpa [S] using varAutocov_natCast M σSq 0
  rw [h0, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  congr 1
  exact sub_eq_of_eq_add' hsplit

/-- **Bi-infinite summability of `‖varAutocov M σSq h‖` over `ℤ`**: under a geometric Frobenius
power bound `‖M ^ k‖ ≤ C * r ^ k` (`0 ≤ r < 1`), `fun h : ℤ ↦ ‖varAutocov M σSq h‖` is summable.
-/
theorem summable_norm_varAutocov {p : ℕ} [NeZero p] (M : Matrix (Fin p) (Fin p) ℝ) (σSq : ℝ)
    {C r : ℝ} (_hC : 0 < C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ k : ℕ, ‖M ^ k‖ ≤ C * r ^ k) :
    Summable (fun h : ℤ ↦ ‖varAutocov M σSq h‖) := by
  let S : Matrix (Fin p) (Fin p) ℝ := ∑' ℓ : ℕ, M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ
  have hnat : Summable (fun n : ℕ ↦ ‖varAutocov M σSq n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (|σSq| * C * ‖S‖))
    rw [varAutocov_natCast, norm_smul, Real.norm_eq_abs]
    calc
      |σSq| * ‖M ^ n * S‖ ≤ |σSq| * (‖M ^ n‖ * ‖S‖) :=
        mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (abs_nonneg _)
      _ ≤ |σSq| * ((C * r ^ n) * ‖S‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _))
          (abs_nonneg _)
      _ = |σSq| * C * ‖S‖ * r ^ n := by ring
  have hneg : Summable (fun n : ℕ ↦ ‖varAutocov M σSq (-n : ℤ)‖) := by
    simpa only [varAutocov_neg, Matrix.frobenius_norm_transpose] using hnat
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg⟩

/-- Causal stationary representation `Φ_k(ω) = ∑'_{ℓ ≥ 0} M^ℓ (ε_{k - ℓ}(ω), 0, …, 0)ᵀ`
generated by transition matrix `M` and bi-infinite innovations `εZ : ℤ → Ω → ℝ`. -/
noncomputable def causalVarProcess {p : ℕ} [NeZero p] {Ω : Type*}
    (M : Matrix (Fin p) (Fin p) ℝ) (εZ : ℤ → Ω → ℝ) (k : ℤ) (ω : Ω) : Fin p → ℝ :=
  ∑' ℓ : ℕ, (M ^ ℓ).mulVec (Pi.single 0 (εZ (k - ℓ) ω))

/-- Definitional expansion of `causalVarProcess`. -/
theorem causalVarProcess_def {p : ℕ} [NeZero p] {Ω : Type*}
    (M : Matrix (Fin p) (Fin p) ℝ) (εZ : ℤ → Ω → ℝ) (k : ℤ) (ω : Ω) :
    causalVarProcess M εZ k ω = ∑' ℓ : ℕ, (M ^ ℓ).mulVec (Pi.single 0 (εZ (k - ℓ) ω)) := by
  rfl

/-- **Almost-sure absolute summability of the causal expansion**: under a geometric Frobenius power
bound `‖M ^ ℓ‖ ≤ C * r ^ ℓ` (`0 ≤ r < 1`) and identically distributed `L²` innovations
`εZ : ℤ → Ω → ℝ`, the summand `WithLp.toLp 2 ((M ^ ℓ).mulVec (Pi.single 0 (εZ (k - ℓ) ω)))` has
`P`-a.e. summable norms. -/
theorem ae_summable_norm_toLp_causalVarSummand {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Matrix (Fin p) (Fin p) ℝ) (εZ : ℤ → Ω → ℝ)
    (hident : ∀ k : ℤ, IdentDistrib (εZ k) (εZ 0) P P) (hmemLp : MemLp (εZ 0) 2 P)
    {C r : ℝ} (hC : 0 < C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ ℓ : ℕ, ‖M ^ ℓ‖ ≤ C * r ^ ℓ) (k : ℤ) :
    ∀ᵐ ω ∂P, Summable
      (fun ℓ : ℕ ↦ ‖WithLp.toLp 2 ((M ^ ℓ).mulVec (Pi.single 0 (εZ (k - ℓ) ω)))‖) := by
  let f : ℕ → Ω → ℝ := fun ℓ ω ↦ ‖WithLp.toLp 2 ((M ^ ℓ).mulVec (Pi.single 0 (εZ (k - ℓ) ω)))‖
  have heLp_finite : ∑' ℓ : ℕ, eLpNorm (f ℓ) 1 P ≠ ∞ := by
    have hL1 : MemLp (εZ 0) 1 P := hmemLp.mono_exponent one_le_two
    have hterm_le (ℓ : ℕ) : eLpNorm (f ℓ) 1 P ≤ ENNReal.ofReal (C * (∫ ω, |εZ 0 ω| ∂P)) *
        ENNReal.ofReal (r ^ ℓ) := by
      have hf_meas : AEStronglyMeasurable (f ℓ) P := by
        have hc : Continuous (fun x : ℝ ↦ ‖WithLp.toLp 2 ((M ^ ℓ).mulVec (Pi.single 0 x))‖) :=
          ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
            simp only [Matrix.mulVec, dotProduct]
            exact continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul (by
              by_cases hm : m = 0
              · subst hm; simpa using continuous_id'
              · simp only [Pi.single_eq_of_ne hm]; exact continuous_const))).norm
        exact hc.comp_aestronglyMeasurable (hident (k - ℓ)).aemeasurable_fst.aestronglyMeasurable
      have hint_eps : Integrable (fun ω ↦ |εZ (k - ℓ) ω|) P :=
        ((hident (k - ℓ)).symm.integrable_snd (hL1.integrable le_rfl)).norm
      have hint_eq : ∫ ω, |εZ (k - ℓ) ω| ∂P = ∫ ω, |εZ 0 ω| ∂P :=
        ((hident (k - ℓ)).comp continuous_abs.measurable).integral_eq
      rw [eLpNorm_one_eq_lintegral_eNorm hf_meas]
      have hpw : ∀ ω, ‖f ℓ ω‖ₑ ≤ ENNReal.ofReal (C * r ^ ℓ * |εZ (k - ℓ) ω|) := fun ω ↦ by
        have hle : f ℓ ω ≤ C * r ^ ℓ * |εZ (k - ℓ) ω| := by
          refine (norm_toLp_mulVec_le (M ^ ℓ) _).trans ?_
          rw [norm_toLp_single_zero]; exact mul_le_mul_of_nonneg_right (hbound ℓ) (abs_nonneg _)
        rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hle
      calc
        ∫⁻ ω, ‖f ℓ ω‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal (C * r ^ ℓ * |εZ (k - ℓ) ω|) ∂P :=
          lintegral_mono hpw
        _ = ENNReal.ofReal (∫ ω, C * r ^ ℓ * |εZ (k - ℓ) ω| ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal (hint_eps.const_mul _)
              (Eventually.of_forall fun ω ↦ mul_nonneg (mul_nonneg hC.le (pow_nonneg hr0 ℓ))
                (abs_nonneg _))).symm
        _ = ENNReal.ofReal (C * (∫ ω, |εZ 0 ω| ∂P)) * ENNReal.ofReal (r ^ ℓ) := by
            rw [integral_const_mul, hint_eq, ← ENNReal.ofReal_mul (mul_nonneg hC.le
              (integral_nonneg fun _ ↦ abs_nonneg _))]
            congr 1; ring
    have hsum_top : (∑' ℓ : ℕ, ENNReal.ofReal (C * (∫ ω, |εZ 0 ω| ∂P)) *
        ENNReal.ofReal (r ^ ℓ)) < ∞ := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ ↦ pow_nonneg hr0 ℓ)
        (summable_geometric_of_lt_one hr0 hr1)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hsum_le : ∑' ℓ : ℕ, eLpNorm (f ℓ) 1 P ≤
        ∑' ℓ : ℕ, ENNReal.ofReal (C * (∫ ω, |εZ 0 ω| ∂P)) * ENNReal.ofReal (r ^ ℓ) :=
      tsum_le_tsum hterm_le
    exact (hsum_le.trans_lt hsum_top).ne
  filter_upwards [MeasureTheory.summable_norm_of_tsum_eLpNorm_ne_top le_rfl heLp_finite] with ω hω
  simpa only [f, Real.norm_of_nonneg (norm_nonneg _)] using hω

/-- **Square-integrability of `causalVarProcess`**: under a geometric Frobenius power bound
`‖M ^ ℓ‖ ≤ C * r ^ ℓ` (`0 ≤ r < 1`) and identically distributed `L²` innovations `εZ`, the process
`ω ↦ WithLp.toLp 2 (causalVarProcess M εZ k ω)` belongs to `L²(P)`. -/
theorem memLp_two_toLp_causalVarProcess {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Matrix (Fin p) (Fin p) ℝ) (εZ : ℤ → Ω → ℝ)
    (_hmeas : ∀ k : ℤ, Measurable (εZ k)) (hident : ∀ k : ℤ, IdentDistrib (εZ k) (εZ 0) P P)
    (hmemLp : MemLp (εZ 0) 2 P) {C r : ℝ} (hC : 0 < C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ ℓ : ℕ, ‖M ^ ℓ‖ ≤ C * r ^ ℓ) (k : ℤ) :
    MemLp (fun ω ↦ WithLp.toLp 2 (causalVarProcess M εZ k ω)) 2 P := by
  let T : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun ℓ ω ↦
    WithLp.toLp 2 ((M ^ ℓ).mulVec (Pi.single 0 (εZ (k - ℓ) ω)))
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun N ω ↦ ∑ ℓ ∈ Finset.range N, T ℓ ω
  have hT_mem (ℓ : ℕ) : MemLp (T ℓ) 2 P :=
    memLp_toLp_mulVec_single_of_memLp (M ^ ℓ) ((hident (k - ℓ)).symm.memLp_snd hmemLp)
  have hT_eLp (ℓ : ℕ) : eLpNorm (T ℓ) 2 P ≤ ENNReal.ofReal C * eLpNorm (εZ 0) 2 P *
      ENNReal.ofReal (r ^ ℓ) := by
    let v0 : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 ((M ^ ℓ).mulVec (Pi.single 0 (1 : ℝ)))
    have heq_smul : T ℓ = fun ω ↦ εZ (k - ℓ) ω • v0 := by
      ext ω i
      simp only [T, v0, Matrix.mulVec, dotProduct, Pi.single_apply, PiLp.smul_apply, smul_eq_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
      change (M ^ ℓ) i 0 * εZ (k - ℓ) ω = εZ (k - ℓ) ω * (M ^ ℓ) i 0
      ring
    have hm_const : eLpNorm (T ℓ) 2 P ≤ ‖v0‖ₑ * eLpNorm (εZ (k - ℓ)) 2 P := by
      rw [heq_smul]
      have h_le : eLpNorm (fun ω ↦ εZ (k - ℓ) ω • v0) 2 P ≤
          eLpNorm (εZ (k - ℓ)) 2 P * eLpNorm (fun _ : Ω ↦ v0) ∞ P :=
        eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 (f := fun _ : Ω ↦ v0) (φ := εZ (k - ℓ))
          aestronglyMeasurable_const
      have h_top : eLpNorm (fun _ : Ω ↦ v0) ∞ P = ‖v0‖ₑ := by
        rw [eLpNorm_exponent_top aestronglyMeasurable_const,
          eLpNormEssSup_const _ (IsProbabilityMeasure.ne_zero P)]
      rw [h_top] at h_le
      simpa only [mul_comm] using h_le
    have hid_norm : eLpNorm (εZ (k - ℓ)) 2 P = eLpNorm (εZ 0) 2 P :=
      (hident (k - ℓ)).eLpNorm_eq 2
    have hM_le : ‖v0‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal (r ^ ℓ) := by
      have hm : ‖v0‖ ≤ C * r ^ ℓ := by
        refine (norm_toLp_mulVec_le (M ^ ℓ) _).trans ?_
        rw [norm_toLp_single_zero, abs_one, mul_one]; exact hbound ℓ
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hC.le]
      exact ENNReal.ofReal_le_ofReal hm
    rw [hid_norm] at hm_const
    calc
      eLpNorm (T ℓ) 2 P ≤ ‖v0‖ₑ * eLpNorm (εZ 0) 2 P := hm_const
      _ ≤ (ENNReal.ofReal C * ENNReal.ofReal (r ^ ℓ)) * eLpNorm (εZ 0) 2 P := by gcongr
      _ = ENNReal.ofReal C * eLpNorm (εZ 0) 2 P * ENNReal.ofReal (r ^ ℓ) := by ring
  have hS_bound : ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ N : ℕ, eLpNorm (S N) 2 P ≤ K := by
    let K0 : ℝ≥0∞ := ENNReal.ofReal C * eLpNorm (εZ 0) 2 P * ENNReal.ofReal (1 - r)⁻¹
    refine ⟨K0, ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmemLp.eLpNorm_lt_top)
      ENNReal.ofReal_lt_top, fun N ↦ ?_⟩
    have hsum_le : ∑ ℓ ∈ Finset.range N, r ^ ℓ ≤ (1 - r)⁻¹ :=
      sum_le_hasSum (Finset.range N) (fun ℓ _ ↦ pow_nonneg hr0 ℓ)
        (hasSum_geometric_of_lt_one hr0 hr1)
    have h_factor : ENNReal.ofReal C * eLpNorm (εZ 0) 2 P *
        ENNReal.ofReal (∑ ℓ ∈ Finset.range N, r ^ ℓ) ≤ K0 :=
      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hsum_le) (by simp)
    have hS_eq : S N = ∑ ℓ ∈ Finset.range N, T ℓ := by ext ω i; simp [S]
    calc
      eLpNorm (S N) 2 P = eLpNorm (∑ ℓ ∈ Finset.range N, T ℓ) 2 P := by rw [hS_eq]
      _ ≤ ∑ ℓ ∈ Finset.range N, eLpNorm (T ℓ) 2 P :=
          eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ ≤ ∑ ℓ ∈ Finset.range N, ENNReal.ofReal C * eLpNorm (εZ 0) 2 P * ENNReal.ofReal (r ^ ℓ) :=
          Finset.sum_le_sum fun ℓ _ ↦ hT_eLp ℓ
      _ = ENNReal.ofReal C * eLpNorm (εZ 0) 2 P * ∑ ℓ ∈ Finset.range N, ENNReal.ofReal (r ^ ℓ) := by
          rw [Finset.mul_sum]
      _ = ENNReal.ofReal C * eLpNorm (εZ 0) 2 P * ENNReal.ofReal (∑ ℓ ∈ Finset.range N, r ^ ℓ) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun ℓ _ ↦ pow_nonneg hr0 ℓ]
      _ ≤ K0 := h_factor
  obtain ⟨K, hK_top, hK_le⟩ := hS_bound
  have hae_sum := ae_summable_norm_toLp_causalVarSummand M εZ hident hmemLp hC hr0 hr1 hbound k
  have hS_tendsto :
      ∀ᵐ ω ∂P, Tendsto (fun N ↦ S N ω) atTop
        (𝓝 (WithLp.toLp 2 (causalVarProcess M εZ k ω))) := by
    filter_upwards [hae_sum] with ω hω
    have hsum_T : Summable (fun ℓ ↦ T ℓ ω) := hω.of_norm
    have htoLp : (∑' ℓ : ℕ, T ℓ ω) = WithLp.toLp 2 (causalVarProcess M εZ k ω) := by
      ext i
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasSum hsum_T.hasSum
      have hsum_pi : Summable (fun ℓ : ℕ ↦ (M ^ ℓ).mulVec (Pi.single 0 (εZ (k - ℓ) ω))) :=
        Pi.summable.mpr fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).hasSum hsum_T.hasSum).summable
      change (∑' ℓ : ℕ, T ℓ ω).ofLp i = (causalVarProcess M εZ k ω) i
      rw [show (∑' ℓ : ℕ, T ℓ ω).ofLp i = EuclideanSpace.proj (𝕜 := ℝ) i (∑' ℓ : ℕ, T ℓ ω) from rfl,
        ← hp.tsum_eq, causalVarProcess_def, Pi.tsum_apply hsum_pi]
      rfl
    rw [← htoLp]
    exact hsum_T.hasSum.tendsto_sum_nat
  have hS_aem (N : ℕ) : AEStronglyMeasurable (S N) P := by
    have hS_eq : S N = ∑ ℓ ∈ Finset.range N, T ℓ := by ext ω i; simp [S]
    rw [hS_eq]
    exact (memLp_finsetSum' (Finset.range N) fun ℓ _ ↦ hT_mem ℓ).aestronglyMeasurable
  have hlim_aem : AEStronglyMeasurable (fun ω ↦ WithLp.toLp 2 (causalVarProcess M εZ k ω)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hS_aem hS_tendsto
  exact lt_of_le_of_lt (MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto (p := 2) (u := atTop)
    (Eventually.of_forall hK_le) hS_aem hlim_aem hS_tendsto) hK_top

/-- **Almost-sure causal stationarity recursion**: under `‖M ^ ℓ‖ ≤ C * r ^ ℓ` (`0 ≤ r < 1`)
and identically distributed `L²` innovations `εZ`,
`causalVarProcess M εZ k ω = M.mulVec (causalVarProcess M εZ (k - 1) ω) + Pi.single 0 (εZ k ω)`
for `P`-almost every `ω`. -/
theorem causalVarProcess_ae_eq_mulVec_add {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Matrix (Fin p) (Fin p) ℝ) (εZ : ℤ → Ω → ℝ)
    (hident : ∀ k : ℤ, IdentDistrib (εZ k) (εZ 0) P P) (hmemLp : MemLp (εZ 0) 2 P)
    {C r : ℝ} (hC : 0 < C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ ℓ : ℕ, ‖M ^ ℓ‖ ≤ C * r ^ ℓ) (k : ℤ) :
    causalVarProcess M εZ k =ᵐ[P]
      fun ω ↦ M.mulVec (causalVarProcess M εZ (k - 1) ω) + Pi.single 0 (εZ k ω) := by
  have hae_k := ae_summable_norm_toLp_causalVarSummand M εZ hident hmemLp hC hr0 hr1 hbound k
  have hae_prev :=
    ae_summable_norm_toLp_causalVarSummand M εZ hident hmemLp hC hr0 hr1 hbound (k - 1)
  filter_upwards [hae_k, hae_prev] with ω hωk hωp
  have hs_k : Summable (fun ℓ : ℕ ↦ (M ^ ℓ).mulVec (Pi.single 0 (εZ (k - ℓ) ω))) :=
    Pi.summable.mpr fun i ↦ (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun ℓ : ℕ ↦ PiLp.norm_apply_le (WithLp.toLp 2 ((M ^ ℓ).mulVec
        (Pi.single 0 (εZ (k - ℓ) ω)))) i) hωk).of_norm
  have hs_p : Summable (fun ℓ : ℕ ↦ (M ^ ℓ).mulVec (Pi.single 0 (εZ (k - 1 - ℓ) ω))) :=
    Pi.summable.mpr fun i ↦ (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun ℓ : ℕ ↦ PiLp.norm_apply_le (WithLp.toLp 2 ((M ^ ℓ).mulVec
        (Pi.single 0 (εZ (k - 1 - ℓ) ω)))) i) hωp).of_norm
  have hlin : Continuous (fun v : Fin p → ℝ ↦ M.mulVec v) :=
    continuous_pi fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
  let LM : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) :=
    { toFun := M.mulVec, map_add' := Matrix.mulVec_add M, map_smul' := Matrix.mulVec_smul M,
      cont := hlin }
  have hshift_eq :
      (∑' ℓ : ℕ, (M ^ (ℓ + 1)).mulVec (Pi.single 0 (εZ (k - ((ℓ + 1 : ℕ) : ℤ)) ω))) =
        ∑' ℓ : ℕ, LM ((M ^ ℓ).mulVec (Pi.single 0 (εZ (k - 1 - ℓ) ω))) :=
    tsum_congr fun ℓ ↦ by
      have hidx : k - ((ℓ + 1 : ℕ) : ℤ) = k - 1 - (ℓ : ℤ) := by omega
      rw [hidx, pow_succ', ← Matrix.mulVec_mulVec]; rfl
  rw [causalVarProcess_def, hs_k.tsum_eq_zero_add, hshift_eq, ← LM.map_tsum hs_p,
    add_comm]
  simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, sub_zero]
  rfl

/-- **Exact Bochner integral autocovariance identity**: for bi-infinite i.i.d. centered `L²`
innovations `εZ` with second moment `σSq` and transition matrix `M` satisfying
`‖M ^ ℓ‖ ≤ C * r ^ ℓ` (`0 ≤ r < 1`),
`∫ ω, Matrix.vecMulVec (causalVarProcess M εZ (k + h) ω) (causalVarProcess M εZ k ω) ∂P =
varAutocov M σSq h` for all `k h : ℤ`. -/
theorem integral_vecMulVec_causalVarProcess {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Matrix (Fin p) (Fin p) ℝ) (εZ : ℤ → Ω → ℝ)
    (σSq : ℝ) (hmeas : ∀ k : ℤ, Measurable (εZ k)) (hindep : iIndepFun εZ P)
    (hident : ∀ k : ℤ, IdentDistrib (εZ k) (εZ 0) P P) (hmemLp : MemLp (εZ 0) 2 P)
    (hmean : ∫ ω, εZ 0 ω ∂P = 0) (hvar : ∫ ω, (εZ 0 ω) ^ 2 ∂P = σSq)
    {C r : ℝ} (hC : 0 < C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ ℓ : ℕ, ‖M ^ ℓ‖ ≤ C * r ^ ℓ) (k h : ℤ) :
    ∫ ω, Matrix.vecMulVec (causalVarProcess M εZ (k + h) ω) (causalVarProcess M εZ k ω) ∂P =
      varAutocov M σSq h := by
  have hmem (m : ℤ) : MemLp (fun ω ↦ WithLp.toLp 2 (causalVarProcess M εZ m ω)) 2 P :=
    memLp_two_toLp_causalVarProcess M εZ hmeas hident hmemLp hC hr0 hr1 hbound m
  have hint_mat (m₁ m₂ : ℤ) :
      Integrable (fun ω ↦
        Matrix.vecMulVec (causalVarProcess M εZ m₁ ω) (causalVarProcess M εZ m₂ ω)) P := by
    have hae_mat : AEStronglyMeasurable (fun ω ↦
        Matrix.vecMulVec (causalVarProcess M εZ m₁ ω) (causalVarProcess M εZ m₂ ω)) P := by
      have hc : Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
          Matrix.vecMulVec q.1.ofLp q.2.ofLp) :=
        continuous_matrix fun i j ↦
          ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).mul
            ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
      exact hc.comp_aestronglyMeasurable
        ((hmem m₁).aestronglyMeasurable.prodMk (hmem m₂).aestronglyMeasurable)
    have hnorm_int :
        Integrable (fun ω ↦
          ‖Matrix.vecMulVec (causalVarProcess M εZ m₁ ω) (causalVarProcess M εZ m₂ ω)‖) P := by
      have heq : (fun ω ↦ ‖Matrix.vecMulVec (causalVarProcess M εZ m₁ ω)
            (causalVarProcess M εZ m₂ ω)‖) = fun ω ↦
          ‖WithLp.toLp 2 (causalVarProcess M εZ m₁ ω)‖ *
            ‖WithLp.toLp 2 (causalVarProcess M εZ m₂ ω)‖ := by
        ext ω; exact frobenius_norm_vecMulVec _ _
      rw [heq]; exact (hmem m₁).norm.integrable_mul (hmem m₂).norm
    exact hnorm_int.mono' hae_mat (Eventually.of_forall fun ω ↦ le_rfl)
  have hnonneg_case (k₀ : ℤ) (h₀ : ℕ) :
      ∫ ω, Matrix.vecMulVec (causalVarProcess M εZ (k₀ + h₀) ω)
        (causalVarProcess M εZ k₀ ω) ∂P = varAutocov M σSq h₀ := by
    let T1 : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun ℓ₁ ω ↦
      Matrix.vecMulVec ((M ^ ℓ₁).mulVec (Pi.single 0 (εZ (k₀ + h₀ - ℓ₁) ω)))
        (causalVarProcess M εZ k₀ ω)
    have hae1 : ∀ᵐ ω ∂P, HasSum (fun ℓ₁ : ℕ ↦ T1 ℓ₁ ω)
        (Matrix.vecMulVec (causalVarProcess M εZ (k₀ + h₀) ω) (causalVarProcess M εZ k₀ ω)) := by
      filter_upwards [ae_summable_norm_toLp_causalVarSummand M εZ hident hmemLp hC hr0 hr1 hbound
        (k₀ + h₀)] with ω hω
      have hs1 : Summable (fun ℓ₁ : ℕ ↦ (M ^ ℓ₁).mulVec (Pi.single 0 (εZ (k₀ + h₀ - ℓ₁) ω))) :=
        Pi.summable.mpr fun i ↦ (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun ℓ₁ : ℕ ↦ PiLp.norm_apply_le (WithLp.toLp 2 ((M ^ ℓ₁).mulVec
            (Pi.single 0 (εZ (k₀ + h₀ - ℓ₁) ω)))) i) hω).of_norm
      let R : (Fin p → ℝ) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
        { toFun := fun u ↦ Matrix.vecMulVec u (causalVarProcess M εZ k₀ ω)
          map_add' := fun u v ↦ by ext i j; simp [Matrix.vecMulVec_apply, add_mul]
          map_smul' := fun c u ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
          cont := continuous_matrix fun i j ↦ (continuous_apply i).mul continuous_const }
      exact R.hasSum hs1.hasSum
    have hT1_int (ℓ₁ : ℕ) : Integrable (T1 ℓ₁) P := by
      have hm1 : MemLp (fun ω ↦ WithLp.toLp 2 ((M ^ ℓ₁).mulVec
          (Pi.single 0 (εZ (k₀ + h₀ - ℓ₁) ω)))) 2 P :=
        memLp_toLp_mulVec_single_of_memLp (M ^ ℓ₁)
          ((hident (k₀ + h₀ - ℓ₁)).symm.memLp_snd hmemLp)
      have hae : AEStronglyMeasurable (T1 ℓ₁) P := by
        have hc : Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
            Matrix.vecMulVec q.1.ofLp q.2.ofLp) :=
          continuous_matrix fun i j ↦
            ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).mul
              ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
        exact hc.comp_aestronglyMeasurable
          (hm1.aestronglyMeasurable.prodMk (hmem k₀).aestronglyMeasurable)
      have hnorm : Integrable (fun ω ↦ ‖T1 ℓ₁ ω‖) P := by
        have heq : (fun ω ↦ ‖T1 ℓ₁ ω‖) = fun ω ↦
            ‖WithLp.toLp 2 ((M ^ ℓ₁).mulVec (Pi.single 0 (εZ (k₀ + h₀ - ℓ₁) ω)))‖ *
              ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖ := by
          ext ω; exact frobenius_norm_vecMulVec _ _
        rw [heq]; exact hm1.norm.integrable_mul (hmem k₀).norm
      exact hnorm.mono' hae (Eventually.of_forall fun ω ↦ le_rfl)
    have hT1_sum_norm : Summable (fun ℓ₁ : ℕ ↦ ∫ ω, ‖T1 ℓ₁ ω‖ ∂P) := by
      have hterm_le (ℓ₁ : ℕ) : ∫ ω, ‖T1 ℓ₁ ω‖ ∂P ≤
          C * r ^ ℓ₁ * (∫ ω, ‖εZ 0 ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) *
            (∫ ω, ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
        have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (f := fun ω ↦ |εZ (k₀ + h₀ - ℓ₁) ω|)
          (g := fun ω ↦ ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖)
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (by simpa using (((hident (k₀ + h₀ - ℓ₁)).symm.memLp_snd hmemLp).norm))
          (by simpa using (hmem k₀).norm)
        have hpw : ∀ ω, ‖T1 ℓ₁ ω‖ ≤
            C * r ^ ℓ₁ * (|εZ (k₀ + h₀ - ℓ₁) ω| * ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖) :=
          fun ω ↦ by
            rw [frobenius_norm_vecMulVec]
            have hm : ‖WithLp.toLp 2 ((M ^ ℓ₁).mulVec (Pi.single 0 (εZ (k₀ + h₀ - ℓ₁) ω)))‖ ≤
                C * r ^ ℓ₁ * |εZ (k₀ + h₀ - ℓ₁) ω| := by
              refine (norm_toLp_mulVec_le (M ^ ℓ₁) _).trans ?_
              rw [norm_toLp_single_zero]
              exact mul_le_mul_of_nonneg_right (hbound ℓ₁) (abs_nonneg _)
            calc
              ‖WithLp.toLp 2 ((M ^ ℓ₁).mulVec (Pi.single 0 (εZ (k₀ + h₀ - ℓ₁) ω)))‖ *
                  ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖
                ≤ (C * r ^ ℓ₁ * |εZ (k₀ + h₀ - ℓ₁) ω|) *
                    ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖ :=
                  mul_le_mul_of_nonneg_right hm (norm_nonneg _)
              _ = C * r ^ ℓ₁ * (|εZ (k₀ + h₀ - ℓ₁) ω| *
                    ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖) := by ring
        have hint_rhs : Integrable (fun ω ↦ C * r ^ ℓ₁ *
            (|εZ (k₀ + h₀ - ℓ₁) ω| * ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖)) P :=
          ((((hident (k₀ + h₀ - ℓ₁)).symm.memLp_snd hmemLp).norm).integrable_mul
            (hmem k₀).norm).const_mul _
        have hsq_eq : ∫ ω, |εZ (k₀ + h₀ - ℓ₁) ω| ^ 2 ∂P = ∫ ω, ‖εZ 0 ω‖ ^ 2 ∂P := by
          have hid := (hident (k₀ + h₀ - ℓ₁)).comp (continuous_abs.pow 2).measurable
          simpa [Real.norm_eq_abs] using hid.integral_eq
        calc
          ∫ ω, ‖T1 ℓ₁ ω‖ ∂P
            ≤ ∫ ω, C * r ^ ℓ₁ * (|εZ (k₀ + h₀ - ℓ₁) ω| *
                ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖) ∂P :=
              integral_mono (hT1_int ℓ₁).norm hint_rhs hpw
          _ = C * r ^ ℓ₁ * ∫ ω, |εZ (k₀ + h₀ - ℓ₁) ω| *
                ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖ ∂P := integral_const_mul _ _
          _ ≤ C * r ^ ℓ₁ *
                ((∫ ω, |εZ (k₀ + h₀ - ℓ₁) ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
                  (∫ ω, ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖ ^ (2 : ℝ) ∂P) ^
                    (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hCS (mul_nonneg hC.le (pow_nonneg hr0 ℓ₁))
          _ = C * r ^ ℓ₁ * (∫ ω, ‖εZ 0 ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) *
                (∫ ω, ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
              norm_cast; rw [hsq_eq]; ring
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hterm_le ?_
      exact ((summable_geometric_of_lt_one hr0 hr1).mul_left
        (C * (∫ ω, ‖εZ 0 ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) *
          (∫ ω, ‖WithLp.toLp 2 (causalVarProcess M εZ k₀ ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ))).congr
        fun ℓ₁ ↦ by ring
    have houter1 :
        ∫ ω, Matrix.vecMulVec (causalVarProcess M εZ (k₀ + h₀) ω)
          (causalVarProcess M εZ k₀ ω) ∂P = ∑' ℓ₁ : ℕ, ∫ ω, T1 ℓ₁ ω ∂P := by
      have heq : (fun ω ↦ Matrix.vecMulVec (causalVarProcess M εZ (k₀ + h₀) ω)
            (causalVarProcess M εZ k₀ ω)) =ᵐ[P] fun ω ↦ ∑' ℓ₁ : ℕ, T1 ℓ₁ ω := by
        filter_upwards [hae1] with ω hω; exact hω.tsum_eq.symm
      rw [integral_congr_ae heq]
      exact (integral_tsum_of_summable_integral_norm hT1_int hT1_sum_norm).symm
    have hinner_eval (ℓ₁ : ℕ) :
        ∫ ω, T1 ℓ₁ ω ∂P =
          if h₀ ≤ ℓ₁ then σSq • (M ^ ℓ₁ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ (ℓ₁ - h₀)) else 0 := by
      let T2 : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun ℓ₂ ω ↦
        Matrix.vecMulVec ((M ^ ℓ₁).mulVec (Pi.single 0 (εZ (k₀ + h₀ - ℓ₁) ω)))
          ((M ^ ℓ₂).mulVec (Pi.single 0 (εZ (k₀ - ℓ₂) ω)))
      have hae2 : ∀ᵐ ω ∂P, HasSum (fun ℓ₂ : ℕ ↦ T2 ℓ₂ ω) (T1 ℓ₁ ω) := by
        filter_upwards [ae_summable_norm_toLp_causalVarSummand M εZ hident hmemLp hC hr0 hr1
          hbound k₀] with ω hω
        have hs2 : Summable (fun ℓ₂ : ℕ ↦ (M ^ ℓ₂).mulVec (Pi.single 0 (εZ (k₀ - ℓ₂) ω))) :=
          Pi.summable.mpr fun i ↦ (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun ℓ₂ : ℕ ↦ PiLp.norm_apply_le (WithLp.toLp 2 ((M ^ ℓ₂).mulVec
              (Pi.single 0 (εZ (k₀ - ℓ₂) ω)))) i) hω).of_norm
        let L : (Fin p → ℝ) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
          { toFun := fun v ↦
              Matrix.vecMulVec ((M ^ ℓ₁).mulVec (Pi.single 0 (εZ (k₀ + h₀ - ℓ₁) ω))) v
            map_add' := fun u v ↦ by
              ext i j
              simp only [Matrix.vecMulVec_apply, Pi.add_apply, Matrix.add_apply, mul_add]
            map_smul' := fun c u ↦ by ext i j; simp [Matrix.vecMulVec_apply]; ring
            cont := continuous_matrix fun i j ↦ continuous_const.mul (continuous_apply j) }
        exact L.hasSum hs2.hasSum
      have hfact (ℓ₂ : ℕ) (ω : Ω) : T2 ℓ₂ ω = (εZ (k₀ + h₀ - ℓ₁) ω * εZ (k₀ - ℓ₂) ω) •
          (M ^ ℓ₁ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ₂) := by
        ext i j
        simp only [T2, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.single_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        have hsum_single (N : Matrix (Fin p) (Fin p) ℝ) (row : Fin p) (x : ℝ) :
            (∑ m : Fin p, N row m * (Pi.single (M := fun _ : Fin p ↦ ℝ) 0 x m)) = N row 0 * x := by
          rw [Finset.sum_eq_single (0 : Fin p)]
          · simp
          · intro m _ hm; simp [Pi.single_eq_of_ne hm]
          · intro hm; exact (hm (Finset.mem_univ 0)).elim
        rw [hsum_single (M ^ ℓ₁) i, hsum_single (M ^ ℓ₂) j]
        have hmat :
            (∑ x : Fin p, (∑ x_1 : Fin p, (M ^ ℓ₁) i x_1 *
              (if 0 = x_1 ∧ 0 = x then (1 : ℝ) else 0)) * ((Mᵀ) ^ ℓ₂) x j) =
              (M ^ ℓ₁) i 0 * (M ^ ℓ₂) j 0 := by
          rw [Finset.sum_eq_single (0 : Fin p)]
          · rw [Finset.sum_eq_single (0 : Fin p)]
            · simp [← Matrix.transpose_pow]
            · intro x1 _ hx1; simp [hx1.symm]
            · intro hx1; exact (hx1 (Finset.mem_univ 0)).elim
          · intro x _ hx
            simp only [hx.symm, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_mul]
          · intro hx; exact (hx (Finset.mem_univ 0)).elim
        rw [hmat]; ring
      have hT2_int (ℓ₂ : ℕ) : Integrable (T2 ℓ₂) P := by
        have heps_int : Integrable (fun ω ↦ εZ (k₀ + h₀ - ℓ₁) ω * εZ (k₀ - ℓ₂) ω) P :=
          ((hident (k₀ + h₀ - ℓ₁)).symm.memLp_snd hmemLp).integrable_mul
            ((hident (k₀ - ℓ₂)).symm.memLp_snd hmemLp)
        have hsmul_int : Integrable (fun ω ↦ (εZ (k₀ + h₀ - ℓ₁) ω * εZ (k₀ - ℓ₂) ω) •
            (M ^ ℓ₁ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ₂)) P := by
          have hnm : Integrable (fun ω ↦ ‖(εZ (k₀ + h₀ - ℓ₁) ω * εZ (k₀ - ℓ₂) ω) •
              (M ^ ℓ₁ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ₂)‖) P := by
            simp only [norm_smul, Real.norm_eq_abs]
            exact heps_int.abs.mul_const _
          exact hnm.mono' (heps_int.aestronglyMeasurable.smul_const _)
            (Eventually.of_forall fun ω ↦ le_rfl)
        exact hsmul_int.congr (Eventually.of_forall fun ω ↦ (hfact ℓ₂ ω).symm)
      have hT2_sum_norm : Summable (fun ℓ₂ : ℕ ↦ ∫ ω, ‖T2 ℓ₂ ω‖ ∂P) := by
        have hnorm_le (ℓ₂ : ℕ) : ∫ ω, ‖T2 ℓ₂ ω‖ ∂P ≤ C ^ 2 * r ^ ℓ₁ * r ^ ℓ₂ * σSq := by
          have hpw : ∀ ω, ‖T2 ℓ₂ ω‖ ≤
              (C * r ^ ℓ₁) * (C * r ^ ℓ₂) * (|εZ (k₀ + h₀ - ℓ₁) ω| * |εZ (k₀ - ℓ₂) ω|) := fun ω ↦ by
            rw [frobenius_norm_vecMulVec]
            have h1 : ‖WithLp.toLp 2 ((M ^ ℓ₁).mulVec (Pi.single 0 (εZ (k₀ + h₀ - ℓ₁) ω)))‖ ≤
                C * r ^ ℓ₁ * |εZ (k₀ + h₀ - ℓ₁) ω| :=
              (norm_toLp_mulVec_le (M ^ ℓ₁) _).trans (by
                rw [norm_toLp_single_zero]
                exact mul_le_mul_of_nonneg_right (hbound ℓ₁) (abs_nonneg _))
            have h2 : ‖WithLp.toLp 2 ((M ^ ℓ₂).mulVec (Pi.single 0 (εZ (k₀ - ℓ₂) ω)))‖ ≤
                C * r ^ ℓ₂ * |εZ (k₀ - ℓ₂) ω| :=
              (norm_toLp_mulVec_le (M ^ ℓ₂) _).trans (by
                rw [norm_toLp_single_zero]
                exact mul_le_mul_of_nonneg_right (hbound ℓ₂) (abs_nonneg _))
            calc
              ‖WithLp.toLp 2 ((M ^ ℓ₁).mulVec (Pi.single 0 (εZ (k₀ + h₀ - ℓ₁) ω)))‖ *
                  ‖WithLp.toLp 2 ((M ^ ℓ₂).mulVec (Pi.single 0 (εZ (k₀ - ℓ₂) ω)))‖
                ≤ (C * r ^ ℓ₁ * |εZ (k₀ + h₀ - ℓ₁) ω|) * (C * r ^ ℓ₂ * |εZ (k₀ - ℓ₂) ω|) :=
                  mul_le_mul h1 h2 (norm_nonneg _)
                    (mul_nonneg (mul_nonneg hC.le (pow_nonneg hr0 ℓ₁)) (abs_nonneg _))
              _ = (C * r ^ ℓ₁) * (C * r ^ ℓ₂) *
                    (|εZ (k₀ + h₀ - ℓ₁) ω| * |εZ (k₀ - ℓ₂) ω|) := by ring
          have hint_abs : Integrable (fun ω ↦ |εZ (k₀ + h₀ - ℓ₁) ω| * |εZ (k₀ - ℓ₂) ω|) P :=
            (((hident (k₀ + h₀ - ℓ₁)).symm.memLp_snd hmemLp).norm).integrable_mul
              (((hident (k₀ - ℓ₂)).symm.memLp_snd hmemLp).norm)
          have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
            (f := fun ω ↦ |εZ (k₀ + h₀ - ℓ₁) ω|) (g := fun ω ↦ |εZ (k₀ - ℓ₂) ω|)
            (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (by simpa using (((hident (k₀ + h₀ - ℓ₁)).symm.memLp_snd hmemLp).norm))
            (by simpa using (((hident (k₀ - ℓ₂)).symm.memLp_snd hmemLp).norm))
          have hsq1 : ∫ ω, |εZ (k₀ + h₀ - ℓ₁) ω| ^ 2 ∂P = σSq := by
            have hid := (hident (k₀ + h₀ - ℓ₁)).comp (continuous_abs.pow 2).measurable
            simpa [sq_abs, hvar] using hid.integral_eq
          have hsq2 : ∫ ω, |εZ (k₀ - ℓ₂) ω| ^ 2 ∂P = σSq := by
            have hid := (hident (k₀ - ℓ₂)).comp (continuous_abs.pow 2).measurable
            simpa [sq_abs, hvar] using hid.integral_eq
          have hvar_nonneg : 0 ≤ σSq := by rw [← hvar]; exact integral_nonneg fun _ ↦ sq_nonneg _
          calc
            ∫ ω, ‖T2 ℓ₂ ω‖ ∂P
              ≤ ∫ ω, (C * r ^ ℓ₁) * (C * r ^ ℓ₂) *
                  (|εZ (k₀ + h₀ - ℓ₁) ω| * |εZ (k₀ - ℓ₂) ω|) ∂P :=
                integral_mono (hT2_int ℓ₂).norm (hint_abs.const_mul _) hpw
            _ = (C * r ^ ℓ₁) * (C * r ^ ℓ₂) *
                  ∫ ω, |εZ (k₀ + h₀ - ℓ₁) ω| * |εZ (k₀ - ℓ₂) ω| ∂P := integral_const_mul _ _
            _ ≤ (C * r ^ ℓ₁) * (C * r ^ ℓ₂) *
                  ((∫ ω, |εZ (k₀ + h₀ - ℓ₁) ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
                    (∫ ω, |εZ (k₀ - ℓ₂) ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hCS
                  (mul_nonneg (mul_nonneg hC.le (pow_nonneg hr0 ℓ₁))
                    (mul_nonneg hC.le (pow_nonneg hr0 ℓ₂)))
            _ = C ^ 2 * r ^ ℓ₁ * r ^ ℓ₂ * σSq := by
                have h21 : (∫ ω, |εZ (k₀ + h₀ - ℓ₁) ω| ^ (2 : ℝ) ∂P) = σSq := by
                  simpa using hsq1
                have h22 : (∫ ω, |εZ (k₀ - ℓ₂) ω| ^ (2 : ℝ) ∂P) = σSq := by
                  simpa using hsq2
                rw [h21, h22, ← Real.rpow_add' hvar_nonneg (by norm_num)]
                rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
                ring
        refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le ?_
        exact ((summable_geometric_of_lt_one hr0 hr1).mul_left (C ^ 2 * r ^ ℓ₁ * σSq)).congr
          fun ℓ₂ ↦ by ring
      have houter2 : ∫ ω, T1 ℓ₁ ω ∂P = ∑' ℓ₂ : ℕ, ∫ ω, T2 ℓ₂ ω ∂P := by
        have heq : T1 ℓ₁ =ᵐ[P] fun ω ↦ ∑' ℓ₂ : ℕ, T2 ℓ₂ ω := by
          filter_upwards [hae2] with ω hω; exact hω.tsum_eq.symm
        rw [integral_congr_ae heq]
        exact (integral_tsum_of_summable_integral_norm hT2_int hT2_sum_norm).symm
      have hT2_eval (ℓ₂ : ℕ) :
          ∫ ω, T2 ℓ₂ ω ∂P =
            if k₀ + h₀ - ℓ₁ = k₀ - ℓ₂ then
              σSq • (M ^ ℓ₁ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ₂)
            else 0 := by
        rw [show T2 ℓ₂ = fun ω ↦ (εZ (k₀ + h₀ - ℓ₁) ω * εZ (k₀ - ℓ₂) ω) •
            (M ^ ℓ₁ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ₂) from funext (hfact ℓ₂),
          integral_smul_const]
        by_cases heq_idx : k₀ + h₀ - ℓ₁ = k₀ - ℓ₂
        · rw [ite_eq_left heq_idx, heq_idx]; congr 1
          have hid := (hident (k₀ - ℓ₂)).comp (measurable_id.pow_const 2)
          simpa only [← sq, Function.comp_def, id_eq] using hid.integral_eq.trans hvar
        · rw [ite_eq_right heq_idx]
          have hm_mean : ∫ ω, εZ (k₀ + h₀ - ℓ₁) ω ∂P = 0 :=
            (hident (k₀ + h₀ - ℓ₁)).integral_eq.trans hmean
          rw [(hindep.indepFun heq_idx).integral_fun_mul_eq_mul_integral
            (hmeas _).aestronglyMeasurable (hmeas _).aestronglyMeasurable,
            hm_mean, zero_mul, zero_smul]
      rw [houter2]
      simp_rw [hT2_eval]
      by_cases hle : h₀ ≤ ℓ₁
      · rw [ite_eq_left hle, tsum_eq_single (ℓ₁ - h₀)]
        · have heq_idx : k₀ + (h₀ : ℤ) - (ℓ₁ : ℤ) = k₀ - ((ℓ₁ - h₀ : ℕ) : ℤ) := by omega
          rw [ite_eq_left heq_idx]
        · intro ℓ₂ hne
          have hneq_idx : k₀ + (h₀ : ℤ) - (ℓ₁ : ℤ) ≠ k₀ - (ℓ₂ : ℤ) := by omega
          rw [ite_eq_right hneq_idx]
      · rw [ite_eq_right hle]
        have hzero_fn : (fun ℓ₂ : ℕ ↦ if k₀ + (h₀ : ℤ) - (ℓ₁ : ℤ) = k₀ - (ℓ₂ : ℤ) then
            σSq • (M ^ ℓ₁ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ₂) else 0) = fun _ ↦ 0 := by
          ext ℓ₂
          have hneq_idx : k₀ + (h₀ : ℤ) - (ℓ₁ : ℤ) ≠ k₀ - (ℓ₂ : ℤ) := by omega
          simp [hneq_idx]
        rw [hzero_fn, tsum_zero]
    rw [houter1]; simp_rw [hinner_eval]
    have hs_L := summable_pow_mul_single_mul_transpose_pow M hr0 hr1 hbound
    have hshift :
        (∑' ℓ₁ : ℕ, if h₀ ≤ ℓ₁ then
            σSq • (M ^ ℓ₁ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ (ℓ₁ - h₀)) else 0) =
          ∑' ℓ : ℕ, σSq • (M ^ (ℓ + h₀) * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ) := by
      let g : ℕ → Matrix (Fin p) (Fin p) ℝ := fun ℓ₁ ↦
        if h₀ ≤ ℓ₁ then σSq • (M ^ ℓ₁ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ (ℓ₁ - h₀)) else 0
      have hsumm : Summable g := by
        refine Summable.of_norm_bounded (g := fun ℓ₁ : ℕ ↦ |σSq| * C ^ 2 * (r ^ 2) ^ (ℓ₁ - h₀))
          ?_ (fun ℓ₁ ↦ ?_)
        · have hgeom : Summable (fun ℓ : ℕ ↦ |σSq| * C ^ 2 * (r ^ 2) ^ ℓ) :=
            (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left (|σSq| * C ^ 2)
          rw [← summable_nat_add_iff h₀]
          refine hgeom.congr fun ℓ ↦ ?_
          simp
        · by_cases hle : h₀ ≤ ℓ₁
          · simp only [g, ite_eq_left hle, norm_smul, Real.norm_eq_abs]
            have hM1 : ‖M ^ ℓ₁‖ ≤ C * r ^ ℓ₁ := hbound ℓ₁
            have hM2 : ‖(Mᵀ) ^ (ℓ₁ - h₀)‖ ≤ C * r ^ (ℓ₁ - h₀) := by
              rw [← Matrix.transpose_pow, Matrix.frobenius_norm_transpose]
              exact hbound (ℓ₁ - h₀)
            have hM12 : ‖M ^ ℓ₁ * Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ) *
                (Mᵀ) ^ (ℓ₁ - h₀)‖ ≤ C ^ 2 * (r ^ 2) ^ (ℓ₁ - h₀) := by
              calc
                ‖M ^ ℓ₁ * Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ) * (Mᵀ) ^ (ℓ₁ - h₀)‖
                  ≤ ‖M ^ ℓ₁ * Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ)‖ *
                      ‖(Mᵀ) ^ (ℓ₁ - h₀)‖ := Matrix.frobenius_norm_mul _ _
                _ ≤ (‖M ^ ℓ₁‖ * ‖Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ)‖) *
                      ‖(Mᵀ) ^ (ℓ₁ - h₀)‖ :=
                    mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
                _ = ‖M ^ ℓ₁‖ * ‖(Mᵀ) ^ (ℓ₁ - h₀)‖ := by
                    rw [frobenius_norm_single_zero, mul_one]
                _ ≤ (C * r ^ ℓ₁) * (C * r ^ (ℓ₁ - h₀)) :=
                    mul_le_mul hM1 hM2 (norm_nonneg _)
                      (mul_nonneg hC.le (pow_nonneg hr0 _))
                _ ≤ (C * r ^ (ℓ₁ - h₀)) * (C * r ^ (ℓ₁ - h₀)) := by
                    have hpow_le : r ^ ℓ₁ ≤ r ^ (ℓ₁ - h₀) := by
                      rcases eq_or_lt_of_le hr0 with rfl | hrpos
                      · by_cases h0 : ℓ₁ = 0
                        · simp [h0]
                        · rw [zero_pow h0]; exact pow_nonneg (le_refl 0) _
                      · exact pow_le_pow_of_le_one hr0 hr1.le (Nat.sub_le ℓ₁ h₀)
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hpow_le hC.le)
                      (mul_nonneg hC.le (pow_nonneg hr0 _))
                _ = C ^ 2 * (r ^ 2) ^ (ℓ₁ - h₀) := by ring
            calc
              |σSq| * ‖M ^ ℓ₁ * Matrix.single 0 0 1 * (Mᵀ) ^ (ℓ₁ - h₀)‖
                ≤ |σSq| * (C ^ 2 * (r ^ 2) ^ (ℓ₁ - h₀)) :=
                  mul_le_mul_of_nonneg_left hM12 (abs_nonneg _)
              _ = |σSq| * C ^ 2 * (r ^ 2) ^ (ℓ₁ - h₀) := by ring
          · simp only [g, ite_eq_right hle, norm_zero]
            positivity
      have hsplit := hsumm.sum_add_tsum_nat_add h₀
      have hfin0 : ∑ i ∈ Finset.range h₀, g i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        simp [g, Finset.mem_range.mp hi]
      rw [hfin0, zero_add] at hsplit
      rw [← hsplit]
      refine tsum_congr fun ℓ ↦ ?_
      simp [g]
    have hpull : (∑' ℓ : ℕ, σSq • (M ^ (ℓ + h₀) * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ)) =
        σSq • ∑' ℓ : ℕ, M ^ h₀ * (M ^ ℓ * Matrix.single 0 0 (1 : ℝ) * (Mᵀ) ^ ℓ) := by
      have hs_mul := hs_L.mul_left (M ^ h₀)
      rw [← hs_mul.tsum_const_smul σSq]
      refine tsum_congr fun ℓ ↦ ?_
      simp [pow_add, add_comm ℓ h₀, Matrix.mul_assoc]
    rw [hshift, varAutocov_natCast, hpull, hs_L.tsum_mul_left (M ^ h₀)]
  rcases le_or_gt 0 h with hh | hh
  · lift h to ℕ using hh; exact hnonneg_case k h
  · have hpos : 0 < -h := by omega
    lift (-h) to ℕ using hpos.le with h₀ hh₀
    have htr :
        (∫ ω, Matrix.vecMulVec (causalVarProcess M εZ (k + h) ω)
          (causalVarProcess M εZ k ω) ∂P) =
          (∫ ω, Matrix.vecMulVec (causalVarProcess M εZ ((k + h) + h₀) ω)
            (causalVarProcess M εZ (k + h) ω) ∂P)ᵀ := by
      have heq_idx : (k + h) + (h₀ : ℤ) = k := by omega
      rw [heq_idx]
      let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
        { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
          map_smul' := Matrix.transpose_smul, cont := continuous_id'.matrix_transpose }
      have hcomm : (∫ ω, L (Matrix.vecMulVec (causalVarProcess M εZ k ω)
          (causalVarProcess M εZ (k + h) ω)) ∂P) =
          L (∫ ω, Matrix.vecMulVec (causalVarProcess M εZ k ω)
            (causalVarProcess M εZ (k + h) ω) ∂P) :=
        L.integral_comp_comm (hint_mat k (k + h))
      change _ = L (∫ ω, Matrix.vecMulVec (causalVarProcess M εZ k ω)
        (causalVarProcess M εZ (k + h) ω) ∂P)
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      ext i j; simp [L, Matrix.vecMulVec_apply, mul_comm]
    rw [htr, hnonneg_case (k + h) h₀, ← varAutocov_neg M σSq (h₀ : ℤ), show -(h₀ : ℤ) = h by omega]

end Papers.arxiv_2211_03385
