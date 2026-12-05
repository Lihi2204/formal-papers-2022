module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikun Liao, Feng Wang, Vincent K. N. Lau,
   "Optimized Design for IRS-Assisted Integrated Sensing and Communication Systems in Clutter
   Environments", arXiv:2208.03970 (v1), https://arxiv.org/abs/2208.03970v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2208_03970.ChannelModel

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Stochastic ISAC Signal Model, Expectation Identities, and PSD Compactness

Stochastic ISAC transmit and CU received baseband signal models, rigorous probability-space
expectation identities deriving BS transmit power, CU received signal-plus-interference-plus-noise
power, target beampattern gain, target cross-correlation, and clutter interference power, together
with topological closedness and compactness of trace-bounded and unit-diagonal positive-semidefinite
matrix sets, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_03970.totalCov` and `Papers.arxiv_2208_03970.transmitPower`: total BS
  transmit covariance $\boldsymbol{R} = \boldsymbol{R}_0 + \sum_{k=1}^K \boldsymbol{w}_k
  \boldsymbol{w}_k^H$ and transmit power $\mathrm{tr}(\boldsymbol{R}_0) + \sum_{k=1}^K
  \|\boldsymbol{w}_k\|^2$.
- `Papers.arxiv_2208_03970.txSignal` and `Papers.arxiv_2208_03970.cuReceivedSignal`:
  instantaneous BS transmit signal and CU received baseband signal.
- `Papers.arxiv_2208_03970.integral_bilinear_txSignal_eq`,
  `Papers.arxiv_2208_03970.integral_normSq_txSignal_eq`,
  `Papers.arxiv_2208_03970.integral_transmitNormSq_eq`, and
  `Papers.arxiv_2208_03970.integral_cuReceivedSignal_normSq_eq`: rigorous probability-space
  second-moment identities.
- `Papers.arxiv_2208_03970.isClosed_posSemidef`,
  `Papers.arxiv_2208_03970.isCompact_posSemidef_trace_le`, and
  `Papers.arxiv_2208_03970.isCompact_posSemidef_unitDiag`: topological closedness and
  compactness of positive-semidefinite matrix domains.

## Source correspondence

- `arXiv:2208.03970v1`, Section II (`main.tex`, eqs. (1)–(2), lines 93–102): `txSignal`,
  `totalCov`, `transmitPower`, `integral_transmitNormSq_eq`.
- `arXiv:2208.03970v1`, Section II.A (`main.tex`, eq. (3), lines 107–112): `cuReceivedSignal`,
  `cuReceivedSignal_expand`, `integral_cuReceivedSignal_normSq_eq`.
- `arXiv:2208.03970v1`, Section II.B–II.C (`main.tex`, eqs. (7), (9), (10), lines 131–156):
  `integral_bilinear_txSignal_eq`, `integral_normSq_txSignal_eq`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2208_03970

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Topological Closedness and Compactness of PSD Matrix Sets -/

/-- Continuity of `quadFormRe` in the matrix argument for any fixed vector `x`. -/
@[fun_prop]
theorem continuous_quadFormRe {M : ℕ} (x : Fin M → ℂ) :
    Continuous (fun A : Matrix (Fin M) (Fin M) ℂ ↦ quadFormRe A x) := by
  simp only [quadFormRe_def, quadForm_def, dotProduct, Matrix.mulVec]
  fun_prop

/-- Continuity of `bilinearForm` in the matrix argument for any fixed vectors `x` and `y`. -/
@[fun_prop]
theorem continuous_bilinearForm {M : ℕ} (x y : Fin M → ℂ) :
    Continuous (fun A : Matrix (Fin M) (Fin M) ℂ ↦ bilinearForm A x y) := by
  simp only [bilinearForm_def, dotProduct, Matrix.mulVec]
  fun_prop

/-- The cone of positive-semidefinite $M \times M$ complex matrices is closed. -/
theorem isClosed_posSemidef (M : ℕ) :
    IsClosed {A : Matrix (Fin M) (Fin M) ℂ | A.PosSemidef} := by
  have heq : {A : Matrix (Fin M) (Fin M) ℂ | A.PosSemidef} =
      {A : Matrix (Fin M) (Fin M) ℂ | ∀ i j : Fin M, star (A j i) = A i j} ∩
      {A : Matrix (Fin M) (Fin M) ℂ | ∀ x : Fin M → ℂ,
        0 ≤ quadFormRe A x ∧ (quadForm A x).im = 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro hA
      refine ⟨fun i j ↦ ?_, fun x ↦ ?_⟩
      · have h := congr_fun (congr_fun hA.isHermitian.eq i) j
        simpa [Matrix.conjTranspose_apply] using h
      · have hnn := RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)
        exact ⟨hnn.1, hnn.2⟩
    · rintro ⟨hH, hq⟩
      have hHerm : A.IsHermitian := by
        ext i j
        simpa [Matrix.conjTranspose_apply] using hH i j
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
      exact RCLike.nonneg_iff.mpr ⟨(hq x).1, (hq x).2⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop)
  · simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun x ↦ IsClosed.inter
      (isClosed_le continuous_const (continuous_quadFormRe x))
      (isClosed_eq ?_ continuous_const)
    simp only [quadForm_def, dotProduct, Matrix.mulVec]
    fun_prop

/-- The set of positive-semidefinite matrices with real trace at most `B` is compact. -/
theorem isCompact_posSemidef_trace_le (M : ℕ) (B : ℝ) :
    IsCompact {A : Matrix (Fin M) (Fin M) ℂ | A.PosSemidef ∧ A.trace.re ≤ B} := by
  let box : Set (Matrix (Fin M) (Fin M) ℂ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) (max 0 B)
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) (max 0 B)
  have hclosed : IsClosed {A : Matrix (Fin M) (Fin M) ℂ | A.PosSemidef ∧ A.trace.re ≤ B} := by
    rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_posSemidef M) (isClosed_le ?_ (continuous_const (y := B)))
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    fun_prop
  refine hbox.of_isClosed_subset hclosed fun A ⟨hA, htr⟩ i _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hB : 0 ≤ max 0 B := le_max_left 0 B
  have hdiag_nn : ∀ m : Fin M, 0 ≤ (A m m).re := fun m ↦ by
    simpa [quadFormRe_def, quadForm_def, dotProduct, Matrix.mulVec, Pi.single_apply] using
      quadFormRe_posSemidef_nonneg hA (Pi.single m 1)
  have hdiag_le : ∀ m : Fin M, (A m m).re ≤ max 0 B := fun m ↦ by
    have hle := Finset.single_le_sum (fun k _ ↦ hdiag_nn k) (Finset.mem_univ m)
    have htr_eq : A.trace.re = ∑ k : Fin M, (A k k).re := by simp [Matrix.trace, Complex.re_sum]
    exact hle.trans (htr_eq ▸ htr.trans (le_max_right 0 B))
  have hcs : Complex.normSq (A i j) ≤ (A i i).re * (A j j).re := hA.normSq_le i j
  have hsq : ‖A i j‖ ^ 2 ≤ (max 0 B) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, sq]
    exact hcs.trans (mul_le_mul (hdiag_le i) (hdiag_le j) (hdiag_nn j) hB)
  nlinarith [norm_nonneg (A i j)]

/-- The set of unit-diagonal positive-semidefinite matrices is compact. -/
theorem isCompact_posSemidef_unitDiag (N : ℕ) :
    IsCompact {V : Matrix (Fin N) (Fin N) ℂ | V.PosSemidef ∧ ∀ n : Fin N, V n n = 1} := by
  let box : Set (Matrix (Fin N) (Fin N) ℂ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  have hclosed : IsClosed {V : Matrix (Fin N) (Fin N) ℂ | V.PosSemidef ∧ ∀ n, V n n = 1} := by
    rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_posSemidef N) ?_
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_eq (by fun_prop) (continuous_const (y := (1 : ℂ)))
  refine hbox.of_isClosed_subset hclosed fun V ⟨hV, hdiag⟩ i _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hV.norm_le_one_of_apply_self_eq_one (hdiag i) (hdiag j)

/-! ### Total Transmit Covariance & Power -/

/-- Total BS transmit covariance matrix
$\boldsymbol{R} = \boldsymbol{R}_0 + \sum_{k=1}^K \boldsymbol{w}_k \boldsymbol{w}_k^H$. -/
def totalCov {M K : ℕ} (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  R0 + ∑ k : Fin K, Matrix.vecMulVec (w k) (star (w k))

lemma totalCov_def {M K : ℕ} (R0 : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) :
    totalCov R0 w = R0 + ∑ k : Fin K, Matrix.vecMulVec (w k) (star (w k)) := rfl

/-- Total BS transmit covariance $\boldsymbol{R}$ is Hermitian whenever $\boldsymbol{R}_0$ is
Hermitian. -/
theorem isHermitian_totalCov {M K : ℕ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hR0 : R0.IsHermitian) (w : Fin K → Fin M → ℂ) : (totalCov R0 w).IsHermitian := by
  rw [totalCov_def, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    hR0.eq]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦
    (Matrix.posSemidef_vecMulVec_self_star (w k)).isHermitian.eq

/-- Total BS transmit covariance $\boldsymbol{R}$ is positive semidefinite whenever
$\boldsymbol{R}_0 \succeq \boldsymbol{0}$. -/
theorem posSemidef_totalCov {M K : ℕ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hR0 : R0.PosSemidef) (w : Fin K → Fin M → ℂ) : (totalCov R0 w).PosSemidef := by
  rw [totalCov_def]
  exact hR0.add (Matrix.posSemidef_sum Finset.univ fun k _ ↦
    Matrix.posSemidef_vecMulVec_self_star (w k))

/-- BS transmit power $\mathrm{tr}(\boldsymbol{R}_0) + \sum_{k=1}^K \|\boldsymbol{w}_k\|^2$. -/
def transmitPower {M K : ℕ} (R0 : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) : ℝ :=
  R0.trace.re + ∑ k : Fin K, (star (w k) ⬝ᵥ w k).re

lemma transmitPower_def {M K : ℕ} (R0 : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) :
    transmitPower R0 w = R0.trace.re + ∑ k : Fin K, (star (w k) ⬝ᵥ w k).re := rfl

/-- BS transmit power equals $\mathrm{Re}(\mathrm{tr}(\boldsymbol{R}))$. -/
theorem transmitPower_eq_trace_totalCov {M K : ℕ} (R0 : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) :
    transmitPower R0 w = (totalCov R0 w).trace.re := by
  simp only [transmitPower_def, totalCov_def, Matrix.trace_add, Matrix.trace_sum,
    trace_vecMulVec_self, Complex.add_re, Complex.re_sum, Complex.ofReal_re]

/-- Nonnegativity of `transmitPower R0 w` when $\boldsymbol{R}_0 \succeq \boldsymbol{0}$. -/
theorem transmitPower_nonneg {M K : ℕ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hR0 : R0.PosSemidef) (w : Fin K → Fin M → ℂ) :
    0 ≤ transmitPower R0 w := by
  rw [transmitPower_eq_trace_totalCov]
  exact (RCLike.nonneg_iff.mp (posSemidef_totalCov hR0 w).trace_nonneg).1

/-! ### Stochastic ISAC Transmit and Received Signal Expectation Identities -/

/-- Instantaneous ISAC transmit signal vector
$\boldsymbol{x}(\omega) = \boldsymbol{x}_0(\omega) + \sum_{k=1}^K \boldsymbol{w}_k s_k(\omega)$. -/
def txSignal {Ω : Type*} {M K : ℕ} (x0 : Ω → Fin M → ℂ)
    (w : Fin K → Fin M → ℂ) (s : Fin K → Ω → ℂ) (ω : Ω) : Fin M → ℂ :=
  x0 ω + ∑ k : Fin K, s k ω • w k

lemma txSignal_def {Ω : Type*} {M K : ℕ} (x0 : Ω → Fin M → ℂ)
    (w : Fin K → Fin M → ℂ) (s : Fin K → Ω → ℂ) (ω : Ω) :
    txSignal x0 w s ω = x0 ω + ∑ k : Fin K, s k ω • w k := rfl

/-- Instantaneous received baseband signal $y_k(\omega) = \boldsymbol{h}_{\mathrm{CU},k}^H
\boldsymbol{x}(\omega) + n_k(\omega)$ at communication user `k`. -/
noncomputable def cuReceivedSignal {Ω : Type*} {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (x0 : Ω → Fin M → ℂ) (w : Fin K → Fin M → ℂ)
    (s : Fin K → Ω → ℂ) (noise : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) : ℂ :=
  star (effectiveCuChannel ch Φ k) ⬝ᵥ txSignal x0 w s ω + noise k ω

lemma cuReceivedSignal_def {Ω : Type*} {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (x0 : Ω → Fin M → ℂ) (w : Fin K → Fin M → ℂ)
    (s : Fin K → Ω → ℂ) (noise : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) :
    cuReceivedSignal ch Φ x0 w s noise k ω =
      star (effectiveCuChannel ch Φ k) ⬝ᵥ txSignal x0 w s ω + noise k ω := rfl

/-- Expanded form $y_k(\omega) = \boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{x}_0(\omega) +
\sum_{j=1}^K s_j(\omega) (\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{w}_j) + n_k(\omega)$ of the
received signal at communication user `k`. -/
theorem cuReceivedSignal_expand {Ω : Type*} {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (x0 : Ω → Fin M → ℂ) (w : Fin K → Fin M → ℂ)
    (s : Fin K → Ω → ℂ) (noise : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) :
    cuReceivedSignal ch Φ x0 w s noise k ω =
      star (effectiveCuChannel ch Φ k) ⬝ᵥ x0 ω +
        (∑ j : Fin K, s j ω * (star (effectiveCuChannel ch Φ k) ⬝ᵥ w j)) +
        noise k ω := by
  simp only [cuReceivedSignal_def, txSignal_def, dotProduct_add, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]

private lemma star_txSignal_dotProduct {Ω : Type*} {M K : ℕ}
    (x0 : Ω → Fin M → ℂ) (w : Fin K → Fin M → ℂ) (s : Fin K → Ω → ℂ)
    (a : Fin M → ℂ) (ω : Ω) :
    star a ⬝ᵥ txSignal x0 w s ω =
      star a ⬝ᵥ x0 ω + ∑ k : Fin K, s k ω * (star a ⬝ᵥ w k) := by
  simp only [txSignal_def, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private lemma star_txSignal_dotProduct_conj {Ω : Type*} {M K : ℕ}
    (x0 : Ω → Fin M → ℂ) (w : Fin K → Fin M → ℂ) (s : Fin K → Ω → ℂ)
    (b : Fin M → ℂ) (ω : Ω) :
    star (star b ⬝ᵥ txSignal x0 w s ω) =
      star (star b ⬝ᵥ x0 ω) + ∑ k : Fin K, star (s k ω) * star (star b ⬝ᵥ w k) := by
  rw [star_txSignal_dotProduct, star_add, star_sum]
  refine congrArg (star (star b ⬝ᵥ x0 ω) + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [star_mul, mul_comm]

private lemma txSignal_bilinear_expand {Ω : Type*} {M K : ℕ}
    (x0 : Ω → Fin M → ℂ) (w : Fin K → Fin M → ℂ) (s : Fin K → Ω → ℂ)
    (a b : Fin M → ℂ) (ω : Ω) :
    (star a ⬝ᵥ txSignal x0 w s ω) * star (star b ⬝ᵥ txSignal x0 w s ω) =
      (∑ i : Fin M, ∑ j : Fin M, (star (a i) * b j) * (x0 ω i * star (x0 ω j))) +
      (∑ i : Fin M, ∑ k : Fin K,
        (star (a i) * star (star b ⬝ᵥ w k)) * (x0 ω i * star (s k ω))) +
      (∑ k : Fin K, ∑ j : Fin M,
        ((star a ⬝ᵥ w k) * b j) * (s k ω * star (x0 ω j))) +
      (∑ k : Fin K, ∑ l : Fin K,
        ((star a ⬝ᵥ w k) * star (star b ⬝ᵥ w l)) * (s k ω * star (s l ω))) := by
  rw [star_txSignal_dotProduct, star_txSignal_dotProduct_conj]
  set A : ℂ := star a ⬝ᵥ x0 ω
  set B : ℂ := ∑ k : Fin K, s k ω * (star a ⬝ᵥ w k)
  set C : ℂ := star (star b ⬝ᵥ x0 ω)
  set D : ℂ := ∑ l : Fin K, star (s l ω) * star (star b ⬝ᵥ w l)
  have hmul : (A + B) * (C + D) = A * C + A * D + B * C + B * D := by ring
  have hA : A = ∑ i : Fin M, star (a i) * x0 ω i := rfl
  have hC : C = ∑ j : Fin M, b j * star (x0 ω j) := by simp [C, dotProduct, mul_comm]
  have hAC : A * C =
      ∑ i : Fin M, ∑ j : Fin M, (star (a i) * b j) * (x0 ω i * star (x0 ω j)) := by
    rw [hA, hC]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hAD : A * D =
      ∑ i : Fin M, ∑ k : Fin K,
        (star (a i) * star (star b ⬝ᵥ w k)) * (x0 ω i * star (s k ω)) := by
    rw [hA]
    simp_rw [D, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hBC : B * C =
      ∑ k : Fin K, ∑ j : Fin M,
        ((star a ⬝ᵥ w k) * b j) * (s k ω * star (x0 ω j)) := by
    rw [hC]
    simp_rw [B, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hBD : B * D =
      ∑ k : Fin K, ∑ l : Fin K,
        ((star a ⬝ᵥ w k) * star (star b ⬝ᵥ w l)) * (s k ω * star (s l ω)) := by
    simp_rw [B, D, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, hAC, hAD, hBC, hBD]

private lemma integrable_double_const_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {ι κ : Type*} (s₁ : Finset ι) (s₂ : Finset κ)
    (c : ι → κ → ℂ) (f : ι → κ → Ω → ℂ)
    (hf : ∀ i j, MeasureTheory.Integrable (f i j) μ) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s₁, ∑ j ∈ s₂, c i j * f i j ω) μ :=
  MeasureTheory.integrable_finsetSum s₁ fun i _ ↦
    MeasureTheory.integrable_finsetSum s₂ fun j _ ↦ (hf i j).const_mul (c i j)

private lemma integrable_bilinear_txSignal {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {M K : ℕ} (x0 : Ω → Fin M → ℂ)
    (w : Fin K → Fin M → ℂ) (s : Fin K → Ω → ℂ) (a b : Fin M → ℂ)
    (hintX : ∀ i j : Fin M, MeasureTheory.Integrable (fun ω ↦ x0 ω i * star (x0 ω j)) μ)
    (hintS : ∀ k j : Fin K, MeasureTheory.Integrable (fun ω ↦ s k ω * star (s j ω)) μ)
    (hintXS : ∀ (i : Fin M) (k : Fin K),
      MeasureTheory.Integrable (fun ω ↦ x0 ω i * star (s k ω)) μ)
    (hintSX : ∀ (k : Fin K) (j : Fin M),
      MeasureTheory.Integrable (fun ω ↦ s k ω * star (x0 ω j)) μ) :
    MeasureTheory.Integrable
      (fun ω ↦ (star a ⬝ᵥ txSignal x0 w s ω) * star (star b ⬝ᵥ txSignal x0 w s ω)) μ := by
  simp_rw [txSignal_bilinear_expand]
  exact ((integrable_double_const_mul Finset.univ Finset.univ _ _ hintX).add
    (integrable_double_const_mul Finset.univ Finset.univ _ _ hintXS)).add
    (integrable_double_const_mul Finset.univ Finset.univ _ _ hintSX) |>.add
    (integrable_double_const_mul Finset.univ Finset.univ _ _ hintS)

/-- For uncorrelated sensing signal $\boldsymbol{x}_0$ with covariance $\boldsymbol{R}_0$ and
orthonormal unit-variance communication symbols $\{s_k\}_{k=1}^K$,
$\mathbb{E}[(\boldsymbol{a}^H \boldsymbol{x}) \overline{(\boldsymbol{b}^H \boldsymbol{x})}] =
\boldsymbol{a}^H \left(\boldsymbol{R}_0 + \sum_{k=1}^K \boldsymbol{w}_k \boldsymbol{w}_k^H\right)
\boldsymbol{b}$. -/
theorem integral_bilinear_txSignal_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {M K : ℕ} (x0 : Ω → Fin M → ℂ) (w : Fin K → Fin M → ℂ) (s : Fin K → Ω → ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (a b : Fin M → ℂ)
    (hintX : ∀ i j : Fin M, MeasureTheory.Integrable (fun ω ↦ x0 ω i * star (x0 ω j)) μ)
    (hintS : ∀ k j : Fin K, MeasureTheory.Integrable (fun ω ↦ s k ω * star (s j ω)) μ)
    (hintXS : ∀ (i : Fin M) (k : Fin K),
      MeasureTheory.Integrable (fun ω ↦ x0 ω i * star (s k ω)) μ)
    (hintSX : ∀ (k : Fin K) (j : Fin M),
      MeasureTheory.Integrable (fun ω ↦ s k ω * star (x0 ω j)) μ)
    (hcovX : ∀ i j : Fin M, (∫ ω, x0 ω i * star (x0 ω j) ∂μ) = R0 i j)
    (hcovS : ∀ k j : Fin K,
      (∫ ω, s k ω * star (s j ω) ∂μ) = if k = j then (1 : ℂ) else 0)
    (huncorrXS : ∀ (i : Fin M) (k : Fin K), (∫ ω, x0 ω i * star (s k ω) ∂μ) = 0)
    (huncorrSX : ∀ (k : Fin K) (j : Fin M), (∫ ω, s k ω * star (x0 ω j) ∂μ) = 0) :
    (∫ ω, (star a ⬝ᵥ txSignal x0 w s ω) * star (star b ⬝ᵥ txSignal x0 w s ω) ∂μ) =
      bilinearForm (totalCov R0 w) a b := by
  simp_rw [txSignal_bilinear_expand]
  have hi1 := integrable_double_const_mul Finset.univ Finset.univ
    (fun i j ↦ star (a i) * b j) (fun i j ω ↦ x0 ω i * star (x0 ω j)) hintX
  have hi2 := integrable_double_const_mul Finset.univ Finset.univ
    (fun i k ↦ star (a i) * star (star b ⬝ᵥ w k))
    (fun i k ω ↦ x0 ω i * star (s k ω)) hintXS
  have hi3 := integrable_double_const_mul Finset.univ Finset.univ
    (fun k j ↦ (star a ⬝ᵥ w k) * b j) (fun k j ω ↦ s k ω * star (x0 ω j)) hintSX
  have hi4 := integrable_double_const_mul Finset.univ Finset.univ
    (fun k l ↦ (star a ⬝ᵥ w k) * star (star b ⬝ᵥ w l))
    (fun k l ω ↦ s k ω * star (s l ω)) hintS
  have hi12 : MeasureTheory.Integrable (fun ω ↦
      (∑ i : Fin M, ∑ j : Fin M, (star (a i) * b j) * (x0 ω i * star (x0 ω j))) +
      (∑ i : Fin M, ∑ k : Fin K,
        (star (a i) * star (star b ⬝ᵥ w k)) * (x0 ω i * star (s k ω)))) μ := hi1.add hi2
  have hi123 : MeasureTheory.Integrable (fun ω ↦
      ((∑ i : Fin M, ∑ j : Fin M, (star (a i) * b j) * (x0 ω i * star (x0 ω j))) +
      (∑ i : Fin M, ∑ k : Fin K,
        (star (a i) * star (star b ⬝ᵥ w k)) * (x0 ω i * star (s k ω)))) +
      (∑ k : Fin K, ∑ j : Fin M,
        ((star a ⬝ᵥ w k) * b j) * (s k ω * star (x0 ω j)))) μ := hi12.add hi3
  rw [MeasureTheory.integral_add hi123 hi4,
    MeasureTheory.integral_add hi12 hi3,
    MeasureTheory.integral_add hi1 hi2]
  have e1 : (∫ ω, ∑ i : Fin M, ∑ j : Fin M,
      (star (a i) * b j) * (x0 ω i * star (x0 ω j)) ∂μ) = bilinearForm R0 a b := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hintX i j).const_mul _]
    have h1 : ∀ i : Fin M, (∫ ω, ∑ j : Fin M,
        (star (a i) * b j) * (x0 ω i * star (x0 ω j)) ∂μ) =
        ∑ j : Fin M, (star (a i) * b j) * R0 i j := by
      intro i
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hintX i j).const_mul _]
      simp_rw [MeasureTheory.integral_const_mul, hcovX]
    simp_rw [h1]
    simp only [bilinearForm_def, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have e2 : (∫ ω, ∑ i : Fin M, ∑ k : Fin K,
      (star (a i) * star (star b ⬝ᵥ w k)) * (x0 ω i * star (s k ω)) ∂μ) = 0 := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hintXS i k).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hintXS i k).const_mul _]
    simp_rw [MeasureTheory.integral_const_mul, huncorrXS, mul_zero, Finset.sum_const_zero]
  have e3 : (∫ ω, ∑ k : Fin K, ∑ j : Fin M,
      ((star a ⬝ᵥ w k) * b j) * (s k ω * star (x0 ω j)) ∂μ) = 0 := by
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hintSX k j).const_mul _]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hintSX k j).const_mul _]
    simp_rw [MeasureTheory.integral_const_mul, huncorrSX, mul_zero, Finset.sum_const_zero]
  have e4 : (∫ ω, ∑ k : Fin K, ∑ l : Fin K,
      ((star a ⬝ᵥ w k) * star (star b ⬝ᵥ w l)) * (s k ω * star (s l ω)) ∂μ) =
      ∑ k : Fin K, bilinearForm (Matrix.vecMulVec (w k) (star (w k))) a b := by
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦
      MeasureTheory.integrable_finsetSum _ fun l _ ↦ (hintS k l).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ (hintS k l).const_mul _]
    simp_rw [MeasureTheory.integral_const_mul, hcovS]
    rw [bilinearForm_vecMulVec]
    have hconj : star (w k) ⬝ᵥ b = star (star b ⬝ᵥ w k) := by simp [dotProduct, mul_comm]
    simp [hconj]
  rw [e1, e2, e3, e4, add_zero, add_zero, totalCov_def, bilinearForm_add_matrix,
    bilinearForm_sum_matrix]

/-- Expected squared magnitude $\mathbb{E}[\|\boldsymbol{a}^H \boldsymbol{x}\|^2] =
\mathrm{Re}(\boldsymbol{a}^H \boldsymbol{R} \boldsymbol{a})$ for any receive channel vector
$\boldsymbol{a}$. -/
theorem integral_normSq_txSignal_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {M K : ℕ} (x0 : Ω → Fin M → ℂ) (w : Fin K → Fin M → ℂ) (s : Fin K → Ω → ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (a : Fin M → ℂ)
    (hintX : ∀ i j : Fin M, MeasureTheory.Integrable (fun ω ↦ x0 ω i * star (x0 ω j)) μ)
    (hintS : ∀ k j : Fin K, MeasureTheory.Integrable (fun ω ↦ s k ω * star (s j ω)) μ)
    (hintXS : ∀ (i : Fin M) (k : Fin K),
      MeasureTheory.Integrable (fun ω ↦ x0 ω i * star (s k ω)) μ)
    (hintSX : ∀ (k : Fin K) (j : Fin M),
      MeasureTheory.Integrable (fun ω ↦ s k ω * star (x0 ω j)) μ)
    (hcovX : ∀ i j : Fin M, (∫ ω, x0 ω i * star (x0 ω j) ∂μ) = R0 i j)
    (hcovS : ∀ k j : Fin K,
      (∫ ω, s k ω * star (s j ω) ∂μ) = if k = j then (1 : ℂ) else 0)
    (huncorrXS : ∀ (i : Fin M) (k : Fin K), (∫ ω, x0 ω i * star (s k ω) ∂μ) = 0)
    (huncorrSX : ∀ (k : Fin K) (j : Fin M), (∫ ω, s k ω * star (x0 ω j) ∂μ) = 0) :
    (∫ ω, Complex.normSq (star a ⬝ᵥ txSignal x0 w s ω) ∂μ) =
      quadFormRe (totalCov R0 w) a := by
  have hint := integrable_bilinear_txSignal μ x0 w s a a hintX hintS hintXS hintSX
  have hre_fn : (fun ω ↦ Complex.normSq (star a ⬝ᵥ txSignal x0 w s ω)) =
      (fun ω ↦ RCLike.re ((star a ⬝ᵥ txSignal x0 w s ω) *
        star (star a ⬝ᵥ txSignal x0 w s ω))) := by
    ext ω
    rw [Complex.star_def, Complex.mul_conj]
    exact (Complex.ofReal_re _).symm
  rw [hre_fn, integral_re hint]
  change (∫ ω, (star a ⬝ᵥ txSignal x0 w s ω) *
    star (star a ⬝ᵥ txSignal x0 w s ω) ∂μ).re = quadFormRe (totalCov R0 w) a
  rw [integral_bilinear_txSignal_eq μ x0 w s R0 a a hintX hintS hintXS hintSX hcovX hcovS
      huncorrXS huncorrSX]
  rfl

/-- Expected BS transmit power $\mathbb{E}[\|\boldsymbol{x}\|^2] = \mathrm{tr}(\boldsymbol{R}_0) +
\sum_{k=1}^K \|\boldsymbol{w}_k\|^2$. -/
theorem integral_transmitNormSq_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {M K : ℕ} (x0 : Ω → Fin M → ℂ) (w : Fin K → Fin M → ℂ) (s : Fin K → Ω → ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ)
    (hintX : ∀ i j : Fin M, MeasureTheory.Integrable (fun ω ↦ x0 ω i * star (x0 ω j)) μ)
    (hintS : ∀ k j : Fin K, MeasureTheory.Integrable (fun ω ↦ s k ω * star (s j ω)) μ)
    (hintXS : ∀ (i : Fin M) (k : Fin K),
      MeasureTheory.Integrable (fun ω ↦ x0 ω i * star (s k ω)) μ)
    (hintSX : ∀ (k : Fin K) (j : Fin M),
      MeasureTheory.Integrable (fun ω ↦ s k ω * star (x0 ω j)) μ)
    (hcovX : ∀ i j : Fin M, (∫ ω, x0 ω i * star (x0 ω j) ∂μ) = R0 i j)
    (hcovS : ∀ k j : Fin K,
      (∫ ω, s k ω * star (s j ω) ∂μ) = if k = j then (1 : ℂ) else 0)
    (huncorrXS : ∀ (i : Fin M) (k : Fin K), (∫ ω, x0 ω i * star (s k ω) ∂μ) = 0)
    (huncorrSX : ∀ (k : Fin K) (j : Fin M), (∫ ω, s k ω * star (x0 ω j) ∂μ) = 0) :
    (∫ ω, ∑ m : Fin M, Complex.normSq (txSignal x0 w s ω m) ∂μ) =
      transmitPower R0 w := by
  have heq : (fun ω ↦ ∑ m : Fin M, Complex.normSq (txSignal x0 w s ω m)) =
      (fun ω ↦ ∑ m : Fin M, Complex.normSq (star (Pi.single m (1 : ℂ)) ⬝ᵥ txSignal x0 w s ω)) := by
    ext ω
    exact Finset.sum_congr rfl fun m _ ↦ by simp [dotProduct, Pi.single_apply]
  have hint_m : ∀ m : Fin M,
      MeasureTheory.Integrable
        (fun ω ↦ Complex.normSq (star (Pi.single m (1 : ℂ)) ⬝ᵥ txSignal x0 w s ω)) μ := by
    intro m
    have hint := integrable_bilinear_txSignal μ x0 w s
      (Pi.single m (1 : ℂ)) (Pi.single m (1 : ℂ)) hintX hintS hintXS hintSX
    have hre : (fun ω ↦ Complex.normSq (star (Pi.single m (1 : ℂ)) ⬝ᵥ txSignal x0 w s ω)) =
        (fun ω ↦ RCLike.re ((star (Pi.single m (1 : ℂ)) ⬝ᵥ txSignal x0 w s ω) *
          star (star (Pi.single m (1 : ℂ)) ⬝ᵥ txSignal x0 w s ω))) := by
      ext ω
      rw [Complex.star_def, Complex.mul_conj]
      exact (Complex.ofReal_re _).symm
    rw [hre]
    exact hint.re
  rw [heq, MeasureTheory.integral_finsetSum _ fun m _ ↦ hint_m m]
  simp_rw [fun m ↦ integral_normSq_txSignal_eq μ x0 w s R0 (Pi.single m (1 : ℂ))
    hintX hintS hintXS hintSX hcovX hcovS huncorrXS huncorrSX]
  rw [transmitPower_eq_trace_totalCov]
  simp only [quadFormRe_def, quadForm_def, Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- Expected received signal-plus-interference-plus-noise power at communication user `k`:
$\mathbb{E}[|y_k|^2] = |\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{w}_k|^2 +
\sum_{j \ne k} |\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{w}_j|^2 +
\mathrm{Re}(\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{R}_0 \boldsymbol{h}_{\mathrm{CU},k}) +
\sigma_k^2$. -/
theorem integral_cuReceivedSignal_normSq_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (x0 : Ω → Fin M → ℂ) (w : Fin K → Fin M → ℂ)
    (s : Fin K → Ω → ℂ) (noise : Fin K → Ω → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (k : Fin K)
    (hintX : ∀ i j : Fin M, MeasureTheory.Integrable (fun ω ↦ x0 ω i * star (x0 ω j)) μ)
    (hintS : ∀ j l : Fin K, MeasureTheory.Integrable (fun ω ↦ s j ω * star (s l ω)) μ)
    (hintXS : ∀ (i : Fin M) (j : Fin K),
      MeasureTheory.Integrable (fun ω ↦ x0 ω i * star (s j ω)) μ)
    (hintSX : ∀ (j : Fin K) (i : Fin M),
      MeasureTheory.Integrable (fun ω ↦ s j ω * star (x0 ω i)) μ)
    (hintN : MeasureTheory.Integrable (fun ω ↦ Complex.normSq (noise k ω)) μ)
    (hintXN : ∀ i : Fin M, MeasureTheory.Integrable (fun ω ↦ x0 ω i * star (noise k ω)) μ)
    (hintSN : ∀ j : Fin K, MeasureTheory.Integrable (fun ω ↦ s j ω * star (noise k ω)) μ)
    (hcovX : ∀ i j : Fin M, (∫ ω, x0 ω i * star (x0 ω j) ∂μ) = R0 i j)
    (hcovS : ∀ j l : Fin K,
      (∫ ω, s j ω * star (s l ω) ∂μ) = if j = l then (1 : ℂ) else 0)
    (hvarN : (∫ ω, Complex.normSq (noise k ω) ∂μ) = ch.noiseVar k)
    (huncorrXS : ∀ (i : Fin M) (j : Fin K), (∫ ω, x0 ω i * star (s j ω) ∂μ) = 0)
    (huncorrSX : ∀ (j : Fin K) (i : Fin M), (∫ ω, s j ω * star (x0 ω i) ∂μ) = 0)
    (huncorrXN : ∀ i : Fin M, (∫ ω, x0 ω i * star (noise k ω) ∂μ) = 0)
    (huncorrSN : ∀ j : Fin K, (∫ ω, s j ω * star (noise k ω) ∂μ) = 0) :
    (∫ ω, Complex.normSq (cuReceivedSignal ch Φ x0 w s noise k ω) ∂μ) =
      quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (effectiveCuChannel ch Φ k) +
      (∑ j ∈ Finset.univ.erase k,
        quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (effectiveCuChannel ch Φ k)) +
      quadFormRe R0 (effectiveCuChannel ch Φ k) + ch.noiseVar k := by
  set hk := effectiveCuChannel ch Φ k
  have hsplit : ∀ ω : Ω, Complex.normSq (cuReceivedSignal ch Φ x0 w s noise k ω) =
      Complex.normSq (star hk ⬝ᵥ txSignal x0 w s ω) +
      2 * ((star hk ⬝ᵥ txSignal x0 w s ω) * star (noise k ω)).re +
      Complex.normSq (noise k ω) := fun ω ↦ by
    rw [cuReceivedSignal_def, Complex.normSq_add]
    have hre : (star hk ⬝ᵥ txSignal x0 w s ω) * starRingEnd ℂ (noise k ω) =
        (star hk ⬝ᵥ txSignal x0 w s ω) * star (noise k ω) := rfl
    rw [← hre]
    ring
  have hintSig : MeasureTheory.Integrable
      (fun ω ↦ Complex.normSq (star hk ⬝ᵥ txSignal x0 w s ω)) μ := by
    have hb := integrable_bilinear_txSignal μ x0 w s hk hk hintX hintS hintXS hintSX
    have hre : (fun ω ↦ Complex.normSq (star hk ⬝ᵥ txSignal x0 w s ω)) =
        (fun ω ↦ RCLike.re ((star hk ⬝ᵥ txSignal x0 w s ω) *
          star (star hk ⬝ᵥ txSignal x0 w s ω))) := by
      ext ω; rw [Complex.star_def, Complex.mul_conj]; exact (Complex.ofReal_re _).symm
    rw [hre]; exact hb.re
  have hcross_eq : ∀ ω : Ω, (star hk ⬝ᵥ txSignal x0 w s ω) * star (noise k ω) =
      (∑ i : Fin M, star (hk i) * (x0 ω i * star (noise k ω))) +
      ∑ j : Fin K, (star hk ⬝ᵥ w j) * (s j ω * star (noise k ω)) := fun ω ↦ by
    rw [star_txSignal_dotProduct, add_mul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.star_apply]; ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hintCrossC : MeasureTheory.Integrable
      (fun ω ↦ (star hk ⬝ᵥ txSignal x0 w s ω) * star (noise k ω)) μ := by
    simp_rw [hcross_eq]
    exact (MeasureTheory.integrable_finsetSum _ fun i _ ↦ (hintXN i).const_mul _).add
      (MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hintSN j).const_mul _)
  have hintCross : MeasureTheory.Integrable
      (fun ω ↦ 2 * ((star hk ⬝ᵥ txSignal x0 w s ω) * star (noise k ω)).re) μ :=
    hintCrossC.re.const_mul 2
  have hintSigCross : MeasureTheory.Integrable
      (fun ω ↦ Complex.normSq (star hk ⬝ᵥ txSignal x0 w s ω) +
        2 * ((star hk ⬝ᵥ txSignal x0 w s ω) * star (noise k ω)).re) μ :=
    hintSig.add hintCross
  have hintCrossZero :
      (∫ ω, 2 * ((star hk ⬝ᵥ txSignal x0 w s ω) * star (noise k ω)).re ∂μ) = 0 := by
    rw [MeasureTheory.integral_const_mul]
    have h0 : (∫ ω, (star hk ⬝ᵥ txSignal x0 w s ω) * star (noise k ω) ∂μ) = 0 := by
      simp_rw [hcross_eq]
      have hc1 : MeasureTheory.Integrable
          (fun ω ↦ ∑ i : Fin M, star (hk i) * (x0 ω i * star (noise k ω))) μ :=
        MeasureTheory.integrable_finsetSum _ fun i _ ↦ (hintXN i).const_mul _
      have hc2 : MeasureTheory.Integrable
          (fun ω ↦ ∑ j : Fin K, (star hk ⬝ᵥ w j) * (s j ω * star (noise k ω))) μ :=
        MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hintSN j).const_mul _
      rw [MeasureTheory.integral_add hc1 hc2,
        MeasureTheory.integral_finsetSum _ fun i _ ↦ (hintXN i).const_mul _,
        MeasureTheory.integral_finsetSum _ fun j _ ↦ (hintSN j).const_mul _]
      simp_rw [MeasureTheory.integral_const_mul, huncorrXN, huncorrSN, mul_zero,
        Finset.sum_const_zero, add_zero]
    have hre : (∫ ω, RCLike.re ((star hk ⬝ᵥ txSignal x0 w s ω) * star (noise k ω)) ∂μ) =
        ((∫ ω, (star hk ⬝ᵥ txSignal x0 w s ω) * star (noise k ω) ∂μ)).re :=
      integral_re hintCrossC
    change 2 * (∫ ω, RCLike.re ((star hk ⬝ᵥ txSignal x0 w s ω) * star (noise k ω)) ∂μ) = 0
    rw [hre, h0, Complex.zero_re, mul_zero]
  simp_rw [hsplit]
  rw [MeasureTheory.integral_add hintSigCross hintN,
    MeasureTheory.integral_add hintSig hintCross,
    integral_normSq_txSignal_eq μ x0 w s R0 hk hintX hintS hintXS hintSX hcovX hcovS
      huncorrXS huncorrSX,
    hintCrossZero, hvarN, add_zero, totalCov_def, quadFormRe_add_matrix, quadFormRe_sum_matrix,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  ring

end Papers.arxiv_2208_03970
