module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zheng Shi, Shaodan Ma, Fen Hou, Kam-Weng Tam, and Yik-Chung Wu, "Optimal Power Allocation for HARQ
Schemes over Time-Correlated Nakagami-m Fading Channels", arXiv:2209.14768 (v1),
https://arxiv.org/abs/2209.14768. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import TauCeti.MeasureTheory.Measure.ProductKernel
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.NoncentralChi.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.Mixture.Basic
import TauCeti.Probability.Distributions.Nakagami.Moments
import TauCeti.Probability.Distributions.NoncentralChi.PDF
import TauCeti.Probability.Distributions.NoncentralChiSquared.CharFun

/-!
# Time-Correlated Nakagami-m Block-Fading Channel Model

This module formalizes the time-correlated Nakagami-$m$ block-fading channel model from Section 2
(`arXiv:2209.14768v1`, `power_allocation.tex`):

- The three HARQ transmission protocols (`HarqScheme`: Type I HARQ, HARQ-CC, and HARQ-IR).
- The channel parameter bundle `NakagamiChannel` specifying fading order $m > 0$, exponential
  time-correlation coefficient $\rho \in [0, 1)$, channel feedback delay $\delta > 0$, and
  per-round average channel power gains $\Omega_\iota = \mathbb{E}\{|h_\iota|^2\} > 0$.
- The exponential correlation matrix ${\bf E}$ (`corrMatrix`), its rank-one decomposition,
  positive definiteness, and determinant $\det({\bf E})$ (`corrDet`), together with the
  correlation factor $\ell(l, \rho) = \det({\bf E})^{-m}$ (`corrFactor`).
- The joint multivariate Nakagami-$m$ probability law `jointMeasure` of channel amplitudes
  $(|h_1|, \dots, |h_l|)$, constructed via the Gamma--noncentral-chi mixture representation,
  prefix marginal consistency, marginal Nakagami-$(m, \Omega_\iota)$ laws, second moments
  $\mathbb{E}\{|h_\iota|^2\} = \Omega_\iota$, and exact Lebesgue joint PDF `jointPDFReal`
  matching Eq. (2).

In zero-based Lean indexing $\iota \in \mathrm{Fin}\ l$ corresponds to the $(\iota + 1)$-th
transmission round, so the paper's exponent $2(\iota_{\text{1-idx}} + \delta - 1)$ becomes
$2(\iota + \delta)$.

## Main declarations

- `Papers.«arxiv-2209.14768».HarqScheme`: Type I HARQ, HARQ-CC, and HARQ-IR.
- `Papers.«arxiv-2209.14768».NakagamiChannel`: time-correlated Nakagami-$m$ channel
  parameters.
- `Papers.«arxiv-2209.14768».NakagamiChannel.corrMatrix`: exponential correlation matrix
  ${\bf E}$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.posDef_corrMatrix`: positive definiteness of
  ${\bf E}$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.det_corrMatrix`: determinant formula for
  ${\bf E}$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.corrFactor`: correlation factor $\ell(l, \rho)$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.jointMeasure`: joint probability law of
  $(|h_1|, \dots, |h_l|)$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.jointPDFReal`: joint probability density
  function $f_{|{\bf h}_l|}(z_1, \dots, z_l)$.
- `Papers.«arxiv-2209.14768».NakagamiChannel.jointMeasure_eq_withDensity`: identification of
  `jointMeasure` with Lebesgue measure weighted by `jointPDFReal`.
- `Papers.«arxiv-2209.14768».NakagamiChannel.map_eval_jointMeasure`: each coordinate
  amplitude $|h_\iota|$ follows the Nakagami-$(m, \Omega_\iota)$ distribution.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2209_14768

/-- The three hybrid automatic repeat request (HARQ) protocols studied in the paper:
Type I HARQ (`typeI`), HARQ with chase combining (`cc`), and HARQ with incremental redundancy
(`ir`). -/
inductive HarqScheme : Type
  | typeI
  | cc
  | ir
  deriving DecidableEq, Repr

instance instFintypeHarqScheme : Fintype HarqScheme where
  elems := {.typeI, .cc, .ir}
  complete x := by cases x <;> decide

/-- Baseband received signal $y_l = \sqrt{P_l} h_l x_l + \eta_l$ in HARQ round $l$
(Eq. (1)), for transmit power `P`, complex channel fading coefficient `h`,
transmitted symbol `x`, and additive noise `η`. -/
def receivedSignal (P : ℝ) (h x η : ℂ) : ℂ :=
  Real.sqrt P * h * x + η

/-- Definitional equality for `receivedSignal`. -/
lemma receivedSignal_def (P : ℝ) (h x η : ℂ) :
    receivedSignal P h x η = Real.sqrt P * h * x + η := rfl

/-- Squared norm of the noise-free received signal component $\sqrt{P} h x$ for unit-power
transmitted symbol `‖x‖ = 1` and nonnegative transmit power `0 ≤ P` (Eq. (1)). -/
lemma norm_sq_signal_component {P : ℝ} (hP : 0 ≤ P) (h : ℂ) {x : ℂ} (hx : ‖x‖ = 1) :
    ‖(Real.sqrt P : ℂ) * h * x‖ ^ 2 = P * ‖h‖ ^ 2 := by
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg P), hx, mul_one, mul_pow,
    Real.sq_sqrt hP]


/-- Parameters of a point-to-point time-correlated Nakagami-$m$ block-fading channel with
exponential correlation: fading order `m > 0`, time correlation `0 ≤ rho < 1`, channel
feedback delay `delta > 0`, and per-round average channel power gains `omega ι > 0`. -/
structure NakagamiChannel : Type where
  /-- Nakagami fading order $m > 0$. -/
  m : ℝ
  /-- Time correlation coefficient $\rho \in [0, 1)$. -/
  rho : ℝ
  /-- Channel feedback delay $\delta > 0$. -/
  delta : ℝ
  /-- Average power $\Omega_\iota = \mathbb{E}\{|h_\iota|^2\} > 0$ of round $\iota$. -/
  omega : ℕ → ℝ
  /-- Positivity of the fading order $m$. -/
  m_pos : 0 < m
  /-- Nonnegativity of the time correlation $\rho$. -/
  rho_nonneg : 0 ≤ rho
  /-- Strict sub-unit bound $\rho < 1$. -/
  rho_lt_one : rho < 1
  /-- Positivity of the feedback delay $\delta$. -/
  delta_pos : 0 < delta
  /-- Positivity of every per-round average channel power $\Omega_\iota$. -/
  omega_pos : ∀ ι, 0 < omega ι

namespace NakagamiChannel

/-- Construct a `NakagamiChannel` with identical average channel power `Ω > 0` across all
transmission rounds. -/
def uniform (m rho delta Ω : ℝ) (hm : 0 < m) (hρ0 : 0 ≤ rho) (hρ1 : rho < 1)
    (hδ : 0 < delta) (hΩ : 0 < Ω) : NakagamiChannel where
  m := m
  rho := rho
  delta := delta
  omega := fun _ ↦ Ω
  m_pos := hm
  rho_nonneg := hρ0
  rho_lt_one := hρ1
  delta_pos := hδ
  omega_pos := fun _ ↦ hΩ

@[simp]
lemma uniform_m (m rho delta Ω : ℝ) (hm : 0 < m) (hρ0 : 0 ≤ rho) (hρ1 : rho < 1)
    (hδ : 0 < delta) (hΩ : 0 < Ω) :
    (uniform m rho delta Ω hm hρ0 hρ1 hδ hΩ).m = m := rfl

@[simp]
lemma uniform_rho (m rho delta Ω : ℝ) (hm : 0 < m) (hρ0 : 0 ≤ rho) (hρ1 : rho < 1)
    (hδ : 0 < delta) (hΩ : 0 < Ω) :
    (uniform m rho delta Ω hm hρ0 hρ1 hδ hΩ).rho = rho := rfl

@[simp]
lemma uniform_delta (m rho delta Ω : ℝ) (hm : 0 < m) (hρ0 : 0 ≤ rho) (hρ1 : rho < 1)
    (hδ : 0 < delta) (hΩ : 0 < Ω) :
    (uniform m rho delta Ω hm hρ0 hρ1 hδ hΩ).delta = delta := rfl

@[simp]
lemma uniform_omega (m rho delta Ω : ℝ) (hm : 0 < m) (hρ0 : 0 ≤ rho) (hρ1 : rho < 1)
    (hδ : 0 < delta) (hΩ : 0 < Ω) (ι : ℕ) :
    (uniform m rho delta Ω hm hρ0 hρ1 hδ hΩ).omega ι = Ω := rfl

/-! ### Correlation weights, scales, and correlation matrix -/

section Parameters

variable (ch : NakagamiChannel)

/-- The correlation amplitude $\rho^{\iota + \delta}$ for zero-based round index `ι`. -/
def rhoPow (ι : ℕ) : ℝ := ch.rho ^ ((ι : ℝ) + ch.delta)

/-- Definitional equality for `NakagamiChannel.rhoPow`. -/
lemma rhoPow_def (ι : ℕ) : ch.rhoPow ι = ch.rho ^ ((ι : ℝ) + ch.delta) := rfl

/-- The squared correlation parameter $\rho^{2(\iota + \delta)}$ for zero-based round `ι`. -/
def rhoSq (ι : ℕ) : ℝ := ch.rho ^ (2 * ((ι : ℝ) + ch.delta))

/-- Definitional equality for `NakagamiChannel.rhoSq`. -/
lemma rhoSq_def (ι : ℕ) : ch.rhoSq ι = ch.rho ^ (2 * ((ι : ℝ) + ch.delta)) := rfl

/-- The squared correlation parameter equals the square of `rhoPow`. -/
lemma rhoSq_eq_sq (ι : ℕ) : ch.rhoSq ι = ch.rhoPow ι ^ 2 := by
  rw [rhoSq_def, rhoPow_def, ← Real.rpow_natCast, ← Real.rpow_mul ch.rho_nonneg, mul_comm]
  norm_num

/-- Nonnegativity of `rhoPow`. -/
lemma rhoPow_nonneg (ι : ℕ) : 0 ≤ ch.rhoPow ι :=
  Real.rpow_nonneg ch.rho_nonneg _

/-- Strict upper bound `rhoPow ι < 1`. -/
lemma rhoPow_lt_one (ι : ℕ) : ch.rhoPow ι < 1 := by
  have hexp : 0 < (ι : ℝ) + ch.delta := by positivity [ch.delta_pos]
  rcases ch.rho_nonneg.eq_or_lt with h0 | hpos
  · rw [rhoPow_def, ← h0, Real.zero_rpow hexp.ne']
    exact zero_lt_one
  · exact Real.rpow_lt_one ch.rho_nonneg ch.rho_lt_one hexp

/-- Nonnegativity of `rhoSq`. -/
lemma rhoSq_nonneg (ι : ℕ) : 0 ≤ ch.rhoSq ι := by
  rw [rhoSq_eq_sq]
  exact sq_nonneg _

/-- Strict upper bound `rhoSq ι < 1`. -/
lemma rhoSq_lt_one (ι : ℕ) : ch.rhoSq ι < 1 := by
  rw [rhoSq_eq_sq]
  exact sq_lt_one_iff_abs_lt_one _ |>.mpr
    (abs_lt.mpr ⟨by linarith [ch.rhoPow_nonneg ι], ch.rhoPow_lt_one ι⟩)

/-- Positivity of $1 - \rho^{2(\iota + \delta)}$. -/
lemma one_sub_rhoSq_pos (ι : ℕ) : 0 < 1 - ch.rhoSq ι :=
  sub_pos.mpr (ch.rhoSq_lt_one ι)

/-- Nonzero property of $1 - \rho^{2(\iota + \delta)}$. -/
lemma one_sub_rhoSq_ne_zero (ι : ℕ) : 1 - ch.rhoSq ι ≠ 0 :=
  (ch.one_sub_rhoSq_pos ι).ne'

/-- Correlation weight
$\omega_\iota = \frac{\rho^{2(\iota + \delta)}}{1 - \rho^{2(\iota + \delta)}}$
for zero-based round `ι`. -/
def omegaWeight (ι : ℕ) : ℝ := ch.rhoSq ι / (1 - ch.rhoSq ι)

/-- Definitional equality for `NakagamiChannel.omegaWeight`. -/
lemma omegaWeight_def (ι : ℕ) :
    ch.omegaWeight ι = ch.rhoSq ι / (1 - ch.rhoSq ι) := rfl

/-- Nonnegativity of `omegaWeight`. -/
lemma omegaWeight_nonneg (ι : ℕ) : 0 ≤ ch.omegaWeight ι :=
  div_nonneg (ch.rhoSq_nonneg ι) (ch.one_sub_rhoSq_pos ι).le

/-- Identity $1 + \omega_\iota = (1 - \rho^{2(\iota + \delta)})^{-1}$. -/
lemma one_add_omegaWeight (ι : ℕ) :
    1 + ch.omegaWeight ι = (1 - ch.rhoSq ι)⁻¹ := by
  rw [omegaWeight_def]
  field_simp [ch.one_sub_rhoSq_ne_zero ι]
  ring

/-- Conditional chi scale parameter $\sqrt{\Omega_\iota (1 - \rho^{2(\iota + \delta)}) / (2m)}$. -/
def condScale (ι : ℕ) : ℝ :=
  Real.sqrt (ch.omega ι * (1 - ch.rhoSq ι) / (2 * ch.m))

/-- Definitional equality for `NakagamiChannel.condScale`. -/
lemma condScale_def (ι : ℕ) :
    ch.condScale ι = Real.sqrt (ch.omega ι * (1 - ch.rhoSq ι) / (2 * ch.m)) := rfl

/-- Positivity of `condScale`. -/
lemma condScale_pos (ι : ℕ) : 0 < ch.condScale ι := by
  rw [condScale_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (ch.omega_pos ι) (ch.one_sub_rhoSq_pos ι))
    (mul_pos zero_lt_two ch.m_pos))

/-- Square of `condScale`. -/
lemma sq_condScale (ι : ℕ) :
    ch.condScale ι ^ 2 = ch.omega ι * (1 - ch.rhoSq ι) / (2 * ch.m) := by
  rw [condScale_def]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (ch.omega_pos ι).le (ch.one_sub_rhoSq_pos ι).le)
    (mul_pos zero_lt_two ch.m_pos).le)

/-- Determinant of the $l \times l$ exponential correlation matrix ${\bf E}$:
$\det({\bf E}) = (1 + \sum_\iota \omega_\iota) \prod_\iota (1 - \rho^{2(\iota + \delta)})$. -/
def corrDet (l : ℕ) : ℝ :=
  (1 + ∑ ι : Fin l, ch.omegaWeight ι) * ∏ ι : Fin l, (1 - ch.rhoSq ι)

/-- Definitional equality for `NakagamiChannel.corrDet`. -/
lemma corrDet_def (l : ℕ) :
    ch.corrDet l = (1 + ∑ ι : Fin l, ch.omegaWeight ι) * ∏ ι : Fin l, (1 - ch.rhoSq ι) := rfl

/-- Positivity of `corrDet`. -/
lemma corrDet_pos (l : ℕ) : 0 < ch.corrDet l := by
  rw [corrDet_def]
  refine mul_pos ?_ (Finset.prod_pos fun ι _ ↦ ch.one_sub_rhoSq_pos ι)
  have hsum : 0 ≤ ∑ ι : Fin l, ch.omegaWeight ι :=
    Finset.sum_nonneg fun ι _ ↦ ch.omegaWeight_nonneg ι
  linarith

/-- At $l = 0$, `corrDet 0 = 1`. -/
@[simp]
lemma corrDet_zero : ch.corrDet 0 = 1 := by
  simp [corrDet_def]

/-- At $l = 1$, `corrDet 1 = 1`. -/
@[simp]
lemma corrDet_one : ch.corrDet 1 = 1 := by
  simp only [corrDet_def, Fin.sum_univ_one, Fin.prod_univ_one, Fin.val_zero]
  rw [one_add_omegaWeight, inv_mul_cancel₀ (ch.one_sub_rhoSq_ne_zero 0)]

/-- Correlation factor $\ell(l, \rho) = \det({\bf E})^{-m}$. -/
def corrFactor (l : ℕ) : ℝ := ch.corrDet l ^ (-ch.m)

/-- Definitional equality for `NakagamiChannel.corrFactor`. -/
lemma corrFactor_def (l : ℕ) : ch.corrFactor l = ch.corrDet l ^ (-ch.m) := rfl

/-- Positivity of `corrFactor`. -/
lemma corrFactor_pos (l : ℕ) : 0 < ch.corrFactor l := by
  rw [corrFactor_def]
  exact Real.rpow_pos_of_pos (ch.corrDet_pos l) _

/-- At $l = 0$, `corrFactor 0 = 1`. -/
@[simp]
lemma corrFactor_zero : ch.corrFactor 0 = 1 := by
  simp [corrFactor_def]

/-- At $l = 1$, `corrFactor 1 = 1`. -/
@[simp]
lemma corrFactor_one : ch.corrFactor 1 = 1 := by
  simp [corrFactor_def]

/-- The $l \times l$ exponential correlation matrix ${\bf E}$ with diagonal entries $1$ and
off-diagonal entries $\rho^{2\delta + i + j}$ ($0$-based indices $i \ne j$). -/
def corrMatrix (l : ℕ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ch.rho ^ (2 * ch.delta + (i : ℝ) + (j : ℝ))

/-- Entrywise evaluation of `NakagamiChannel.corrMatrix`. -/
@[simp]
lemma corrMatrix_apply (l : ℕ) (i j : Fin l) :
    ch.corrMatrix l i j = if i = j then 1 else ch.rho ^ (2 * ch.delta + (i : ℝ) + (j : ℝ)) :=
  rfl

/-- Rank-one decomposition ${\bf E} = \mathrm{diag}(1 - \rho^{2(\delta + i)}) + u u^T$ where
$u_i = \rho^{\delta + i}$. -/
lemma corrMatrix_eq_diagonal_add_vecMulVec (l : ℕ) :
    ch.corrMatrix l =
      Matrix.diagonal (fun i : Fin l ↦ 1 - ch.rhoSq i) +
        Matrix.vecMulVec (fun i : Fin l ↦ ch.rhoPow i) (fun j : Fin l ↦ ch.rhoPow j) := by
  ext i j
  simp only [corrMatrix_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, ← sq, ← ch.rhoSq_eq_sq]
    ring
  · rw [ite_eq_right hij, ite_eq_right hij, zero_add, rhoPow_def, rhoPow_def]
    rcases ch.rho_nonneg.eq_or_lt with h0 | hpos
    · have hi : 0 < (i : ℝ) + ch.delta := by positivity [ch.delta_pos]
      have hj : 0 < (j : ℝ) + ch.delta := by positivity [ch.delta_pos]
      have hij' : 0 < 2 * ch.delta + (i : ℝ) + (j : ℝ) := by positivity [ch.delta_pos]
      rw [← h0, Real.zero_rpow hi.ne', Real.zero_rpow hj.ne', Real.zero_rpow hij'.ne', mul_zero]
    · rw [← Real.rpow_add hpos]
      congr 1
      ring

/-- The correlation matrix ${\bf E}$ is symmetric (`IsHermitian`). -/
lemma isHermitian_corrMatrix (l : ℕ) : (ch.corrMatrix l).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, corrMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]
    congr 1
    ring

/-- The correlation matrix ${\bf E}$ is positive definite (`PosDef`). -/
lemma posDef_corrMatrix (l : ℕ) : (ch.corrMatrix l).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (ch.isHermitian_corrMatrix l) fun x hx ↦ ?_
  rw [ch.corrMatrix_eq_diagonal_add_vecMulVec l, Matrix.add_mulVec, dotProduct_add]
  have hdiag : 0 < star x ⬝ᵥ (Matrix.diagonal fun i : Fin l ↦ 1 - ch.rhoSq i) *ᵥ x := by
    simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · calc 0 ≤ (1 - ch.rhoSq i) * (x i * x i) :=
          mul_nonneg (ch.one_sub_rhoSq_pos i).le (mul_self_nonneg (x i))
        _ = x i * ((1 - ch.rhoSq i) * x i) := by ring
    · have hsq : 0 < x i₀ * x i₀ := mul_self_pos.mpr hi₀
      nlinarith [ch.one_sub_rhoSq_pos i₀]
  have hrank : 0 ≤ star x ⬝ᵥ
      Matrix.vecMulVec (fun i : Fin l ↦ ch.rhoPow i) (fun j : Fin l ↦ ch.rhoPow j) *ᵥ x := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, star_trivial]
    have hsum : (∑ i : Fin l, x i * ∑ j : Fin l, ch.rhoPow i * ch.rhoPow j * x j) =
        (∑ i : Fin l, ch.rhoPow i * x i) ^ 2 := by
      calc (∑ i : Fin l, x i * ∑ j : Fin l, ch.rhoPow i * ch.rhoPow j * x j)
          = ∑ i : Fin l, ∑ j : Fin l, (ch.rhoPow i * x i) * (ch.rhoPow j * x j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : Fin l, ch.rhoPow i * x i) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum]
    exact sq_nonneg _
  linarith

/-- Determinant of the exponential correlation matrix ${\bf E}$:
$\det({\bf E}) = \text{corrDet}\ l$. -/
lemma det_corrMatrix (l : ℕ) : (ch.corrMatrix l).det = ch.corrDet l := by
  rw [ch.corrMatrix_eq_diagonal_add_vecMulVec l]
  let d : Fin l → ℝ := fun i ↦ 1 - ch.rhoSq i
  let u : Fin l → ℝ := fun i ↦ ch.rhoPow i
  let w : Fin l → ℝ := fun i ↦ (d i)⁻¹ * u i
  have hfac : Matrix.diagonal d + Matrix.vecMulVec u u =
      Matrix.diagonal d * (1 + Matrix.replicateCol Unit w * Matrix.replicateRow Unit u) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.one_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, w]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hd : d i ≠ 0 := ch.one_sub_rhoSq_ne_zero i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp
    · simp only [hij, ↓reduceIte]
      field_simp
      ring
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hdot : 1 + u ⬝ᵥ w = 1 + ∑ i : Fin l, ch.omegaWeight i := by
    congr 1
    simp only [dotProduct, w, u, d]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [omegaWeight_def, ch.rhoSq_eq_sq i]
    ring
  rw [hdot, corrDet_def, mul_comm]

/-- Relation $\det({\bf E})^{-m} = \ell(l, \rho)$. -/
lemma det_corrMatrix_rpow_neg_m (l : ℕ) :
    (ch.corrMatrix l).det ^ (-ch.m) = ch.corrFactor l := by
  rw [ch.det_corrMatrix l, corrFactor_def]

end Parameters

/-! ### Joint multivariate Nakagami-m distribution and joint PDF -/

section JointDistribution

variable (ch : NakagamiChannel)

/-- Conditional noncentrality parameter $\sqrt{2 \omega_\iota \max(t, 0)}$ for round `ι` given the
common Gamma mixing variable `t`. -/
def condNoncentrality (ι : ℕ) (t : ℝ) : ℝ≥0 :=
  ⟨Real.sqrt (2 * ch.omegaWeight ι * t), Real.sqrt_nonneg _⟩

@[simp]
lemma coe_condNoncentrality (ι : ℕ) (t : ℝ) :
    ((ch.condNoncentrality ι t : ℝ≥0) : ℝ) = Real.sqrt (2 * ch.omegaWeight ι * t) := rfl

lemma sq_condNoncentrality (ι : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((ch.condNoncentrality ι t : ℝ≥0) : ℝ) ^ 2 = 2 * ch.omegaWeight ι * t := by
  rw [coe_condNoncentrality]
  exact Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two (ch.omegaWeight_nonneg ι)) ht)

/-- Conditional distribution of channel amplitude $|h_\iota|$ given $T = t$: a noncentral chi law
with $2m$ degrees of freedom, noncentrality $\sqrt{2 \omega_\iota t}$, and scale
`ch.condScale ι`. -/
def condFactorMeasure (ι : ℕ) (t : ℝ) : Measure ℝ :=
  TauCeti.Probability.noncentralChiMeasure (2 * ch.m)
    (ch.condNoncentrality ι t) (ch.condScale ι)

/-- Definitional equality for `NakagamiChannel.condFactorMeasure`. -/
lemma condFactorMeasure_def (ι : ℕ) (t : ℝ) :
    ch.condFactorMeasure ι t =
      TauCeti.Probability.noncentralChiMeasure (2 * ch.m)
        (ch.condNoncentrality ι t) (ch.condScale ι) := rfl

/-- Every conditional factor measure `condFactorMeasure ι t` is a probability measure. -/
instance instIsProbabilityMeasureCondFactor (ι : ℕ) (t : ℝ) :
    IsProbabilityMeasure (ch.condFactorMeasure ι t) :=
  TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure
    (mul_pos zero_lt_two ch.m_pos).le (ch.condScale_pos ι)

/-- Bundled `ProbabilityMeasure` for `condFactorMeasure ι t`. -/
def condFactorProbMeasure (ι : ℕ) (t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨ch.condFactorMeasure ι t, ch.instIsProbabilityMeasureCondFactor ι t⟩

@[simp]
lemma coe_condFactorProbMeasure (ι : ℕ) (t : ℝ) :
    (ch.condFactorProbMeasure ι t : Measure ℝ) = ch.condFactorMeasure ι t := rfl

@[fun_prop]
lemma measurable_condNoncentrality (ι : ℕ) :
    Measurable (ch.condNoncentrality ι) := by
  refine Measurable.subtype_mk ?_
  fun_prop

@[fun_prop]
lemma measurable_condFactorProbMeasure (ι : ℕ) :
    Measurable (ch.condFactorProbMeasure ι) := by
  refine Measurable.subtype_mk ?_
  change Measurable (fun t ↦ ch.condFactorMeasure ι t)
  have h : (fun t ↦ ch.condFactorMeasure ι t) =
      (fun p : ℝ × ℝ≥0 × ℝ ↦ TauCeti.Probability.noncentralChiMeasure p.1 p.2.1 p.2.2) ∘
        fun t ↦ (2 * ch.m, ch.condNoncentrality ι t, ch.condScale ι) := rfl
  rw [h]
  exact TauCeti.Probability.measurable_noncentralChiMeasure.comp
    (measurable_const.prodMk ((ch.measurable_condNoncentrality ι).prodMk measurable_const))

/-- Joint probability law of the channel amplitudes $|{\bf h}_l| = [|h_1|, \dots, |h_l|]$ over
$l$ HARQ rounds, constructed as a `gammaMeasure ch.m 1` mixture of independent noncentral chi
laws. -/
def jointMeasure (l : ℕ) : Measure (Fin l → ℝ) :=
  (gammaMeasure ch.m 1).bind fun t ↦
    (ProbabilityMeasure.pi fun ι : Fin l ↦ ch.condFactorProbMeasure ι t).toMeasure

/-- Definitional equality for `NakagamiChannel.jointMeasure`. -/
lemma jointMeasure_def (l : ℕ) :
    ch.jointMeasure l =
      (gammaMeasure ch.m 1).bind fun t ↦
        (ProbabilityMeasure.pi fun ι : Fin l ↦ ch.condFactorProbMeasure ι t).toMeasure := rfl

/-- The joint distribution `jointMeasure l` is a probability measure for all $l \ge 0$. -/
instance instIsProbabilityMeasureJointMeasure (l : ℕ) :
    IsProbabilityMeasure (ch.jointMeasure l) := by
  have _ : IsProbabilityMeasure (gammaMeasure ch.m 1) :=
    isProbabilityMeasure_gammaMeasure ch.m_pos zero_lt_one
  refine isProbabilityMeasure_bind ?_ (ae_of_all _ fun _ ↦ inferInstance)
  exact (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
    (fun ι : Fin l ↦ ch.condFactorProbMeasure ι)
    (fun ι ↦ ch.measurable_condFactorProbMeasure ι)).aemeasurable

/-- Every coordinate amplitude $|h_\iota|$ is almost surely strictly positive under
`jointMeasure l`. -/
lemma ae_pos_jointMeasure (l : ℕ) :
    ∀ᵐ z ∂ch.jointMeasure l, ∀ ι : Fin l, 0 < z ι := by
  rw [ae_all_iff]
  intro ι
  set T : Set ℝ := {x | ¬ 0 < x}
  have hT : MeasurableSet T := (measurableSet_lt measurable_const measurable_id).compl
  set S : Set (Fin l → ℝ) := {z | ¬ 0 < z ι}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const (measurable_pi_apply ι)).compl
  rw [ae_iff]
  change (ch.jointMeasure l) S = 0
  rw [jointMeasure, Measure.bind_apply hS
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
      (fun j : Fin l ↦ ch.condFactorProbMeasure j)
      (fun j ↦ ch.measurable_condFactorProbMeasure j)).aemeasurable]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [ProbabilityMeasure.toMeasure_pi]
  change (Measure.pi fun j : Fin l ↦ ch.condFactorMeasure j t) ((Function.eval ι) ⁻¹' T) = 0
  rw [← Measure.map_apply (measurable_pi_apply ι) hT]
  have hmap : (Measure.pi fun j : Fin l ↦ ch.condFactorMeasure j t).map (Function.eval ι) =
      ch.condFactorMeasure ι t :=
    (measurePreserving_eval (fun j : Fin l ↦ ch.condFactorMeasure j t) ι).map_eq
  rw [hmap, ← ae_iff]
  exact TauCeti.Probability.ae_pos_noncentralChiMeasure
    (mul_pos zero_lt_two ch.m_pos) (ch.condNoncentrality ι t) (ch.condScale ι)

/-- Prefix marginal consistency: projecting `jointMeasure l` onto the first $k \le l$ rounds
recovers `jointMeasure k`. -/
lemma map_castLE_jointMeasure {k l : ℕ} (hkl : k ≤ l) :
    (ch.jointMeasure l).map (fun z (i : Fin k) ↦ z (Fin.castLE hkl i)) = ch.jointMeasure k := by
  have hproj : Measurable (fun (z : Fin l → ℝ) (i : Fin k) ↦ z (Fin.castLE hkl i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hkl i)
  have hkern : Measurable (fun t ↦
      (ProbabilityMeasure.pi fun ι : Fin l ↦ ch.condFactorProbMeasure ι t).toMeasure) :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
      (fun ι : Fin l ↦ ch.condFactorProbMeasure ι)
      (fun ι ↦ ch.measurable_condFactorProbMeasure ι)
  rw [jointMeasure, Measure.map_bind hkern.aemeasurable hproj.aemeasurable, jointMeasure]
  congr 1
  funext t
  rw [ProbabilityMeasure.toMeasure_pi, ProbabilityMeasure.toMeasure_pi]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : (fun (z : Fin l → ℝ) (i : Fin k) ↦ z (Fin.castLE hkl i)) ⁻¹'
      (Set.univ.pi s) = Set.univ.pi (fun j : Fin l ↦
        if h : (j : ℕ) < k then s ⟨j, h⟩ else Set.univ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hz j
      split_ifs with hj
      · exact hz ⟨j, hj⟩
      · trivial
    · intro hz i
      have hi := hz (Fin.castLE hkl i)
      simp only [Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta] at hi
      exact hi
  have hs' : ∀ j : Fin l, MeasurableSet
      (if h : (j : ℕ) < k then s ⟨j, h⟩ else Set.univ) := fun j ↦ by
    split_ifs with hj
    · exact hs ⟨j, hj⟩
    · exact MeasurableSet.univ
  rw [Measure.map_apply hproj (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  change (∏ j : Fin l, (ch.condFactorMeasure j t)
      (if h : (j : ℕ) < k then s ⟨j, h⟩ else Set.univ)) =
      ∏ i : Fin k, (ch.condFactorMeasure (Fin.castLE hkl i) t) (s i)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin l ↦ (j : ℕ) < k)]
  have htail : (∏ j ∈ Finset.univ.filter (fun j : Fin l ↦ ¬ (j : ℕ) < k),
      (ch.condFactorMeasure j t) (if h : (j : ℕ) < k then s ⟨j, h⟩ else Set.univ)) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [dite_eq_right (Finset.mem_filter.mp hj).2]
    exact measure_univ
  rw [htail, mul_one]
  refine (Finset.prod_bij (fun (i : Fin k) _ ↦ Fin.castLE hkl i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun a₁ _ a₂ _ h ↦ Fin.castLE_injective hkl h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    (fun i _ ↦ ?_)).symm
  simp only [Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]

/-- Joint probability density function $f_{|{\bf h}_l|}(z_1, \dots, z_l)$ of the time-correlated
Nakagami-$m$ amplitudes (Eq. (2)), defined on $(0, \infty)^l$ and extended by $0$
outside the positive orthant. -/
def jointPDFReal (l : ℕ) (z : Fin l → ℝ) : ℝ :=
  if ∀ ι : Fin l, 0 < z ι then
    ∫ t in Set.Ioi (0 : ℝ),
      (t ^ (ch.m - 1) / Real.Gamma ch.m * Real.exp (-t)) *
      ∏ ι : Fin l,
        (2 * z ι ^ (2 * ch.m - 1) /
          (Real.Gamma ch.m * (ch.omega ι * (1 - ch.rhoSq ι) / ch.m) ^ ch.m) *
          Real.exp (-(ch.m * z ι ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)))) *
          Real.exp (-(ch.omegaWeight ι * t)) *
          (Real.Gamma ch.m * (Complex.regularizedHGFun 0 {(ch.m : ℂ)}
            ((((ch.m * z ι ^ 2 * ch.rhoSq ι * t /
              (ch.omega ι * (1 - ch.rhoSq ι) ^ 2)) : ℝ) : ℂ))).re))
  else 0

/-- Outside the open positive orthant, `jointPDFReal` vanishes. -/
@[simp]
lemma jointPDFReal_of_not_pos (l : ℕ) {z : Fin l → ℝ} (hz : ¬ ∀ ι : Fin l, 0 < z ι) :
    ch.jointPDFReal l z = 0 := by
  rw [jointPDFReal, ite_eq_right hz]

/-- On the open positive orthant, `jointPDFReal` is the integral formula Eq. (2). -/
lemma jointPDFReal_of_pos (l : ℕ) {z : Fin l → ℝ} (hz : ∀ ι : Fin l, 0 < z ι) :
    ch.jointPDFReal l z =
      ∫ t in Set.Ioi (0 : ℝ),
        (t ^ (ch.m - 1) / Real.Gamma ch.m * Real.exp (-t)) *
        ∏ ι : Fin l,
          (2 * z ι ^ (2 * ch.m - 1) /
            (Real.Gamma ch.m * (ch.omega ι * (1 - ch.rhoSq ι) / ch.m) ^ ch.m) *
            Real.exp (-(ch.m * z ι ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)))) *
            Real.exp (-(ch.omegaWeight ι * t)) *
            (Real.Gamma ch.m * (Complex.regularizedHGFun 0 {(ch.m : ℂ)}
              ((((ch.m * z ι ^ 2 * ch.rhoSq ι * t /
                (ch.omega ι * (1 - ch.rhoSq ι) ^ 2)) : ℝ) : ℂ))).re)) := by
  rw [jointPDFReal, ite_eq_left hz]

/-- Pointwise identification between the conditional noncentral chi density factor and the
$\iota$-th factor of Eq. (2) for $t > 0$ and $z_\iota > 0$. -/
private lemma noncentralChiPDFReal_factor_eq (ι : ℕ) {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    TauCeti.Probability.noncentralChiPDFReal (2 * ch.m)
        (ch.condNoncentrality ι t) (ch.condScale ι) z =
      2 * z ^ (2 * ch.m - 1) /
        (Real.Gamma ch.m * (ch.omega ι * (1 - ch.rhoSq ι) / ch.m) ^ ch.m) *
        Real.exp (-(ch.m * z ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)))) *
        Real.exp (-(ch.omegaWeight ι * t)) *
        (Real.Gamma ch.m * (Complex.regularizedHGFun 0 {(ch.m : ℂ)}
          ((((ch.m * z ^ 2 * ch.rhoSq ι * t /
            (ch.omega ι * (1 - ch.rhoSq ι) ^ 2)) : ℝ) : ℂ))).re) := by
  have hm2 : 0 ≤ 2 * ch.m := (mul_pos zero_lt_two ch.m_pos).le
  have hs : 0 < ch.condScale ι := ch.condScale_pos ι
  have hzs : 0 < (z / ch.condScale ι) ^ 2 := sq_pos_of_pos (div_pos hz hs)
  rw [TauCeti.Probability.noncentralChiPDFReal_of_pos hs hz,
    TauCeti.Probability.noncentralChiSquaredPDFReal_of_pos hm2 hzs]
  have hseries :
      (∑' n : ℕ,
        (poissonMeasure ((ch.condNoncentrality ι t) ^ 2 / 2)).real {n} *
          TauCeti.Probability.chiSquaredPDFReal (2 * ch.m + 2 * n) ((z / ch.condScale ι) ^ 2)) =
      (Real.exp (-(((ch.condNoncentrality ι t : ℝ≥0) : ℝ) ^ 2) / 2) *
        Real.exp (-((z / ch.condScale ι) ^ 2) / 2) *
        ((z / ch.condScale ι) ^ 2) ^ (ch.m - 1) / 2 ^ ch.m) *
      (Complex.regularizedHGFun 0 {(ch.m : ℂ)}
        (((((ch.condNoncentrality ι t : ℝ≥0) : ℝ) ^ 2 *
          (z / ch.condScale ι) ^ 2 / 4 : ℝ) : ℂ))).re := by
    have hterm : ∀ n : ℕ,
        (poissonMeasure ((ch.condNoncentrality ι t) ^ 2 / 2)).real {n} *
          TauCeti.Probability.chiSquaredPDFReal (2 * ch.m + 2 * n) ((z / ch.condScale ι) ^ 2) =
        (Real.exp (-(((ch.condNoncentrality ι t : ℝ≥0) : ℝ) ^ 2) / 2) *
          Real.exp (-((z / ch.condScale ι) ^ 2) / 2) *
          ((z / ch.condScale ι) ^ 2) ^ (ch.m - 1) / 2 ^ ch.m) *
        (((((ch.condNoncentrality ι t : ℝ≥0) : ℝ) ^ 2 *
          (z / ch.condScale ι) ^ 2 / 4) ^ n) / ((n.factorial : ℝ) * Real.Gamma (ch.m + n))) := by
      intro n
      rw [poissonMeasure_real_singleton,
        TauCeti.Probability.chiSquaredPDFReal_of_nonneg hzs.le]
      push_cast
      have he1 : (2 * ch.m + 2 * (n : ℝ)) / 2 = ch.m + n := by ring
      have he2 : (ch.m + (n : ℝ)) - 1 = (ch.m - 1) + n := by ring
      rw [he1, he2, Real.rpow_add hzs, Real.rpow_add zero_lt_two,
        Real.rpow_natCast, Real.rpow_natCast]
      have hfour : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      simp only [mul_pow, hfour, div_eq_mul_inv, mul_inv_rev, inv_pow]
      ring_nf
    simp_rw [hterm, tsum_mul_left]
    congr 1
    exact (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re ch.m
      (((ch.condNoncentrality ι t : ℝ≥0) : ℝ) ^ 2 * (z / ch.condScale ι) ^ 2 / 4)).tsum_eq
  rw [hseries, ch.sq_condNoncentrality ι ht.le]
  set A := ch.omega ι * (1 - ch.rhoSq ι) / ch.m
  have hA : 0 < A := div_pos (mul_pos (ch.omega_pos ι) (ch.one_sub_rhoSq_pos ι)) ch.m_pos
  have hs2 : ch.condScale ι ^ 2 = A / 2 := by
    rw [ch.sq_condScale ι]
    simp only [A]
    ring
  have harg : (2 * ch.omegaWeight ι * t) * (z / ch.condScale ι) ^ 2 / 4 =
      ch.m * z ^ 2 * ch.rhoSq ι * t / (ch.omega ι * (1 - ch.rhoSq ι) ^ 2) := by
    rw [div_pow, hs2, omegaWeight_def]
    have h1 : 1 - ch.rhoSq ι ≠ 0 := ch.one_sub_rhoSq_ne_zero ι
    have h2 : ch.omega ι ≠ 0 := (ch.omega_pos ι).ne'
    have h3 : ch.m ≠ 0 := ch.m_pos.ne'
    simp only [A]
    field_simp
    ring
  have hexp1 : -(2 * ch.omegaWeight ι * t) / 2 = -(ch.omegaWeight ι * t) := by ring
  have hexp2 : -((z / ch.condScale ι) ^ 2) / 2 =
      -(ch.m * z ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι))) := by
    rw [div_pow, hs2]
    simp only [A]
    field_simp [ch.m_pos.ne', (ch.omega_pos ι).ne', ch.one_sub_rhoSq_ne_zero ι]
  have hpow : 2 * z / ch.condScale ι ^ 2 * ((z / ch.condScale ι) ^ 2) ^ (ch.m - 1) / 2 ^ ch.m =
      2 * z ^ (2 * ch.m - 1) / A ^ ch.m := by
    have hzs_eq : (z / ch.condScale ι) ^ 2 = z ^ 2 / (A / 2) := by rw [div_pow, hs2]
    rw [hs2, hzs_eq, Real.div_rpow (sq_nonneg z) (div_pos hA zero_lt_two).le,
      ← Real.rpow_natCast z 2, ← Real.rpow_mul hz.le,
      Real.div_rpow hA.le zero_lt_two.le]
    have hG : (2 : ℝ) ^ (ch.m - 1) = 2 ^ ch.m / 2 := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
    have hAz : A ^ (ch.m - 1) = A ^ ch.m / A := by
      rw [Real.rpow_sub hA, Real.rpow_one]
    have hzpow : z ^ (((2 : ℕ) : ℝ) * (ch.m - 1)) = z ^ (2 * ch.m - 1) / z := by
      have hex : ((2 : ℕ) : ℝ) * (ch.m - 1) = (2 * ch.m - 1) - 1 := by norm_num; ring
      rw [hex, Real.rpow_sub hz, Real.rpow_one]
    rw [hG, hAz, hzpow]
    have h2m : (2 : ℝ) ^ ch.m ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two ch.m).ne'
    have hAm : A ^ ch.m ≠ 0 := (Real.rpow_pos_of_pos hA ch.m).ne'
    field_simp [hz.ne', hA.ne', h2m, hAm]
  rw [harg, hexp1, hexp2]
  have hGm : Real.Gamma ch.m ≠ 0 := (Real.Gamma_pos_of_pos ch.m_pos).ne'
  set hg := (Complex.regularizedHGFun 0 {(ch.m : ℂ)}
    (((ch.m * z ^ 2 * ch.rhoSq ι * t / (ch.omega ι * (1 - ch.rhoSq ι) ^ 2) : ℝ) : ℂ))).re
  calc 2 * z / ch.condScale ι ^ 2 *
        (Real.exp (-(ch.omegaWeight ι * t)) *
          Real.exp (-(ch.m * z ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)))) *
          ((z / ch.condScale ι) ^ 2) ^ (ch.m - 1) / 2 ^ ch.m * hg)
      = (2 * z / ch.condScale ι ^ 2 * ((z / ch.condScale ι) ^ 2) ^ (ch.m - 1) / 2 ^ ch.m) *
          Real.exp (-(ch.m * z ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)))) *
          Real.exp (-(ch.omegaWeight ι * t)) * hg := by ring
    _ = (2 * z ^ (2 * ch.m - 1) / A ^ ch.m) *
          Real.exp (-(ch.m * z ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)))) *
          Real.exp (-(ch.omegaWeight ι * t)) * hg := by rw [hpow]
    _ = 2 * z ^ (2 * ch.m - 1) / (Real.Gamma ch.m * A ^ ch.m) *
          Real.exp (-(ch.m * z ^ 2 / (ch.omega ι * (1 - ch.rhoSq ι)))) *
          Real.exp (-(ch.omegaWeight ι * t)) * (Real.Gamma ch.m * hg) := by
        field_simp [hGm]

/-- Uniform bound in `t ≥ 0` on the conditional noncentral chi density factor for fixed `z > 0`. -/
private lemma noncentralChiPDFReal_factor_le (ι : ℕ) {z : ℝ} (hz : 0 < z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      TauCeti.Probability.noncentralChiPDFReal (2 * ch.m)
        (ch.condNoncentrality ι t) (ch.condScale ι) z ≤ C := by
  have hm2 : 0 ≤ 2 * ch.m := (mul_pos zero_lt_two ch.m_pos).le
  have hs : 0 < ch.condScale ι := ch.condScale_pos ι
  set u := (z / ch.condScale ι) ^ 2
  have hu : 0 < u := sq_pos_of_pos (div_pos hz hs)
  have hpow_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (u / 2) ^ n / Real.Gamma (ch.m + n) ≤ B := by
    obtain ⟨N, hN⟩ := exists_nat_gt (u / 2)
    have hstep : ∀ k : ℕ, (u / 2) ^ (N + k) / Real.Gamma (ch.m + (N + k)) ≤
        (u / 2) ^ N / Real.Gamma (ch.m + N) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hGpos : 0 < Real.Gamma (ch.m + ((N : ℝ) + (k : ℝ))) :=
          Real.Gamma_pos_of_pos (by positivity [ch.m_pos])
        have haddNat : N + (k + 1) = (N + k) + 1 := by ring
        have hcast : (ch.m + ((N : ℝ) + ((k + 1 : ℕ) : ℝ))) =
            (ch.m + ((N : ℝ) + (k : ℝ))) + 1 := by
          push_cast; ring
        rw [haddNat, pow_succ, hcast, Real.Gamma_add_one (by positivity [ch.m_pos])]
        have hpos1 : (0 : ℝ) < ch.m + ((N : ℝ) + (k : ℝ)) := by positivity [ch.m_pos]
        have hfrac : (u / 2) / (ch.m + ((N : ℝ) + (k : ℝ))) ≤ 1 := by
          rw [div_le_one hpos1]
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith [ch.m_pos]
        have hmul_eq : (u / 2) ^ (N + k) * (u / 2) /
              ((ch.m + ((N : ℝ) + (k : ℝ))) * Real.Gamma (ch.m + ((N : ℝ) + (k : ℝ)))) =
            ((u / 2) ^ (N + k) / Real.Gamma (ch.m + ((N : ℝ) + (k : ℝ)))) *
              ((u / 2) / (ch.m + ((N : ℝ) + (k : ℝ)))) := by
          field_simp [hGpos.ne', hpos1.ne']
        rw [hmul_eq]
        calc ((u / 2) ^ (N + k) / Real.Gamma (ch.m + ((N : ℝ) + (k : ℝ)))) *
              ((u / 2) / (ch.m + ((N : ℝ) + (k : ℝ))))
            ≤ ((u / 2) ^ (N + k) / Real.Gamma (ch.m + ((N : ℝ) + (k : ℝ)))) * 1 :=
              mul_le_mul_of_nonneg_left hfrac (div_nonneg (pow_nonneg (by positivity) _) hGpos.le)
          _ ≤ (u / 2) ^ N / Real.Gamma (ch.m + N) := by simpa using ih
    let s : Finset ℕ := Finset.range (N + 1)
    let f : ℕ → ℝ := fun n ↦ (u / 2) ^ n / Real.Gamma (ch.m + n)
    refine ⟨s.sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ f, ?_, fun n ↦ ?_⟩
    · have hf0 : 0 ≤ f 0 := by
        simp only [f, pow_zero, CharP.cast_eq_zero, add_zero]
        exact div_nonneg zero_le_one (Real.Gamma_pos_of_pos ch.m_pos).le
      exact hf0.trans (Finset.le_sup' f (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
    · rcases le_or_gt n N with hn | hn
      · exact Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
        have h1 : (u / 2) ^ (N + k + 1) / Real.Gamma (ch.m + ((N + k + 1 : ℕ) : ℝ)) =
            (u / 2) ^ (N + (1 + k)) / Real.Gamma (ch.m + ((N : ℝ) + ((1 + k : ℕ) : ℝ))) := by
          push_cast
          ring_nf
        rw [h1]
        exact (hstep (1 + k)).trans
          (Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_self N)))
  obtain ⟨B, hB0, hB⟩ := hpow_le
  set pre := 2 * z / ch.condScale ι ^ 2 * (Real.exp (-u / 2) * u ^ (ch.m - 1) / 2 ^ ch.m)
  refine ⟨pre * B, mul_nonneg (by positivity) hB0, fun t _ ↦ ?_⟩
  rw [TauCeti.Probability.noncentralChiPDFReal_of_pos hs hz,
    TauCeti.Probability.noncentralChiSquaredPDFReal_of_pos hm2 hu]
  set lam := (ch.condNoncentrality ι t) ^ 2 / 2
  have hterm_le : ∀ n : ℕ,
      (poissonMeasure lam).real {n} *
        TauCeti.Probability.chiSquaredPDFReal (2 * ch.m + 2 * n) u ≤
      (Real.exp (-u / 2) * u ^ (ch.m - 1) / 2 ^ ch.m * B) *
        (poissonMeasure lam).real {n} := by
    intro n
    set p : ℝ := (poissonMeasure lam).real {n}
    have hp0 : 0 ≤ p := measureReal_nonneg
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hu.le]
    have he1 : (2 * ch.m + 2 * (n : ℝ)) / 2 = ch.m + n := by ring
    rw [he1, Real.rpow_sub hu, Real.rpow_one, Real.rpow_add hu, Real.rpow_add zero_lt_two,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_sub hu, Real.rpow_one]
    have hfac :
        p * (u ^ ch.m * u ^ n / u * Real.exp (-u / 2) /
          (2 ^ ch.m * 2 ^ n * Real.Gamma (ch.m + n))) =
        (Real.exp (-u / 2) * (u ^ ch.m / u) / 2 ^ ch.m *
          ((u / 2) ^ n / Real.Gamma (ch.m + n))) * p := by
      rw [div_pow]
      ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB n) (by positivity)) hp0
  have hhas : HasSum (fun n : ℕ ↦ (poissonMeasure lam).real {n}) 1 := by
    simpa [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure lam
  have htsum_eq :
      (∑' n : ℕ, (Real.exp (-u / 2) * u ^ (ch.m - 1) / 2 ^ ch.m * B) *
        (poissonMeasure lam).real {n}) =
      Real.exp (-u / 2) * u ^ (ch.m - 1) / 2 ^ ch.m * B := by
    rw [tsum_mul_left, hhas.tsum_eq, mul_one]
  have htsum : (∑' n : ℕ, (poissonMeasure lam).real {n} *
      TauCeti.Probability.chiSquaredPDFReal (2 * ch.m + 2 * n) u) ≤
      Real.exp (-u / 2) * u ^ (ch.m - 1) / 2 ^ ch.m * B := by
    rw [← htsum_eq]
    exact Summable.tsum_le_tsum hterm_le
      (TauCeti.Probability.summable_poisson_mul_chiSquaredPDFReal _ _ hu)
      (hhas.summable.mul_left _)
  calc 2 * z / ch.condScale ι ^ 2 *
        ∑' n : ℕ, (poissonMeasure lam).real {n} *
          TauCeti.Probability.chiSquaredPDFReal (2 * ch.m + 2 * n) u
      ≤ 2 * z / ch.condScale ι ^ 2 *
        (Real.exp (-u / 2) * u ^ (ch.m - 1) / 2 ^ ch.m * B) :=
        mul_le_mul_of_nonneg_left htsum (by positivity)
    _ = pre * B := by
        simp only [pre]
        ring

/-- Joint measurability of `noncentralChiPDFReal (2 * ch.m) (ch.condNoncentrality ι t)
(ch.condScale ι) z` in `(t, z)`. -/
private lemma measurable_condFactorPDFReal (ι : ℕ) :
    Measurable fun p : ℝ × ℝ ↦
      TauCeti.Probability.noncentralChiPDFReal (2 * ch.m)
        (ch.condNoncentrality ι p.1) (ch.condScale ι) p.2 := by
  have hs : 0 < ch.condScale ι := ch.condScale_pos ι
  have h_eq :
      (fun p : ℝ × ℝ ↦
        TauCeti.Probability.noncentralChiPDFReal (2 * ch.m)
          (ch.condNoncentrality ι p.1) (ch.condScale ι) p.2) =
      fun p : ℝ × ℝ ↦
        if 0 < p.2 then
          2 * p.2 / ch.condScale ι ^ 2 *
            ∑' n : ℕ,
              (poissonMeasure ((ch.condNoncentrality ι p.1) ^ 2 / 2)).real {n} *
                TauCeti.Probability.chiSquaredPDFReal (2 * ch.m + 2 * n)
                  ((p.2 / ch.condScale ι) ^ 2)
        else 0 := by
    ext ⟨t, z⟩
    by_cases hz : 0 < z
    · rw [ite_eq_left hz, TauCeti.Probability.noncentralChiPDFReal_of_pos hs hz,
        TauCeti.Probability.noncentralChiSquaredPDFReal_of_pos
          (mul_pos zero_lt_two ch.m_pos).le (sq_pos_of_pos (div_pos hz hs))]
    · rw [ite_eq_right hz, TauCeti.Probability.noncentralChiPDFReal_of_nonpos (not_lt.mp hz)]
  rw [h_eq]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  refine Measurable.mul (by fun_prop) (Measurable.tsum fun n ↦ Measurable.mul ?_ ?_)
  · have hpois : Measurable fun t : ℝ ↦
        (poissonMeasure ((ch.condNoncentrality ι t) ^ 2 / 2)) {n} :=
      (Measure.measurable_coe (measurableSet_singleton n)).comp
        (TauCeti.Probability.measurable_poissonMeasure.comp
          (((ch.measurable_condNoncentrality ι).pow_const 2).div_const 2))
    exact (ENNReal.measurable_toReal.comp hpois).comp measurable_fst
  · exact (TauCeti.Probability.measurable_chiSquaredPDFReal (2 * ch.m + 2 * n)).comp
      ((measurable_snd.div_const (ch.condScale ι)).pow_const 2)

/-- Nonnegativity of `jointPDFReal`. -/
lemma jointPDFReal_nonneg (l : ℕ) (z : Fin l → ℝ) : 0 ≤ ch.jointPDFReal l z := by
  by_cases hz : ∀ ι : Fin l, 0 < z ι
  · rw [ch.jointPDFReal_of_pos l hz]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg ?_ (Finset.prod_nonneg ?_)
    · exact mul_nonneg (div_nonneg (Real.rpow_nonneg ht.le _)
        (Real.Gamma_pos_of_pos ch.m_pos).le) (Real.exp_pos _).le
    · intro ι _
      rw [← ch.noncentralChiPDFReal_factor_eq ι ht (hz ι)]
      exact TauCeti.Probability.noncentralChiPDFReal_nonneg _ _ _ _
  · rw [ch.jointPDFReal_of_not_pos l hz]

/-- Measurability of `jointPDFReal l`. -/
@[fun_prop]
lemma measurable_jointPDFReal (l : ℕ) : Measurable (ch.jointPDFReal l) := by
  have hS : MeasurableSet {z : Fin l → ℝ | ∀ ι : Fin l, 0 < z ι} := by
    have heq : {z : Fin l → ℝ | ∀ ι : Fin l, 0 < z ι} =
        ⋂ ι : Fin l, {z : Fin l → ℝ | 0 < z ι} := by
      ext z; simp
    rw [heq]
    exact MeasurableSet.iInter fun ι ↦ measurableSet_lt measurable_const (measurable_pi_apply ι)
  have heq : ch.jointPDFReal l = fun z ↦
      if ∀ ι : Fin l, 0 < z ι then
        ∫ t in Set.Ioi (0 : ℝ),
          gammaPDFReal ch.m 1 t *
            ∏ ι : Fin l, TauCeti.Probability.noncentralChiPDFReal (2 * ch.m)
              (ch.condNoncentrality ι t) (ch.condScale ι) (z ι)
      else 0 := by
    ext z
    by_cases hz : ∀ ι : Fin l, 0 < z ι
    · rw [ch.jointPDFReal_of_pos l hz, ite_eq_left hz]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hgam : gammaPDFReal ch.m 1 t = t ^ (ch.m - 1) / Real.Gamma ch.m * Real.exp (-t) := by
        rw [gammaPDFReal, ite_eq_left ht.le, Real.one_rpow, one_mul]
        ring
      rw [hgam]
      congr 1
      exact Finset.prod_congr rfl fun (j : Fin l) _ ↦
        (ch.noncentralChiPDFReal_factor_eq j ht (hz j)).symm
    · rw [ch.jointPDFReal_of_not_pos l hz, ite_eq_right hz]
  rw [heq]
  refine Measurable.ite hS ?_ measurable_const
  have hint_meas : Measurable fun p : (Fin l → ℝ) × ℝ ↦
      gammaPDFReal ch.m 1 p.2 *
        ∏ ι : Fin l, TauCeti.Probability.noncentralChiPDFReal (2 * ch.m)
          (ch.condNoncentrality ι p.2) (ch.condScale ι) (p.1 ι) := by
    refine Measurable.mul ((measurable_gammaPDFReal ch.m 1).comp measurable_snd) ?_
    refine Finset.measurable_prod Finset.univ fun ι _ ↦ ?_
    exact (ch.measurable_condFactorPDFReal ι).comp
      (measurable_snd.prodMk ((measurable_pi_apply ι).comp measurable_fst))
  exact hint_meas.stronglyMeasurable.integral_prod_right'.measurable

/-- Extended nonnegative joint PDF `ENNReal.ofReal ∘ ch.jointPDFReal l`. -/
def jointPDF (l : ℕ) (z : Fin l → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ch.jointPDFReal l z)

@[fun_prop]
lemma measurable_jointPDF (l : ℕ) : Measurable (ch.jointPDF l) :=
  (ch.measurable_jointPDFReal l).ennreal_ofReal

/-- Identification of `jointMeasure l` with Lebesgue measure weighted by `jointPDF l`
(Eq. (2)). -/
lemma jointMeasure_eq_withDensity (l : ℕ) :
    ch.jointMeasure l = volume.withDensity (ch.jointPDF l) := by
  let g : ℝ → (Fin l → ℝ) → ℝ≥0∞ := fun t z ↦
    ∏ ι : Fin l, TauCeti.Probability.noncentralChiPDF (2 * ch.m)
      (ch.condNoncentrality ι t) (ch.condScale ι) (z ι)
  have hg_meas : Measurable (Function.uncurry g) := by
    refine Finset.measurable_prod Finset.univ fun ι _ ↦ ?_
    have h_eq :
        (fun p : ℝ × (Fin l → ℝ) ↦
          TauCeti.Probability.noncentralChiPDF (2 * ch.m)
            (ch.condNoncentrality ι p.1) (ch.condScale ι) (p.2 ι)) =
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (TauCeti.Probability.noncentralChiPDFReal (2 * ch.m)
          (ch.condNoncentrality ι p.1) (ch.condScale ι) p.2)) ∘
          fun p : ℝ × (Fin l → ℝ) ↦ (p.1, p.2 ι) := by
      ext p
      exact TauCeti.Probability.noncentralChiPDF_eq_ofReal _ _ _ _
    rw [h_eq]
    exact (ch.measurable_condFactorPDFReal ι).ennreal_ofReal.comp
      (measurable_fst.prodMk ((measurable_pi_apply ι).comp measurable_snd))
  have hpi_dens : ∀ t : ℝ,
      (ProbabilityMeasure.pi fun ι : Fin l ↦ ch.condFactorProbMeasure ι t).toMeasure =
        (volume : Measure (Fin l → ℝ)).withDensity (g t) := by
    intro t
    rw [ProbabilityMeasure.toMeasure_pi, volume_pi]
    change (Measure.pi fun ι : Fin l ↦ ch.condFactorMeasure ι t) =
      (Measure.pi fun _ : Fin l ↦ (volume : Measure ℝ)).withDensity (g t)
    have hfac : ∀ ι : Fin l, ch.condFactorMeasure ι t =
        (volume : Measure ℝ).withDensity fun x ↦
          TauCeti.Probability.noncentralChiPDF (2 * ch.m)
            (ch.condNoncentrality ι t) (ch.condScale ι) x := fun ι ↦
      TauCeti.Probability.noncentralChiMeasure_eq_withDensity
        (mul_pos zero_lt_two ch.m_pos) (ch.condScale_pos ι)
    have hsig : ∀ ι : Fin l, SigmaFinite ((volume : Measure ℝ).withDensity fun x ↦
        TauCeti.Probability.noncentralChiPDF (2 * ch.m)
          (ch.condNoncentrality ι t) (ch.condScale ι) x) := fun ι ↦ by
      rw [← hfac ι]
      infer_instance
    simp_rw [hfac]
    exact TauCeti.pi_withDensity (fun _ ↦ (volume : Measure ℝ)) fun ι ↦
      TauCeti.Probability.measurable_noncentralChiPDF _ _ _
  ext S hS
  rw [withDensity_apply _ hS, jointMeasure, Measure.bind_apply hS
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
      (fun ι : Fin l ↦ ch.condFactorProbMeasure ι)
      (fun ι ↦ ch.measurable_condFactorProbMeasure ι)).aemeasurable]
  simp_rw [hpi_dens, withDensity_apply _ hS]
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi]
  have hgam_meas : Measurable (gammaPDF ch.m 1) :=
    TauCeti.Probability.measurable_gammaPDF ch.m 1
  have hinner_meas : Measurable fun t : ℝ ↦ ∫⁻ z in S, g t z ∂volume := by
    have heq : (fun t : ℝ ↦ ∫⁻ z in S, g t z ∂volume) =
        fun t : ℝ ↦ ∫⁻ z, (Set.univ ×ˢ S).indicator (Function.uncurry g) (t, z) ∂volume := by
      funext t
      rw [← lintegral_indicator hS (g t)]
      congr 1
      ext z
      by_cases hz : z ∈ S <;> simp [hz]
    rw [heq]
    exact Measurable.lintegral_prod_right' (hg_meas.indicator (MeasurableSet.univ.prod hS))
  rw [lintegral_withDensity_eq_lintegral_mul _ hgam_meas hinner_meas]
  have hmul_in :
      (∫⁻ t in Set.Ioi (0 : ℝ), (gammaPDF ch.m 1 * fun t ↦ ∫⁻ z in S, g t z ∂volume) t ∂volume) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ z in S, g t z * gammaPDF ch.m 1 t ∂volume ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [mul_comm]
    exact (lintegral_mul_const (gammaPDF ch.m 1 t) (f := g t)
      (hg_meas.comp measurable_prodMk_left)).symm
  rw [hmul_in]
  have hswap :
      (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ z in S,
        g t z * gammaPDF ch.m 1 t ∂volume ∂volume) =
      ∫⁻ z in S, ∫⁻ t in Set.Ioi (0 : ℝ),
        g t z * gammaPDF ch.m 1 t ∂volume ∂volume := by
    refine lintegral_lintegral_swap ?_
    exact (hg_meas.mul (hgam_meas.comp measurable_fst)).aemeasurable
  rw [hswap]
  refine (lintegral_congr fun z ↦ ?_).symm
  by_cases hz : ∀ ι : Fin l, 0 < z ι
  · choose C hC0 hC using fun ι : Fin l ↦ ch.noncentralChiPDFReal_factor_le ι (hz ι)
    let hfun : ℝ → ℝ := fun t ↦ gammaPDFReal ch.m 1 t *
      ∏ ι : Fin l, TauCeti.Probability.noncentralChiPDFReal (2 * ch.m)
        (ch.condNoncentrality ι t) (ch.condScale ι) (z ι)
    have hh_meas : Measurable hfun := by
      refine (measurable_gammaPDFReal ch.m 1).mul ?_
      refine Finset.measurable_prod Finset.univ fun ι _ ↦ ?_
      exact (ch.measurable_condFactorPDFReal ι).comp (measurable_id.prodMk measurable_const)
    have hh_int : IntegrableOn hfun (Set.Ioi 0) := by
      have hdom : IntegrableOn (fun t ↦ (∏ ι : Fin l, C ι) * gammaPDFReal ch.m 1 t) (Set.Ioi 0) :=
        (TauCeti.Probability.integrable_gammaPDFReal ch.m_pos zero_lt_one).integrableOn.const_mul _
      refine hdom.mono' hh_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hnonneg : 0 ≤ hfun t := mul_nonneg (gammaPDFReal_nonneg ch.m_pos zero_lt_one t)
        (Finset.prod_nonneg fun ι _ ↦ TauCeti.Probability.noncentralChiPDFReal_nonneg _ _ _ _)
      rw [Real.norm_of_nonneg hnonneg, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (gammaPDFReal_nonneg ch.m_pos zero_lt_one t)
      exact Finset.prod_le_prod₀
        (fun ι _ ↦ TauCeti.Probability.noncentralChiPDFReal_nonneg _ _ _ _)
        fun ι _ ↦ hC ι t ht.le
    have hpdf_eq : ch.jointPDFReal l z = ∫ t in Set.Ioi (0 : ℝ), hfun t := by
      rw [ch.jointPDFReal_of_pos l hz]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [hfun]
      have hgam : gammaPDFReal ch.m 1 t = t ^ (ch.m - 1) / Real.Gamma ch.m * Real.exp (-t) := by
        rw [gammaPDFReal, ite_eq_left ht.le, Real.one_rpow, one_mul]
        ring
      rw [hgam]
      congr 1
      exact Finset.prod_congr rfl fun (j : Fin l) _ ↦
        (ch.noncentralChiPDFReal_factor_eq j ht (hz j)).symm
    rw [jointPDF, hpdf_eq, ofReal_integral_eq_lintegral_ofReal hh_int
      (ae_restrict_of_ae (ae_of_all _ fun t ↦ mul_nonneg
        (gammaPDFReal_nonneg ch.m_pos zero_lt_one t)
        (Finset.prod_nonneg fun ι _ ↦
          TauCeti.Probability.noncentralChiPDFReal_nonneg _ _ _ _)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [hfun, g, gammaPDF, TauCeti.Probability.noncentralChiPDF_eq_ofReal]
    rw [ENNReal.ofReal_mul (gammaPDFReal_nonneg ch.m_pos zero_lt_one t),
      ENNReal.ofReal_prod_of_nonneg fun ι _ ↦
        TauCeti.Probability.noncentralChiPDFReal_nonneg _ _ _ _, mul_comm]
  · push Not at hz
    obtain ⟨ι₀, hι₀⟩ := hz
    have hpdf0 : ch.jointPDF l z = 0 := by
      rw [jointPDF, ch.jointPDFReal_of_not_pos l (not_forall.mpr ⟨ι₀, not_lt.mpr hι₀⟩),
        ENNReal.ofReal_zero]
    have hg0 : ∀ t : ℝ, g t z = 0 := fun t ↦ by
      refine Finset.prod_eq_zero (Finset.mem_univ ι₀) ?_
      rw [TauCeti.Probability.noncentralChiPDF_eq_ofReal,
        TauCeti.Probability.noncentralChiPDFReal_of_nonpos hι₀, ENNReal.ofReal_zero]
    simp [hpdf0, hg0]

/-- Characteristic function of the squared channel amplitude $|h_\iota|^2$ under `jointMeasure l`
equals that of `gammaMeasure ch.m (ch.m / ch.omega ι)`. -/
lemma charFun_sq_eval_jointMeasure (l : ℕ) (ι : Fin l) (u : ℝ) :
    charFun ((ch.jointMeasure l).map (fun z ↦ z ι ^ 2)) u =
      charFun (gammaMeasure ch.m (ch.m / ch.omega ι)) u := by
  have hsq_meas : Measurable (fun z : Fin l → ℝ ↦ z ι ^ 2) := (measurable_pi_apply ι).pow_const 2
  have hkern : Measurable (fun t ↦
      (ProbabilityMeasure.pi fun j : Fin l ↦ ch.condFactorProbMeasure j t).toMeasure) :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
      (fun j : Fin l ↦ ch.condFactorProbMeasure j)
      (fun j ↦ ch.measurable_condFactorProbMeasure j)
  have hsub_meas : Measurable (fun t ↦ (ch.condFactorMeasure ι t).map (fun x ↦ x ^ 2)) := by
    have h1 : Measurable (fun t ↦ ch.condFactorMeasure ι t) :=
      measurable_subtype_coe.comp (ch.measurable_condFactorProbMeasure ι)
    exact (Measure.measurable_map _ (by fun_prop)).comp h1
  have hmap_bind :
      (ch.jointMeasure l).map (fun z ↦ z ι ^ 2) =
        (gammaMeasure ch.m 1).bind fun t ↦ (ch.condFactorMeasure ι t).map (fun x ↦ x ^ 2) := by
    rw [jointMeasure, Measure.map_bind hkern.aemeasurable hsq_meas.aemeasurable]
    congr 1
    funext t
    rw [ProbabilityMeasure.toMeasure_pi]
    change Measure.map ((fun x : ℝ ↦ x ^ 2) ∘ fun z : Fin l → ℝ ↦ z ι)
      (Measure.pi fun j : Fin l ↦ ch.condFactorMeasure j t) =
      Measure.map (fun x ↦ x ^ 2) (ch.condFactorMeasure ι t)
    rw [← Measure.map_map (g := fun x : ℝ ↦ x ^ 2) (f := fun z : Fin l → ℝ ↦ z ι)
        (continuous_pow 2).measurable (measurable_pi_apply ι),
      (measurePreserving_eval (fun j : Fin l ↦ ch.condFactorMeasure j t) ι).map_eq]
  have _ : IsProbabilityMeasure (gammaMeasure ch.m 1) :=
    isProbabilityMeasure_gammaMeasure ch.m_pos zero_lt_one
  have _ : IsFiniteMeasure
      ((gammaMeasure ch.m 1).bind fun t ↦ (ch.condFactorMeasure ι t).map (fun x ↦ x ^ 2)) := by
    rw [← hmap_bind]
    infer_instance
  rw [hmap_bind, Measure.charFun_bind (gammaMeasure ch.m 1) hsub_meas.aemeasurable u]
  set w : ℝ := 2 * ch.condScale ι ^ 2 * u
  let z₀ : ℂ := (ch.omegaWeight ι : ℂ) * (Complex.I * w) / (1 - Complex.I * w)
  have hre_den : (1 - Complex.I * (w : ℂ)).re = 1 := by simp
  have hden_ne : (1 - Complex.I * (w : ℂ)) ≠ 0 := Complex.ne_zero_of_re_pos (by simp [hre_den])
  have hcond_cf : ∀ᵐ t ∂gammaMeasure ch.m 1,
      charFun ((ch.condFactorMeasure ι t).map (fun x ↦ x ^ 2)) u =
        (1 - Complex.I * w) ^ (-(ch.m : ℂ)) * Complex.exp (z₀ * t) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure ch.m 1] with t (ht : 0 < t)
    rw [condFactorMeasure, TauCeti.Probability.noncentralChiMeasure_map_sq (ch.condScale_pos ι),
      charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    have hcf := TauCeti.Probability.charFun_noncentralChiSquaredMeasure
      (mul_pos zero_lt_two ch.m_pos).le ((ch.condNoncentrality ι t) ^ 2) (ch.condScale ι ^ 2 * u)
    rw [charFun_apply_real] at hcf
    have hint_eq :
        (∫ x : ℝ, Complex.exp (↑u * ↑(ch.condScale ι ^ 2 * x) * Complex.I)
          ∂TauCeti.Probability.noncentralChiSquaredMeasure (2 * ch.m)
            (ch.condNoncentrality ι t ^ 2)) =
        ∫ x : ℝ, Complex.exp (↑(ch.condScale ι ^ 2 * u) * ↑x * Complex.I)
          ∂TauCeti.Probability.noncentralChiSquaredMeasure (2 * ch.m)
            (ch.condNoncentrality ι t ^ 2) := by
      congr 1
      ext x
      congr 1
      push_cast
      ring
    rw [hint_eq, hcf]
    have hbase : (1 - 2 * Complex.I * ↑(ch.condScale ι ^ 2 * u)) = 1 - Complex.I * ↑w := by
      simp only [w]
      push_cast
      ring
    have hexp : (-(↑(2 * ch.m) : ℂ) / 2) = -(ch.m : ℂ) := by
      push_cast
      ring
    have harg_eq :
        (↑↑(ch.condNoncentrality ι t ^ 2) * Complex.I * ↑(ch.condScale ι ^ 2 * u) /
          (1 - Complex.I * ↑w)) = z₀ * ↑t := by
      rw [NNReal.coe_pow, ch.sq_condNoncentrality ι ht.le]
      simp only [z₀, w]
      push_cast
      ring
    rw [hbase, hexp, harg_eq]
  rw [integral_congr_ae hcond_cf, integral_const_mul]
  have hz₀_re : z₀.re < 1 := by
    have h1w : (1 + Complex.I * (w : ℂ)) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    have hdiv : z₀ = ((ch.omegaWeight ι : ℂ) * (Complex.I * w) * (1 + Complex.I * w)) /
        ((1 + w ^ 2 : ℝ) : ℂ) := by
      have hconj : (1 - Complex.I * (w : ℂ)) * (1 + Complex.I * w) = ((1 + w ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring_nf
        simp
      rw [← hconj]
      simp only [z₀]
      field_simp [hden_ne, h1w]
    rw [hdiv, Complex.div_ofReal_re]
    have hnum : ((ch.omegaWeight ι : ℂ) * (Complex.I * w) * (1 + Complex.I * w)).re =
        -(ch.omegaWeight ι * w ^ 2) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
      ring
    rw [hnum]
    have hnonpos : -(ch.omegaWeight ι * w ^ 2) / (1 + w ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (ch.omegaWeight_nonneg ι)
        (sq_nonneg w))) (by positivity)
    linarith
  have hmgf := TauCeti.Probability.complexMGF_id_gammaMeasure ch.m_pos zero_lt_one hz₀_re
  simp only [ProbabilityTheory.complexMGF, id_eq] at hmgf
  have hmgf' : (∫ t : ℝ, Complex.exp (z₀ * t) ∂gammaMeasure ch.m 1) = (1 - z₀) ^ (-(ch.m : ℂ)) := by
    simpa [mul_comm] using hmgf
  rw [hmgf']
  have hb_re : 0 < (1 - z₀).re := by simp; linarith [hz₀_re]
  have hb_ne : (1 - z₀) ≠ 0 := Complex.ne_zero_of_re_pos hb_re
  have ha_arg : |(1 - Complex.I * (w : ℂ)).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [hre_den]))
  have hb_arg : |(1 - z₀).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb_re)
  have hab_mem : (1 - Complex.I * (w : ℂ)).arg + (1 - z₀).arg ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [(abs_lt.mp ha_arg).1, (abs_lt.mp hb_arg).1],
     by linarith [(abs_lt.mp ha_arg).2, (abs_lt.mp hb_arg).2]⟩
  have hcpow_mul :
      (1 - Complex.I * (w : ℂ)) ^ (-(ch.m : ℂ)) * (1 - z₀) ^ (-(ch.m : ℂ)) =
        ((1 - Complex.I * (w : ℂ)) * (1 - z₀)) ^ (-(ch.m : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hden_ne, Complex.cpow_def_of_ne_zero hb_ne,
      Complex.cpow_def_of_ne_zero (mul_ne_zero hden_ne hb_ne), ← Complex.exp_add,
      Complex.log_mul hden_ne hb_ne hab_mem]
    congr 1
    ring
  rw [hcpow_mul]
  have hprod : (1 - Complex.I * (w : ℂ)) * (1 - z₀) =
      1 - Complex.I * u / ((ch.m / ch.omega ι : ℝ) : ℂ) := by
    have h1z : 1 - z₀ = (1 - Complex.I * w * (1 + ch.omegaWeight ι)) / (1 - Complex.I * w) := by
      simp only [z₀]
      field_simp [hden_ne]
      ring
    have h1w_eq : (1 + (ch.omegaWeight ι : ℂ)) = (((1 - ch.rhoSq ι)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast ch.one_add_omegaWeight ι
    rw [h1z, mul_div_cancel₀ _ hden_ne, h1w_eq]
    have hw_eq : w * (1 - ch.rhoSq ι)⁻¹ = u / (ch.m / ch.omega ι) := by
      simp only [w, ch.sq_condScale ι]
      field_simp [ch.m_pos.ne', (ch.omega_pos ι).ne', ch.one_sub_rhoSq_ne_zero ι]
    rw [mul_assoc, ← Complex.ofReal_mul, hw_eq, Complex.ofReal_div, mul_div_assoc']
  rw [hprod, ← TauCeti.Probability.charFun_gammaMeasure ch.m_pos
    (div_pos ch.m_pos (ch.omega_pos ι)) u]

/-- Each squared channel amplitude $|h_\iota|^2$ follows `gammaMeasure ch.m (ch.m / ch.omega ι)`. -/
lemma map_sq_eval_jointMeasure (l : ℕ) (ι : Fin l) :
    (ch.jointMeasure l).map (fun z ↦ z ι ^ 2) = gammaMeasure ch.m (ch.m / ch.omega ι) := by
  have _ : IsProbabilityMeasure (gammaMeasure ch.m (ch.m / ch.omega ι)) :=
    isProbabilityMeasure_gammaMeasure ch.m_pos (div_pos ch.m_pos (ch.omega_pos ι))
  exact Measure.ext_of_charFun (funext (ch.charFun_sq_eval_jointMeasure l ι))

/-- Each coordinate channel amplitude $|h_\iota|$ follows the Nakagami-$(m, \Omega_\iota)$ law. -/
lemma map_eval_jointMeasure (l : ℕ) (ι : Fin l) :
    (ch.jointMeasure l).map (fun z ↦ z ι) =
      TauCeti.Probability.nakagamiMeasure ch.m (ch.omega ι) := by
  rw [TauCeti.Probability.nakagamiMeasure_of_pos ch.m_pos (ch.omega_pos ι),
    ← ch.map_sq_eval_jointMeasure l ι,
    Measure.map_map continuous_sqrt.measurable ((measurable_pi_apply ι).pow_const 2)]
  refine (Measure.map_congr ?_).symm
  filter_upwards [ch.ae_pos_jointMeasure l] with z hz
  exact Real.sqrt_sq (hz ι).le

/-- The second moment of $|h_\iota|$ under `jointMeasure l` is
$\Omega_\iota = \mathbb{E}\{|h_\iota|^2\}$. -/
lemma integral_sq_eval_jointMeasure (l : ℕ) (ι : Fin l) :
    ∫ z, z ι ^ 2 ∂ch.jointMeasure l = ch.omega ι := by
  have hmap : (ch.jointMeasure l).map (fun z ↦ z ι) =
      TauCeti.Probability.nakagamiMeasure ch.m (ch.omega ι) :=
    ch.map_eval_jointMeasure l ι
  have heval : Measurable (fun z : Fin l → ℝ ↦ z ι) := measurable_pi_apply ι
  have heq : ∫ z, z ι ^ 2 ∂ch.jointMeasure l =
      ∫ x, x ^ 2 ∂((ch.jointMeasure l).map (fun z ↦ z ι)) :=
    (integral_map heval.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable).symm
  rw [heq, hmap, TauCeti.Probability.integral_sq_nakagamiMeasure ch.m_pos (ch.omega_pos ι)]

end JointDistribution

end NakagamiChannel

end Papers.arxiv_2209_14768

end
