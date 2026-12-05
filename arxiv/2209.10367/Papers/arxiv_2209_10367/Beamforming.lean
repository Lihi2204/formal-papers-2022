module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Guo, Dinh-Thuy Phan-Huy, Tommy
   Svensson, "Electromagnetic Field Exposure Avoidance thanks to Non-Intended User Equipment and
   RIS", arXiv:2209.10367 (v1), https://arxiv.org/abs/2209.10367. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2209_10367.SystemModel

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.CompleteLattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Joint Active and Passive Beamforming for RIS-Assisted Links

Formalizes the active maximum-ratio transmission (MRT) precoder, dominant right eigenvector
characterization of the channel Gram matrix, passive RIS phase alignment, alternating optimization
(AO) iteration and convergence (`alg_1`), DFT codebook-based joint beamforming (`alg_2`), the 2D
Kronecker DFT codebook, and the multipath mmWave channel model from Section III-A (lines 201–246)
and Section IV (lines 313–328) of Hao Guo, Dinh-Thuy Phan-Huy, and Tommy Svensson,
*Electromagnetic Field Exposure Avoidance thanks to Non-Intended User Equipment and RIS*
(`arXiv:2209.10367v1`).

## Main declarations

- `Papers.arxiv_2209_10367.mrtPrecoder`, `Papers.arxiv_2209_10367.channelGramMatrix`:
  unit-norm MRT precoder $\mathbf{w}_{\mathrm{MRT}}(\mathbf{h}) = \mathbf{h}^{H}/\|\mathbf{h}\|$,
  optimality `linkGain_le_mrtPrecoder`, and dominant right eigenvector characterization
  `channelGramMatrix_mulVec_mrtPrecoder`, `channelGramMatrix_mulVec_eq_zero_of_amp_zero`, and
  `channelGramMatrix_quadForm_eq_linkGain`.
- `Papers.arxiv_2209_10367.optimalRisPhase`: constructive-alignment RIS phase shifts
  $\phi_n^* = (-\angle(\mathbf{h}_{\mathrm{RI}}(n)\mathbf{h}_{\mathrm{w}}(n))) \bmod 2\pi$,
  with global optimality `risGain_le_optimalRisPhase` and counterexamples
  `paper_risPhase_suboptimal_counterexample` and `paper_risPhase_suboptimal_channel_counterexample`.
- `Papers.arxiv_2209_10367.aoIter`: alternating optimization sequence (`alg_1`), with phase
  feasibility `aoIter_phase_mem_Icc`, monotonicity from $k = 0$ (`aoIter_gain_mono_of_norm_le_one`)
  and for $k \ge 1$ (`aoIter_gain_mono`), uniform upper bound `aoIter_gain_le`, and convergence
  `tendsto_aoIter_gain`.
- `Papers.arxiv_2209_10367.dftBestIndex`, `Papers.arxiv_2209_10367.dftPrecoder`,
  `Papers.arxiv_2209_10367.alg2_joint_optimal`, `Papers.arxiv_2209_10367.dftMatrix1D`,
  `Papers.arxiv_2209_10367.kroneckerDftMatrix`, and `Papers.arxiv_2209_10367.mmWaveChannel`:
  DFT codebook joint beamforming (`alg_2`), orthogonal 2D Kronecker DFT codebook matrices
  (`dftMatrix1D_mul_conjTranspose`, `kroneckerDftMatrix_mul_conjTranspose`), and multipath mmWave
  steering channel model.

## Source correspondence

- `main.tex`, Section III-A (`Joint Beam Optimization for the BS
  and RIS`, lines 201–246), Algorithm 1 (`alg_1`, lines 208–223), Algorithm 2 (`alg_2`,
  lines 229–245), and Section IV (lines 313–328).

## Formalization Notes

See `README.md#formalization-notes` Section 1, `paper_risPhase_suboptimal_counterexample`, and
`paper_risPhase_suboptimal_channel_counterexample` for the phase-conjugation sign discrepancy in
`alg_1` Step 3 (`main.tex:205, 215`). Also note the typographical omission of the imaginary unit $j$
in the 2D Kronecker DFT exponent (`main.tex:323, 326`), corrected in `dftMatrix1D` and
`kroneckerDftEntry`.
-/

public section

namespace Papers.arxiv_2209_10367

open Complex Real
open Matrix
open scoped Matrix

section MRT

variable {N_T : ℕ}

private noncomputable def conjVec (h : EuclideanSpace ℂ (Fin N_T)) : EuclideanSpace ℂ (Fin N_T) :=
  (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin N_T)).symm fun k ↦ star (h.ofLp k)

private lemma conjVec_apply (h : EuclideanSpace ℂ (Fin N_T)) (k : Fin N_T) :
    (conjVec h).ofLp k = star (h.ofLp k) := by simp [conjVec]

private lemma norm_conjVec (h : EuclideanSpace ℂ (Fin N_T)) : ‖conjVec h‖ = ‖h‖ := by
  have hsq : ‖conjVec h‖ ^ 2 = ‖h‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, conjVec_apply]
  nlinarith [norm_nonneg (conjVec h), norm_nonneg h]

private lemma inner_conjVec (h w : EuclideanSpace ℂ (Fin N_T)) :
    inner ℂ (conjVec h) w = channelBeamAmplitude h w := by
  simp [PiLp.inner_apply, conjVec_apply, channelBeamAmplitude_def, mul_comm]

/-- Maximum-ratio transmission (MRT) active precoder
$\mathbf{w}_{\mathrm{MRT}}(\mathbf{h}) = \mathbf{h}^{H}/\|\mathbf{h}\|$ (`main.tex:203, 239`). -/
noncomputable def mrtPrecoder (h : EuclideanSpace ℂ (Fin N_T)) : EuclideanSpace ℂ (Fin N_T) :=
  ((‖h‖ : ℂ)⁻¹) • conjVec h

lemma mrtPrecoder_def (h : EuclideanSpace ℂ (Fin N_T)) :
    mrtPrecoder h =
      ((‖h‖ : ℂ)⁻¹) •
        (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin N_T)).symm (fun k ↦ star (h.ofLp k)) := by
  rw [mrtPrecoder, conjVec]

@[simp]
lemma mrtPrecoder_apply (h : EuclideanSpace ℂ (Fin N_T)) (k : Fin N_T) :
    (mrtPrecoder h).ofLp k = ((‖h‖ : ℂ)⁻¹) * star (h.ofLp k) := by simp [mrtPrecoder, conjVec_apply]

/-- For any nonzero channel vector $\mathbf{h} \neq 0$, the MRT precoder has unit Euclidean
norm $\|\mathbf{w}_{\mathrm{MRT}}(\mathbf{h})\| = 1$. -/
lemma norm_mrtPrecoder {h : EuclideanSpace ℂ (Fin N_T)} (hh : h ≠ 0) :
    ‖mrtPrecoder h‖ = 1 := by
  rw [mrtPrecoder, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h),
    norm_conjVec, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]

/-- The MRT precoder achieves directional channel power gain
$|\mathbf{h}\mathbf{w}_{\mathrm{MRT}}(\mathbf{h})|^2 = \|\mathbf{h}\|^2$ for all
$\mathbf{h} \in \mathbb{C}^{N_{\mathrm{T}}}$ (including $\mathbf{h} = 0$, where both sides are
$0$). -/
theorem linkGain_mrtPrecoder (h : EuclideanSpace ℂ (Fin N_T)) :
    linkGain h (mrtPrecoder h) = ‖h‖ ^ 2 := by
  by_cases hh : h = 0
  · simp [hh, linkGain_def, channelBeamAmplitude_def]
  have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have hnormsq : (∑ k : Fin N_T, h.ofLp k * star (h.ofLp k)) = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
      ← EuclideanSpace.norm_sq_eq]
  have hamp : channelBeamAmplitude h (mrtPrecoder h) = (‖h‖ : ℂ) := by
    rw [channelBeamAmplitude_def]
    simp_rw [mrtPrecoder_apply, ← mul_assoc, mul_comm (h.ofLp _) ((‖h‖ : ℂ)⁻¹), mul_assoc,
      ← Finset.mul_sum, hnormsq, Complex.ofReal_pow, sq, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm), one_mul]
  rw [linkGain_def, hamp, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h)]

/-- Cauchy–Schwarz upper bound on directional link gain:
$|\mathbf{h}\mathbf{w}|^2 \le \|\mathbf{h}\|^2 \|\mathbf{w}\|^2$. -/
theorem linkGain_le_norm_sq (h w : EuclideanSpace ℂ (Fin N_T)) :
    linkGain h w ≤ ‖h‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [linkGain_def, ← inner_conjVec]
  have hcs : ‖inner ℂ (conjVec h) w‖ ≤ ‖h‖ * ‖w‖ := by
    simpa [norm_conjVec] using norm_inner_le_norm (conjVec h) w
  calc ‖inner ℂ (conjVec h) w‖ ^ 2 ≤ (‖h‖ * ‖w‖) ^ 2 := by gcongr
    _ = ‖h‖ ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ 2

/-- Optimality of MRT beamforming over unit-norm active precoders:
$|\mathbf{h}\mathbf{w}|^2 \le |\mathbf{h}\mathbf{w}_{\mathrm{MRT}}(\mathbf{h})|^2$ whenever
$\|\mathbf{w}\| = 1$. -/
theorem linkGain_le_mrtPrecoder (h : EuclideanSpace ℂ (Fin N_T))
    {w : EuclideanSpace ℂ (Fin N_T)} (hw : ‖w‖ = 1) :
    linkGain h w ≤ linkGain h (mrtPrecoder h) := by
  rw [linkGain_mrtPrecoder h]
  simpa [hw] using linkGain_le_norm_sq h w

/-- Rank-one Hermitian Gram matrix $\mathbf{g}^H \mathbf{g}$ associated with row channel vector
$\mathbf{g} \in \mathbb{C}^{N_{\mathrm{T}}}$ (`main.tex:205, 217`). -/
noncomputable def channelGramMatrix (g : EuclideanSpace ℂ (Fin N_T)) :
    Matrix (Fin N_T) (Fin N_T) ℂ :=
  Matrix.of fun i j ↦ star (g.ofLp i) * g.ofLp j

@[simp]
lemma channelGramMatrix_apply (g : EuclideanSpace ℂ (Fin N_T)) (i j : Fin N_T) :
    channelGramMatrix g i j = star (g.ofLp i) * g.ofLp j := by
  rw [channelGramMatrix, Matrix.of_apply]

private lemma channelGramMatrix_mulVec_apply (g w : EuclideanSpace ℂ (Fin N_T)) (i : Fin N_T) :
    (channelGramMatrix g *ᵥ w.ofLp) i = star (g.ofLp i) * channelBeamAmplitude g w := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, channelGramMatrix_apply,
    channelBeamAmplitude_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Dominant right eigenvector characterization (`alg_1`, Step 5, `main.tex:205, 217`):
$(\mathbf{g}^H \mathbf{g})\mathbf{w}_{\mathrm{MRT}}(\mathbf{g}) =
\|\mathbf{g}\|^2 \mathbf{w}_{\mathrm{MRT}}(\mathbf{g})$. -/
theorem channelGramMatrix_mulVec_mrtPrecoder (g : EuclideanSpace ℂ (Fin N_T)) :
    channelGramMatrix g *ᵥ (mrtPrecoder g).ofLp =
      ((‖g‖ ^ 2 : ℝ) : ℂ) • (mrtPrecoder g).ofLp := by
  ext i
  rw [channelGramMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, mrtPrecoder_apply]
  by_cases hg : g = 0
  · simp [hg]
  have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hamp : channelBeamAmplitude g (mrtPrecoder g) = (‖g‖ : ℂ) := by
    have h1 : channelBeamAmplitude g (mrtPrecoder g) * (‖g‖ : ℂ) = ((‖g‖ : ℂ) * (‖g‖ : ℂ)) := by
      rw [channelBeamAmplitude_def, Finset.sum_mul]
      have hsum : (∑ j : Fin N_T, g.ofLp j * (mrtPrecoder g).ofLp j * (‖g‖ : ℂ)) =
          ∑ j : Fin N_T, ((‖g.ofLp j‖ ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun j _ ↦ by
        rw [mrtPrecoder_apply, mul_assoc, mul_right_comm ((‖g‖ : ℂ)⁻¹), inv_mul_cancel₀
          (Complex.ofReal_ne_zero.mpr hnorm), one_mul, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      rw [hsum, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, Complex.ofReal_pow, sq]
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm) h1
  rw [hamp, Complex.ofReal_pow, sq]
  have hgC : ((‖g‖ : ℂ) ≠ 0) := Complex.ofReal_ne_zero.mpr hnorm
  field_simp [hgC]

/-- Every precoder $\mathbf{w}$ orthogonal to $\mathbf{g}^H$ ($\mathbf{g}\mathbf{w} = 0$) lies in
the nullspace of $\mathbf{g}^H \mathbf{g}$ (eigenvalue $0$), so $\|\mathbf{g}\|^2$ is the unique
nonzero dominant eigenvalue of $\mathbf{g}^H \mathbf{g}$ when $\mathbf{g} \neq 0$. -/
theorem channelGramMatrix_mulVec_eq_zero_of_amp_zero
    (g w : EuclideanSpace ℂ (Fin N_T)) (hamp : channelBeamAmplitude g w = 0) :
    channelGramMatrix g *ᵥ w.ofLp = 0 := by
  ext i; rw [channelGramMatrix_mulVec_apply, hamp, mul_zero, Pi.zero_apply]

/-- Quadratic-form identity relating the Gram matrix $\mathbf{g}^H \mathbf{g}$ to the directional
channel power gain: $\mathbf{w}^H (\mathbf{g}^H \mathbf{g}) \mathbf{w} = |\mathbf{g}\mathbf{w}|^2$.
-/
theorem channelGramMatrix_quadForm_eq_linkGain (g w : EuclideanSpace ℂ (Fin N_T)) :
    (∑ i : Fin N_T, star (w.ofLp i) * (channelGramMatrix g *ᵥ w.ofLp) i) =
      ((linkGain g w : ℝ) : ℂ) := by
  simp_rw [channelGramMatrix_mulVec_apply, ← mul_assoc, ← Finset.sum_mul]
  have hsum :
      (∑ i : Fin N_T, star (w.ofLp i) * star (g.ofLp i)) = star (channelBeamAmplitude g w) := by
    rw [channelBeamAmplitude_def, star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, mul_comm]
  rw [hsum, Complex.star_def, Complex.conj_mul', linkGain_def, Complex.ofReal_pow]

end MRT

section RISPhaseAndAO

variable {N N_T : ℕ}

/-- Cascaded BS-to-RIS effective channel vector $\mathbf{h}_{\mathrm{w}} =
\mathbf{h}_{\mathrm{BR}}\mathbf{w}_{\mathrm{R}} \in \mathbb{C}^N$ (`main.tex:205, 214`). -/
noncomputable def bsRisVector
    (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w_R : EuclideanSpace ℂ (Fin N_T)) : EuclideanSpace ℂ (Fin N) :=
  (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin N)).symm fun n ↦
    ∑ k : Fin N_T, h_BR n k * w_R.ofLp k

lemma bsRisVector_def
    (h_BR : Matrix (Fin N) (Fin N_T) ℂ) (w_R : EuclideanSpace ℂ (Fin N_T)) :
    bsRisVector h_BR w_R =
      (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin N)).symm fun n ↦
        ∑ k : Fin N_T, h_BR n k * w_R.ofLp k := by rw [bsRisVector]

@[simp]
lemma bsRisVector_apply
    (h_BR : Matrix (Fin N) (Fin N_T) ℂ) (w_R : EuclideanSpace ℂ (Fin N_T)) (n : Fin N) :
    (bsRisVector h_BR w_R).ofLp n = ∑ k : Fin N_T, h_BR n k * w_R.ofLp k := by simp [bsRisVector]

/-- Coherent phase-aligned upper bound
$\left(\sum_{n=1}^{N} |\mathbf{h}_{\mathrm{RI}}(n)| |\mathbf{h}_{\mathrm{w}}(n)|\right)^2$
on the cascaded RIS link power gain. -/
noncomputable def risPhaseAlignedBound (h_RI h_w : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (∑ n : Fin N, ‖h_RI.ofLp n‖ * ‖h_w.ofLp n‖) ^ 2

lemma risPhaseAlignedBound_def (h_RI h_w : EuclideanSpace ℂ (Fin N)) :
    risPhaseAlignedBound h_RI h_w = (∑ n : Fin N, ‖h_RI.ofLp n‖ * ‖h_w.ofLp n‖) ^ 2 := by
  rw [risPhaseAlignedBound]

/-- Triangle-inequality upper bound on the cascaded RIS link gain for any phase vector $\phi$:
$|\mathbf{h}_{\mathrm{RI}}\mathbf{\Theta}(\phi)\mathbf{h}_{\mathrm{BR}}\mathbf{w}_{\mathrm{R}}|^2
\le \left(\sum_{n=1}^{N} |\mathbf{h}_{\mathrm{RI}}(n)|
|(\mathbf{h}_{\mathrm{BR}}\mathbf{w}_{\mathrm{R}})(n)|\right)^2$. -/
theorem linkGain_ris_le_alignedBound
    (h_RI : EuclideanSpace ℂ (Fin N)) (φ : Fin N → ℝ)
    (h_BR : Matrix (Fin N) (Fin N_T) ℂ) (w_R : EuclideanSpace ℂ (Fin N_T)) :
    linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w_R ≤
      risPhaseAlignedBound h_RI (bsRisVector h_BR w_R) := by
  rw [linkGain_def, risPhaseAlignedBound_def, channelBeamAmplitude_risEffectiveChannel]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_mul, norm_mul, norm_risReflectionMatrix_diag, mul_one, bsRisVector_apply]

/-- Constructively aligned RIS phase shift
$\phi_n^* = (-\angle(\mathbf{h}_{\mathrm{RI}}(n)\mathbf{h}_{\mathrm{w}}(n))) \bmod 2\pi
\in [0, 2\pi)$ aligning all $N$ reflected paths onto the non-negative real axis (`alg_1`,
Step 3; see `README.md#formalization-notes` Section 1). -/
noncomputable def optimalRisPhase (h_RI h_w : EuclideanSpace ℂ (Fin N)) (n : Fin N) : ℝ :=
  let θ := -Complex.arg (h_RI.ofLp n * h_w.ofLp n)
  if 0 ≤ θ then θ else θ + 2 * Real.pi

lemma optimalRisPhase_def (h_RI h_w : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    optimalRisPhase h_RI h_w n =
      let θ := -Complex.arg (h_RI.ofLp n * h_w.ofLp n)
      if 0 ≤ θ then θ else θ + 2 * Real.pi := by rw [optimalRisPhase]

private lemma neg_arg_wrap_mem_Icc (z : ℂ) :
    (let θ := -Complex.arg z; if 0 ≤ θ then θ else θ + 2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) := by
  dsimp only; have harg := Complex.arg_mem_Ioc z
  split_ifs with hnonneg
  · exact ⟨hnonneg, by linarith [harg.1, Real.pi_pos]⟩
  · push Not at hnonneg; exact ⟨by linarith [harg.2, Real.pi_pos], by linarith⟩

/-- Every constructive RIS phase shift $\phi_n^*$ lies in $[0, 2\pi]$. -/
lemma optimalRisPhase_mem_Icc (h_RI h_w : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    optimalRisPhase h_RI h_w n ∈ Set.Icc 0 (2 * Real.pi) := by
  rw [optimalRisPhase_def]; exact neg_arg_wrap_mem_Icc _

private lemma exp_I_mul_optimalRisPhase (h_RI h_w : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    Complex.exp (Complex.I * (optimalRisPhase h_RI h_w n : ℂ)) =
      Complex.exp (Complex.I * ((-Complex.arg (h_RI.ofLp n * h_w.ofLp n) : ℝ) : ℂ)) := by
  rw [optimalRisPhase_def]; dsimp only
  split_ifs with hnonneg
  · rfl
  · have hadd :
        Complex.I * (((-Complex.arg (h_RI.ofLp n * h_w.ofLp n) + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.I * ((-Complex.arg (h_RI.ofLp n * h_w.ofLp n) : ℝ) : ℂ) +
            ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_ofReal_mul_I, Real.cos_two_pi, Real.sin_two_pi]; simp

private lemma mul_exp_I_mul_neg_arg (z : ℂ) :
    z * Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) = (‖z‖ : ℂ) := by
  conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← Complex.exp_add]
  have h0 : (Complex.arg z : ℂ) * Complex.I + Complex.I * ((-Complex.arg z : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [h0, Complex.exp_zero, mul_one]

/-- The constructive phase vector `optimalRisPhase` achieves the coherent phase-aligned upper
bound with exact equality. -/
theorem linkGain_ris_optimalRisPhase
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w_R : EuclideanSpace ℂ (Fin N_T)) :
    linkGain
        (risEffectiveChannel h_RI
          (fun n ↦ risReflectionMatrix (optimalRisPhase h_RI (bsRisVector h_BR w_R)) n n) h_BR)
        w_R =
      risPhaseAlignedBound h_RI (bsRisVector h_BR w_R) := by
  set h_w := bsRisVector h_BR w_R
  rw [linkGain_def, risPhaseAlignedBound_def, channelBeamAmplitude_risEffectiveChannel]
  have hsum :
      (∑ n : Fin N, h_RI.ofLp n *
        risReflectionMatrix (optimalRisPhase h_RI h_w) n n *
        (∑ k : Fin N_T, h_BR n k * w_R.ofLp k)) =
        ((∑ n : Fin N, ‖h_RI.ofLp n‖ * ‖h_w.ofLp n‖ : ℝ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [risReflectionMatrix_apply_same, ← bsRisVector_apply, exp_I_mul_optimalRisPhase]
    have hrearr :
        h_RI.ofLp n *
            Complex.exp (Complex.I * ((-Complex.arg (h_RI.ofLp n * h_w.ofLp n) : ℝ) : ℂ)) *
            h_w.ofLp n =
          (h_RI.ofLp n * h_w.ofLp n) *
            Complex.exp (Complex.I * ((-Complex.arg (h_RI.ofLp n * h_w.ofLp n) : ℝ) : ℂ)) := by
      ring
    rw [hrearr, mul_exp_I_mul_neg_arg, norm_mul, Complex.ofReal_mul]
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]

/-- Global optimality of `optimalRisPhase` among all RIS phase configurations
$\phi : \mathrm{Fin}\,N \to \mathbb{R}$. -/
theorem risGain_le_optimalRisPhase
    (h_RI : EuclideanSpace ℂ (Fin N)) (φ : Fin N → ℝ)
    (h_BR : Matrix (Fin N) (Fin N_T) ℂ) (w_R : EuclideanSpace ℂ (Fin N_T)) :
    linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR) w_R ≤
      linkGain
        (risEffectiveChannel h_RI
          (fun n ↦ risReflectionMatrix (optimalRisPhase h_RI (bsRisVector h_BR w_R)) n n) h_BR)
        w_R := by
  rw [linkGain_ris_optimalRisPhase]; exact linkGain_ris_le_alignedBound h_RI φ h_BR w_R

/-- Explicit 2-element counterexample (`N = 2`, $\mathbf{h}_{\mathrm{RI}} = (1, i)$,
$\mathbf{h}_{\mathrm{w}} = (1, 1)$) demonstrating that the conjugated phase formula
$\phi_n = -\angle(\mathbf{h}_{\mathrm{RI}}^*(n)\mathbf{h}_{\mathrm{w}}(n))$ printed in
`alg_1` Step 3 (`main.tex:205, 215`) yields zero cascaded gain $0 < 4$ instead of the
phase-aligned maximum (`README.md#formalization-notes` Section 1). -/
theorem paper_risPhase_suboptimal_counterexample :
    let h_RI : EuclideanSpace ℂ (Fin 2) :=
      (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin 2)).symm ![1, Complex.I]
    let h_w : EuclideanSpace ℂ (Fin 2) :=
      (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin 2)).symm ![1, 1]
    let φ_paper : Fin 2 → ℝ := fun n ↦ -(Complex.arg (star (h_RI.ofLp n) * h_w.ofLp n))
    ‖∑ n : Fin 2, h_RI.ofLp n * Complex.exp (Complex.I * (φ_paper n : ℂ)) * h_w.ofLp n‖ ^ 2 = 0 ∧
      risPhaseAlignedBound h_RI h_w = 4 := by
  dsimp only
  have hexpI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  constructor
  · rw [Fin.sum_univ_two]
    have h0 : (1 : ℂ) * Complex.exp (Complex.I * (-(Complex.arg (star (1 : ℂ) * 1)) : ℝ)) * 1 =
        1 := by simp
    have h1 : Complex.I * Complex.exp (Complex.I * (-(Complex.arg (star Complex.I * 1)) : ℝ)) * 1 =
        -1 := by
      have harg : Complex.arg (star Complex.I * 1) = -(Real.pi / 2) := by simp [Complex.arg_neg_I]
      change Complex.I * Complex.exp (Complex.I * (-(Complex.arg (star Complex.I * 1)) : ℝ)) * 1 =
        -1
      rw [harg, neg_neg, hexpI]; simp [Complex.I_mul_I]
    change ‖((1 : ℂ) * Complex.exp (Complex.I * (-(Complex.arg (star (1 : ℂ) * 1)) : ℝ)) * 1) +
      (Complex.I * Complex.exp (Complex.I * (-(Complex.arg (star Complex.I * 1)) : ℝ)) * 1)‖ ^ 2 =
      0
    rw [h0, h1, add_neg_cancel, norm_zero, sq, mul_zero]
  · rw [risPhaseAlignedBound_def, Fin.sum_univ_two]
    change (‖(1 : ℂ)‖ * ‖(1 : ℂ)‖ + ‖Complex.I‖ * ‖(1 : ℂ)‖) ^ 2 = 4
    simp only [norm_one, Complex.norm_I]; norm_num

/-- Phase-update step of Algorithm 1 (`alg_1`, Step 3): optimal RIS phases for fixed precoder
$\mathbf{w}_{\mathrm{R}}$. -/
noncomputable def aoPhaseStep
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w_R : EuclideanSpace ℂ (Fin N_T)) : Fin N → ℝ :=
  optimalRisPhase h_RI (bsRisVector h_BR w_R)

/-- Channel-level 2-element counterexample on genuine carriers (`h_RI`, `h_BR`, unit-norm `w_R`)
with phases in $[0, 2\pi]$, demonstrating that the conjugated phase formula printed in `alg_1`
Step 3 (`main.tex:205, 215`) yields `linkGain = 0` whereas `aoPhaseStep` achieves the global
maximum `linkGain = 4` (`README.md#formalization-notes` Section 1). -/
theorem paper_risPhase_suboptimal_channel_counterexample :
    ∃ (h_RI : EuclideanSpace ℂ (Fin 2)) (h_BR : Matrix (Fin 2) (Fin 2) ℂ)
      (w_R : EuclideanSpace ℂ (Fin 2)) (φ_paper : Fin 2 → ℝ),
      (∀ n, φ_paper n =
        let θ := -(Complex.arg (star (h_RI.ofLp n) * (bsRisVector h_BR w_R).ofLp n))
        if 0 ≤ θ then θ else θ + 2 * Real.pi) ∧
      ‖w_R‖ = 1 ∧ (∀ n, φ_paper n ∈ Set.Icc 0 (2 * Real.pi)) ∧
      linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ_paper n n) h_BR) w_R = 0 ∧
      linkGain
        (risEffectiveChannel h_RI
          (fun n ↦ risReflectionMatrix (aoPhaseStep h_RI h_BR w_R) n n) h_BR)
        w_R = 4 := by
  let h_RI : EuclideanSpace ℂ (Fin 2) :=
    (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin 2)).symm ![1, Complex.I]
  let h_BR : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ k ↦ if k = 0 then (1 : ℂ) else 0
  let w_R : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let φ_paper : Fin 2 → ℝ := fun n ↦
    let θ := -(Complex.arg (star (h_RI.ofLp n) * (bsRisVector h_BR w_R).ofLp n))
    if 0 ≤ θ then θ else θ + 2 * Real.pi
  have hw_bs : ∀ n : Fin 2, (bsRisVector h_BR w_R).ofLp n = 1 := fun n ↦ by
    simp [bsRisVector_apply, h_BR, w_R]
  have hRI0 : h_RI.ofLp 0 = 1 := rfl
  have hRI1 : h_RI.ofLp 1 = Complex.I := rfl
  have hφ0 : φ_paper 0 = 0 := by
    have h0 : star (h_RI.ofLp 0) * (bsRisVector h_BR w_R).ofLp 0 = 1 := by
      rw [hRI0, hw_bs 0]; simp
    dsimp only [φ_paper]
    rw [h0, Complex.arg_one, neg_zero, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have hφ1 : φ_paper 1 = Real.pi / 2 := by
    have h1 : star (h_RI.ofLp 1) * (bsRisVector h_BR w_R).ofLp 1 = -Complex.I := by
      rw [hRI1, hw_bs 1]; simp
    dsimp only [φ_paper]
    rw [h1, Complex.arg_neg_I, neg_neg, ite_eq_left_iff.mpr fun h ↦ absurd (by positivity) h]
  have hgain_paper :
      linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ_paper n n) h_BR)
        w_R = 0 := by
    have hexp1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hamp :
        channelBeamAmplitude
          (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ_paper n n) h_BR) w_R = 0 := by
      rw [channelBeamAmplitude_risEffectiveChannel, Fin.sum_univ_two]
      simp_rw [← bsRisVector_apply, hw_bs, risReflectionMatrix_apply_same]
      rw [hRI0, hRI1, hφ0, hφ1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp1]
      ring_nf; simp [Complex.I_sq]
    rw [linkGain_def, hamp, norm_zero, sq, mul_zero]
  have hgain_opt :
      linkGain
        (risEffectiveChannel h_RI
          (fun n ↦ risReflectionMatrix (aoPhaseStep h_RI h_BR w_R) n n) h_BR) w_R = 4 := by
    rw [aoPhaseStep, linkGain_ris_optimalRisPhase, risPhaseAlignedBound_def, Fin.sum_univ_two,
      hRI0, hRI1, hw_bs 0, hw_bs 1]
    simp only [norm_one, Complex.norm_I]; norm_num
  exact ⟨h_RI, h_BR, w_R, φ_paper, fun _ ↦ rfl, by simp [w_R], fun _ ↦ neg_arg_wrap_mem_Icc _,
    hgain_paper, hgain_opt⟩

/-- Active-precoder update step of Algorithm 1 (`alg_1`, Step 5): MRT precoder for the effective
cascaded channel under RIS phases $\phi$. -/
noncomputable def aoPrecoderStep
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (φ : Fin N → ℝ) : EuclideanSpace ℂ (Fin N_T) :=
  mrtPrecoder (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix φ n n) h_BR)

/-- Single alternating-optimization sweep combining `aoPhaseStep` and `aoPrecoderStep`. -/
noncomputable def aoStep
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (state : (Fin N → ℝ) × EuclideanSpace ℂ (Fin N_T)) :
    (Fin N → ℝ) × EuclideanSpace ℂ (Fin N_T) :=
  let φ' := aoPhaseStep h_RI h_BR state.2
  (φ', aoPrecoderStep h_RI h_BR φ')

/-- Alternating optimization iterate sequence $(\phi^{(k)}, \mathbf{w}_{\mathrm{R}}^{(k)})$
starting from initial BS precoder $\mathbf{w}_0$ (`alg_1`, lines 212–218). -/
noncomputable def aoIter
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w₀ : EuclideanSpace ℂ (Fin N_T)) : ℕ → (Fin N → ℝ) × EuclideanSpace ℂ (Fin N_T)
  | 0 => (aoPhaseStep h_RI h_BR w₀, w₀)
  | k + 1 => aoStep h_RI h_BR (aoIter h_RI h_BR w₀ k)

/-- Cascaded RIS link gain at iteration $k$ of `aoIter`. -/
noncomputable def aoIterGain
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w₀ : EuclideanSpace ℂ (Fin N_T)) (k : ℕ) : ℝ :=
  let st := aoIter h_RI h_BR w₀ k
  linkGain (risEffectiveChannel h_RI (fun n ↦ risReflectionMatrix st.1 n n) h_BR) st.2

/-- Every RIS phase vector generated along `aoIter` satisfies the $[0, 2\pi]$ box constraint
for all $k \ge 0$ (`eq_R`, `main.tex:196`). -/
lemma aoIter_phase_mem_Icc
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w₀ : EuclideanSpace ℂ (Fin N_T)) (k : ℕ) (n : Fin N) :
    (aoIter h_RI h_BR w₀ k).1 n ∈ Set.Icc 0 (2 * Real.pi) := by
  cases k <;> exact optimalRisPhase_mem_Icc _ _ _

private lemma norm_mrtPrecoder_le_one (h : EuclideanSpace ℂ (Fin N_T)) : ‖mrtPrecoder h‖ ≤ 1 := by
  by_cases hh : h = 0
  · simp [hh, mrtPrecoder]
  · exact (norm_mrtPrecoder hh).le

private lemma aoIter_norm_wR_le_one (h_RI : EuclideanSpace ℂ (Fin N))
    (h_BR : Matrix (Fin N) (Fin N_T) ℂ) (w₀ : EuclideanSpace ℂ (Fin N_T)) (k : ℕ) :
    ‖(aoIter h_RI h_BR w₀ (k + 1)).2‖ ≤ 1 := by
  simp only [aoIter, aoStep, aoPrecoderStep]; exact norm_mrtPrecoder_le_one _

/-- Every post-initialization iterate $\mathbf{w}_{\mathrm{R}}^{(k+1)}$ has unit norm whenever
the effective cascaded channel at step $k + 1$ is nonzero. -/
lemma aoIter_norm_wR
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w₀ : EuclideanSpace ℂ (Fin N_T)) (k : ℕ)
    (hne :
      risEffectiveChannel h_RI
        (fun n ↦ risReflectionMatrix (aoIter h_RI h_BR w₀ (k + 1)).1 n n) h_BR ≠ 0) :
    ‖(aoIter h_RI h_BR w₀ (k + 1)).2‖ = 1 := by
  simp only [aoIter, aoStep, aoPrecoderStep] at hne ⊢; exact norm_mrtPrecoder hne

private lemma aoIterGain_le_succ
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w₀ : EuclideanSpace ℂ (Fin N_T)) (k : ℕ) (hk : ‖(aoIter h_RI h_BR w₀ k).2‖ ≤ 1) :
    aoIterGain h_RI h_BR w₀ k ≤ aoIterGain h_RI h_BR w₀ (k + 1) := by
  set st := aoIter h_RI h_BR w₀ k
  set g' := risEffectiveChannel h_RI
    (fun n ↦ risReflectionMatrix (aoPhaseStep h_RI h_BR st.2) n n) h_BR
  have h1 := risGain_le_optimalRisPhase h_RI st.1 h_BR st.2
  have h2 : linkGain g' st.2 ≤ ‖g'‖ ^ 2 := by
    calc linkGain g' st.2 ≤ ‖g'‖ ^ 2 * ‖st.2‖ ^ 2 := linkGain_le_norm_sq g' st.2
      _ ≤ ‖g'‖ ^ 2 * 1 ^ 2 := by gcongr
      _ = ‖g'‖ ^ 2 := by ring
  change _ ≤ linkGain g' (mrtPrecoder g')
  rw [linkGain_mrtPrecoder g']; exact h1.trans h2

/-- Monotonicity of the cascaded RIS link gain along Algorithm 1 (`aoIter`) for all $k \ge 0$
whenever the initial precoder satisfies $\|\mathbf{w}_0\| \le 1$. -/
theorem aoIter_gain_mono_of_norm_le_one
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    {w₀ : EuclideanSpace ℂ (Fin N_T)} (hw₀ : ‖w₀‖ ≤ 1) :
    Monotone (aoIterGain h_RI h_BR w₀) :=
  monotone_nat_of_le_succ fun k ↦ aoIterGain_le_succ h_RI h_BR w₀ k <|
    Nat.casesOn k hw₀ (aoIter_norm_wR_le_one h_RI h_BR w₀)

/-- Monotonicity of the cascaded RIS link gain along Algorithm 1 (`aoIter`) for all $k \ge 1$. -/
theorem aoIter_gain_mono
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w₀ : EuclideanSpace ℂ (Fin N_T)) :
    Monotone fun k ↦ aoIterGain h_RI h_BR w₀ (k + 1) :=
  monotone_nat_of_le_succ fun k ↦
    aoIterGain_le_succ h_RI h_BR w₀ (k + 1) (aoIter_norm_wR_le_one h_RI h_BR w₀ k)

private noncomputable def bsRisRow (h_BR : Matrix (Fin N) (Fin N_T) ℂ) (n : Fin N) :
    EuclideanSpace ℂ (Fin N_T) :=
  (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin N_T)).symm fun j ↦ h_BR n j

private lemma norm_bsRisVector_apply_le (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    {w : EuclideanSpace ℂ (Fin N_T)} (hw : ‖w‖ ≤ 1) (n : Fin N) :
    ‖(bsRisVector h_BR w).ofLp n‖ ≤ Real.sqrt (∑ j : Fin N_T, ‖h_BR n j‖ ^ 2) := by
  have hamp : (bsRisVector h_BR w).ofLp n = channelBeamAmplitude (bsRisRow h_BR n) w := by
    simp [bsRisVector_apply, channelBeamAmplitude_def, bsRisRow]
  have hnorm : ‖bsRisRow h_BR n‖ ^ 2 = ∑ j : Fin N_T, ‖h_BR n j‖ ^ 2 := by
    simp [bsRisRow, EuclideanSpace.norm_sq_eq]
  refine Real.le_sqrt_of_sq_le ?_
  rw [hamp, ← hnorm, ← linkGain_def]
  calc linkGain (bsRisRow h_BR n) w ≤ ‖bsRisRow h_BR n‖ ^ 2 * ‖w‖ ^ 2 := linkGain_le_norm_sq _ _
    _ ≤ ‖bsRisRow h_BR n‖ ^ 2 * 1 ^ 2 := by gcongr
    _ = ‖bsRisRow h_BR n‖ ^ 2 := by ring

/-- Uniform channel-norm upper bound on the cascaded RIS link gain achieved by Algorithm 1. -/
theorem aoIter_gain_le
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w₀ : EuclideanSpace ℂ (Fin N_T)) (k : ℕ) :
    aoIterGain h_RI h_BR w₀ (k + 1) ≤
      (∑ n : Fin N, ‖h_RI.ofLp n‖ * Real.sqrt (∑ j : Fin N_T, ‖h_BR n j‖ ^ 2)) ^ 2 := by
  set st := aoIter h_RI h_BR w₀ (k + 1)
  have h1 := linkGain_ris_le_alignedBound h_RI st.1 h_BR st.2
  rw [risPhaseAlignedBound_def] at h1
  have hsum : ∑ n : Fin N, ‖h_RI.ofLp n‖ * ‖(bsRisVector h_BR st.2).ofLp n‖ ≤
      ∑ n : Fin N, ‖h_RI.ofLp n‖ * Real.sqrt (∑ j : Fin N_T, ‖h_BR n j‖ ^ 2) :=
    Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
      (norm_bsRisVector_apply_le h_BR (aoIter_norm_wR_le_one h_RI h_BR w₀ k) n) (norm_nonneg _)
  exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum 2)

/-- Convergence of the cascaded RIS link gain sequence generated by Algorithm 1 (`alg_1`,
`main.tex:205, 218`). -/
theorem tendsto_aoIter_gain
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (w₀ : EuclideanSpace ℂ (Fin N_T)) :
    ∃ L : ℝ, Filter.Tendsto (fun k ↦ aoIterGain h_RI h_BR w₀ k) Filter.atTop (nhds L) := by
  refine ⟨⨆ k : ℕ, aoIterGain h_RI h_BR w₀ (k + 1), ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine tendsto_atTop_ciSup (aoIter_gain_mono h_RI h_BR w₀) ?_
  exact ⟨(∑ n : Fin N, ‖h_RI.ofLp n‖ * Real.sqrt (∑ j : Fin N_T, ‖h_BR n j‖ ^ 2)) ^ 2,
    Set.forall_mem_range.mpr (aoIter_gain_le h_RI h_BR w₀)⟩

end RISPhaseAndAO

section DFTCodebook

variable {M N N_T : ℕ}

/-- Cascaded BS–RIS–IU channel squared norm $\|\mathbf{h}_{\mathrm{RI}}\mathrm{diag}(\mathbf{v}_i)
\mathbf{h}_{\mathrm{BR}}\|^2$ for the $i$-th DFT codebook beam (`alg_2`, Step 3). -/
noncomputable def dftCodebookChannelNormSq
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (V : Fin M → (Fin N → ℂ)) (i : Fin M) : ℝ :=
  ‖risEffectiveChannel h_RI (V i) h_BR‖ ^ 2

lemma dftCodebookChannelNormSq_def
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (V : Fin M → (Fin N → ℂ)) (i : Fin M) :
    dftCodebookChannelNormSq h_RI h_BR V i = ‖risEffectiveChannel h_RI (V i) h_BR‖ ^ 2 := by
  rw [dftCodebookChannelNormSq]

/-- Best RIS codebook beam index $i_{\mathrm{best}} \in \arg\max_i
\|\mathbf{h}_{\mathrm{RI}}\mathrm{diag}(\mathbf{v}_i)\mathbf{h}_{\mathrm{BR}}\|^2$ (`alg_2`,
Step 5). -/
noncomputable def dftBestIndex
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (V : Fin M → (Fin N → ℂ)) [NeZero M] : Fin M :=
  (Finset.exists_max_image Finset.univ (dftCodebookChannelNormSq h_RI h_BR V)
    Finset.univ_nonempty).choose

lemma dftCodebookChannelNormSq_le_best
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (V : Fin M → (Fin N → ℂ)) [NeZero M] (i : Fin M) :
    dftCodebookChannelNormSq h_RI h_BR V i ≤
      dftCodebookChannelNormSq h_RI h_BR V (dftBestIndex h_RI h_BR V) :=
  (Finset.exists_max_image Finset.univ (dftCodebookChannelNormSq h_RI h_BR V)
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- Active BS precoder $\mathbf{w}_{\mathrm{DFT}} = \mathbf{h}_{\mathrm{DFT}}^{H} /
\|\mathbf{h}_{\mathrm{DFT}}\|$ matched to the selected codebook channel
$\mathbf{h}_{\mathrm{DFT}} = \mathbf{h}_{\mathrm{RI}}\mathrm{diag}(\mathbf{v}_{i_{\mathrm{best}}})
\mathbf{h}_{\mathrm{BR}}$ (`alg_2`, Step 6). -/
noncomputable def dftPrecoder
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (V : Fin M → (Fin N → ℂ)) [NeZero M] : EuclideanSpace ℂ (Fin N_T) :=
  mrtPrecoder (risEffectiveChannel h_RI (V (dftBestIndex h_RI h_BR V)) h_BR)

lemma dftPrecoder_def
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (V : Fin M → (Fin N → ℂ)) [NeZero M] :
    dftPrecoder h_RI h_BR V =
      mrtPrecoder (risEffectiveChannel h_RI (V (dftBestIndex h_RI h_BR V)) h_BR) := by
  rw [dftPrecoder]

/-- Unit Euclidean norm of the Algorithm 2 precoder $\mathbf{w}_{\mathrm{DFT}}$ whenever the
selected effective cascaded channel is nonzero (`alg_2`, Step 6). -/
lemma norm_dftPrecoder
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (V : Fin M → (Fin N → ℂ)) [NeZero M]
    (hne : risEffectiveChannel h_RI (V (dftBestIndex h_RI h_BR V)) h_BR ≠ 0) :
    ‖dftPrecoder h_RI h_BR V‖ = 1 := by
  rw [dftPrecoder_def]; exact norm_mrtPrecoder hne

/-- Joint optimality of Algorithm 2 (`alg_2`) over all codebook beams $\mathbf{v}_i$ and all
unit-norm BS precoders $\mathbf{w}$. -/
theorem alg2_joint_optimal
    (h_RI : EuclideanSpace ℂ (Fin N)) (h_BR : Matrix (Fin N) (Fin N_T) ℂ)
    (V : Fin M → (Fin N → ℂ)) [NeZero M]
    (i : Fin M) {w : EuclideanSpace ℂ (Fin N_T)} (hw : ‖w‖ = 1) :
    linkGain (risEffectiveChannel h_RI (V i) h_BR) w ≤
      linkGain (risEffectiveChannel h_RI (V (dftBestIndex h_RI h_BR V)) h_BR)
        (dftPrecoder h_RI h_BR V) := by
  calc linkGain (risEffectiveChannel h_RI (V i) h_BR) w
      ≤ dftCodebookChannelNormSq h_RI h_BR V i := by
        simpa [hw, dftCodebookChannelNormSq_def] using linkGain_le_norm_sq _ w
    _ ≤ dftCodebookChannelNormSq h_RI h_BR V (dftBestIndex h_RI h_BR V) :=
        dftCodebookChannelNormSq_le_best h_RI h_BR V i
    _ = linkGain (risEffectiveChannel h_RI (V (dftBestIndex h_RI h_BR V)) h_BR)
          (dftPrecoder h_RI h_BR V) := by
        rw [dftCodebookChannelNormSq_def, dftPrecoder_def, linkGain_mrtPrecoder]

/-- Entry $\exp\left(j\frac{2\pi(i p + j q)}{K}\right)$ of the 2D Kronecker DFT codebook
$\mathbf{V} = \{\boldsymbol{\mu}_i\}_{i=1}^{\sqrt{N}} \otimes
\{\boldsymbol{\nu}_j\}_{j=1}^{\sqrt{N}}$ (`main.tex:318-328`).
Note: `main.tex:323, 326` omits the imaginary unit $j$ in the exponent as a typographical omission;
a passive DFT codebook has unit-modulus entries $\exp(j 2\pi(\cdots)/K)$. -/
noncomputable def kroneckerDftEntry (K : ℕ) (i j p q : Fin K) : ℂ :=
  Complex.exp
    (Complex.I * (2 * Real.pi * ((i.1 * p.1 + j.1 * q.1 : ℕ) : ℝ) / (K : ℝ) : ℂ))

lemma kroneckerDftEntry_def (K : ℕ) (i j p q : Fin K) :
    kroneckerDftEntry K i j p q =
      Complex.exp
        (Complex.I * (2 * Real.pi * ((i.1 * p.1 + j.1 * q.1 : ℕ) : ℝ) / (K : ℝ) : ℂ)) := by
  rw [kroneckerDftEntry]

/-- Every 2D Kronecker DFT codebook entry lies on the unit circle ($|V_{(i,j),(p,q)}| = 1$). -/
@[simp]
lemma norm_kroneckerDftEntry (K : ℕ) (i j p q : Fin K) :
    ‖kroneckerDftEntry K i j p q‖ = 1 := by
  rw [kroneckerDftEntry_def, show (2 * Real.pi * ((i.1 * p.1 + j.1 * q.1 : ℕ) : ℝ) / (K : ℝ) : ℂ) =
      ((2 * Real.pi * ((i.1 * p.1 + j.1 * q.1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- 1D $K \times K$ DFT matrix with entries $\exp(j 2\pi i p / K)$ (`main.tex:323, 326`,
including the imaginary unit $j$ omitted in the source display). -/
noncomputable def dftMatrix1D (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i p ↦ Complex.exp (Complex.I * (2 * Real.pi * ((i.1 * p.1 : ℕ) : ℝ) / (K : ℝ) : ℂ))

@[simp]
lemma dftMatrix1D_apply (K : ℕ) (i p : Fin K) :
    dftMatrix1D K i p =
      Complex.exp (Complex.I * (2 * Real.pi * ((i.1 * p.1 : ℕ) : ℝ) / (K : ℝ) : ℂ)) := by
  rw [dftMatrix1D, Matrix.of_apply]

/-- 2D Kronecker DFT codebook matrix $\mathbf{V} = \mathbf{F}_K \otimes \mathbf{F}_K$
(`main.tex:318-328`). -/
noncomputable def kroneckerDftMatrix (K : ℕ) : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ :=
  Matrix.kronecker (dftMatrix1D K) (dftMatrix1D K)

lemma kroneckerDftMatrix_def (K : ℕ) :
    kroneckerDftMatrix K = Matrix.kronecker (dftMatrix1D K) (dftMatrix1D K) := by
  rw [kroneckerDftMatrix]

/-- Entrywise identification of `kroneckerDftMatrix` with `kroneckerDftEntry`.
Note: `main.tex:323, 326` omits the imaginary unit $j$ in the exponent as a typographical omission,
whereas a passive DFT codebook has unit-modulus entries $\exp(j 2\pi(i p + j q)/K)$. -/
theorem kroneckerDftMatrix_apply (K : ℕ) (i j p q : Fin K) :
    kroneckerDftMatrix K (i, j) (p, q) = kroneckerDftEntry K i j p q := by
  rw [kroneckerDftMatrix_def, Matrix.kronecker, Matrix.kronecker_apply, dftMatrix1D_apply,
    dftMatrix1D_apply, ← Complex.exp_add, kroneckerDftEntry_def]
  congr 1; push_cast; ring

/-- Every entry of the 2D Kronecker DFT codebook matrix has unit modulus. -/
lemma norm_kroneckerDftMatrix_apply (K : ℕ) (a b : Fin K × Fin K) :
    ‖kroneckerDftMatrix K a b‖ = 1 := by
  rw [kroneckerDftMatrix_apply, norm_kroneckerDftEntry]

private lemma dftRoot_ne_one {K : ℕ} [NeZero K] {i m : Fin K} (him : i ≠ m) :
    Complex.exp (Complex.I * (((2 * Real.pi * (((i.1 : ℤ) - m.1) : ℤ) / (K : ℝ) : ℝ) : ℂ))) ≠
      1 := by
  intro hω1; rw [Complex.exp_eq_one_iff] at hω1; rcases hω1 with ⟨n, hn⟩
  have hKreal : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos K).ne'
  have himag :
      2 * Real.pi * (((i.1 : ℤ) - m.1 : ℤ) : ℝ) / (K : ℝ) = (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, mul_comm, mul_left_comm, mul_assoc] using congrArg Complex.im hn
  have hcast : ((i.1 : ℤ) - m.1 : ℤ) = n * (K : ℤ) := Int.cast_injective (by
    have hdiv : (((i.1 : ℤ) - m.1 : ℤ) : ℝ) / (K : ℝ) = (n : ℝ) :=
      mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by
        calc 2 * Real.pi * ((((i.1 : ℤ) - m.1 : ℤ) : ℝ) / (K : ℝ))
            = 2 * Real.pi * (((i.1 : ℤ) - m.1 : ℤ) : ℝ) / (K : ℝ) := by ring
          _ = 2 * Real.pi * (n : ℝ) := by rw [himag, mul_comm])
    rw [show (((i.1 : ℤ) - m.1 : ℤ) : ℝ) = (n : ℝ) * (K : ℝ) from (div_eq_iff hKreal).mp hdiv]
    push_cast; rfl)
  have hlt : -(K : ℤ) < (i.1 : ℤ) - m.1 ∧ (i.1 : ℤ) - m.1 < (K : ℤ) := by omega
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have : n * (K : ℤ) ≤ -(K : ℤ) := by nlinarith
      omega
    · rfl
    · have : (K : ℤ) ≤ n * (K : ℤ) := by nlinarith
      omega
  rw [hn0, zero_mul] at hcast; exact him (Fin.ext (by omega))

/-- Row orthogonality of the 1D $K \times K$ DFT matrix:
$\mathbf{F}_K \mathbf{F}_K^H = K \mathbf{I}_K$. -/
theorem dftMatrix1D_mul_conjTranspose (K : ℕ) [NeZero K] :
    dftMatrix1D K * (dftMatrix1D K)ᴴ = (K : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos K).ne'
  ext i m; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  let ω : ℂ :=
    Complex.exp (Complex.I * (((2 * Real.pi * (((i.1 : ℤ) - m.1) : ℤ) / (K : ℝ) : ℝ) : ℂ)))
  have hsum_ω :
      (∑ p : Fin K, dftMatrix1D K i p * ((dftMatrix1D K)ᴴ p m)) = ∑ p ∈ Finset.range K, ω ^ p := by
    have hterm : ∀ p : Fin K, dftMatrix1D K i p * ((dftMatrix1D K)ᴴ p m) = ω ^ p.1 := fun p ↦ by
      rw [Matrix.conjTranspose_apply, dftMatrix1D_apply, dftMatrix1D_apply, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_I,
        show (2 * Real.pi * ((m.1 * p.1 : ℕ) : ℝ) / (K : ℝ) : ℂ) =
          ((2 * Real.pi * ((m.1 * p.1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.conj_ofReal, ← Complex.exp_add,
        show ω ^ p.1 = Complex.exp ((p.1 : ℂ) * (Complex.I *
          (((2 * Real.pi * (((i.1 : ℤ) - m.1) : ℤ) / (K : ℝ) : ℝ) : ℂ)))) by
          simpa [ω] using (Complex.exp_nat_mul _ p.1).symm]
      congr 1; push_cast; ring
    simp_rw [hterm]; exact Fin.sum_univ_eq_sum_range (fun p ↦ ω ^ p) K
  rw [hsum_ω]
  by_cases him : i = m
  · subst him; simp [show ω = 1 by simp [ω]]
  · have hpow : ω ^ K = 1 := by
      have hKmul :
          (K : ℂ) *
              (Complex.I * (((2 * Real.pi * (((i.1 : ℤ) - m.1) : ℤ) / (K : ℝ) : ℝ) : ℂ))) =
            (((i.1 : ℤ) - m.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hK]
      rw [← Complex.exp_nat_mul, hKmul, Complex.exp_int_mul, Complex.exp_two_pi_mul_I,
        _root_.one_zpow]
    rw [geom_sum_eq (dftRoot_ne_one him) K, hpow, sub_self, zero_div,
      ite_eq_right_iff.mpr fun h ↦ absurd h him, mul_zero]

/-- Row orthogonality of the 2D Kronecker DFT codebook matrix:
$\mathbf{V} \mathbf{V}^H = K^2 \mathbf{I}_{K^2}$ (`main.tex:318-328`). -/
theorem kroneckerDftMatrix_mul_conjTranspose (K : ℕ) [NeZero K] :
    kroneckerDftMatrix K * (kroneckerDftMatrix K)ᴴ =
      ((K ^ 2 : ℕ) : ℂ) • (1 : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) := by
  rw [kroneckerDftMatrix_def, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, dftMatrix1D_mul_conjTranspose K, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
  norm_cast; rw [sq]

/-- Uniform linear array (ULA) half-wavelength steering vector
$\mathbf{a}(\psi) =
\{e^{j k d_a (n_{\mathrm{T}} - 1) \sin(\psi)}\}_{n_{\mathrm{T}}=1}^{N_{\mathrm{T}}}$
with $k d_a = (2\pi/\lambda)(\lambda/2) = \pi$ (`main.tex:317`). -/
noncomputable def ulaSteeringVector (N_T : ℕ) (ψ : ℝ) : EuclideanSpace ℂ (Fin N_T) :=
  (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin N_T)).symm fun n ↦
    Complex.exp (Complex.I * ((Real.pi * (n.1 : ℝ) * Real.sin ψ : ℝ) : ℂ))

lemma ulaSteeringVector_def (N_T : ℕ) (ψ : ℝ) :
    ulaSteeringVector N_T ψ =
      (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin N_T)).symm fun n ↦
        Complex.exp (Complex.I * ((Real.pi * (n.1 : ℝ) * Real.sin ψ : ℝ) : ℂ)) := by
  rw [ulaSteeringVector]

@[simp]
lemma ulaSteeringVector_apply (N_T : ℕ) (ψ : ℝ) (n : Fin N_T) :
    (ulaSteeringVector N_T ψ).ofLp n =
      Complex.exp (Complex.I * ((Real.pi * (n.1 : ℝ) * Real.sin ψ : ℝ) : ℂ)) := by
  simp [ulaSteeringVector]

/-- Every entry of the half-wavelength ULA steering vector has unit modulus. -/
lemma norm_ulaSteeringVector_apply (N_T : ℕ) (ψ : ℝ) (n : Fin N_T) :
    ‖(ulaSteeringVector N_T ψ).ofLp n‖ = 1 := by
  rw [ulaSteeringVector_apply, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- Multipath mmWave channel $\mathbf{h} = \sqrt{\mathrm{PL}/L} \sum_{l=1}^L \beta_l
\mathbf{a}(\psi_l)$ with path loss $\mathrm{PL}$, path fading coefficients $\beta_l$, and
angles of departure $\psi_l$ (`main.tex:315`). -/
noncomputable def mmWaveChannel {L N_T : ℕ}
    (pathLoss : ℝ) (β : Fin L → ℂ) (ψ : Fin L → ℝ) : EuclideanSpace ℂ (Fin N_T) :=
  (Real.sqrt (pathLoss / (L : ℝ)) : ℂ) • ∑ l : Fin L, β l • ulaSteeringVector N_T (ψ l)

lemma mmWaveChannel_def {L N_T : ℕ}
    (pathLoss : ℝ) (β : Fin L → ℂ) (ψ : Fin L → ℝ) :
    mmWaveChannel (N_T := N_T) pathLoss β ψ =
      (Real.sqrt (pathLoss / (L : ℝ)) : ℂ) • ∑ l : Fin L, β l • ulaSteeringVector N_T (ψ l) := by
  rw [mmWaveChannel]

end DFTCodebook

end Papers.arxiv_2209_10367

end
