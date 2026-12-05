module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryuji Takagi, Hiroyasu Tajima, Mile Gu,
   "Universal Sampling Lower Bounds for Quantum Error Mitigation", arXiv:2208.09178,
   https://arxiv.org/abs/2208.09178, DOI: https://doi.org/10.1103/PhysRevLett.131.210602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09178.Defs
public import Papers.arxiv_2208_09178.QuantumTools
public import Papers.arxiv_2208_09178.KatsubeAndContinuity
public import Papers.arxiv_2208_09178.BallCarlenLieb
public import Papers.arxiv_2208_09178.DepolarizingContraction
public import Papers.arxiv_2208_09178.SamplingBounds
public import Papers.arxiv_2208_09178.LayeredCircuits
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing

/-!
# Thermodynamic Sampling Lower Bounds (Appendix E)

This module formalizes the thermodynamic interpretation of Takagi, Tajima, and Gu
(*Universal Sampling Lower Bounds for Quantum Error Mitigation*, arXiv:2208.09178,
Appendix E, eqs. (1054), (1057), (1063), (1069), and (1072)).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open scoped Matrix ComplexOrder
open Matrix Cslib.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Thermodynamics

/-- The Gibbs state `σ_{β, H} = exp(-β H) / Tr(exp(-β H))` is positive definite for every
Hermitian Hamiltonian `H` on a nonempty finite-dimensional space. -/
theorem posDef_gibbsState [Nonempty ι] (β : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (gibbsState β H).PosDef := by
  have hX : ((-(β : ℂ)) • H).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hH.eq]
    congr 1
    simp
  have hE : (NormedSpace.exp ((-(β : ℂ)) • H)).PosDef := hX.posDef_exp
  have htr_pos : 0 < (NormedSpace.exp ((-(β : ℂ)) • H)).trace.re := by
    have hspec := hE.isHermitian.spectral_theorem
    have htr : (NormedSpace.exp ((-(β : ℂ)) • H)).trace =
        ∑ i, (hE.isHermitian.eigenvalues i : ℂ) := by
      have hUU : (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
          (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
        Unitary.coe_star_mul_self hE.isHermitian.eigenvectorUnitary
      have hsp : NormedSpace.exp ((-(β : ℂ)) • H) =
          (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
            diagonal (fun i => (hE.isHermitian.eigenvalues i : ℂ)) *
            (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
          using hspec
      conv_lhs => rw [hsp]
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
    rw [htr, Complex.re_sum]
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    rw [Complex.ofReal_re]
    exact hE.eigenvalues_pos i
  have htr_im : (NormedSpace.exp ((-(β : ℂ)) • H)).trace.im = 0 :=
    (Complex.nonneg_iff.mp hE.posSemidef.trace_nonneg).2.symm
  have htr_eq : (NormedSpace.exp ((-(β : ℂ)) • H)).trace =
      ((NormedSpace.exp ((-(β : ℂ)) • H)).trace.re : ℂ) :=
    Complex.ext rfl htr_im
  rw [gibbsState_eq_smul_exp]
  have hsmul : ((NormedSpace.exp ((-(β : ℂ)) • H)).trace)⁻¹ •
        NormedSpace.exp ((-(β : ℂ)) • H) =
      ((NormedSpace.exp ((-(β : ℂ)) • H)).trace.re)⁻¹ •
        NormedSpace.exp ((-(β : ℂ)) • H) := by
    rw [htr_eq, ← Complex.ofReal_inv]
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact hE.smul (inv_pos.mpr htr_pos)

/-- The Gibbs state `σ_{β, H}` is a valid density matrix for every Hermitian `H` on a nonempty
finite-dimensional space. -/
theorem isDensityMatrix_gibbsState [Nonempty ι] (β : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    IsDensityMatrix (gibbsState β H) := by
  have hpos := posDef_gibbsState β hH
  have hX : ((-(β : ℂ)) • H).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hH.eq]; congr 1; simp
  have hE : (NormedSpace.exp ((-(β : ℂ)) • H)).PosDef := hX.posDef_exp
  have htr_ne : (NormedSpace.exp ((-(β : ℂ)) • H)).trace ≠ 0 := by
    intro hz
    have htr_pos : 0 < (NormedSpace.exp ((-(β : ℂ)) • H)).trace.re := by
      have hspec := hE.isHermitian.spectral_theorem
      have htr : (NormedSpace.exp ((-(β : ℂ)) • H)).trace =
          ∑ i, (hE.isHermitian.eigenvalues i : ℂ) := by
        have hUU : (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
            (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
          Unitary.coe_star_mul_self hE.isHermitian.eigenvectorUnitary
        have hsp : NormedSpace.exp ((-(β : ℂ)) • H) =
            (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
              diagonal (fun i => (hE.isHermitian.eigenvalues i : ℂ)) *
              (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
            using hspec
        conv_lhs => rw [hsp]
        rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
      rw [htr, Complex.re_sum]
      refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
      rw [Complex.ofReal_re]
      exact hE.eigenvalues_pos i
    rw [hz, Complex.zero_re] at htr_pos
    exact lt_irrefl _ htr_pos
  refine ⟨hpos.posSemidef, ?_⟩
  rw [gibbsState_eq_smul_exp, trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]

/-- **Appendix E (L1054)**: quantum relative entropy in nats with respect to a thermal Gibbs state
equals `β` times the nonequilibrium free-energy difference:
`S_nats(τ ‖ σ_{β, H}) = β * (F(τ) - F(σ_{β, H}))` for `β ≠ 0` and any density matrix `τ`. -/
theorem relativeEntropyReal_gibbsState [Nonempty ι] {β : ℝ} (hβ : β ≠ 0)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {τ : Matrix ι ι ℂ} (hτ : IsDensityMatrix τ) :
    relativeEntropyReal τ (gibbsState β H) =
      β * (freeEnergy β H τ - freeEnergy β H (gibbsState β H)) := by
  let E := NormedSpace.exp ((-(β : ℂ)) • H)
  have hX : ((-(β : ℂ)) • H).IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_smul, hH.eq]; congr 1; simp
  have hE : E.PosDef := hX.posDef_exp
  have hZ_im : E.trace.im = 0 := (Complex.nonneg_iff.mp hE.posSemidef.trace_nonneg).2.symm
  set Z : ℝ := E.trace.re
  have hZ_pos : 0 < Z := by
    have htr : E.trace = ∑ i, (hE.isHermitian.eigenvalues i : ℂ) := by
      have hUU : (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
          (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
        Unitary.coe_star_mul_self hE.isHermitian.eigenvectorUnitary
      have hsp : E = (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
          diagonal (fun i => (hE.isHermitian.eigenvalues i : ℂ)) *
          (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
          using hE.isHermitian.spectral_theorem
      conv_lhs => rw [hsp]
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
    dsimp only [Z]
    rw [htr, Complex.re_sum]
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    rw [Complex.ofReal_re]
    exact hE.eigenvalues_pos i
  have hZ_eq : E.trace = (Z : ℂ) := Complex.ext rfl hZ_im
  -- Show `gibbsState β H = exp (-(β : ℂ) • H - (Real.log Z : ℂ) • 1)`
  let Y : Matrix ι ι ℂ := (-(β : ℂ)) • H + (-(Real.log Z : ℂ)) • (1 : Matrix ι ι ℂ)
  have hY : Y.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [Y, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hH.eq]
    congr 1 <;> (congr 1; simp)
  have hgibbs_exp : gibbsState β H = NormedSpace.exp Y := by
    open scoped Matrix.Norms.L2Operator in
    have hcomm : Commute ((-(β : ℂ)) • H) ((-(Real.log Z : ℂ)) • (1 : Matrix ι ι ℂ)) := by
      simp only [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.one_mul]
      rw [smul_comm]
    open scoped Matrix.Norms.L2Operator in
    have hexp_scalar : NormedSpace.exp ((-(Real.log Z : ℂ)) • (1 : Matrix ι ι ℂ)) =
        ((Z : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := by
      have ha : (-(Real.log Z : ℂ)) • (1 : Matrix ι ι ℂ) =
          algebraMap ℂ (Matrix ι ι ℂ) (-(Real.log Z : ℂ)) :=
        (Algebra.algebraMap_eq_smul_one _).symm
      rw [ha, ← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one]
      congr 1
      rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
        Real.exp_log hZ_pos, Complex.ofReal_inv]
    open scoped Matrix.Norms.L2Operator in
    have hadd : NormedSpace.exp ((-(β : ℂ)) • H + (-(Real.log Z : ℂ)) • (1 : Matrix ι ι ℂ)) =
        NormedSpace.exp ((-(β : ℂ)) • H) *
          NormedSpace.exp ((-(Real.log Z : ℂ)) • (1 : Matrix ι ι ℂ)) := by
      let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
      exact NormedSpace.exp_add_of_commute hcomm
    dsimp only [Y]
    rw [hadd, hexp_scalar, gibbsState_eq_smul_exp]
    change (E.trace)⁻¹ • E = E * ((Z : ℂ)⁻¹ • (1 : Matrix ι ι ℂ))
    rw [hZ_eq, Matrix.mul_smul, Matrix.mul_one]
  have hcfc_gibbs : cfc Real.log (gibbsState β H) = Y := by
    rw [hgibbs_exp]
    exact hY.cfc_log_exp
  -- Formula `relativeEntropyReal ω (gibbsState β H) = β * freeEnergy β H ω + Real.log Z`
  have hformula : ∀ ω : Matrix ι ι ℂ, IsDensityMatrix ω →
      relativeEntropyReal ω (gibbsState β H) = β * freeEnergy β H ω + Real.log Z := by
    intro ω hω
    unfold relativeEntropyReal
    rw [freeEnergy_eq_expVal_sub, expVal_eq_trace_re]
    rw [hcfc_gibbs, Matrix.mul_sub, trace_sub, Complex.sub_re]
    have hvn : (ω * cfc Real.log ω).trace.re = -ω.vonNeumannEntropy := by
      rw [hω.posSemidef.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
      simp
    have htrY : (ω * Y).trace.re = -β * (H * ω).trace.re - Real.log Z := by
      dsimp only [Y]
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_add,
        trace_smul, trace_smul, hω.trace_eq_one, Matrix.trace_mul_comm ω H]
      simp only [Complex.add_re, smul_eq_mul, mul_one, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hvn, htrY]
    field_simp [hβ]
    ring
  have h1 := hformula τ hτ
  have h2 := hformula (gibbsState β H) (isDensityMatrix_gibbsState β hH)
  have h0 : relativeEntropyReal (gibbsState β H) (gibbsState β H) = 0 := by
    simp [relativeEntropyReal]
  rw [h0] at h2
  linarith

/-- **Appendix E eq. (1057)** (free-energy sampling lower bound, division-free form):
for a QEM strategy mitigating thermal maps `Φ_n` with equilibrium Gibbs state `σ_{β, H}`
(`β > 0`), if `F(Φ_n(ρ)) - F_eq ≤ ΔF` and `F(Φ_n(σ)) - F_eq ≤ ΔF`, then
`(1 - 2ε)² ≤ 2 β N ΔF`. -/
theorem sampling_bound_freeEnergy_mul [Nonempty ι] {N : ℕ}
    (S : QEMStrategy ι N) {β : ℝ} (hβ : 0 < β) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {states observables : Set (Matrix ι ι ℂ)} {δ ε ΔF : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ σ)
    (hε1 : ε ≤ 1 / 2)
    (hΔF_ρ : ∀ n : Fin N,
      freeEnergy β H ((S.noise n).apply ρ) - freeEnergy β H (gibbsState β H) ≤ ΔF)
    (hΔF_σ : ∀ n : Fin N,
      freeEnergy β H ((S.noise n).apply σ) - freeEnergy β H (gibbsState β H) ≤ ΔF) :
    (1 - 2 * ε) ^ 2 ≤ 2 * β * (N : ℝ) * ΔF := by
  let σeq := gibbsState β H
  have hσeq : IsDensityMatrix σeq := isDensityMatrix_gibbsState β hH
  have hσeq_pos : σeq.PosDef := posDef_gibbsState β hH
  let σtot := tensorProdMatrix (fun _ : Fin N => σeq)
  have hσtot : IsDensityMatrix σtot := isDensityMatrix_tensorProdMatrix fun _ => hσeq
  have hσtot_pos : σtot.PosDef := posDef_tensorProdMatrix fun _ => hσeq_pos
  have hbound : ∀ (ω : Matrix ι ι ℂ), IsDensityMatrix ω →
      (∀ n : Fin N, freeEnergy β H ((S.noise n).apply ω) - freeEnergy β H σeq ≤ ΔF) →
      traceDistance (S.distortedState ω) σtot ≤ Real.sqrt ((β / 2) * (N : ℝ) * ΔF) := by
    intro ω hω hΔ
    have hωtot := S.isDensityMatrix_distortedState hω
    have hpin := traceDistance_le_sqrt_relativeEntropyBits hωtot hσtot
      (supportLE_of_posDef hσtot_pos)
    have hadd := relativeEntropyBitsReal_tensorProdMatrix_of_posDef
      (fun n => (S.noise n).apply_isDensityMatrix hω) (fun _ => hσeq_pos)
    simp only [QEMStrategy.distortedState_eq_tensorProd, σtot] at hpin
    rw [hadd] at hpin
    have hnats_eq : (Real.log 2 / 2) *
        ∑ n : Fin N, relativeEntropyBitsReal ((S.noise n).apply ω) σeq =
        (1 / 2) * ∑ n : Fin N, relativeEntropyReal ((S.noise n).apply ω) σeq := by
      simp_rw [relativeEntropyBitsReal_eq_div_log_two]
      rw [← Finset.sum_div]
      field_simp [ne_of_gt log_two_pos]
    rw [hnats_eq] at hpin
    have hsum_le : ∑ n : Fin N, relativeEntropyReal ((S.noise n).apply ω) σeq ≤
        β * (N : ℝ) * ΔF := by
      calc
        ∑ n : Fin N, relativeEntropyReal ((S.noise n).apply ω) σeq
          = ∑ n : Fin N, β * (freeEnergy β H ((S.noise n).apply ω) - freeEnergy β H σeq) :=
            Finset.sum_congr rfl fun n _ =>
              relativeEntropyReal_gibbsState (ne_of_gt hβ) hH ((S.noise n).apply_isDensityMatrix hω)
        _ ≤ ∑ _n : Fin N, (β * ΔF) :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hΔ n) (le_of_lt hβ)
        _ = β * (N : ℝ) * ΔF := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact hpin.trans (Real.sqrt_le_sqrt (by linarith))
  have htd_ge := traceDistance_distortedState_ge_of_achievesAccuracy S hacc hρ_mem hσ_mem hρ hσ
    hobs_ne hsep
  have htri : traceDistance (S.distortedState ρ) (S.distortedState σ) ≤
      traceDistance (S.distortedState ρ) σtot + traceDistance (S.distortedState σ) σtot := by
    have h := traceDistance_triangle (S.distortedState ρ) σtot (S.distortedState σ)
    rwa [traceDistance_comm σtot (S.distortedState σ)] at h
  have h1 := hbound ρ hρ hΔF_ρ
  have h2 := hbound σ hσ hΔF_σ
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcomb : 1 - 2 * ε ≤ Real.sqrt (2 * β * (N : ℝ) * ΔF) := by
    have h2s : 2 * Real.sqrt ((β / 2) * (N : ℝ) * ΔF) = Real.sqrt (2 * β * (N : ℝ) * ΔF) := by
      conv_lhs => arg 1; rw [← h4]
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    linarith
  have hsq : (1 - 2 * ε) ^ 2 ≤ Real.sqrt (2 * β * (N : ℝ) * ΔF) ^ 2 := by nlinarith
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, zero_pow (by norm_num : 2 ≠ 0)]
      at hsq ⊢
    exact hsq
  · have hΔ_nn : 0 ≤ ΔF := by
      have hn : Fin N := ⟨0, Nat.pos_of_ne_zero hN0⟩
      have hrel := relativeEntropyReal_nonneg ((S.noise hn).apply_isDensityMatrix hρ) hσeq
        (supportLE_of_posDef hσeq_pos)
      rw [relativeEntropyReal_gibbsState (ne_of_gt hβ) hH
        ((S.noise hn).apply_isDensityMatrix hρ)] at hrel
      have hdiff_nn : 0 ≤ freeEnergy β H ((S.noise hn).apply ρ) - freeEnergy β H σeq :=
        nonneg_of_mul_nonneg_right hrel hβ
      exact hdiff_nn.trans (hΔF_ρ hn)
    have hnn : 0 ≤ 2 * β * (N : ℝ) * ΔF := by positivity
    rwa [Real.sq_sqrt hnn] at hsq

/-- **Appendix E eq. (1057)** (ratio form): `N ≥ (1 - 2ε)² / (2 β ΔF)`. -/
theorem sampling_bound_freeEnergy [Nonempty ι] {N : ℕ}
    (S : QEMStrategy ι N) {β : ℝ} (hβ : 0 < β) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {states observables : Set (Matrix ι ι ℂ)} {δ ε ΔF : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ σ)
    (hε1 : ε ≤ 1 / 2) (hΔF : 0 < ΔF)
    (hΔF_ρ : ∀ n : Fin N,
      freeEnergy β H ((S.noise n).apply ρ) - freeEnergy β H (gibbsState β H) ≤ ΔF)
    (hΔF_σ : ∀ n : Fin N,
      freeEnergy β H ((S.noise n).apply σ) - freeEnergy β H (gibbsState β H) ≤ ΔF) :
    (1 - 2 * ε) ^ 2 / (2 * β * ΔF) ≤ (N : ℝ) := by
  have hden : 0 < 2 * β * ΔF := by positivity
  rw [div_le_iff₀ hden]
  have h := sampling_bound_freeEnergy_mul S hβ hH hacc hρ_mem hσ_mem hρ hσ hobs_ne hsep hε1
    hΔF_ρ hΔF_σ
  linarith

/-- **Appendix E eqs. (1063) & (1069)**: if a differentiable density-matrix trajectory
`ρ : ℝ → Matrix ι ι ℂ` on `[0, T]` (`ρ t` positive definite on `(0, T)`) satisfies the
entropy-production-rate bound
`α_ent * β * (F(ρ t) - F_eq) ≤ -Tr(ρ'(t) log ρ(t)).re - β Tr(ρ'(t) H).re`
for all `t ∈ (0, T)` (correcting the missing `β` factor in `main.tex:1069`), then the excess free
energy decays exponentially: `F(ρ T) - F_eq ≤ e^{-α_ent T} (F(ρ 0) - F_eq)`. -/
theorem freeEnergy_decay_of_entropyProductionRate
    {β α_ent T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T)
    {H : Matrix ι ι ℂ} {ρ Lρ : ℝ → Matrix ι ι ℂ}
    (hcont : ContinuousOn (fun t => freeEnergy β H (ρ t)) (Set.Icc 0 T))
    (hpos : ∀ t ∈ Set.Ioo 0 T, (ρ t).PosDef)
    (hderiv : ∀ t ∈ Set.Ioo 0 T, ∀ i j, HasDerivAt (fun s => ρ s i j) (Lρ t i j) t)
    (htr0 : ∀ t ∈ Set.Ioo 0 T, (Lρ t).trace.re = 0)
    (hprod : ∀ t ∈ Set.Ioo 0 T,
      α_ent * (β * (freeEnergy β H (ρ t) - freeEnergy β H (gibbsState β H))) ≤
        -(Lρ t * cfc Real.log (ρ t)).trace.re - β * (H * Lρ t).trace.re) :
    freeEnergy β H (ρ T) - freeEnergy β H (gibbsState β H) ≤
      Real.exp (-α_ent * T) * (freeEnergy β H (ρ 0) - freeEnergy β H (gibbsState β H)) := by
  let g : ℝ → ℝ := fun t => freeEnergy β H (ρ t) - freeEnergy β H (gibbsState β H)
  let f : ℝ → ℝ := fun t => Real.exp (α_ent * t) * g t
  have hderiv_expVal : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s => expVal H (ρ s)) (H * Lρ t).trace.re t := by
    intro t ht
    have hentry : ∀ s : ℝ, expVal H (ρ s) =
        ∑ i : ι, ∑ j : ι, (H i j * ρ s j i).re := fun s => by
      simp only [expVal_eq_trace_re, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    have hterm : ∀ i j : ι,
        HasDerivAt (fun s => (H i j * ρ s j i).re) (H i j * Lρ t j i).re t := by
      intro i j
      have h1 : HasDerivAt (fun s => H i j * ρ s j i) (H i j * Lρ t j i) t :=
        (hderiv t ht j i).const_mul (H i j)
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm i j
    have heq_val : ∑ i : ι, ∑ j : ι, (H i j * Lρ t j i).re = (H * Lρ t).trace.re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    rw [heq_val] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hentry s)
  have hderiv_g : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt g ((H * Lρ t).trace.re + (Lρ t * cfc Real.log (ρ t)).trace.re / β) t := by
    intro t ht
    have h1 := hderiv_expVal t ht
    have h2 := hasDerivAt_neg_vonNeumannEntropy ht hpos (hderiv t ht)
    rw [htr0 t ht, add_zero] at h2
    have h2' : HasDerivAt (fun s => -(ρ s).vonNeumannEntropy / β)
        ((Lρ t * cfc Real.log (ρ t)).trace.re / β) t := h2.div_const β
    have h3 : HasDerivAt (fun s => expVal H (ρ s) + -(ρ s).vonNeumannEntropy / β -
          freeEnergy β H (gibbsState β H))
        ((H * Lρ t).trace.re + (Lρ t * cfc Real.log (ρ t)).trace.re / β) t :=
      (h1.fun_add h2').sub_const (freeEnergy β H (gibbsState β H))
    exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp only [g, freeEnergy_eq_expVal_sub]; ring)
  have hanti : AntitoneOn f (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hcont.sub continuousOn_const)
    · intro t ht
      rw [interior_Icc] at ht
      have he : HasDerivAt (fun s => Real.exp (α_ent * s)) (α_ent * Real.exp (α_ent * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul α_ent).exp
      exact (he.fun_mul (hderiv_g t ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have he : HasDerivAt (fun s => Real.exp (α_ent * s)) (α_ent * Real.exp (α_ent * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul α_ent).exp
      have hf : HasDerivAt f (α_ent * Real.exp (α_ent * t) * g t +
          Real.exp (α_ent * t) *
            ((H * Lρ t).trace.re + (Lρ t * cfc Real.log (ρ t)).trace.re / β)) t :=
        he.fun_mul (hderiv_g t ht)
      rw [hf.deriv]
      have hrate := hprod t ht
      have hneg : α_ent * g t + ((H * Lρ t).trace.re +
          (Lρ t * cfc Real.log (ρ t)).trace.re / β) ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_right
          (show α_ent * (β * g t) + ((Lρ t * cfc Real.log (ρ t)).trace.re +
            β * (H * Lρ t).trace.re) ≤ 0 by linarith) (le_of_lt (inv_pos.mpr hβ))
        have hsimp : (α_ent * (β * g t) + ((Lρ t * cfc Real.log (ρ t)).trace.re +
            β * (H * Lρ t).trace.re)) * β⁻¹ =
            α_ent * g t + ((H * Lρ t).trace.re +
              (Lρ t * cfc Real.log (ρ t)).trace.re / β) := by
          field_simp [ne_of_gt hβ]; ring
        linarith
      have hfac : α_ent * Real.exp (α_ent * t) * g t +
          Real.exp (α_ent * t) *
            ((H * Lρ t).trace.re + (Lρ t * cfc Real.log (ρ t)).trace.re / β) =
          Real.exp (α_ent * t) *
            (α_ent * g t + ((H * Lρ t).trace.re +
              (Lρ t * cfc Real.log (ρ t)).trace.re / β)) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hneg
  have hle : f T ≤ f 0 := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [f, mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-α_ent * T)))
  have hcancel : Real.exp (-α_ent * T) * (Real.exp (α_ent * T) * g T) = g T := by
    rw [← mul_assoc, ← Real.exp_add]
    have : -α_ent * T + α_ent * T = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

/-- **Appendix E eq. (1072)**: combining `sampling_bound_freeEnergy` with exponential free-energy
decay `F(Φ_n(τ)) - F_eq ≤ e^{-α_ent T} ΔF₀` gives the exponential-in-time sampling lower bound
`N ≥ (1 - 2ε)² e^{α_ent T} / (2 β ΔF₀)`. -/
theorem sampling_bound_freeEnergy_exp [Nonempty ι] {N : ℕ}
    (S : QEMStrategy ι N) {β α_ent T ΔF₀ : ℝ} (hβ : 0 < β) (hΔF₀ : 0 < ΔF₀)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {states observables : Set (Matrix ι ι ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ σ)
    (hε1 : ε ≤ 1 / 2)
    (hdecay_ρ : ∀ n : Fin N,
      freeEnergy β H ((S.noise n).apply ρ) - freeEnergy β H (gibbsState β H) ≤
        Real.exp (-α_ent * T) * ΔF₀)
    (hdecay_σ : ∀ n : Fin N,
      freeEnergy β H ((S.noise n).apply σ) - freeEnergy β H (gibbsState β H) ≤
        Real.exp (-α_ent * T) * ΔF₀) :
    (1 - 2 * ε) ^ 2 * Real.exp (α_ent * T) / (2 * β * ΔF₀) ≤ (N : ℝ) := by
  have hbound := sampling_bound_freeEnergy S hβ hH hacc hρ_mem hσ_mem hρ hσ hobs_ne hsep hε1
    (mul_pos (Real.exp_pos _) hΔF₀) hdecay_ρ hdecay_σ
  have heq : (1 - 2 * ε) ^ 2 / (2 * β * (Real.exp (-α_ent * T) * ΔF₀)) =
      (1 - 2 * ε) ^ 2 * Real.exp (α_ent * T) / (2 * β * ΔF₀) := by
    have hmul : Real.exp (-α_ent * T) * Real.exp (α_ent * T) = 1 := by
      rw [← Real.exp_add, show -α_ent * T + α_ent * T = 0 by ring, Real.exp_zero]
    have hne : Real.exp (-α_ent * T) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h1 : (2 * β * (Real.exp (-α_ent * T) * ΔF₀)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hβ)) (mul_ne_zero hne (ne_of_gt hΔF₀))
    have h2 : (2 * β * ΔF₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hβ)) (ne_of_gt hΔF₀)
    rw [div_eq_div_iff h1 h2]
    calc
      (1 - 2 * ε) ^ 2 * (2 * β * ΔF₀)
        = (1 - 2 * ε) ^ 2 * (2 * β * ΔF₀) * 1 := (mul_one _).symm
      _ = (1 - 2 * ε) ^ 2 * (2 * β * ΔF₀) * (Real.exp (-α_ent * T) * Real.exp (α_ent * T)) := by
          rw [hmul]
      _ = (1 - 2 * ε) ^ 2 * Real.exp (α_ent * T) * (2 * β * (Real.exp (-α_ent * T) * ΔF₀)) := by
          ring
  rwa [← heq]

end Thermodynamics

end Papers.arxiv_2208_09178

end
