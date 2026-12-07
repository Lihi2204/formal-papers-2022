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
public import Papers.arxiv_2208_09178.ContinuityBounds
public import Papers.arxiv_2208_09178.DepolarizingContraction
public import Papers.arxiv_2208_09178.SamplingBounds
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing

/-!
# Sampling Lower Bounds for Noisy Layered Quantum Circuits

This module formalizes the layered-circuit sampling lower bounds of Takagi, Tajima, and Gu
(*Universal Sampling Lower Bounds for Quantum Error Mitigation*, arXiv:2208.09178):

* **Theorem 6** (`thm:layer with contraction factor`, eqs. (958) & (963)): general contraction-based
  exponential lower bounds, both for arbitrary full-rank fixed points (parameterized by an upper
  bound `Smax` on `S_bits(ρ ‖ σ_n)`, with `Smax = log₂(1 / λ_min(σ_n))` as a canonical choice) and
  for the unital `M`-qubit fixed point `I / 2^M` (where `Smax = M`).
* **Theorem 4** (`thm:layer`, eq. (461)): exponential sampling lower bound for `M`-qubit layered
  circuits with local depolarizing noise under accuracy–failure-probability `(δ, ε)`.
* **Theorem 5** (`thm:layer standard deviation`, eq. (476)): exponential sampling lower bound for
  `M`-qubit layered circuits with local depolarizing noise under bias–standard-deviation
  `(bMax, σMax)`.
* **Appendix F alternative bounds** (eqs. (889), (894), (900), (910), (916), (924), (931)):
  minimum-eigenvalue bounds and alternative sampling bounds diverging as `ε → 0` or `σMax → 0`.
-/

public section

namespace Papers.arxiv_2208_09178

open scoped Matrix ComplexOrder
open Matrix Cslib.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Helper Bounds on Relative Entropy, Fidelity, and Layered Contraction -/

/-- If `η ≥ lamMin • 1` (`0 < lamMin`), then `S_bits(ρ ‖ η) ≤ log₂(1 / lamMin)` for every density
matrix `ρ`. This provides a canonical upper bound `Smax = log₂(1 / λ_min(σ_n))` for general
non-unital full-rank fixed points in Theorem 6. -/
theorem relativeEntropyBitsReal_le_logb_inv_minEig
    {ρ η : Matrix ι ι ℂ} {lamMin : ℝ}
    (hρ : IsDensityMatrix ρ) (hη : IsDensityMatrix η)
    (hlam : 0 < lamMin)
    (hge : (η - (lamMin : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) :
    relativeEntropyBitsReal ρ η ≤ Real.logb 2 (1 / lamMin) := by
  have hHρ := hρ.posSemidef.isHermitian
  have hHη := hη.posSemidef.isHermitian
  let a := hHρ.eigenvalues
  let b := hHη.eigenvalues
  let W : Matrix ι ι ℂ :=
    (hHρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hHη.eigenvectorUnitary : Matrix ι ι ℂ)
  have ha0 : ∀ i, 0 ≤ a i := fun i => hρ.posSemidef.eigenvalues_nonneg i
  have hb_ge : ∀ j, lamMin ≤ b j := eigenvalues_ge_of_minEig_lower hHη hge
  have ha_sum : ∑ i, a i = 1 := by
    have htr : ρ.trace = ∑ i, (a i : ℂ) := by
      have hspec : ρ = (hHρ.eigenvectorUnitary : Matrix ι ι ℂ) *
          diagonal (fun i => (a i : ℂ)) * (hHρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
        simpa [a, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
          using hHρ.spectral_theorem
      have hUU : (hHρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
          (hHρ.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
        Unitary.coe_star_mul_self hHρ.eigenvectorUnitary
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
    rw [hρ.trace_eq_one] at htr
    have := congrArg Complex.re htr.symm
    simpa using this
  have ha_le1 : ∀ i, a i ≤ 1 := fun i => by
    rw [← ha_sum]
    exact Finset.single_le_sum (fun k _ => ha0 k) (Finset.mem_univ i)
  have hrel_nats : relativeEntropyReal ρ η ≤ -Real.log lamMin := by
    rw [relativeEntropyReal_eq_sum_eigenbasis hHρ hHη]
    calc
      ∑ i, ∑ j, (a i * Real.log (a i) - a i * Real.log (b j)) * Complex.normSq (W i j)
        ≤ ∑ i, ∑ j, (-(a i * Real.log lamMin)) * Complex.normSq (W i j) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
          have h1 : a i * Real.log (a i) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (ha0 i) (Real.log_nonpos (ha0 i) (ha_le1 i))
          have h2 : a i * Real.log lamMin ≤ a i * Real.log (b j) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hlam (hb_ge j)) (ha0 i)
          linarith
      _ = ∑ i, (-(a i * Real.log lamMin)) * ∑ j, Complex.normSq (W i j) := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i, (-(a i * Real.log lamMin)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_eigenbasis_overlap_row hHρ hHη i, mul_one]
      _ = -(∑ i, a i) * Real.log lamMin := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
      _ = -Real.log lamMin := by rw [ha_sum, neg_mul, one_mul]
  rw [relativeEntropyBitsReal_eq_div_log_two, Real.logb, one_div, Real.log_inv]
  exact div_le_div_of_nonneg_right hrel_nats (le_of_lt log_two_pos)

/-- Helper: `SupportLE τ η` implies strictly positive fidelity `0 < fidelity τ η`. -/
private theorem fidelity_pos_of_supportLE {τ η : Matrix ι ι ℂ}
    (hτ : IsDensityMatrix τ) (hη : IsDensityMatrix η) (hs : SupportLE τ η) :
    0 < fidelity τ η := by
  have hexp := exp_neg_half_relativeEntropyReal_le_rootFidelity hτ hη hs
  have hrf_pos : 0 < rootFidelity τ η := lt_of_lt_of_le (Real.exp_pos _) hexp
  rw [fidelity_eq_sq_rootFidelity]
  exact sq_pos_of_pos hrf_pos

/-- Helper: if a unitary channel `ofUnitary U` fixes `σ`, then its inverse `ofUnitary (star U)`
also fixes `σ`. -/
private theorem apply_ofUnitary_star_fixed {U : unitaryGroup ι ℂ} {σ : Matrix ι ι ℂ}
    (hfix : (QuantumChannel.ofUnitary U).apply σ = σ) :
    (QuantumChannel.ofUnitary (star U)).apply σ = σ := by
  simp only [QuantumChannel.apply_ofUnitary, Unitary.coe_star,
    Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose] at hfix ⊢
  have hUl : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  calc
    (U : Matrix ι ι ℂ)ᴴ * σ * (U : Matrix ι ι ℂ)
      = (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * σ * (U : Matrix ι ι ℂ)ᴴ) *
          (U : Matrix ι ι ℂ) := by rw [hfix]
    _ = ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * σ *
          ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) := by simp only [Matrix.mul_assoc]
    _ = σ := by rw [hUl, Matrix.one_mul, Matrix.mul_one]

/-- Helper: if every unitary layer `U_l` preserves `σ`, then `C.idealUnitaryInv` also preserves `σ`.
-/
private theorem idealUnitaryInv_apply_fixed {L : ℕ} (C : LayeredCircuitCopy ι L)
    {σ : Matrix ι ι ℂ}
    (hU : ∀ l : Fin L, (QuantumChannel.ofUnitary (C.unitary l)).apply σ = σ) :
    C.idealUnitaryInv.apply σ = σ := by
  rw [LayeredCircuitCopy.idealUnitaryInv_eq_compChain]
  have hchain : ∀ {k : ℕ} (g : Fin k → QuantumChannel ι ι),
      (∀ j, (g j).apply σ = σ) → (QuantumChannel.compChain g).apply σ = σ := by
    intro k g hg
    induction k with
    | zero => simp
    | succ k ih =>
      rw [QuantumChannel.apply_compChain_succ, ih (fun j => g j.castSucc) (fun j => hg _), hg]
  exact hchain _ fun l => apply_ofUnitary_star_fixed (hU l.rev)

/-- **One-layer relative-entropy contraction (Appendix D eq. (801) & Appendix G)**:
if `Λ_l`, `Ξ_l`, and `𝒰_l` preserve a full-rank state `σ`, and `𝒩_l` contracts `S_bits(· ‖ σ)` by
`ξ ≥ 0`, then `S_bits((𝒩_l ∘ Ξ_l ∘ 𝒰_l ∘ Λ_l)(τ) ‖ σ) ≤ ξ · S_bits(τ ‖ σ)`. -/
theorem relativeEntropyBitsReal_singleLayer_le {L : ℕ} (C : LayeredCircuitCopy ι L) (l : Fin L)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) (hσ_pos : σ.PosDef) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hpre : (C.preChannel l).apply σ = σ)
    (hpost : (C.postChannel l).apply σ = σ)
    (hU : (QuantumChannel.ofUnitary (C.unitary l)).apply σ = σ)
    (hcon : HasRelEntropyContraction (C.noiseLayer l) σ ξ)
    {τ : Matrix ι ι ℂ} (hτ : IsDensityMatrix τ) :
    relativeEntropyBitsReal ((C.singleLayer l).apply τ) σ ≤ ξ * relativeEntropyBitsReal τ σ := by
  let Φ : QuantumChannel ι ι :=
    (C.postChannel l).comp ((QuantumChannel.ofUnitary (C.unitary l)).comp (C.preChannel l))
  have hΦ_fix : Φ.apply σ = σ := by
    simp [Φ, hpre, hU, hpost]
  have hΦτ : IsDensityMatrix (Φ.apply τ) := Φ.apply_isDensityMatrix hτ
  have hstep1 : relativeEntropyBitsReal ((C.noiseLayer l).apply (Φ.apply τ)) σ ≤
      ξ * relativeEntropyBitsReal (Φ.apply τ) σ := by
    have h := hcon.2 (Φ.apply τ) hΦτ
    rw [relativeEntropyBits_of_supportLE (supportLE_of_posDef hσ_pos),
      relativeEntropyBits_of_supportLE (supportLE_of_posDef hσ_pos),
      ← WithTop.coe_mul, WithTop.coe_le_coe] at h
    exact h
  have hstep2 : relativeEntropyBitsReal (Φ.apply τ) σ ≤ relativeEntropyBitsReal τ σ := by
    have hdp := relativeEntropyBits_apply_le Φ hτ.posSemidef hσ.posSemidef
    rw [hΦ_fix, relativeEntropyBits_of_supportLE (supportLE_of_posDef hσ_pos),
      relativeEntropyBits_of_supportLE (supportLE_of_posDef hσ_pos),
      WithTop.coe_le_coe] at hdp
    exact hdp
  have hsingle : (C.singleLayer l).apply τ = (C.noiseLayer l).apply (Φ.apply τ) := by
    simp [LayeredCircuitCopy.singleLayer_eq_comp, Φ]
  rw [hsingle]
  exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hξ0)

/-- **`L`-layer relative-entropy contraction (Appendix D eq. (807) & Appendix G)**:
`S_bits(ℱ(ρ_in) ‖ σ) ≤ ξ^L · S_bits(ρ_in ‖ σ)` for an `L`-layer noisy circuit whose intermediate
operations and unitary layers preserve `σ` and whose noise layers contract by `ξ ≥ 0`. -/
theorem relativeEntropyBitsReal_noisyCircuit_le {L : ℕ} (C : LayeredCircuitCopy ι L)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) (hσ_pos : σ.PosDef) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hpre : ∀ l : Fin L, (C.preChannel l).apply σ = σ)
    (hpost : ∀ l : Fin L, (C.postChannel l).apply σ = σ)
    (hU : ∀ l : Fin L, (QuantumChannel.ofUnitary (C.unitary l)).apply σ = σ)
    (hcon : ∀ l : Fin L, HasRelEntropyContraction (C.noiseLayer l) σ ξ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyBitsReal (C.noisyCircuit.apply ρ) σ ≤ ξ ^ L * relativeEntropyBitsReal ρ σ := by
  induction L with
  | zero =>
    rw [LayeredCircuitCopy.noisyCircuit_eq_compChain, QuantumChannel.compChain_zero,
      QuantumChannel.apply_id, pow_zero, one_mul]
  | succ L ih =>
    let C' : LayeredCircuitCopy ι L :=
      { unitary := fun l => C.unitary l.castSucc
        preChannel := fun l => C.preChannel l.castSucc
        postChannel := fun l => C.postChannel l.castSucc
        noiseLayer := fun l => C.noiseLayer l.castSucc }
    have hsplit : C.noisyCircuit.apply ρ =
        (C.singleLayer (Fin.last L)).apply (C'.noisyCircuit.apply ρ) := by
      rw [LayeredCircuitCopy.noisyCircuit_eq_compChain,
        LayeredCircuitCopy.noisyCircuit_eq_compChain,
        QuantumChannel.apply_compChain_succ]
      rfl
    rw [hsplit]
    have hlast := relativeEntropyBitsReal_singleLayer_le C (Fin.last L) hσ hσ_pos hξ0
      (hpre _) (hpost _) (hU _) (hcon _) (C'.noisyCircuit.apply_isDensityMatrix hρ)
    have hih := ih C' (fun l => hpre l.castSucc) (fun l => hpost l.castSucc)
      (fun l => hU l.castSucc) (fun l => hcon l.castSucc)
    calc
      relativeEntropyBitsReal ((C.singleLayer (Fin.last L)).apply (C'.noisyCircuit.apply ρ)) σ
        ≤ ξ * relativeEntropyBitsReal (C'.noisyCircuit.apply ρ) σ := hlast
      _ ≤ ξ * (ξ ^ L * relativeEntropyBitsReal ρ σ) := mul_le_mul_of_nonneg_left hih hξ0
      _ = ξ ^ (L + 1) * relativeEntropyBitsReal ρ σ := by rw [pow_succ]; ring

/-- **Effective-noise contraction**: for any ideal output density matrix `ρ`,
`S_bits(ℰ(ρ) ‖ σ) ≤ ξ^L · S_bits(ρ ‖ σ)` where `ℰ = ℱ ∘ 𝒰†`. -/
theorem relativeEntropyBitsReal_effectiveNoise_le {L : ℕ} (C : LayeredCircuitCopy ι L)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) (hσ_pos : σ.PosDef) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hpre : ∀ l : Fin L, (C.preChannel l).apply σ = σ)
    (hpost : ∀ l : Fin L, (C.postChannel l).apply σ = σ)
    (hU : ∀ l : Fin L, (QuantumChannel.ofUnitary (C.unitary l)).apply σ = σ)
    (hcon : ∀ l : Fin L, HasRelEntropyContraction (C.noiseLayer l) σ ξ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyBitsReal (C.effectiveNoise.apply ρ) σ ≤ ξ ^ L * relativeEntropyBitsReal ρ σ := by
  rw [LayeredCircuitCopy.effectiveNoise_eq_comp, QuantumChannel.apply_comp]
  have h1 := relativeEntropyBitsReal_noisyCircuit_le C hσ hσ_pos hξ0 hpre hpost hU hcon
    (C.idealUnitaryInv.apply_isDensityMatrix hρ)
  have hinv_fix : C.idealUnitaryInv.apply σ = σ := idealUnitaryInv_apply_fixed C hU
  have hdp := relativeEntropyBits_apply_le C.idealUnitaryInv hρ.posSemidef hσ.posSemidef
  rw [hinv_fix, relativeEntropyBits_of_supportLE (supportLE_of_posDef hσ_pos),
    relativeEntropyBits_of_supportLE (supportLE_of_posDef hσ_pos),
    WithTop.coe_le_coe] at hdp
  exact h1.trans (mul_le_mul_of_nonneg_left hdp (pow_nonneg hξ0 L))

/-! ### Multi-Copy Trace-Distance and Purified-Distance Decay (eqs. (815), (838), (973), (983)) -/

private theorem two_mul_sqrt_log2_div_two (x : ℝ) :
    2 * Real.sqrt ((Real.log 2 / 2) * x) = Real.sqrt (2 * Real.log 2 * x) := by
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  conv_lhs => arg 1; rw [← h4]
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1; ring

/-- **Appendix D eq. (815) & Appendix G eq. (973)**:
for `N` noisy `L`-layer circuits whose layers preserve full-rank fixed points `σs n` and contract
`S_bits(· ‖ σs n)` by `ξ ≥ 0`, if `S_bits(ρ ‖ σs n) ≤ Smax` and `S_bits(τ ‖ σs n) ≤ Smax`, then
`D_tr(⨂_n ℰ_n(ρ), ⨂_n ℰ_n(τ)) ≤ √(2 ln 2 · N · Smax · ξ^L)`. -/
theorem traceDistance_tensorProd_effectiveNoise_le {N L : ℕ}
    (circuits : Fin N → LayeredCircuitCopy ι L)
    (σs : Fin N → Matrix ι ι ℂ)
    (hσs : ∀ n, IsDensityMatrix (σs n)) (hσs_pos : ∀ n, (σs n).PosDef)
    {ξ Smax : ℝ} (hξ0 : 0 ≤ ξ)
    (hpre : ∀ n l, ((circuits n).preChannel l).apply (σs n) = σs n)
    (hpost : ∀ n l, ((circuits n).postChannel l).apply (σs n) = σs n)
    (hU : ∀ n l, (QuantumChannel.ofUnitary ((circuits n).unitary l)).apply (σs n) = σs n)
    (hcon : ∀ n l, HasRelEntropyContraction ((circuits n).noiseLayer l) (σs n) ξ)
    {ρ τ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hρ_le : ∀ n, relativeEntropyBitsReal ρ (σs n) ≤ Smax)
    (hτ_le : ∀ n, relativeEntropyBitsReal τ (σs n) ≤ Smax) :
    traceDistance (tensorProdMatrix fun n => (circuits n).effectiveNoise.apply ρ)
        (tensorProdMatrix fun n => (circuits n).effectiveNoise.apply τ) ≤
      Real.sqrt (2 * Real.log 2 * ((N : ℝ) * Smax * ξ ^ L)) := by
  let ρtot := tensorProdMatrix fun n => (circuits n).effectiveNoise.apply ρ
  let τtot := tensorProdMatrix fun n => (circuits n).effectiveNoise.apply τ
  let σtot := tensorProdMatrix σs
  have hρtot : IsDensityMatrix ρtot :=
    isDensityMatrix_tensorProdMatrix fun n => (circuits n).effectiveNoise.apply_isDensityMatrix hρ
  have hτtot : IsDensityMatrix τtot :=
    isDensityMatrix_tensorProdMatrix fun n => (circuits n).effectiveNoise.apply_isDensityMatrix hτ
  have hσtot : IsDensityMatrix σtot := isDensityMatrix_tensorProdMatrix hσs
  have hσtot_pos : σtot.PosDef := posDef_tensorProdMatrix hσs_pos
  have hbound : ∀ (ω : Matrix ι ι ℂ), IsDensityMatrix ω →
      (∀ n, relativeEntropyBitsReal ω (σs n) ≤ Smax) →
      traceDistance (tensorProdMatrix fun n => (circuits n).effectiveNoise.apply ω) σtot ≤
        Real.sqrt ((Real.log 2 / 2) * ((N : ℝ) * Smax * ξ ^ L)) := by
    intro ω hω hω_le
    have hωtot : IsDensityMatrix (tensorProdMatrix fun n => (circuits n).effectiveNoise.apply ω) :=
      isDensityMatrix_tensorProdMatrix fun n => (circuits n).effectiveNoise.apply_isDensityMatrix hω
    have hpinsk := traceDistance_le_sqrt_relativeEntropyBits hωtot hσtot
      (supportLE_of_posDef hσtot_pos)
    have hadd := relativeEntropyBitsReal_tensorProdMatrix_of_posDef
      (fun n => (circuits n).effectiveNoise.apply_isDensityMatrix hω) hσs_pos
    rw [hadd] at hpinsk
    have hsum_le : ∑ n : Fin N, relativeEntropyBitsReal ((circuits n).effectiveNoise.apply ω)
        (σs n) ≤ (N : ℝ) * Smax * ξ ^ L := by
      calc
        ∑ n : Fin N, relativeEntropyBitsReal ((circuits n).effectiveNoise.apply ω) (σs n)
          ≤ ∑ _n : Fin N, (ξ ^ L * Smax) := by
            refine Finset.sum_le_sum fun n _ => ?_
            exact (relativeEntropyBitsReal_effectiveNoise_le (circuits n) (hσs n) (hσs_pos n)
              hξ0 (hpre n) (hpost n) (hU n) (hcon n) hω).trans
              (mul_le_mul_of_nonneg_left (hω_le n) (pow_nonneg hξ0 L))
        _ = (N : ℝ) * Smax * ξ ^ L := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact hpinsk.trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hsum_le (div_nonneg (le_of_lt log_two_pos) (by norm_num))))
  have htri : traceDistance ρtot τtot ≤ traceDistance ρtot σtot + traceDistance τtot σtot := by
    have h := traceDistance_triangle ρtot σtot τtot
    rwa [traceDistance_comm σtot τtot] at h
  have h1 := hbound ρ hρ hρ_le
  have h2 := hbound τ hτ hτ_le
  have h2sqrt := two_mul_sqrt_log2_div_two ((N : ℝ) * Smax * ξ ^ L)
  linarith

/-- **Appendix E eq. (838) & Appendix G eq. (983)**:
under the same layered contraction hypotheses,
`D_F(⨂_n ℰ_n(ρ), ⨂_n ℰ_n(τ)) ≤ 2 √(N · Smax · ξ^L)`. -/
theorem purifiedDistance_tensorProd_effectiveNoise_le {N L : ℕ}
    (circuits : Fin N → LayeredCircuitCopy ι L)
    (σs : Fin N → Matrix ι ι ℂ)
    (hσs : ∀ n, IsDensityMatrix (σs n)) (hσs_pos : ∀ n, (σs n).PosDef)
    {ξ Smax : ℝ} (hξ0 : 0 ≤ ξ)
    (hpre : ∀ n l, ((circuits n).preChannel l).apply (σs n) = σs n)
    (hpost : ∀ n l, ((circuits n).postChannel l).apply (σs n) = σs n)
    (hU : ∀ n l, (QuantumChannel.ofUnitary ((circuits n).unitary l)).apply (σs n) = σs n)
    (hcon : ∀ n l, HasRelEntropyContraction ((circuits n).noiseLayer l) (σs n) ξ)
    {ρ τ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hρ_le : ∀ n, relativeEntropyBitsReal ρ (σs n) ≤ Smax)
    (hτ_le : ∀ n, relativeEntropyBitsReal τ (σs n) ≤ Smax) :
    purifiedDistance (tensorProdMatrix fun n => (circuits n).effectiveNoise.apply ρ)
        (tensorProdMatrix fun n => (circuits n).effectiveNoise.apply τ) ≤
      2 * Real.sqrt ((N : ℝ) * Smax * ξ ^ L) := by
  let ρtot := tensorProdMatrix fun n => (circuits n).effectiveNoise.apply ρ
  let τtot := tensorProdMatrix fun n => (circuits n).effectiveNoise.apply τ
  let σtot := tensorProdMatrix σs
  have hρtot : IsDensityMatrix ρtot :=
    isDensityMatrix_tensorProdMatrix fun n => (circuits n).effectiveNoise.apply_isDensityMatrix hρ
  have hτtot : IsDensityMatrix τtot :=
    isDensityMatrix_tensorProdMatrix fun n => (circuits n).effectiveNoise.apply_isDensityMatrix hτ
  have hσtot : IsDensityMatrix σtot := isDensityMatrix_tensorProdMatrix hσs
  have hσtot_pos : σtot.PosDef := posDef_tensorProdMatrix hσs_pos
  have hbound : ∀ (ω : Matrix ι ι ℂ), IsDensityMatrix ω →
      (∀ n, relativeEntropyBitsReal ω (σs n) ≤ Smax) →
      purifiedDistance (tensorProdMatrix fun n => (circuits n).effectiveNoise.apply ω) σtot ≤
        Real.sqrt ((N : ℝ) * Smax * ξ ^ L) := by
    intro ω hω hω_le
    have hωtot : IsDensityMatrix (tensorProdMatrix fun n => (circuits n).effectiveNoise.apply ω) :=
      isDensityMatrix_tensorProdMatrix fun n => (circuits n).effectiveNoise.apply_isDensityMatrix hω
    have hpf := purifiedDistance_le_sqrt_relativeEntropyBits hωtot hσtot
      (supportLE_of_posDef hσtot_pos)
    have hadd := relativeEntropyBitsReal_tensorProdMatrix_of_posDef
      (fun n => (circuits n).effectiveNoise.apply_isDensityMatrix hω) hσs_pos
    rw [hadd] at hpf
    have hsum_le : ∑ n : Fin N, relativeEntropyBitsReal ((circuits n).effectiveNoise.apply ω)
        (σs n) ≤ (N : ℝ) * Smax * ξ ^ L := by
      calc
        ∑ n : Fin N, relativeEntropyBitsReal ((circuits n).effectiveNoise.apply ω) (σs n)
          ≤ ∑ _n : Fin N, (ξ ^ L * Smax) := by
            refine Finset.sum_le_sum fun n _ => ?_
            exact (relativeEntropyBitsReal_effectiveNoise_le (circuits n) (hσs n) (hσs_pos n)
              hξ0 (hpre n) (hpost n) (hU n) (hcon n) hω).trans
              (mul_le_mul_of_nonneg_left (hω_le n) (pow_nonneg hξ0 L))
        _ = (N : ℝ) * Smax * ξ ^ L := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact hpf.trans (Real.sqrt_le_sqrt hsum_le)
  have htri : purifiedDistance ρtot τtot ≤
      purifiedDistance ρtot σtot + purifiedDistance τtot σtot := by
    have h := purifiedDistance_triangle hρtot hσtot hτtot
    rwa [purifiedDistance_comm (ρ := σtot) (σ := τtot)] at h
  linarith [hbound ρ hρ hρ_le, hbound τ hτ hτ_le]

/-! ### Theorem 6 (`thm:layer with contraction factor`, eqs. (958) & (963)) -/

/-- **Theorem 6 (general full-rank fixed point, accuracy–probability, division-free form)**:
`(1 - 2ε)^2 ≤ 2 ln 2 · N · Smax · ξ^L` whenever every layer preserves full-rank `σs n`, noise
layers contract by `ξ ≥ 0`, `S_bits(ρ ‖ σs n), S_bits(τ ‖ σs n) ≤ Smax`, and `D_𝕆(ρ, τ) > 2δ`. -/
theorem sampling_bound_layer_contraction_mul {N L : ℕ}
    (S : QEMStrategy ι N) (circuits : Fin N → LayeredCircuitCopy ι L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    (σs : Fin N → Matrix ι ι ℂ)
    (hσs : ∀ n, IsDensityMatrix (σs n)) (hσs_pos : ∀ n, (σs n).PosDef)
    {ξ Smax : ℝ} (hξ0 : 0 ≤ ξ) (hSmax0 : 0 ≤ Smax)
    (hpre : ∀ n l, ((circuits n).preChannel l).apply (σs n) = σs n)
    (hpost : ∀ n l, ((circuits n).postChannel l).apply (σs n) = σs n)
    (hU : ∀ n l, (QuantumChannel.ofUnitary ((circuits n).unitary l)).apply (σs n) = σs n)
    (hcon : ∀ n l, HasRelEntropyContraction ((circuits n).noiseLayer l) (σs n) ξ)
    {states observables : Set (Matrix ι ι ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ τ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hτ_mem : τ ∈ states)
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hρ_le : ∀ n, relativeEntropyBitsReal ρ (σs n) ≤ Smax)
    (hτ_le : ∀ n, relativeEntropyBitsReal τ (σs n) ≤ Smax)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ τ)
    (hε1 : ε ≤ 1 / 2) :
    (1 - 2 * ε) ^ 2 ≤ 2 * Real.log 2 * ((N : ℝ) * Smax * ξ ^ L) := by
  have htd_ge := traceDistance_distortedState_ge_of_achievesAccuracy S hacc hρ_mem hτ_mem hρ hτ
    hobs_ne hsep
  have htd_le := traceDistance_tensorProd_effectiveNoise_le circuits σs hσs hσs_pos hξ0
    hpre hpost hU hcon hρ hτ hρ_le hτ_le
  have hdist_ρ : S.distortedState ρ =
      tensorProdMatrix fun n => (circuits n).effectiveNoise.apply ρ := by
    simp [QEMStrategy.distortedState_eq_tensorProd, hnoise]
  have hdist_τ : S.distortedState τ =
      tensorProdMatrix fun n => (circuits n).effectiveNoise.apply τ := by
    simp [QEMStrategy.distortedState_eq_tensorProd, hnoise]
  rw [hdist_ρ, hdist_τ] at htd_ge
  have hnn : 0 ≤ 2 * Real.log 2 * ((N : ℝ) * Smax * ξ ^ L) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_of_lt log_two_pos))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hSmax0) (pow_nonneg hξ0 L))
  have hcomb : 1 - 2 * ε ≤ Real.sqrt (2 * Real.log 2 * ((N : ℝ) * Smax * ξ ^ L)) :=
    htd_ge.trans htd_le
  have hsq : (1 - 2 * ε) ^ 2 ≤ Real.sqrt (2 * Real.log 2 * ((N : ℝ) * Smax * ξ ^ L)) ^ 2 := by
    nlinarith
  rwa [Real.sq_sqrt hnn] at hsq

/-- **Theorem 6 (general full-rank fixed point, accuracy–probability, ratio form)**:
`N ≥ (1 - 2ε)^2 / (2 ln 2 · Smax · ξ^L)` whenever `0 < Smax` and `0 < ξ^L`. -/
theorem sampling_bound_layer_contraction {N L : ℕ}
    (S : QEMStrategy ι N) (circuits : Fin N → LayeredCircuitCopy ι L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    (σs : Fin N → Matrix ι ι ℂ)
    (hσs : ∀ n, IsDensityMatrix (σs n)) (hσs_pos : ∀ n, (σs n).PosDef)
    {ξ Smax : ℝ} (hξ0 : 0 ≤ ξ) (hSmax : 0 < Smax) (hξpow : 0 < ξ ^ L)
    (hpre : ∀ n l, ((circuits n).preChannel l).apply (σs n) = σs n)
    (hpost : ∀ n l, ((circuits n).postChannel l).apply (σs n) = σs n)
    (hU : ∀ n l, (QuantumChannel.ofUnitary ((circuits n).unitary l)).apply (σs n) = σs n)
    (hcon : ∀ n l, HasRelEntropyContraction ((circuits n).noiseLayer l) (σs n) ξ)
    {states observables : Set (Matrix ι ι ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ τ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hτ_mem : τ ∈ states)
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hρ_le : ∀ n, relativeEntropyBitsReal ρ (σs n) ≤ Smax)
    (hτ_le : ∀ n, relativeEntropyBitsReal τ (σs n) ≤ Smax)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ τ)
    (hε1 : ε ≤ 1 / 2) :
    (1 - 2 * ε) ^ 2 / (2 * Real.log 2 * Smax * ξ ^ L) ≤ (N : ℝ) := by
  have hden : 0 < 2 * Real.log 2 * Smax * ξ ^ L := by
    have := log_two_pos; positivity
  rw [div_le_iff₀ hden]
  have hmul := sampling_bound_layer_contraction_mul S circuits hnoise σs hσs hσs_pos hξ0
    (le_of_lt hSmax) hpre hpost hU hcon hacc hρ_mem hτ_mem hρ hτ hρ_le hτ_le hobs_ne hsep hε1
  linarith

/-- **Theorem 6 (general full-rank fixed point, bias–stdDev, division-free form)**:
`(1 / (2 σMax / (D_𝕆(ρ, τ) - 2 bMax) + 1))^2 ≤ 4 N · Smax · ξ^L`. -/
theorem sampling_bound_layer_contraction_stdDev_mul {N L : ℕ}
    (S : QEMStrategy ι N) (circuits : Fin N → LayeredCircuitCopy ι L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    (σs : Fin N → Matrix ι ι ℂ)
    (hσs : ∀ n, IsDensityMatrix (σs n)) (hσs_pos : ∀ n, (σs n).PosDef)
    {ξ Smax : ℝ} (hξ0 : 0 ≤ ξ) (hSmax0 : 0 ≤ Smax)
    (hpre : ∀ n l, ((circuits n).preChannel l).apply (σs n) = σs n)
    (hpost : ∀ n l, ((circuits n).postChannel l).apply (σs n) = σs n)
    (hU : ∀ n l, (QuantumChannel.ofUnitary ((circuits n).unitary l)).apply (σs n) = σs n)
    (hcon : ∀ n l, HasRelEntropyContraction ((circuits n).noiseLayer l) (σs n) ξ)
    {states observables : Set (Matrix ι ι ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ τ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hτ_mem : τ ∈ states)
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hρ_le : ∀ n, relativeEntropyBitsReal ρ (σs n) ≤ Smax)
    (hτ_le : ∀ n, relativeEntropyBitsReal τ (σs n) ≤ Smax)
    (hobs_ne : observables.Nonempty)
    (hsep : 0 < obsDistinguishability observables ρ τ - 2 * bMax) :
    (1 / (2 * σMax / (obsDistinguishability observables ρ τ - 2 * bMax) + 1)) ^ 2 ≤
      4 * ((N : ℝ) * Smax * ξ ^ L) := by
  have hDF_ge := purifiedDistance_distortedState_ge_of_boundedBiasStdDev S hbound hρ_mem hτ_mem
    hρ hτ hobs_ne hsep
  have hDF_le := purifiedDistance_tensorProd_effectiveNoise_le circuits σs hσs hσs_pos hξ0
    hpre hpost hU hcon hρ hτ hρ_le hτ_le
  have hdist_ρ : S.distortedState ρ =
      tensorProdMatrix fun n => (circuits n).effectiveNoise.apply ρ := by
    simp [QEMStrategy.distortedState_eq_tensorProd, hnoise]
  have hdist_τ : S.distortedState τ =
      tensorProdMatrix fun n => (circuits n).effectiveNoise.apply τ := by
    simp [QEMStrategy.distortedState_eq_tensorProd, hnoise]
  rw [hdist_ρ, hdist_τ] at hDF_ge
  have hσMax0 : 0 ≤ σMax := by
    obtain ⟨A, hA⟩ := hobs_ne
    exact ((S.process A).stdDev_nonneg _).trans (hbound.2.2 ρ hρ_mem A hA)
  have hden_pos : 0 < 2 * σMax / (obsDistinguishability observables ρ τ - 2 * bMax) + 1 := by
    positivity
  have hcomb : 1 / (2 * σMax / (obsDistinguishability observables ρ τ - 2 * bMax) + 1) ≤
      2 * Real.sqrt ((N : ℝ) * Smax * ξ ^ L) := by
    rw [add_comm]
    exact hDF_ge.trans hDF_le
  have hsq : (1 / (2 * σMax / (obsDistinguishability observables ρ τ - 2 * bMax) + 1)) ^ 2 ≤
      (2 * Real.sqrt ((N : ℝ) * Smax * ξ ^ L)) ^ 2 := by
    nlinarith [div_pos one_pos hden_pos]
  have hnn : 0 ≤ (N : ℝ) * Smax * ξ ^ L :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hSmax0) (pow_nonneg hξ0 L)
  have hrhs : (2 * Real.sqrt ((N : ℝ) * Smax * ξ ^ L)) ^ 2 = 4 * ((N : ℝ) * Smax * ξ ^ L) := by
    rw [mul_pow, Real.sq_sqrt hnn]; norm_num
  linarith

/-- **Theorem 6 (general full-rank fixed point, bias–stdDev, ratio form)**:
`N ≥ (1 / (4 Smax ξ^L)) · (1 / (2 σMax / (D_𝕆(ρ, τ) - 2 bMax) + 1))^2`. -/
theorem sampling_bound_layer_contraction_stdDev {N L : ℕ}
    (S : QEMStrategy ι N) (circuits : Fin N → LayeredCircuitCopy ι L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    (σs : Fin N → Matrix ι ι ℂ)
    (hσs : ∀ n, IsDensityMatrix (σs n)) (hσs_pos : ∀ n, (σs n).PosDef)
    {ξ Smax : ℝ} (hξ0 : 0 ≤ ξ) (hSmax : 0 < Smax) (hξpow : 0 < ξ ^ L)
    (hpre : ∀ n l, ((circuits n).preChannel l).apply (σs n) = σs n)
    (hpost : ∀ n l, ((circuits n).postChannel l).apply (σs n) = σs n)
    (hU : ∀ n l, (QuantumChannel.ofUnitary ((circuits n).unitary l)).apply (σs n) = σs n)
    (hcon : ∀ n l, HasRelEntropyContraction ((circuits n).noiseLayer l) (σs n) ξ)
    {states observables : Set (Matrix ι ι ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ τ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hτ_mem : τ ∈ states)
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hρ_le : ∀ n, relativeEntropyBitsReal ρ (σs n) ≤ Smax)
    (hτ_le : ∀ n, relativeEntropyBitsReal τ (σs n) ≤ Smax)
    (hobs_ne : observables.Nonempty)
    (hsep : 0 < obsDistinguishability observables ρ τ - 2 * bMax) :
    (1 / (4 * Smax * ξ ^ L)) *
        (1 / (2 * σMax / (obsDistinguishability observables ρ τ - 2 * bMax) + 1)) ^ 2 ≤
      (N : ℝ) := by
  have hden : 0 < 4 * Smax * ξ ^ L := by positivity
  have hmul := sampling_bound_layer_contraction_stdDev_mul S circuits hnoise σs hσs hσs_pos hξ0
    (le_of_lt hSmax) hpre hpost hU hcon hbound hρ_mem hτ_mem hρ hτ hρ_le hτ_le hobs_ne hsep
  rw [one_div_mul_eq_div, div_le_iff₀ hden]
  linarith

/-- **Theorem 6 (`thm:layer with contraction factor`, eq. (958), unital `M`-qubit fixed point)**:
for `M`-qubit circuits with unital intermediate channels and noise layers contracting
`S_bits(· ‖ I / 2^M)` by `ξ ≥ 0`,
`N ≥ (1 - 2ε)^2 / (2 ln 2 · M · ξ^L)`. -/
theorem sampling_bound_layer_contraction_unital {M N L : ℕ}
    (S : QEMStrategy (Fin M → Bool) N)
    (circuits : Fin N → LayeredCircuitCopy (Fin M → Bool) L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hM : 0 < M) (hξpow : 0 < ξ ^ L)
    (hpre : ∀ n l, ((circuits n).preChannel l).IsUnital)
    (hpost : ∀ n l, ((circuits n).postChannel l).IsUnital)
    (hcon : ∀ n l, HasRelEntropyContraction ((circuits n).noiseLayer l)
      (maximallyMixed (Fin M → Bool)) ξ)
    {states observables : Set (Matrix (Fin M → Bool) (Fin M → Bool) ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ τ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ_mem : ρ ∈ states) (hτ_mem : τ ∈ states)
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ τ)
    (hε1 : ε ≤ 1 / 2) :
    (1 - 2 * ε) ^ 2 / (2 * Real.log 2 * (M : ℝ) * ξ ^ L) ≤ (N : ℝ) :=
  sampling_bound_layer_contraction S circuits hnoise
    (fun _ => maximallyMixed (Fin M → Bool))
    (fun _ => isDensityMatrix_maximallyMixed (Fin M → Bool))
    (fun _ => posDef_maximallyMixed (Fin M → Bool))
    hξ0 (Nat.cast_pos.mpr hM) hξpow
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital (hpre n l))
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital (hpost n l))
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital
      (QuantumChannel.isUnital_ofUnitary ((circuits n).unitary l)))
    hcon hacc hρ_mem hτ_mem hρ hτ
    (fun _ => relativeEntropyBitsReal_maximallyMixed_qubits_le hρ)
    (fun _ => relativeEntropyBitsReal_maximallyMixed_qubits_le hτ)
    hobs_ne hsep hε1

/-- **Theorem 6 (`thm:layer with contraction factor`, eq. (963), unital `M`-qubit fixed point)**:
`N ≥ (1 / (4 M ξ^L)) · (1 / (2 σMax / (D_𝕆(ρ, τ) - 2 bMax) + 1))^2`. -/
theorem sampling_bound_layer_contraction_stdDev_unital {M N L : ℕ}
    (S : QEMStrategy (Fin M → Bool) N)
    (circuits : Fin N → LayeredCircuitCopy (Fin M → Bool) L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hM : 0 < M) (hξpow : 0 < ξ ^ L)
    (hpre : ∀ n l, ((circuits n).preChannel l).IsUnital)
    (hpost : ∀ n l, ((circuits n).postChannel l).IsUnital)
    (hcon : ∀ n l, HasRelEntropyContraction ((circuits n).noiseLayer l)
      (maximallyMixed (Fin M → Bool)) ξ)
    {states observables : Set (Matrix (Fin M → Bool) (Fin M → Bool) ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ τ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ_mem : ρ ∈ states) (hτ_mem : τ ∈ states)
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hobs_ne : observables.Nonempty)
    (hsep : 0 < obsDistinguishability observables ρ τ - 2 * bMax) :
    (1 / (4 * (M : ℝ) * ξ ^ L)) *
        (1 / (2 * σMax / (obsDistinguishability observables ρ τ - 2 * bMax) + 1)) ^ 2 ≤
      (N : ℝ) :=
  sampling_bound_layer_contraction_stdDev S circuits hnoise
    (fun _ => maximallyMixed (Fin M → Bool))
    (fun _ => isDensityMatrix_maximallyMixed (Fin M → Bool))
    (fun _ => posDef_maximallyMixed (Fin M → Bool))
    hξ0 (Nat.cast_pos.mpr hM) hξpow
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital (hpre n l))
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital (hpost n l))
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital
      (QuantumChannel.isUnital_ofUnitary ((circuits n).unitary l)))
    hcon hbound hρ_mem hτ_mem hρ hτ
    (fun _ => relativeEntropyBitsReal_maximallyMixed_qubits_le hρ)
    (fun _ => relativeEntropyBitsReal_maximallyMixed_qubits_le hτ)
    hobs_ne hsep

/-! ### Theorems 4 & 5: Local Depolarizing Layered Circuits (eqs. (461) & (476)) -/

/-- **Theorem 4 (`thm:layer`, eq. (461)), division-free form**:
for `M`-qubit circuits with `L` layers followed by local depolarizing noise of strength
`γ_{n,l,m} ≥ γ`, `(1 - 2ε)^2 ≤ 2 ln 2 · N · M · (1 - γ)^(2L)`. -/
theorem sampling_bound_layer_mul {M N L : ℕ}
    (S : QEMStrategy (Fin M → Bool) N)
    (circuits : Fin N → LayeredCircuitCopy (Fin M → Bool) L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (γvec : Fin N → Fin L → Fin M → ℝ)
    (hγ_le : ∀ n l m, γ ≤ γvec n l m)
    (hγ1 : ∀ n l m, γvec n l m ≤ 1)
    (hpre : ∀ n l, ((circuits n).preChannel l).IsUnital)
    (hpost : ∀ n l, ((circuits n).postChannel l).IsUnital)
    (hdepol : ∀ n l, (circuits n).noiseLayer l =
      localDepolarizing M (γvec n l) (fun m => hγ0.trans (hγ_le n l m)) (hγ1 n l))
    {states observables : Set (Matrix (Fin M → Bool) (Fin M → Bool) ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ τ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ_mem : ρ ∈ states) (hτ_mem : τ ∈ states)
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ τ)
    (hε1 : ε ≤ 1 / 2) :
    (1 - 2 * ε) ^ 2 ≤ 2 * Real.log 2 * ((N : ℝ) * (M : ℝ) * (1 - γ) ^ (2 * L)) := by
  have hcon : ∀ n l, HasRelEntropyContraction ((circuits n).noiseLayer l)
      (maximallyMixed (Fin M → Bool)) ((1 - γ) ^ 2) := fun n l => by
    rw [hdepol n l]
    exact hasRelEntropyContraction_localDepolarizing M hγ0 (hγ_le n l) (hγ1 n l)
  have h := sampling_bound_layer_contraction_mul S circuits hnoise
    (fun _ => maximallyMixed (Fin M → Bool))
    (fun _ => isDensityMatrix_maximallyMixed (Fin M → Bool))
    (fun _ => posDef_maximallyMixed (Fin M → Bool))
    (sq_nonneg _) (Nat.cast_nonneg M)
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital (hpre n l))
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital (hpost n l))
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital
      (QuantumChannel.isUnital_ofUnitary ((circuits n).unitary l)))
    hcon hacc hρ_mem hτ_mem hρ hτ
    (fun _ => relativeEntropyBitsReal_maximallyMixed_qubits_le hρ)
    (fun _ => relativeEntropyBitsReal_maximallyMixed_qubits_le hτ)
    hobs_ne hsep hε1
  rwa [← pow_mul] at h

/-- **Theorem 4 (`thm:layer`, eq. (461)), exact displayed form**:
`N ≥ (1 - 2ε)^2 / (2 ln 2 · M · (1 - γ)^(2L))` for `M > 0`, `0 ≤ γ < 1`, `ε ≤ 1/2`, and
`D_𝕆(ρ, τ) > 2δ`. -/
theorem sampling_bound_layer {M N L : ℕ}
    (S : QEMStrategy (Fin M → Bool) N)
    (circuits : Fin N → LayeredCircuitCopy (Fin M → Bool) L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγlt1 : γ < 1) (hM : 0 < M)
    (γvec : Fin N → Fin L → Fin M → ℝ)
    (hγ_le : ∀ n l m, γ ≤ γvec n l m)
    (hγ1 : ∀ n l m, γvec n l m ≤ 1)
    (hpre : ∀ n l, ((circuits n).preChannel l).IsUnital)
    (hpost : ∀ n l, ((circuits n).postChannel l).IsUnital)
    (hdepol : ∀ n l, (circuits n).noiseLayer l =
      localDepolarizing M (γvec n l) (fun m => hγ0.trans (hγ_le n l m)) (hγ1 n l))
    {states observables : Set (Matrix (Fin M → Bool) (Fin M → Bool) ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ τ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ_mem : ρ ∈ states) (hτ_mem : τ ∈ states)
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ τ)
    (hε1 : ε ≤ 1 / 2) :
    (1 - 2 * ε) ^ 2 / (2 * Real.log 2 * (M : ℝ) * (1 - γ) ^ (2 * L)) ≤ (N : ℝ) := by
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγlt1
  have hden : 0 < 2 * Real.log 2 * (M : ℝ) * (1 - γ) ^ (2 * L) := by
    have := log_two_pos; positivity
  rw [div_le_iff₀ hden]
  have hmul := sampling_bound_layer_mul S circuits hnoise hγ0 γvec hγ_le hγ1 hpre hpost hdepol
    hacc hρ_mem hτ_mem hρ hτ hobs_ne hsep hε1
  linarith

/-- **Theorem 5 (`thm:layer standard deviation`, eq. (476)), division-free form**:
`(1 / (2 σMax / (D_𝕆(ρ, τ) - 2 bMax) + 1))^2 ≤ 4 N · M · (1 - γ)^(2L)`. -/
theorem sampling_bound_layer_stdDev_mul {M N L : ℕ}
    (S : QEMStrategy (Fin M → Bool) N)
    (circuits : Fin N → LayeredCircuitCopy (Fin M → Bool) L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (γvec : Fin N → Fin L → Fin M → ℝ)
    (hγ_le : ∀ n l m, γ ≤ γvec n l m)
    (hγ1 : ∀ n l m, γvec n l m ≤ 1)
    (hpre : ∀ n l, ((circuits n).preChannel l).IsUnital)
    (hpost : ∀ n l, ((circuits n).postChannel l).IsUnital)
    (hdepol : ∀ n l, (circuits n).noiseLayer l =
      localDepolarizing M (γvec n l) (fun m => hγ0.trans (hγ_le n l m)) (hγ1 n l))
    {states observables : Set (Matrix (Fin M → Bool) (Fin M → Bool) ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ τ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ_mem : ρ ∈ states) (hτ_mem : τ ∈ states)
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hobs_ne : observables.Nonempty)
    (hsep : 0 < obsDistinguishability observables ρ τ - 2 * bMax) :
    (1 / (2 * σMax / (obsDistinguishability observables ρ τ - 2 * bMax) + 1)) ^ 2 ≤
      4 * ((N : ℝ) * (M : ℝ) * (1 - γ) ^ (2 * L)) := by
  have hcon : ∀ n l, HasRelEntropyContraction ((circuits n).noiseLayer l)
      (maximallyMixed (Fin M → Bool)) ((1 - γ) ^ 2) := fun n l => by
    rw [hdepol n l]
    exact hasRelEntropyContraction_localDepolarizing M hγ0 (hγ_le n l) (hγ1 n l)
  have h := sampling_bound_layer_contraction_stdDev_mul S circuits hnoise
    (fun _ => maximallyMixed (Fin M → Bool))
    (fun _ => isDensityMatrix_maximallyMixed (Fin M → Bool))
    (fun _ => posDef_maximallyMixed (Fin M → Bool))
    (sq_nonneg _) (Nat.cast_nonneg M)
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital (hpre n l))
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital (hpost n l))
    (fun n l => QuantumChannel.apply_maximallyMixed_of_isUnital
      (QuantumChannel.isUnital_ofUnitary ((circuits n).unitary l)))
    hcon hbound hρ_mem hτ_mem hρ hτ
    (fun _ => relativeEntropyBitsReal_maximallyMixed_qubits_le hρ)
    (fun _ => relativeEntropyBitsReal_maximallyMixed_qubits_le hτ)
    hobs_ne hsep
  rwa [← pow_mul] at h

/-- **Theorem 5 (`thm:layer standard deviation`, eq. (476)), exact displayed form**:
`N ≥ (1 / (4 M (1 - γ)^(2L))) · (1 / (2 σMax / (D_𝕆(ρ, τ) - 2 bMax) + 1))^2`. -/
theorem sampling_bound_layer_stdDev {M N L : ℕ}
    (S : QEMStrategy (Fin M → Bool) N)
    (circuits : Fin N → LayeredCircuitCopy (Fin M → Bool) L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγlt1 : γ < 1) (hM : 0 < M)
    (γvec : Fin N → Fin L → Fin M → ℝ)
    (hγ_le : ∀ n l m, γ ≤ γvec n l m)
    (hγ1 : ∀ n l m, γvec n l m ≤ 1)
    (hpre : ∀ n l, ((circuits n).preChannel l).IsUnital)
    (hpost : ∀ n l, ((circuits n).postChannel l).IsUnital)
    (hdepol : ∀ n l, (circuits n).noiseLayer l =
      localDepolarizing M (γvec n l) (fun m => hγ0.trans (hγ_le n l m)) (hγ1 n l))
    {states observables : Set (Matrix (Fin M → Bool) (Fin M → Bool) ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ τ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ_mem : ρ ∈ states) (hτ_mem : τ ∈ states)
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    (hobs_ne : observables.Nonempty)
    (hsep : 0 < obsDistinguishability observables ρ τ - 2 * bMax) :
    (1 / (4 * (M : ℝ) * (1 - γ) ^ (2 * L))) *
        (1 / (2 * σMax / (obsDistinguishability observables ρ τ - 2 * bMax) + 1)) ^ 2 ≤
      (N : ℝ) := by
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγlt1
  have hden : 0 < 4 * (M : ℝ) * (1 - γ) ^ (2 * L) := by positivity
  have hmul := sampling_bound_layer_stdDev_mul S circuits hnoise hγ0 γvec hγ_le hγ1 hpre hpost
    hdepol hbound hρ_mem hτ_mem hρ hτ hobs_ne hsep
  rw [one_div_mul_eq_div, div_le_iff₀ hden]
  linarith

/-! ### Appendix F Alternative Bounds (eqs. (889), (894), (900), (910), (916), (924), (931)) -/

/-- **Appendix F eq. (889)**: for an `M`-qubit `L`-layer circuit (`L ≥ 1`) whose final layer is
local depolarizing with per-qubit strengths `γ_m ≥ γ ≥ 0`, every distorted output state satisfies
`ℰ(σ) ≥ (γ / 2)^M • 1`. -/
theorem posSemidef_sub_minEig_effectiveNoise_localDepolarizing {M L : ℕ} (hL : 0 < L)
    (C : LayeredCircuitCopy (Fin M → Bool) L)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (γvec : Fin L → Fin M → ℝ)
    (hγ_le : ∀ l m, γ ≤ γvec l m)
    (hγ1 : ∀ l m, γvec l m ≤ 1)
    (hdepol : ∀ l, C.noiseLayer l =
      localDepolarizing M (γvec l) (fun m => hγ0.trans (hγ_le l m)) (hγ1 l))
    {σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ} (hσ : IsDensityMatrix σ) :
    (C.effectiveNoise.apply σ -
      ((((γ / 2) ^ M : ℝ) : ℂ) •
        (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ))).PosSemidef := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  let τ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
    ((C.postChannel (Fin.last L')).comp
      ((QuantumChannel.ofUnitary (C.unitary (Fin.last L'))).comp
        (C.preChannel (Fin.last L')))).apply
      ((QuantumChannel.compChain fun l : Fin L' => C.singleLayer l.castSucc).apply
        (C.idealUnitaryInv.apply σ))
  have hτ : IsDensityMatrix τ :=
    ((C.postChannel _).comp ((QuantumChannel.ofUnitary _).comp
      (C.preChannel _))).apply_isDensityMatrix
      ((QuantumChannel.compChain _).apply_isDensityMatrix
        (C.idealUnitaryInv.apply_isDensityMatrix hσ))
  have heq : C.effectiveNoise.apply σ = (C.noiseLayer (Fin.last L')).apply τ := by
    rw [LayeredCircuitCopy.effectiveNoise_eq_comp, LayeredCircuitCopy.noisyCircuit_eq_compChain,
      QuantumChannel.apply_comp, QuantumChannel.apply_compChain_succ]
    simp only [LayeredCircuitCopy.singleLayer_eq_comp, QuantumChannel.apply_comp, τ]
  rw [heq, hdepol (Fin.last L')]
  have hbase := posSemidef_sub_minEig_localDepolarizing M (γvec (Fin.last L'))
    (fun m => hγ0.trans (hγ_le (Fin.last L') m)) (hγ1 (Fin.last L')) hτ
  have hprod_ge : (γ / 2) ^ M ≤ ∏ m : Fin M, (γvec (Fin.last L') m / 2) := by
    have hgen : ∀ s : Finset (Fin M),
        ∏ _m ∈ s, (γ / 2) ≤ ∏ m ∈ s, (γvec (Fin.last L') m / 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert m s hm ih =>
        rw [Finset.prod_insert hm, Finset.prod_insert hm]
        exact mul_le_mul (by linarith [hγ_le (Fin.last L') m]) ih
          (Finset.prod_nonneg fun _ _ => by linarith) (by linarith [hγ_le (Fin.last L') m])
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hgen Finset.univ
  have hdiff_psd : ((((∏ m : Fin M, (γvec (Fin.last L') m / 2)) - (γ / 2) ^ M : ℝ) : ℂ) •
      (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ)).PosSemidef := by
    have hsm : ((((∏ m : Fin M, (γvec (Fin.last L') m / 2)) - (γ / 2) ^ M : ℝ) : ℂ) •
        (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ)) =
        ((∏ m : Fin M, (γvec (Fin.last L') m / 2)) - (γ / 2) ^ M) •
          (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hprod_ge)
  have hrewrite :
      (localDepolarizing M (γvec (Fin.last L'))
          (fun m => hγ0.trans (hγ_le (Fin.last L') m)) (hγ1 (Fin.last L'))).apply τ -
        (((γ / 2) ^ M : ℝ) : ℂ) • (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) =
      ((localDepolarizing M (γvec (Fin.last L'))
          (fun m => hγ0.trans (hγ_le (Fin.last L') m)) (hγ1 (Fin.last L'))).apply τ -
        ((∏ m : Fin M, (γvec (Fin.last L') m / 2) : ℝ) : ℂ) •
          (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ)) +
      ((((∏ m : Fin M, (γvec (Fin.last L') m / 2)) - (γ / 2) ^ M : ℝ) : ℂ) •
        (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ)) := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  rw [hrewrite]
  exact hbase.add hdiff_psd

/-- Helper: single-copy trace-distance decay for a local-depolarizing layered circuit:
`D_tr(ℰ(ρ), ℰ(σ)) ≤ √(2 ln 2 · M · (1 - γ)^(2L))`. -/
private theorem traceDistance_effectiveNoise_localDepolarizing_le {M L : ℕ}
    (C : LayeredCircuitCopy (Fin M → Bool) L)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (γvec : Fin L → Fin M → ℝ)
    (hγ_le : ∀ l m, γ ≤ γvec l m)
    (hγ1 : ∀ l m, γvec l m ≤ 1)
    (hpre : ∀ l, (C.preChannel l).IsUnital)
    (hpost : ∀ l, (C.postChannel l).IsUnital)
    (hdepol : ∀ l, C.noiseLayer l =
      localDepolarizing M (γvec l) (fun m => hγ0.trans (hγ_le l m)) (hγ1 l))
    {ρ σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    traceDistance (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ) ≤
      Real.sqrt (2 * Real.log 2 * ((M : ℝ) * (1 - γ) ^ (2 * L))) := by
  let mm := maximallyMixed (Fin M → Bool)
  have hmm : IsDensityMatrix mm := isDensityMatrix_maximallyMixed (Fin M → Bool)
  have hmm_pos : mm.PosDef := posDef_maximallyMixed (Fin M → Bool)
  have hbound : ∀ (ω : Matrix (Fin M → Bool) (Fin M → Bool) ℂ), IsDensityMatrix ω →
      traceDistance (C.effectiveNoise.apply ω) mm ≤
        Real.sqrt ((Real.log 2 / 2) * ((M : ℝ) * (1 - γ) ^ (2 * L))) := by
    intro ω hω
    have hpinsk := traceDistance_le_sqrt_relativeEntropyBits
      (C.effectiveNoise.apply_isDensityMatrix hω) hmm (supportLE_of_posDef hmm_pos)
    have hcon := relativeEntropyBitsReal_effectiveNoise_le C hmm hmm_pos (sq_nonneg _)
      (fun l => QuantumChannel.apply_maximallyMixed_of_isUnital (hpre l))
      (fun l => QuantumChannel.apply_maximallyMixed_of_isUnital (hpost l))
      (fun l => QuantumChannel.apply_maximallyMixed_of_isUnital
        (QuantumChannel.isUnital_ofUnitary (C.unitary l)))
      (fun l => by
        rw [hdepol l]
        exact hasRelEntropyContraction_localDepolarizing M hγ0 (hγ_le l) (hγ1 l)) hω
    have hle : relativeEntropyBitsReal (C.effectiveNoise.apply ω) mm ≤
        (M : ℝ) * (1 - γ) ^ (2 * L) := by
      have h1 := hcon.trans (mul_le_mul_of_nonneg_left
        (relativeEntropyBitsReal_maximallyMixed_qubits_le hω) (pow_nonneg (sq_nonneg _) L))
      rw [← pow_mul] at h1
      linarith
    exact hpinsk.trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hle (div_nonneg (le_of_lt log_two_pos) (by norm_num))))
  have htri : traceDistance (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ) ≤
      traceDistance (C.effectiveNoise.apply ρ) mm +
        traceDistance (C.effectiveNoise.apply σ) mm := by
    have h := traceDistance_triangle (C.effectiveNoise.apply ρ) mm (C.effectiveNoise.apply σ)
    rwa [traceDistance_comm mm (C.effectiveNoise.apply σ)] at h
  have h2sqrt := two_mul_sqrt_log2_div_two ((M : ℝ) * (1 - γ) ^ (2 * L))
  linarith [hbound ρ hρ, hbound σ hσ]

/-- **Appendix F eq. (894)**:
`S_bits(ℰ(ρ) ‖ ℰ(σ)) ≤ 8 ln 2 · M (1 - γ)^(2L) · (2 / γ)^M` for `L ≥ 1`, `0 < γ ≤ γ_{l,m} ≤ 1`. -/
theorem relativeEntropyBitsReal_effectiveNoise_le_expQubit {M L : ℕ} (hL : 0 < L)
    (C : LayeredCircuitCopy (Fin M → Bool) L)
    {γ : ℝ} (hγ0 : 0 < γ)
    (γvec : Fin L → Fin M → ℝ)
    (hγ_le : ∀ l m, γ ≤ γvec l m)
    (hγ1 : ∀ l m, γvec l m ≤ 1)
    (hpre : ∀ l, (C.preChannel l).IsUnital)
    (hpost : ∀ l, (C.postChannel l).IsUnital)
    (hdepol : ∀ l, C.noiseLayer l =
      localDepolarizing M (γvec l) (fun m => (le_of_lt hγ0).trans (hγ_le l m)) (hγ1 l))
    {ρ σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    relativeEntropyBitsReal (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ) ≤
      8 * Real.log 2 * (M : ℝ) * (1 - γ) ^ (2 * L) * (2 / γ) ^ M := by
  have hge := posSemidef_sub_minEig_effectiveNoise_localDepolarizing hL C (le_of_lt hγ0)
    γvec hγ_le hγ1 hdepol hσ
  have hlam : 0 < (γ / 2) ^ M := by positivity
  have hae := relativeEntropyBitsReal_le_four_mul_traceDistance_sq_div_minEig
    (C.effectiveNoise.apply_isDensityMatrix hρ) (C.effectiveNoise.apply_isDensityMatrix hσ)
    hlam hge
  have htd := traceDistance_effectiveNoise_localDepolarizing_le C (le_of_lt hγ0) γvec hγ_le hγ1
    hpre hpost hdepol hρ hσ
  have hnn : 0 ≤ 2 * Real.log 2 * ((M : ℝ) * (1 - γ) ^ (2 * L)) := by
    have := log_two_pos
    have hpow : 0 ≤ (1 - γ) ^ (2 * L) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) L
    positivity
  have hsq : traceDistance (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ) ^ 2 ≤
      2 * Real.log 2 * ((M : ℝ) * (1 - γ) ^ (2 * L)) := by
    have h0 := traceDistance_nonneg (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ)
    have h : traceDistance (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ) ^ 2 ≤
        Real.sqrt (2 * Real.log 2 * ((M : ℝ) * (1 - γ) ^ (2 * L))) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hnn] at h
  have hinv : ((γ / 2) ^ M)⁻¹ = (2 / γ) ^ M := by
    rw [← inv_pow, inv_div]
  calc
    relativeEntropyBitsReal (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ)
      ≤ 4 * traceDistance (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ) ^ 2 /
          (γ / 2) ^ M := hae
    _ ≤ 4 * (2 * Real.log 2 * ((M : ℝ) * (1 - γ) ^ (2 * L))) / (γ / 2) ^ M :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hlam)
    _ = 8 * Real.log 2 * (M : ℝ) * (1 - γ) ^ (2 * L) * ((γ / 2) ^ M)⁻¹ := by
        rw [div_eq_mul_inv]; ring
    _ = 8 * Real.log 2 * (M : ℝ) * (1 - γ) ^ (2 * L) * (2 / γ) ^ M := by rw [hinv]

/-- Helper: monotonicity of `x ↦ x * log₂(2 / x)` on `(0, 1 / 2]` (used in Appendix F eq. (910)).
Note: the paper text (L907) writes `x log(1/x)`, whereas eq. (874) actually involves `x log₂(2/x)`,
whose derivative `(ln(2/x) - 1) / ln 2` is indeed strictly positive on all of `(0, 1/2]` since
`2 / x ≥ 4 > e`. -/
private theorem mul_logb_two_div_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    x * Real.logb 2 (2 / x) ≤ y * Real.logb 2 (2 / y) := by
  have hlog2 : 0 < Real.log 2 := log_two_pos
  unfold Real.logb
  rw [← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2)
  let g : ℝ → ℝ := fun t => t * Real.log (2 / t)
  have hmono : MonotoneOn g (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hx ht.1
      have hcont : ContinuousAt g t := by
        have h1 : ContinuousAt (fun s : ℝ => 2 / s) t :=
          continuousAt_const.div continuousAt_id (ne_of_gt htpos)
        exact continuousAt_id.mul (h1.log (ne_of_gt (div_pos two_pos htpos)))
      exact hcont.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htpos : 0 < t := lt_of_lt_of_le hx (le_of_lt ht.1)
      have h1 : HasDerivAt (fun s : ℝ => 2 / s) (-2 / t ^ 2) t := by
        have h := (hasDerivAt_inv (ne_of_gt htpos)).const_mul (2 : ℝ)
        convert h using 1
        · ext s; ring
        · ring
      have h2 : HasDerivAt (fun s : ℝ => Real.log (2 / s)) ((-2 / t ^ 2) / (2 / t)) t :=
        h1.log (ne_of_gt (div_pos two_pos htpos))
      have h3 : HasDerivAt g (1 * Real.log (2 / t) + t * ((-2 / t ^ 2) / (2 / t))) t :=
        (hasDerivAt_id t).mul h2
      exact h3.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htpos : 0 < t := lt_of_lt_of_le hx (le_of_lt ht.1)
      have htle : t ≤ 1 / 2 := (le_of_lt ht.2).trans hy
      have h1 : HasDerivAt (fun s : ℝ => 2 / s) (-2 / t ^ 2) t := by
        have h := (hasDerivAt_inv (ne_of_gt htpos)).const_mul (2 : ℝ)
        convert h using 1
        · ext s; ring
        · ring
      have h2 : HasDerivAt (fun s : ℝ => Real.log (2 / s)) ((-2 / t ^ 2) / (2 / t)) t :=
        h1.log (ne_of_gt (div_pos two_pos htpos))
      have h3 : HasDerivAt g (1 * Real.log (2 / t) + t * ((-2 / t ^ 2) / (2 / t))) t :=
        (hasDerivAt_id t).mul h2
      rw [h3.deriv]
      have hsimp : 1 * Real.log (2 / t) + t * ((-2 / t ^ 2) / (2 / t)) = Real.log (2 / t) - 1 := by
        field_simp [ne_of_gt htpos]; ring
      rw [hsimp]
      have h4 : (4 : ℝ) ≤ 2 / t := by
        rw [le_div_iff₀ htpos]; linarith
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have h1 := half_lt_log_two
        have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      have hlog : 1 ≤ Real.log (2 / t) :=
        hlog4.trans (Real.log_le_log (by norm_num) h4)
      linarith
  exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- **Appendix F eq. (910)**:
whenever `u := √(2 ln 2) √M (1 - γ)^L ≤ 1/2` (`M > 0`, `L > 0`, `0 < γ < 1`),
`S_bits(ℰ(ρ) ‖ ℰ(σ)) ≤ 2 √(2 / ln 2) √M (1 - γ)^L · [M + log₂(2 / u) + (M / 2) log₂(2 / γ)]`. -/
theorem relativeEntropyBitsReal_effectiveNoise_le_polyQubit {M L : ℕ}
    (hM : 0 < M) (hL : 0 < L)
    (C : LayeredCircuitCopy (Fin M → Bool) L)
    {γ : ℝ} (hγ0 : 0 < γ) (hγlt1 : γ < 1)
    (γvec : Fin L → Fin M → ℝ)
    (hγ_le : ∀ l m, γ ≤ γvec l m)
    (hγ1 : ∀ l m, γvec l m ≤ 1)
    (hpre : ∀ l, (C.preChannel l).IsUnital)
    (hpost : ∀ l, (C.postChannel l).IsUnital)
    (hdepol : ∀ l, C.noiseLayer l =
      localDepolarizing M (γvec l) (fun m => (le_of_lt hγ0).trans (hγ_le l m)) (hγ1 l))
    (hsmall : Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L ≤ 1 / 2)
    {ρ σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    relativeEntropyBitsReal (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ) ≤
      2 * Real.sqrt (2 / Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L *
        ((M : ℝ) +
          Real.logb 2 (2 / (Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L)) +
          ((M : ℝ) / 2) * Real.logb 2 (2 / γ)) := by
  set u : ℝ := Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L
  have hu_pos : 0 < u := by
    have := log_two_pos
    have h1mγ : 0 < 1 - γ := sub_pos.mpr hγlt1
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    positivity
  have hu_sq : u = Real.sqrt (2 * Real.log 2 * ((M : ℝ) * (1 - γ) ^ (2 * L))) := by
    have h1mγ : 0 ≤ 1 - γ := le_of_lt (sub_pos.mpr hγlt1)
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hpow : (1 - γ) ^ L = Real.sqrt ((1 - γ) ^ (2 * L)) := by
      rw [mul_comm 2 L, pow_mul, Real.sqrt_sq (pow_nonneg h1mγ L)]
    dsimp only [u]
    rw [hpow, ← Real.sqrt_mul (by linarith [log_two_pos]),
      ← Real.sqrt_mul (mul_nonneg (by linarith [log_two_pos]) hM0)]
    congr 1; ring
  have htd_le : traceDistance (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ) ≤ u := by
    rw [hu_sq]
    exact traceDistance_effectiveNoise_localDepolarizing_le C (le_of_lt hγ0) γvec hγ_le hγ1
      hpre hpost hdepol hρ hσ
  have hpref : (2 / Real.log 2) * u =
      2 * Real.sqrt (2 / Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L := by
    have hlog2 : 0 < Real.log 2 := log_two_pos
    dsimp only [u]
    have h2 : (2 / Real.log 2) * Real.sqrt (2 * Real.log 2) = 2 * Real.sqrt (2 / Real.log 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
      have hsq : Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) = Real.log 2 :=
        Real.mul_self_sqrt (le_of_lt hlog2)
      have hne : Real.sqrt (Real.log 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog2)
      field_simp [ne_of_gt hlog2, hne]
      nlinarith [hsq]
    calc
      (2 / Real.log 2) * (Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L)
        = ((2 / Real.log 2) * Real.sqrt (2 * Real.log 2)) * Real.sqrt (M : ℝ) * (1 - γ) ^ L := by
            ring
      _ = 2 * Real.sqrt (2 / Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L := by rw [h2]
  have h2γ : 1 ≤ 2 / γ := by
    rw [one_le_div hγ0]; linarith
  have hlog_2γ_nn : 0 ≤ Real.logb 2 (2 / γ) := Real.logb_nonneg (by norm_num) h2γ
  have hlog_2u_nn : 0 ≤ Real.logb 2 (2 / u) := by
    refine Real.logb_nonneg (by norm_num) ?_
    rw [one_le_div hu_pos]; linarith
  by_cases hT0 : traceDistance (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ) = 0
  · have heq := (traceDistance_eq_zero_iff _ _).mp hT0
    rw [heq]
    have h0 : relativeEntropyBitsReal (C.effectiveNoise.apply σ)
        (C.effectiveNoise.apply σ) = 0 := by
      simp [relativeEntropyBitsReal_eq_div_log_two, relativeEntropyReal]
    rw [h0]
    have hlog2 : 0 < Real.log 2 := log_two_pos
    have h1mγ : 0 ≤ 1 - γ := le_of_lt (sub_pos.mpr hγlt1)
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    positivity
  · have hTpos : 0 < traceDistance (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ) :=
      lt_of_le_of_ne (traceDistance_nonneg _ _) (Ne.symm hT0)
    have hge := posSemidef_sub_minEig_effectiveNoise_localDepolarizing hL C (le_of_lt hγ0)
      γvec hγ_le hγ1 hdepol hσ
    have hlam : 0 < (γ / 2) ^ M := by positivity
    have hw := relativeEntropyBitsReal_le_winter
      (C.effectiveNoise.apply_isDensityMatrix hρ) (C.effectiveNoise.apply_isDensityMatrix hσ)
      hlam hge hTpos (htd_le.trans hsmall)
    have hcard : Real.logb 2 (Fintype.card (Fin M → Bool) : ℝ) = (M : ℝ) := by
      simp [Fintype.card_bool, Fintype.card_fin, Real.logb_pow, Real.logb_self_eq_one]
    have hlam_log : Real.logb 2 (1 / (γ / 2) ^ M) = (M : ℝ) * Real.logb 2 (2 / γ) := by
      have heq : 1 / (γ / 2) ^ M = (2 / γ) ^ M := by rw [one_div, ← inv_pow, inv_div]
      rw [heq, Real.logb_pow]
    rw [hcard, hlam_log] at hw
    set T := traceDistance (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ)
    have hmono := mul_logb_two_div_le hTpos htd_le hsmall
    have hterm1 : T * (M : ℝ) ≤ u * (M : ℝ) :=
      mul_le_mul_of_nonneg_right htd_le (Nat.cast_nonneg M)
    have hterm3 : T * ((M : ℝ) / 2 * Real.logb 2 (2 / γ)) ≤
        u * ((M : ℝ) / 2 * Real.logb 2 (2 / γ)) :=
      mul_le_mul_of_nonneg_right htd_le (mul_nonneg (by positivity) hlog_2γ_nn)
    have hinner : T * ((M : ℝ) + Real.logb 2 (2 / T) + 1 / 2 * ((M : ℝ) * Real.logb 2 (2 / γ))) ≤
        u * ((M : ℝ) + Real.logb 2 (2 / u) + ((M : ℝ) / 2) * Real.logb 2 (2 / γ)) := by
      have h1 : T * ((M : ℝ) + Real.logb 2 (2 / T) + 1 / 2 * ((M : ℝ) * Real.logb 2 (2 / γ))) =
          T * (M : ℝ) + T * Real.logb 2 (2 / T) + T * ((M : ℝ) / 2 * Real.logb 2 (2 / γ)) := by
        ring
      have h2 : u * ((M : ℝ) + Real.logb 2 (2 / u) + ((M : ℝ) / 2) * Real.logb 2 (2 / γ)) =
          u * (M : ℝ) + u * Real.logb 2 (2 / u) + u * ((M : ℝ) / 2 * Real.logb 2 (2 / γ)) := by
        ring
      linarith
    have hlog2_pos : 0 < Real.log 2 := log_two_pos
    calc
      relativeEntropyBitsReal (C.effectiveNoise.apply ρ) (C.effectiveNoise.apply σ)
        ≤ (2 / Real.log 2) * T *
            ((M : ℝ) + Real.logb 2 (2 / T) + 1 / 2 * ((M : ℝ) * Real.logb 2 (2 / γ))) := hw
      _ = (2 / Real.log 2) *
            (T * ((M : ℝ) + Real.logb 2 (2 / T) + 1 / 2 * ((M : ℝ) * Real.logb 2 (2 / γ)))) := by
          ring
      _ ≤ (2 / Real.log 2) *
            (u * ((M : ℝ) + Real.logb 2 (2 / u) + ((M : ℝ) / 2) * Real.logb 2 (2 / γ))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ((2 / Real.log 2) * u) *
            ((M : ℝ) + Real.logb 2 (2 / u) + ((M : ℝ) / 2) * Real.logb 2 (2 / γ)) := by ring
      _ = 2 * Real.sqrt (2 / Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L *
            ((M : ℝ) + Real.logb 2 (2 / u) + ((M : ℝ) / 2) * Real.logb 2 (2 / γ)) := by
          rw [hpref]

/-- Helper: algebraic simplification relating the bracket in eq. (910) to the bracket in eq. (916)
and eq. (931). -/
private theorem polyQubit_bracket_le {M L : ℕ} (hM : 0 < M) {γ : ℝ} (hγlt1 : γ < 1) :
    (M : ℝ) +
        Real.logb 2 (2 / (Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L)) +
        ((M : ℝ) / 2) * Real.logb 2 (2 / γ) ≤
      (L : ℝ) * Real.logb 2 (2 / (1 - γ)) + (M : ℝ) -
        (1 / 2) * Real.logb 2 ((M : ℝ) * Real.log 2 / 2) +
        ((M : ℝ) / 2) * Real.logb 2 (2 / γ) := by
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγlt1
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have harg :
      2 / (Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L) =
        (1 / (1 - γ)) ^ L / Real.sqrt ((M : ℝ) * Real.log 2 / 2) := by
    have hsqrt_eq : Real.sqrt ((M : ℝ) * Real.log 2 / 2) =
        Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) / 2 := by
      have h1 : (M : ℝ) * Real.log 2 / 2 = (2 * Real.log 2 * (M : ℝ)) / 4 := by ring
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), h4]
    rw [hsqrt_eq, one_div, inv_pow]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.log 2)),
      ne_of_gt (Real.sqrt_pos.mpr hM'), ne_of_gt (pow_pos h1mγ L)]
  have hlog_eq :
      Real.logb 2 (2 / (Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L)) =
        (L : ℝ) * Real.logb 2 (1 / (1 - γ)) -
          (1 / 2) * Real.logb 2 ((M : ℝ) * Real.log 2 / 2) := by
    rw [harg, Real.logb_div (ne_of_gt (pow_pos (div_pos one_pos h1mγ) L))
      (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),
      Real.logb_pow, Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  rw [hlog_eq]
  have hstep : Real.logb 2 (1 / (1 - γ)) ≤ Real.logb 2 (2 / (1 - γ)) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos one_pos h1mγ)
      (div_le_div_of_nonneg_right (by norm_num) (le_of_lt h1mγ))
  have hLstep : (L : ℝ) * Real.logb 2 (1 / (1 - γ)) ≤ (L : ℝ) * Real.logb 2 (2 / (1 - γ)) :=
    mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg L)
  linarith

/-- Helper: `2 √(2 / ln 2) √M (1 - γ)^L = (√(8 M) (1 - γ)^L) / √(ln 2)`. -/
private theorem polyQubit_prefactor_eq {M L : ℕ} {γ : ℝ} :
    2 * Real.sqrt (2 / Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L =
      Real.sqrt (8 * (M : ℝ)) * (1 - γ) ^ L / Real.sqrt (Real.log 2) := by
  have h8 : Real.sqrt (8 * (M : ℝ)) = 2 * Real.sqrt 2 * Real.sqrt (M : ℝ) := by
    have h4 : (8 : ℝ) * (M : ℝ) = 4 * (2 * (M : ℝ)) := by ring
    have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), hs4]
    ring
  rw [Real.sqrt_div (by norm_num), h8]
  ring

/-- Helper: Appendix C eq. (731) sum form without selecting `nStar`, for direct use in Appendix F
eqs. (924) & (931). -/
private theorem sampling_bound_stdDev_sum {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 0 < obsDistinguishability observables ρ σ - 2 * bMax)
    (hσMax : 0 < σMax)
    (hFpos : ∀ n : Fin N, 0 < fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) :
    Real.logb 2
        ((1 - 1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ^ 2)⁻¹) ≤
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) := by
  have hDF := purifiedDistance_distortedState_ge_of_boundedBiasStdDev S hbound hρ_mem hσ_mem
    hρ hσ hobs_ne hsep
  set α : ℝ := 1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)
  have hα_gt1 : 1 < α := by
    have : 0 < 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax) := by positivity
    linarith
  have hα_pos : 0 < α := by linarith
  have hτ₁ := S.isDensityMatrix_distortedState hρ
  have hτ₂ := S.isDensityMatrix_distortedState hσ
  have hsq : (1 / α) ^ 2 ≤ purifiedDistance (S.distortedState ρ) (S.distortedState σ) ^ 2 := by
    nlinarith [div_pos one_pos hα_pos]
  rw [purifiedDistance_eq_sqrt, Real.sq_sqrt (sub_nonneg.mpr (fidelity_le_one hτ₁ hτ₂))] at hsq
  simp only [QEMStrategy.distortedState_eq_tensorProd] at hsq
  rw [fidelity_tensorProdMatrix (fun n => ((S.noise n).apply_isDensityMatrix hρ).posSemidef)
      (fun n => ((S.noise n).apply_isDensityMatrix hσ).posSemidef)] at hsq
  have hprod_le : ∏ n : Fin N, fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ) ≤
      1 - 1 / α ^ 2 := by
    rw [one_div, inv_pow, ← one_div] at hsq
    linarith
  have hprod_pos : 0 < ∏ n : Fin N, fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ) :=
    Finset.prod_pos fun n _ => hFpos n
  have h1m_pos : 0 < 1 - 1 / α ^ 2 := by
    have : 1 / α ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hα_pos)).mpr (by nlinarith)
    linarith
  have hinv_le : (1 - 1 / α ^ 2)⁻¹ ≤
      1 / ∏ n : Fin N, fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ) := by
    conv_rhs => rw [one_div]
    exact inv_anti₀ hprod_pos hprod_le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr h1m_pos) hinv_le
  have hprod_log :
      Real.logb 2 (1 / ∏ n : Fin N, fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) =
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) := by
    unfold Real.logb
    rw [one_div, Real.log_inv, Real.log_prod (fun n _ => ne_of_gt (hFpos n)),
      ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => by rw [one_div, Real.log_inv]
  linarith

/-- Helper: every copy of an `L ≥ 1` local depolarizing layered circuit yields full-rank distorted
states, hence `SupportLE` and positive fidelity between any two density matrices. -/
private theorem supportLE_and_fidelity_pos_localDepolarizing {M N L : ℕ} (hL : 0 < L)
    (S : QEMStrategy (Fin M → Bool) N)
    (circuits : Fin N → LayeredCircuitCopy (Fin M → Bool) L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    {γ : ℝ} (hγ0 : 0 < γ)
    (γvec : Fin N → Fin L → Fin M → ℝ)
    (hγ_le : ∀ n l m, γ ≤ γvec n l m)
    (hγ1 : ∀ n l m, γvec n l m ≤ 1)
    (hdepol : ∀ n l, (circuits n).noiseLayer l =
      localDepolarizing M (γvec n l) (fun m => (le_of_lt hγ0).trans (hγ_le n l m)) (hγ1 n l))
    {ρ σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (∀ n : Fin N, SupportLE ((S.noise n).apply ρ) ((S.noise n).apply σ)) ∧
      (∀ n : Fin N, 0 < fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) := by
  have hsupp : ∀ n : Fin N, SupportLE ((S.noise n).apply ρ) ((S.noise n).apply σ) := fun n => by
    rw [hnoise n]
    exact supportLE_of_posDef (posDef_of_minEig_lower (by positivity)
      (posSemidef_sub_minEig_effectiveNoise_localDepolarizing hL (circuits n) (le_of_lt hγ0)
        (γvec n) (hγ_le n) (hγ1 n) (hdepol n) hσ))
  exact ⟨hsupp, fun n => fidelity_pos_of_supportLE ((S.noise n).apply_isDensityMatrix hρ)
    ((S.noise n).apply_isDensityMatrix hσ) (hsupp n)⟩

/-- **Appendix F eq. (900)** (alternative accuracy–probability bound diverging as `ε → 0`):
`N ≥ log₂(1 / (4ε(1-ε))) · ((γ/2)^M / (8 ln 2 · M (1 - γ)^(2L)))`. -/
theorem sampling_bound_layer_alt_expQubit {M N L : ℕ}
    (hM : 0 < M) (hL : 0 < L)
    (S : QEMStrategy (Fin M → Bool) N)
    (circuits : Fin N → LayeredCircuitCopy (Fin M → Bool) L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    {γ : ℝ} (hγ0 : 0 < γ) (hγlt1 : γ < 1)
    (γvec : Fin N → Fin L → Fin M → ℝ)
    (hγ_le : ∀ n l m, γ ≤ γvec n l m)
    (hγ1 : ∀ n l m, γvec n l m ≤ 1)
    (hpre : ∀ n l, ((circuits n).preChannel l).IsUnital)
    (hpost : ∀ n l, ((circuits n).postChannel l).IsUnital)
    (hdepol : ∀ n l, (circuits n).noiseLayer l =
      localDepolarizing M (γvec n l) (fun m => (le_of_lt hγ0).trans (hγ_le n l m)) (hγ1 n l))
    {states observables : Set (Matrix (Fin M → Bool) (Fin M → Bool) ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ σ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Real.logb 2 (1 / (4 * ε * (1 - ε))) *
        ((γ / 2) ^ M / (8 * Real.log 2 * (M : ℝ) * (1 - γ) ^ (2 * L))) ≤
      (N : ℝ) := by
  have htd := traceDistance_distortedState_ge_of_achievesAccuracy S hacc hρ_mem hσ_mem hρ hσ
    hobs_ne hsep
  obtain ⟨hsupp, hFpos⟩ := supportLE_and_fidelity_pos_localDepolarizing hL S circuits hnoise hγ0
    γvec hγ_le hγ1 hdepol hρ hσ
  have hsum := sampling_bound_fidelity_of_traceDistance S.noise hρ hσ hε0 hε1 htd hFpos
  set B : ℝ := 8 * Real.log 2 * (M : ℝ) * (1 - γ) ^ (2 * L) * (2 / γ) ^ M
  have hB_pos : 0 < B := by
    have := log_two_pos; have : 0 < 1 - γ := sub_pos.mpr hγlt1; positivity
  have hle_sum : ∑ n : Fin N,
      Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) ≤ (N : ℝ) * B := by
    calc
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ))
        ≤ ∑ _n : Fin N, B := Finset.sum_le_sum fun n _ => by
            have h1 := logb_inv_fidelity_le_relativeEntropyBitsReal
              ((S.noise n).apply_isDensityMatrix hρ) ((S.noise n).apply_isDensityMatrix hσ)
              (hsupp n)
            rw [hnoise n] at h1 ⊢
            exact h1.trans (relativeEntropyBitsReal_effectiveNoise_le_expQubit hL (circuits n)
              hγ0 (γvec n) (hγ_le n) (hγ1 n) (hpre n) (hpost n) (hdepol n) hρ hσ)
      _ = (N : ℝ) * B := by simp
  have hdiv : Real.logb 2 (1 / (4 * ε * (1 - ε))) / B ≤ (N : ℝ) :=
    (div_le_iff₀ hB_pos).mpr (hsum.trans hle_sum)
  have hrew : Real.logb 2 (1 / (4 * ε * (1 - ε))) / B =
      Real.logb 2 (1 / (4 * ε * (1 - ε))) *
        ((γ / 2) ^ M / (8 * Real.log 2 * (M : ℝ) * (1 - γ) ^ (2 * L))) := by
    dsimp only [B]; rw [div_eq_mul_inv, mul_inv, ← inv_pow, inv_div]; ring
  rwa [← hrew]

private theorem polyQubit_K_pos {M L : ℕ} (hM : 0 < M) {γ : ℝ} (hγ0 : 0 < γ) (hγlt1 : γ < 1)
    (hsmall : Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L ≤ 1 / 2) :
    0 < (L : ℝ) * Real.logb 2 (2 / (1 - γ)) + (M : ℝ) -
      (1 / 2) * Real.logb 2 ((M : ℝ) * Real.log 2 / 2) +
      ((M : ℝ) / 2) * Real.logb 2 (2 / γ) := by
  have hbr := polyQubit_bracket_le (L := L) hM hγlt1
  have hu_pos : 0 < Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L := by
    have := log_two_pos; have : 0 < 1 - γ := sub_pos.mpr hγlt1; positivity
  have h1 : 0 < Real.logb 2
      (2 / (Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L)) :=
    Real.logb_pos (by norm_num) (by rw [one_lt_div hu_pos]; linarith)
  have h2 : 0 ≤ Real.logb 2 (2 / γ) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hγ0]; linarith)
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM2 : 0 ≤ ((M : ℝ) / 2) * Real.logb 2 (2 / γ) := by positivity
  linarith

/-- **Appendix F eq. (916)** (alternative polynomial-in-`M` accuracy–probability bound diverging
as `ε → 0`):
`N ≥ log₂(1 / (4ε(1-ε))) · (√(ln 2) / (√(8 M) (1 - γ)^L)) ·`
`  [L log₂(2 / (1 - γ)) + M - (1/2) log₂(M ln 2 / 2) + (M / 2) log₂(2 / γ)]⁻¹`. -/
theorem sampling_bound_layer_alt_polyQubit {M N L : ℕ}
    (hM : 0 < M) (hL : 0 < L)
    (S : QEMStrategy (Fin M → Bool) N)
    (circuits : Fin N → LayeredCircuitCopy (Fin M → Bool) L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    {γ : ℝ} (hγ0 : 0 < γ) (hγlt1 : γ < 1)
    (γvec : Fin N → Fin L → Fin M → ℝ)
    (hγ_le : ∀ n l m, γ ≤ γvec n l m)
    (hγ1 : ∀ n l m, γvec n l m ≤ 1)
    (hpre : ∀ n l, ((circuits n).preChannel l).IsUnital)
    (hpost : ∀ n l, ((circuits n).postChannel l).IsUnital)
    (hdepol : ∀ n l, (circuits n).noiseLayer l =
      localDepolarizing M (γvec n l) (fun m => (le_of_lt hγ0).trans (hγ_le n l m)) (hγ1 n l))
    (hsmall : Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L ≤ 1 / 2)
    {states observables : Set (Matrix (Fin M → Bool) (Fin M → Bool) ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ σ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Real.logb 2 (1 / (4 * ε * (1 - ε))) *
        (Real.sqrt (Real.log 2) / (Real.sqrt (8 * (M : ℝ)) * (1 - γ) ^ L)) *
        ((L : ℝ) * Real.logb 2 (2 / (1 - γ)) + (M : ℝ) -
          (1 / 2) * Real.logb 2 ((M : ℝ) * Real.log 2 / 2) +
          ((M : ℝ) / 2) * Real.logb 2 (2 / γ))⁻¹ ≤
      (N : ℝ) := by
  have htd := traceDistance_distortedState_ge_of_achievesAccuracy S hacc hρ_mem hσ_mem hρ hσ
    hobs_ne hsep
  obtain ⟨hsupp, hFpos⟩ := supportLE_and_fidelity_pos_localDepolarizing hL S circuits hnoise hγ0
    γvec hγ_le hγ1 hdepol hρ hσ
  have hsum := sampling_bound_fidelity_of_traceDistance S.noise hρ hσ hε0 hε1 htd hFpos
  set K : ℝ := (L : ℝ) * Real.logb 2 (2 / (1 - γ)) + (M : ℝ) -
      (1 / 2) * Real.logb 2 ((M : ℝ) * Real.log 2 / 2) + ((M : ℝ) / 2) * Real.logb 2 (2 / γ)
  set P : ℝ := Real.sqrt (8 * (M : ℝ)) * (1 - γ) ^ L / Real.sqrt (Real.log 2)
  have hP_pos : 0 < P := by
    have := log_two_pos; have : 0 < 1 - γ := sub_pos.mpr hγlt1; positivity
  have hK_pos : 0 < K := polyQubit_K_pos hM hγ0 hγlt1 hsmall
  have hbr := polyQubit_bracket_le (L := L) hM hγlt1
  have hle_sum : ∑ n : Fin N,
      Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) ≤
      (N : ℝ) * (P * K) := by
    calc
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ))
        ≤ ∑ _n : Fin N, (P * K) := Finset.sum_le_sum fun n _ => by
            have h1 := logb_inv_fidelity_le_relativeEntropyBitsReal
              ((S.noise n).apply_isDensityMatrix hρ) ((S.noise n).apply_isDensityMatrix hσ)
              (hsupp n)
            rw [hnoise n] at h1 ⊢
            have h2 := relativeEntropyBitsReal_effectiveNoise_le_polyQubit hM hL (circuits n)
              hγ0 hγlt1 (γvec n) (hγ_le n) (hγ1 n) (hpre n) (hpost n) (hdepol n) hsmall hρ hσ
            rw [polyQubit_prefactor_eq] at h2
            exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hbr (le_of_lt hP_pos)))
      _ = (N : ℝ) * (P * K) := by simp
  have hdiv : Real.logb 2 (1 / (4 * ε * (1 - ε))) / (P * K) ≤ (N : ℝ) :=
    (div_le_iff₀ (mul_pos hP_pos hK_pos)).mpr (hsum.trans hle_sum)
  have hrew : Real.logb 2 (1 / (4 * ε * (1 - ε))) / (P * K) =
      Real.logb 2 (1 / (4 * ε * (1 - ε))) *
        (Real.sqrt (Real.log 2) / (Real.sqrt (8 * (M : ℝ)) * (1 - γ) ^ L)) * K⁻¹ := by
    dsimp only [P]; rw [div_eq_mul_inv, mul_inv, inv_div]; ring
  rwa [← hrew]

/-- **Appendix F eq. (924)** (alternative bias–stdDev bound diverging as `σMax → 0`):
`N ≥ log₂((1 - (1 + 2 σMax / (D_𝕆(ρ, σ) - 2 bMax))⁻²)⁻¹) · ((γ/2)^M / (8 ln 2 · M (1 - γ)^(2L)))`.
-/
theorem sampling_bound_layer_stdDev_alt_expQubit {M N L : ℕ}
    (hM : 0 < M) (hL : 0 < L)
    (S : QEMStrategy (Fin M → Bool) N)
    (circuits : Fin N → LayeredCircuitCopy (Fin M → Bool) L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    {γ : ℝ} (hγ0 : 0 < γ) (hγlt1 : γ < 1)
    (γvec : Fin N → Fin L → Fin M → ℝ)
    (hγ_le : ∀ n l m, γ ≤ γvec n l m)
    (hγ1 : ∀ n l m, γvec n l m ≤ 1)
    (hpre : ∀ n l, ((circuits n).preChannel l).IsUnital)
    (hpost : ∀ n l, ((circuits n).postChannel l).IsUnital)
    (hdepol : ∀ n l, (circuits n).noiseLayer l =
      localDepolarizing M (γvec n l) (fun m => (le_of_lt hγ0).trans (hγ_le n l m)) (hγ1 n l))
    {states observables : Set (Matrix (Fin M → Bool) (Fin M → Bool) ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 0 < obsDistinguishability observables ρ σ - 2 * bMax)
    (hσMax : 0 < σMax) :
    Real.logb 2
        ((1 - 1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ^ 2)⁻¹) *
        ((γ / 2) ^ M / (8 * Real.log 2 * (M : ℝ) * (1 - γ) ^ (2 * L))) ≤
      (N : ℝ) := by
  obtain ⟨hsupp, hFpos⟩ := supportLE_and_fidelity_pos_localDepolarizing hL S circuits hnoise hγ0
    γvec hγ_le hγ1 hdepol hρ hσ
  have hsum := sampling_bound_stdDev_sum S hbound hρ_mem hσ_mem hρ hσ hobs_ne hsep hσMax hFpos
  set B : ℝ := 8 * Real.log 2 * (M : ℝ) * (1 - γ) ^ (2 * L) * (2 / γ) ^ M
  have hB_pos : 0 < B := by
    have := log_two_pos; have : 0 < 1 - γ := sub_pos.mpr hγlt1; positivity
  have hle_sum : ∑ n : Fin N,
      Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) ≤ (N : ℝ) * B := by
    calc
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ))
        ≤ ∑ _n : Fin N, B := Finset.sum_le_sum fun n _ => by
            have h1 := logb_inv_fidelity_le_relativeEntropyBitsReal
              ((S.noise n).apply_isDensityMatrix hρ) ((S.noise n).apply_isDensityMatrix hσ)
              (hsupp n)
            rw [hnoise n] at h1 ⊢
            exact h1.trans (relativeEntropyBitsReal_effectiveNoise_le_expQubit hL (circuits n)
              hγ0 (γvec n) (hγ_le n) (hγ1 n) (hpre n) (hpost n) (hdepol n) hρ hσ)
      _ = (N : ℝ) * B := by simp
  have hdiv : Real.logb 2
      ((1 - 1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ^ 2)⁻¹) /
      B ≤ (N : ℝ) :=
    (div_le_iff₀ hB_pos).mpr (hsum.trans hle_sum)
  have hrew : Real.logb 2
      ((1 - 1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ^ 2)⁻¹) / B =
      Real.logb 2
        ((1 - 1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ^ 2)⁻¹) *
        ((γ / 2) ^ M / (8 * Real.log 2 * (M : ℝ) * (1 - γ) ^ (2 * L))) := by
    dsimp only [B]; rw [div_eq_mul_inv, mul_inv, ← inv_pow, inv_div]; ring
  rwa [← hrew]

/-- **Appendix F eq. (931)** (alternative polynomial-in-`M` bias–stdDev bound diverging as
`σMax → 0`):
`N ≥ log₂((1 - (1 + 2 σMax / (D_𝕆(ρ, σ) - 2 bMax))⁻²)⁻¹) · (√(ln 2) / (√(8 M) (1 - γ)^L)) ·`
`  [L log₂(2 / (1 - γ)) + M - (1/2) log₂(M ln 2 / 2) + (M / 2) log₂(2 / γ)]⁻¹`. -/
theorem sampling_bound_layer_stdDev_alt_polyQubit {M N L : ℕ}
    (hM : 0 < M) (hL : 0 < L)
    (S : QEMStrategy (Fin M → Bool) N)
    (circuits : Fin N → LayeredCircuitCopy (Fin M → Bool) L)
    (hnoise : ∀ n, S.noise n = (circuits n).effectiveNoise)
    {γ : ℝ} (hγ0 : 0 < γ) (hγlt1 : γ < 1)
    (γvec : Fin N → Fin L → Fin M → ℝ)
    (hγ_le : ∀ n l m, γ ≤ γvec n l m)
    (hγ1 : ∀ n l m, γvec n l m ≤ 1)
    (hpre : ∀ n l, ((circuits n).preChannel l).IsUnital)
    (hpost : ∀ n l, ((circuits n).postChannel l).IsUnital)
    (hdepol : ∀ n l, (circuits n).noiseLayer l =
      localDepolarizing M (γvec n l) (fun m => (le_of_lt hγ0).trans (hγ_le n l m)) (hγ1 n l))
    (hsmall : Real.sqrt (2 * Real.log 2) * Real.sqrt (M : ℝ) * (1 - γ) ^ L ≤ 1 / 2)
    {states observables : Set (Matrix (Fin M → Bool) (Fin M → Bool) ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ σ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ}
    (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 0 < obsDistinguishability observables ρ σ - 2 * bMax)
    (hσMax : 0 < σMax) :
    Real.logb 2
        ((1 - 1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ^ 2)⁻¹) *
        (Real.sqrt (Real.log 2) / (Real.sqrt (8 * (M : ℝ)) * (1 - γ) ^ L)) *
        ((L : ℝ) * Real.logb 2 (2 / (1 - γ)) + (M : ℝ) -
          (1 / 2) * Real.logb 2 ((M : ℝ) * Real.log 2 / 2) +
          ((M : ℝ) / 2) * Real.logb 2 (2 / γ))⁻¹ ≤
      (N : ℝ) := by
  obtain ⟨hsupp, hFpos⟩ := supportLE_and_fidelity_pos_localDepolarizing hL S circuits hnoise hγ0
    γvec hγ_le hγ1 hdepol hρ hσ
  have hsum := sampling_bound_stdDev_sum S hbound hρ_mem hσ_mem hρ hσ hobs_ne hsep hσMax hFpos
  set K : ℝ := (L : ℝ) * Real.logb 2 (2 / (1 - γ)) + (M : ℝ) -
      (1 / 2) * Real.logb 2 ((M : ℝ) * Real.log 2 / 2) + ((M : ℝ) / 2) * Real.logb 2 (2 / γ)
  set P : ℝ := Real.sqrt (8 * (M : ℝ)) * (1 - γ) ^ L / Real.sqrt (Real.log 2)
  have hP_pos : 0 < P := by
    have := log_two_pos; have : 0 < 1 - γ := sub_pos.mpr hγlt1; positivity
  have hK_pos : 0 < K := polyQubit_K_pos hM hγ0 hγlt1 hsmall
  have hbr := polyQubit_bracket_le (L := L) hM hγlt1
  have hle_sum : ∑ n : Fin N,
      Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) ≤
      (N : ℝ) * (P * K) := by
    calc
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ))
        ≤ ∑ _n : Fin N, (P * K) := Finset.sum_le_sum fun n _ => by
            have h1 := logb_inv_fidelity_le_relativeEntropyBitsReal
              ((S.noise n).apply_isDensityMatrix hρ) ((S.noise n).apply_isDensityMatrix hσ)
              (hsupp n)
            rw [hnoise n] at h1 ⊢
            have h2 := relativeEntropyBitsReal_effectiveNoise_le_polyQubit hM hL (circuits n)
              hγ0 hγlt1 (γvec n) (hγ_le n) (hγ1 n) (hpre n) (hpost n) (hdepol n) hsmall hρ hσ
            rw [polyQubit_prefactor_eq] at h2
            exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hbr (le_of_lt hP_pos)))
      _ = (N : ℝ) * (P * K) := by simp
  have hdiv : Real.logb 2
      ((1 - 1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ^ 2)⁻¹) /
      (P * K) ≤ (N : ℝ) :=
    (div_le_iff₀ (mul_pos hP_pos hK_pos)).mpr (hsum.trans hle_sum)
  have hrew : Real.logb 2
      ((1 - 1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ^ 2)⁻¹) /
      (P * K) =
      Real.logb 2
        ((1 - 1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ^ 2)⁻¹) *
        (Real.sqrt (Real.log 2) / (Real.sqrt (8 * (M : ℝ)) * (1 - γ) ^ L)) * K⁻¹ := by
    dsimp only [P]; rw [div_eq_mul_inv, mul_inv, inv_div]; ring
  rwa [← hrew]

end Papers.arxiv_2208_09178

end
