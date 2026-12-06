module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas, "Exact
   SDP Formulation for Discrete-Time Covariance Steering with Wasserstein Terminal Cost",
   arXiv:2205.10740, https://arxiv.org/abs/2205.10740. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10740.RandomizedPolicy

import PaperLib.Analysis.Matrix.WeightedGeometricMean
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Exact SDP Formulation of Discrete-Time Covariance Steering (Section 5, Part 1)

Formalizes the NLP-to-SDP reduction in Section 5 of Balci–Bakolas (`arXiv:2205.10740v1`):
the finite-dimensional NLP (Eqs. (20)–(21)) over randomized state-feedback policies `Π₂`,
Lemma 2 (Schur complement LMI equivalence `∃ Q ⪰ 0, X = N Y⁻¹ Nᵀ + Q ↔ [X, N; Nᵀ, Y] ⪰ 0`),
Lemma 3 (variational SDP epigraph for `φ(M, N) = -tr((√M N √M)^{1/2})` via Loewner–Heinz
monotonicity of `X ↦ X^{1/2}`, repairing the non-monotone `X ↦ X²` proof gap and requiring
`M ≻ 0`), the standard SDP formulation (Eqs. (28)–(29)), Remark 3 (mean/covariance
separability into an equality-constrained convex QP and covariance SDP), and Theorem 2
(exact infimum equivalence, bidirectional minimizer correspondence, and uniqueness of the
mean-steering variables `(v, μ)`).

## Main declarations

- `nlpObjective`, `realObjective_randomized_eq_nlpObjective`: NLP objective Eq. (21) and exact
  equivalence with Problem 1 over `Π₂`.
- `exists_posSemidef_sub_quad_iff_fromBlocks`: Lemma 2.
- `buresNegTrace`, `buresLmiSet`, `buresNegTrace_eq_sInf`, `isLeast_buresNegTrace`: Lemma 3 with
  exact minimizer `L⋆ = (√M N √M)^{1/2}`.
- `SdpFeasible`, `sdpObjective`, `sdpMeanObjective`, `sdpCovObjective`,
  `sdpObjective_eq_mean_add_cov`: SDP formulation Eqs. (28)–(29) and Remark 3 separability.
- `SdpFeasible.ofRandomized`, `SdpFeasible.toRandomized`,
  `SdpFeasible.toRandomized_eq_inv_of_posDef`, `sInf_sdpObjective_eq_sInf_nlpObjective`,
  `sdp_nlp_minimizer_equivalence`, `sdp_nlp_mean_eq_of_minimizers`,
  `strictConvexOn_sdpMeanObjective`: Theorem 2.

## Source correspondence

- `main.tex` (`\label{s:SDP-statefeedback}`, lines 387–554):
  - Eqs. `\eqref{eq:problem-NLP-beforeSDP}`, `\eqref{eq:objective-NLP-beforeSDP}`:
    `nlpObjective`, `realObjective_randomized_eq_nlpObjective`.
  - Eqs. `\eqref{eq:Pkdef}`, `\eqref{eq:MKdef}`, `\eqref{eq:nonlinear-equality-partA}`:
    `SdpFeasible`, `SdpFeasible.ofRandomized`.
  - Lemma 2: `exists_posSemidef_sub_quad_iff_fromBlocks`.
  - Lemma 3: `buresNegTrace`, `buresLmiSet`,
    `isLeast_buresNegTrace`, `buresNegTrace_eq_sInf`.
  - Eqs. `\eqref{problem:sdp-formulation}`–(29): `SdpFeasible`, `sdpObjective`.
  - Theorem 2:
    `sInf_sdpObjective_eq_sInf_nlpObjective`, `sdp_nlp_minimizer_equivalence`,
    `sdp_nlp_mean_eq_of_minimizers`.
  - Remark 3: `sdpMeanObjective`, `sdpCovObjective`,
    `sdpObjective_eq_mean_add_cov`, `sdp_separable_sInf`, `sdpMeanObjective_strictConvex`.

## Formalization Notes

- Eq. `\eqref{eq:objective-NLP-beforeSDP}` (`main.tex` line 407) omits the transpose on the
  second `K_k`, writing `K_k Σ_k K_k + Q_k` instead of `K_k Σ_k K_kᵀ + Q_k`.
- Lemma 3 (`main.tex` lines 454–498) states `M ∈ S_n^+` while forming `M^{-1/2}` (requiring
  `M ≻ 0`), and justifies `(√M N √M)^{1/2} ⪰ L ⇔ √M N √M ⪰ L²` by claiming `X ↦ X²` is
  Loewner-monotone on `S_n^+` (false for `n ≥ 2`; only the reverse implication holds via
  Loewner–Heinz monotonicity of `X ↦ X^{1/2}`, which suffices for the minimum value and
  attaining minimizer `L⋆ = (√M N √M)^{1/2}`).
- Theorem 2 (`main.tex` lines 523–542) implicitly assumes `Σ_k'' ≻ 0` when writing
  `(Σ_k'')⁻¹` and implies uniqueness of minimizers; the covariance block may have multiple
  minimizers in general (`WitnessesAndErrata`), whereas `(v, μ)` is unique whenever `R_k ≻ 0`
  and `λ ≥ 0`, and recovery holds unconditionally with `covariancePseudoInverse` (reducing to
  `(Σ_k'')⁻¹` whenever `Σ_k'' ≻ 0`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2205_10740

/-! ### 1. Finite-Dimensional NLP Objective over `Π₂` (Eqs. (20)–(21)) -/

section NlpFormulation

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Finite-dimensional NLP objective `J_NLP` from Eq. `\eqref{eq:objective-NLP-beforeSDP}`
(with the corrected transpose `K_k Σ_k K_kᵀ + Q_k`):
`∑_k (v_kᵀ R_k v_k + tr(R_k (K_k Σ_k K_kᵀ + Q_k))) + λ (‖μ_N - μ_d‖² + tr(Σ_N + Σ_d) -
2 tr((√Σ_d Σ_N √Σ_d)^{1/2}))`. -/
def nlpObjective (P : CovarianceSteeringProblem N ι κ) (π : RandomizedPolicy N ι κ) : ℝ :=
  (∑ k : Fin N,
    (⟪π.v k, (P.R k).toEuclideanLin (π.v k)⟫_ℝ +
      (P.R k * randControlCov P π.K π.Q k).trace)) +
  P.lam * (‖stateMean P π.v (Fin.last N) - P.μd‖ ^ 2 +
    (randStateCov P π.K π.Q (Fin.last N) + P.Sd).trace -
    2 * (CFC.sqrt (CFC.sqrt P.Sd * randStateCov P π.K π.Q (Fin.last N) * CFC.sqrt P.Sd)).trace)

lemma nlpObjective_def (P : CovarianceSteeringProblem N ι κ) (π : RandomizedPolicy N ι κ) :
    nlpObjective P π =
      (∑ k : Fin N,
        (⟪π.v k, (P.R k).toEuclideanLin (π.v k)⟫_ℝ +
          (P.R k * randControlCov P π.K π.Q k).trace)) +
      P.lam * (‖stateMean P π.v (Fin.last N) - P.μd‖ ^ 2 +
        (randStateCov P π.K π.Q (Fin.last N) + P.Sd).trace -
        2 * (CFC.sqrt
          (CFC.sqrt P.Sd * randStateCov P π.K π.Q (Fin.last N) * CFC.sqrt P.Sd)).trace) := by
  rfl

/-- Exact equivalence between Problem 1's stochastic objective `realObjective` over `Π₂` and
the finite-dimensional NLP objective `nlpObjective` (Eqs. (20)–(21)). -/
theorem realObjective_randomized_eq_nlpObjective (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (hSd : P.Sd.PosSemidef)
    (π : RandomizedPolicy N ι κ) :
    realObjective P (π.toCausalPolicy P) = nlpObjective P π := by
  have hrun : realRunningCost P (π.toCausalPolicy P) =
      ∑ k : Fin N,
        (⟪π.v k, (P.R k).toEuclideanLin (π.v k)⟫_ℝ +
          (P.R k * randControlCov P π.K π.Q k).trace) := by
    rw [realRunningCost_eq_sum_moment P (π.toCausalPolicy P) (memLp_controlSeq_randomized P π)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_controlSeq_randomized P hS₀ hW π k, covMatrix_controlSeq_randomized P hS₀ hW π k]
  have hSN_psd := posSemidef_randStateCov P hS₀ hW π.K π.posSemidef_Q (Fin.last N)
  have hterm := realTerminalCost_of_gaussian P (π.toCausalPolicy P)
    (stateMean P π.v (Fin.last N)) hSN_psd hSd
    (map_stateSeq_randomized P hS₀ hW π (Fin.last N))
  rw [MeasureTheory.gaussianWassersteinSq_comm hSN_psd hSd, TauCeti.gaussianWassersteinSq_def,
    norm_sub_rev] at hterm
  rw [realObjective_def, nlpObjective_def, hrun, hterm, Matrix.trace_add]
  ring

end NlpFormulation

/-! ### 2. Lemma 2: Schur Complement LMI Equivalence -/

section Lemma2

/-- Lemma 2: for `Y ∈ S_m^{++}` and `N ∈ ℝ^{n × m}`, there
exists `Q ∈ S_n^+` such that `X = N Y⁻¹ Nᵀ + Q` if and only if
`[X, N; Nᵀ, Y] ⪰ 0`. (Note `X ∈ S_n^+` follows automatically from either side.) -/
theorem exists_posSemidef_sub_quad_iff_fromBlocks
    {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]
    (X : Matrix n n ℝ) {Y : Matrix m m ℝ} (hY : Y.PosDef) (N : Matrix n m ℝ) :
    (∃ Q : Matrix n n ℝ, Q.PosSemidef ∧ X = N * Y⁻¹ * Nᵀ + Q) ↔
      (Matrix.fromBlocks X N Nᵀ Y).PosSemidef := by
  let _ : Invertible Y := hY.isUnit.invertible
  have hschur : (Matrix.fromBlocks X N Nᵀ Y).PosSemidef ↔ (X - N * Y⁻¹ * Nᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hY.fromBlocks₂₂ X N
  rw [hschur]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    simpa only [add_sub_cancel_left] using hQ
  · intro hsub
    exact ⟨X - N * Y⁻¹ * Nᵀ, hsub, by abel⟩

/-- Corollary of Lemma 2: whenever `[X, N; Nᵀ, Y] ⪰ 0` and `Y ≻ 0`, `X` is positive
semidefinite automatically. -/
theorem posSemidef_of_fromBlocks_posSemidef
    {m n : Type*} [Finite m] [Finite n]
    {X : Matrix n n ℝ} {Y : Matrix m m ℝ} (hY : Y.PosDef) {N : Matrix n m ℝ}
    (hblk : (Matrix.fromBlocks X N Nᵀ Y).PosSemidef) :
    X.PosSemidef := by
  classical
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨Q, hQ, rfl⟩ := (exists_posSemidef_sub_quad_iff_fromBlocks X hY N).mpr hblk
  have hYinv : Y⁻¹.PosSemidef := hY.inv.posSemidef
  have hquad : (N * Y⁻¹ * Nᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hYinv.mul_mul_conjTranspose_same N
  exact hquad.add hQ

end Lemma2

/-! ### 3. Lemma 3: Variational SDP Epigraph for `φ(M, N)` via Loewner–Heinz -/

section Lemma3

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Negative Bures–Wasserstein cross-term `φ(M, N) = -tr((√M N √M)^{1/2})` from Eq.
`\eqref{eq:varphi-definition}`. -/
def buresNegTrace (M N : Matrix n n ℝ) : ℝ :=
  -(CFC.sqrt (CFC.sqrt M * N * CFC.sqrt M)).trace

lemma buresNegTrace_def (M N : Matrix n n ℝ) :
    buresNegTrace M N = -(CFC.sqrt (CFC.sqrt M * N * CFC.sqrt M)).trace := by
  rfl

/-- LMI feasible set `ℳ(N, M) = { L ∈ S_n^+ | [N, M^{-1/2} L; L M^{-1/2}, I_n] ⪰ 0 }` from
Eq. (27). Here `M^{-1/2}` is represented canonically as `(CFC.sqrt M)⁻¹`. -/
def buresLmiSet (N M : Matrix n n ℝ) : Set (Matrix n n ℝ) :=
  { L | L.PosSemidef ∧
    (Matrix.fromBlocks N ((CFC.sqrt M)⁻¹ * L) (L * (CFC.sqrt M)⁻¹) (1 : Matrix n n ℝ)).PosSemidef }

lemma mem_buresLmiSet_iff (N M L : Matrix n n ℝ) :
    L ∈ buresLmiSet N M ↔
      L.PosSemidef ∧
        (Matrix.fromBlocks N ((CFC.sqrt M)⁻¹ * L) (L * (CFC.sqrt M)⁻¹)
          (1 : Matrix n n ℝ)).PosSemidef := by
  rfl

/-- Key LMI characterization inside Lemma 3: for `M ≻ 0`, `N ⪰ 0`, and `L ⪰ 0`,
`L ∈ ℳ(N, M)` iff `L² ⪯ √M N √M`, which implies `L ⪯ (√M N √M)^{1/2}` by Loewner–Heinz
monotonicity of `X ↦ X^{1/2}` (even though the converse `L ⪯ (√M N √M)^{1/2} ⇒ L² ⪯ √M N √M`
fails in general for `n ≥ 2`). -/
theorem mem_buresLmiSet_iff_sq_le {M N L : Matrix n n ℝ}
    (hM : M.PosDef) (hL : L.PosSemidef) :
    L ∈ buresLmiSet N M ↔ L * L ≤ CFC.sqrt M * N * CFC.sqrt M := by
  have hsqrtM_pd : (CFC.sqrt M).PosDef := by
    rw [CFC.sqrt_eq_rpow]
    exact hM.rpow_posDef (1 / 2 : ℝ)
  have hsqrtM_symm : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrtM_pd.isHermitian.eq
  have hinv_symm : (CFC.sqrt M)⁻¹ᵀ = (CFC.sqrt M)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrtM_pd.inv.isHermitian.eq
  have hL_symm : Lᵀ = L := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hL.isHermitian.eq
  have htrans : ((CFC.sqrt M)⁻¹ * L)ᵀ = L * (CFC.sqrt M)⁻¹ := by
    rw [Matrix.transpose_mul, hL_symm, hinv_symm]
  have hschur : (Matrix.fromBlocks N ((CFC.sqrt M)⁻¹ * L) (L * (CFC.sqrt M)⁻¹)
      (1 : Matrix n n ℝ)).PosSemidef ↔
      (N - (CFC.sqrt M)⁻¹ * L * (L * (CFC.sqrt M)⁻¹)).PosSemidef := by
    let _ : Invertible (1 : Matrix n n ℝ) := invertibleOne
    rw [← htrans]
    have h1inv : (1 : Matrix n n ℝ)⁻¹ = 1 := inv_one
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, h1inv, Matrix.mul_one] using
      (Matrix.PosDef.one (n := n) (R := ℝ)).fromBlocks₂₂ N ((CFC.sqrt M)⁻¹ * L)
  have hdet_u : IsUnit (CFC.sqrt M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hsqrtM_pd.isUnit
  have hinv_mul : CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet_u
  have hmul_inv : (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 :=
    Matrix.nonsing_inv_mul _ hdet_u
  rw [mem_buresLmiSet_iff, and_iff_right hL, hschur, Matrix.le_iff]
  constructor
  · intro hpsd
    have hconj : (CFC.sqrt M * (N - (CFC.sqrt M)⁻¹ * L * (L * (CFC.sqrt M)⁻¹)) *
        (CFC.sqrt M)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hpsd.mul_mul_conjTranspose_same (CFC.sqrt M)
    have heq : CFC.sqrt M * (N - (CFC.sqrt M)⁻¹ * L * (L * (CFC.sqrt M)⁻¹)) * (CFC.sqrt M)ᵀ =
        CFC.sqrt M * N * CFC.sqrt M - L * L := by
      rw [hsqrtM_symm, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      calc CFC.sqrt M * ((CFC.sqrt M)⁻¹ * L * (L * (CFC.sqrt M)⁻¹)) * CFC.sqrt M
          = (CFC.sqrt M * (CFC.sqrt M)⁻¹) * (L * L) * ((CFC.sqrt M)⁻¹ * CFC.sqrt M) := by
            simp only [Matrix.mul_assoc]
        _ = L * L := by rw [hinv_mul, hmul_inv, Matrix.one_mul, Matrix.mul_one]
    exact heq ▸ hconj
  · intro hpsd
    have hconj : ((CFC.sqrt M)⁻¹ * (CFC.sqrt M * N * CFC.sqrt M - L * L) *
        (CFC.sqrt M)⁻¹ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hpsd.mul_mul_conjTranspose_same (CFC.sqrt M)⁻¹
    have heq : (CFC.sqrt M)⁻¹ * (CFC.sqrt M * N * CFC.sqrt M - L * L) * (CFC.sqrt M)⁻¹ᵀ =
        N - (CFC.sqrt M)⁻¹ * L * (L * (CFC.sqrt M)⁻¹) := by
      rw [hinv_symm, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · calc (CFC.sqrt M)⁻¹ * (CFC.sqrt M * N * CFC.sqrt M) * (CFC.sqrt M)⁻¹
            = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) * N * (CFC.sqrt M * (CFC.sqrt M)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = N := by rw [hmul_inv, hinv_mul, Matrix.one_mul, Matrix.mul_one]
      · simp only [Matrix.mul_assoc]
    exact heq ▸ hconj

/-- Optimal witness `L⋆ = (√M N √M)^{1/2}` lies in `ℳ(N, M)`. -/
theorem sqrt_bures_mem_buresLmiSet {M N : Matrix n n ℝ}
    (hM : M.PosDef) (hN : N.PosSemidef) :
    CFC.sqrt (CFC.sqrt M * N * CFC.sqrt M) ∈ buresLmiSet N M := by
  have hsqrtM_symm : (CFC.sqrt M)ᴴ = CFC.sqrt M :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hMNM : (CFC.sqrt M * N * CFC.sqrt M).PosSemidef := by
    simpa only [hsqrtM_symm] using hN.mul_mul_conjTranspose_same (CFC.sqrt M)
  have hL : (CFC.sqrt (CFC.sqrt M * N * CFC.sqrt M)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  rw [mem_buresLmiSet_iff_sq_le hM hL, CFC.sqrt_mul_sqrt_self _ hMNM.nonneg]

/-- Upper trace bound for every feasible `L ∈ ℳ(N, M)`:
`tr(L) ≤ tr((√M N √M)^{1/2})`, hence `φ(M, N) ≤ -tr(L)`. -/
theorem buresNegTrace_le_neg_trace_of_mem {M N L : Matrix n n ℝ}
    (hM : M.PosDef) (hN : N.PosSemidef) (hL : L ∈ buresLmiSet N M) :
    buresNegTrace M N ≤ -L.trace := by
  have hsqrtM_symm : (CFC.sqrt M)ᴴ = CFC.sqrt M :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hMNM : (CFC.sqrt M * N * CFC.sqrt M).PosSemidef := by
    simpa only [hsqrtM_symm] using hN.mul_mul_conjTranspose_same (CFC.sqrt M)
  have hsq : L * L ≤ CFC.sqrt M * N * CFC.sqrt M :=
    (mem_buresLmiSet_iff_sq_le hM hL.1).mp hL
  have hLsq : (L * L).PosSemidef := by
    have hLt : Lᴴ = L := hL.1.isHermitian.eq
    simpa only [Matrix.mul_one, hLt] using
      (Matrix.PosSemidef.one (n := n) (R := ℝ)).mul_mul_conjTranspose_same L
  have hle : L ≤ CFC.sqrt (CFC.sqrt M * N * CFC.sqrt M) := by
    have hrpow : (L * L) ^ (1 / 2 : ℝ) ≤ (CFC.sqrt M * N * CFC.sqrt M) ^ (1 / 2 : ℝ) :=
      hLsq.rpow_le_rpow_of_mem_Icc_zero_one (by norm_num) hsq
    rw [← CFC.sqrt_eq_rpow, ← CFC.sqrt_eq_rpow, CFC.sqrt_mul_self L hL.1.nonneg] at hrpow
    exact hrpow
  have hdiff : 0 ≤ (CFC.sqrt (CFC.sqrt M * N * CFC.sqrt M) - L).trace :=
    (Matrix.le_iff.mp hle).trace_nonneg
  rw [Matrix.trace_sub] at hdiff
  rw [buresNegTrace_def]
  linarith

/-- Lemma 3, least-element form:
for `M ∈ S_n^{++}` and `N ∈ S_n^+`, `φ(M, N)` is the minimum of `-tr(L)` over `L ∈ ℳ(N, M)`,
attained at `L⋆ = (√M N √M)^{1/2}`. -/
theorem isLeast_buresNegTrace {M N : Matrix n n ℝ}
    (hM : M.PosDef) (hN : N.PosSemidef) :
    IsLeast ((fun L : Matrix n n ℝ ↦ -L.trace) '' buresLmiSet N M) (buresNegTrace M N) := by
  refine ⟨⟨CFC.sqrt (CFC.sqrt M * N * CFC.sqrt M), sqrt_bures_mem_buresLmiSet hM hN, rfl⟩, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  exact buresNegTrace_le_neg_trace_of_mem hM hN hL

/-- Lemma 3, `sInf` form Eq.
`\eqref{eq:equivalent-varphi-constr}`: `φ(M, N) = inf_{L ∈ ℳ(N, M)} (-tr L)`. -/
theorem buresNegTrace_eq_sInf {M N : Matrix n n ℝ}
    (hM : M.PosDef) (hN : N.PosSemidef) :
    buresNegTrace M N = sInf ((fun L : Matrix n n ℝ ↦ -L.trace) '' buresLmiSet N M) :=
  (isLeast_buresNegTrace hM hN).csInf_eq.symm

end Lemma3

/-! ### 4. Standard SDP Formulation, Separability (Remark 3), and Theorem 2 -/

section SdpAndTheorem2

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Decision variable tuple and linear/LMI feasibility constraints of the SDP in
Eq. `\eqref{problem:sdp-formulation}` (for `k ∈ {0, ..., N - 1}` and terminal state
`μ_N, Σ_N`). -/
@[ext]
structure SdpFeasible (P : CovarianceSteeringProblem N ι κ) where
  /-- Feedforward control means `v_k`. -/
  v : Fin N → EuclideanSpace ℝ κ
  /-- State means `μ_k` for `k ∈ {0, ..., N}`. -/
  μ : Fin (N + 1) → EuclideanSpace ℝ ι
  /-- Linearized state-control cross-covariances `P_k = K_k Σ_k`. -/
  Pmat : Fin N → Matrix κ ι ℝ
  /-- Linearized control covariances `M_k = K_k Σ_k K_kᵀ + Q_k`. -/
  M : Fin N → Matrix κ κ ℝ
  /-- State covariances `Σ_k` for `k ∈ {0, ..., N}`. -/
  S : Fin (N + 1) → Matrix ι ι ℝ
  /-- Epigraph variable `L ∈ S_n^+` for the Bures–Wasserstein cross-term. -/
  L : Matrix ι ι ℝ
  /-- Initial state mean `μ₀`. -/
  μ_zero : μ 0 = P.μ₀
  /-- Mean dynamics Eq. `\eqref{eq:state-mean-random-policy}`. -/
  μ_succ : ∀ k : Fin N,
    μ k.succ = (P.A k).toEuclideanLin (μ k.castSucc) + (P.B k).toEuclideanLin (v k)
  /-- Initial state covariance `Σ₀`. -/
  S_zero : S 0 = P.S₀
  /-- Linearized state covariance dynamics Eq. `\eqref{eq:nonlinear-equality-partA}`. -/
  S_succ : ∀ k : Fin N,
    S k.succ = P.A k * S k.castSucc * (P.A k)ᵀ + P.A k * (Pmat k)ᵀ * (P.B k)ᵀ +
      P.B k * Pmat k * (P.A k)ᵀ + P.B k * M k * (P.B k)ᵀ + P.W k
  /-- Block LMI constraint Eq. `\eqref{eq:SDP-Mk-constr}`: `[M_k, P_k; P_kᵀ, Σ_k] ⪰ 0`. -/
  lmi_M : ∀ k : Fin N, (Matrix.fromBlocks (M k) (Pmat k) (Pmat k)ᵀ (S k.castSucc)).PosSemidef
  /-- Terminal Bures LMI constraint Eq. (28d): `[Σ_N, Σ_d^{-1/2} L; L Σ_d^{-1/2}, I_n] ⪰ 0`. -/
  lmi_L : (Matrix.fromBlocks (S (Fin.last N)) ((CFC.sqrt P.Sd)⁻¹ * L)
    (L * (CFC.sqrt P.Sd)⁻¹) (1 : Matrix ι ι ℝ)).PosSemidef
  /-- Positive semidefiniteness `L ⪰ 0` Eq. `\eqref{eq:SDP-PSD-constr}`. -/
  posSemidef_L : L.PosSemidef
  /-- Positive semidefiniteness `Σ_k ⪰ 0` for all `k ∈ {0, ..., N}`. -/
  posSemidef_S : ∀ k : Fin (N + 1), (S k).PosSemidef
  /-- Positive semidefiniteness `M_k ⪰ 0` for all `k ∈ {0, ..., N - 1}`. -/
  posSemidef_M : ∀ k : Fin N, (M k).PosSemidef

/-- Every `SdpFeasible` mean trajectory satisfies `μ_k = stateMean P v k`. -/
theorem SdpFeasible.μ_eq_stateMean {P : CovarianceSteeringProblem N ι κ}
    (x : SdpFeasible P) (k : Fin (N + 1)) :
    x.μ k = stateMean P x.v k := by
  induction k using Fin.induction with
  | zero => rw [x.μ_zero, stateMean_zero]
  | succ k ih => rw [x.μ_succ k, stateMean_succ, ih]

/-- Mean-steering objective `J_{SDP,mean}` from Remark 3:
`∑_k v_kᵀ R_k v_k + λ ‖μ_N - μ_d‖²`. -/
def sdpMeanObjective (P : CovarianceSteeringProblem N ι κ) (v : Fin N → EuclideanSpace ℝ κ) : ℝ :=
  (∑ k : Fin N, ⟪v k, (P.R k).toEuclideanLin (v k)⟫_ℝ) +
    P.lam * ‖stateMean P v (Fin.last N) - P.μd‖ ^ 2

/-- Covariance-steering objective `J_{SDP,cov}` from Remark 3: `∑_k tr(R_k M_k) + λ tr(Σ_N + Σ_d
- 2 L)`. -/
def sdpCovObjective (P : CovarianceSteeringProblem N ι κ)
    (M : Fin N → Matrix κ κ ℝ) (SN L : Matrix ι ι ℝ) : ℝ :=
  (∑ k : Fin N, (P.R k * M k).trace) + P.lam * (SN + P.Sd - (2 : ℝ) • L).trace

/-- Full SDP objective `J_SDP` from Eq. (29):
`∑_k (v_kᵀ R_k v_k + tr(R_k M_k)) + λ (‖μ_N - μ_d‖² + tr(Σ_N + Σ_d - 2 L))`. -/
def sdpObjective (P : CovarianceSteeringProblem N ι κ) (x : SdpFeasible P) : ℝ :=
  (∑ k : Fin N, (⟪x.v k, (P.R k).toEuclideanLin (x.v k)⟫_ℝ + (P.R k * x.M k).trace)) +
    P.lam * (‖x.μ (Fin.last N) - P.μd‖ ^ 2 + (x.S (Fin.last N) + P.Sd - (2 : ℝ) • x.L).trace)

/-- Remark 3: exact additive decomposition
`J_SDP = J_{SDP,mean} + J_{SDP,cov}`. -/
theorem sdpObjective_eq_mean_add_cov (P : CovarianceSteeringProblem N ι κ) (x : SdpFeasible P) :
    sdpObjective P x = sdpMeanObjective P x.v + sdpCovObjective P x.M (x.S (Fin.last N)) x.L := by
  rw [sdpObjective, sdpMeanObjective, sdpCovObjective, x.μ_eq_stateMean (Fin.last N),
    Finset.sum_add_distrib]
  ring

/-- Every `x : SdpFeasible P` can have its feedforward mean sequence `v` replaced arbitrarily
while keeping all covariance variables `(Pmat, M, S, L)` unchanged (confirming constraint
separability in Remark 3). -/
def SdpFeasible.withMean {P : CovarianceSteeringProblem N ι κ} (x : SdpFeasible P)
    (v' : Fin N → EuclideanSpace ℝ κ) : SdpFeasible P where
  v := v'
  μ := stateMean P v'
  Pmat := x.Pmat
  M := x.M
  S := x.S
  L := x.L
  μ_zero := stateMean_zero P v'
  μ_succ := fun k ↦ stateMean_succ P v' k
  S_zero := x.S_zero
  S_succ := x.S_succ
  lmi_M := x.lmi_M
  lmi_L := x.lmi_L
  posSemidef_L := x.posSemidef_L
  posSemidef_S := x.posSemidef_S
  posSemidef_M := x.posSemidef_M

/-- Remark 3 convexity and strict convexity of the equality-constrained mean QP
`v ↦ J_{SDP,mean}(v)`: strictly convex whenever `R_k ≻ 0` and `λ ≥ 0`. -/
theorem strictConvexOn_sdpMeanObjective (P : CovarianceSteeringProblem N ι κ)
    (hR : ∀ k, (P.R k).PosDef) (hlam : 0 ≤ P.lam) :
    StrictConvexOn ℝ Set.univ (sdpMeanObjective P) := by
  have hmean_aff : ∀ (v₁ v₂ : Fin N → EuclideanSpace ℝ κ) (a b : ℝ), a + b = 1 →
      ∀ k : Fin (N + 1),
        stateMean P (a • v₁ + b • v₂) k = a • stateMean P v₁ k + b • stateMean P v₂ k := by
    intro v₁ v₂ a b hab k
    induction k using Fin.induction with
    | zero =>
      rw [stateMean_zero, stateMean_zero, stateMean_zero, ← add_smul, hab, one_smul]
    | succ k ih =>
      rw [stateMean_succ, stateMean_succ, stateMean_succ, ih, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_add,
        smul_add]
      abel
  refine ⟨convex_univ, fun v₁ _ v₂ _ hne a b ha hb hab ↦ ?_⟩
  have hterm_conv : ‖stateMean P (a • v₁ + b • v₂) (Fin.last N) - P.μd‖ ^ 2 ≤
      a * ‖stateMean P v₁ (Fin.last N) - P.μd‖ ^ 2 +
        b * ‖stateMean P v₂ (Fin.last N) - P.μd‖ ^ 2 := by
    let u₁ := stateMean P v₁ (Fin.last N) - P.μd
    let u₂ := stateMean P v₂ (Fin.last N) - P.μd
    have hcomb : stateMean P (a • v₁ + b • v₂) (Fin.last N) - P.μd = a • u₁ + b • u₂ := by
      rw [hmean_aff v₁ v₂ a b hab (Fin.last N)]
      dsimp only [u₁, u₂]
      rw [smul_sub, smul_sub]
      have hμ : a • P.μd + b • P.μd = P.μd := by rw [← add_smul, hab, one_smul]
      calc a • stateMean P v₁ (Fin.last N) + b • stateMean P v₂ (Fin.last N) - P.μd
          = a • stateMean P v₁ (Fin.last N) + b • stateMean P v₂ (Fin.last N) -
              (a • P.μd + b • P.μd) := by rw [hμ]
        _ = (a • stateMean P v₁ (Fin.last N) - a • P.μd) +
              (b • stateMean P v₂ (Fin.last N) - b • P.μd) := by abel
    rw [hcomb]
    have h1 : ‖a • u₁ + b • u₂‖ ^ 2 = a ^ 2 * ‖u₁‖ ^ 2 + 2 * (a * b) * ⟪u₁, u₂⟫_ℝ +
        b ^ 2 * ‖u₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      nlinarith
    have h2 : ‖u₁ - u₂‖ ^ 2 = ‖u₁‖ ^ 2 - 2 * ⟪u₁, u₂⟫_ℝ + ‖u₂‖ ^ 2 := norm_sub_sq_real u₁ u₂
    have ha' : a = 1 - b := by linarith
    have hdiff : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - ‖a • u₁ + b • u₂‖ ^ 2 =
        a * b * ‖u₁ - u₂‖ ^ 2 := by
      rw [h1, h2, ha']; ring
    nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg ‖u₁ - u₂‖)]
  have hquad_id : ∀ k : Fin N,
      a * ⟪v₁ k, (P.R k).toEuclideanLin (v₁ k)⟫_ℝ + b * ⟪v₂ k, (P.R k).toEuclideanLin (v₂ k)⟫_ℝ -
        ⟪a • v₁ k + b • v₂ k, (P.R k).toEuclideanLin (a • v₁ k + b • v₂ k)⟫_ℝ =
      a * b * ⟪v₁ k - v₂ k, (P.R k).toEuclideanLin (v₁ k - v₂ k)⟫_ℝ := by
    intro k
    have hsymm : ⟪v₂ k, (P.R k).toEuclideanLin (v₁ k)⟫_ℝ =
        ⟪v₁ k, (P.R k).toEuclideanLin (v₂ k)⟫_ℝ := by
      have hRt : (P.R k)ᴴ = P.R k := (hR k).isHermitian.eq
      calc ⟪v₂ k, (P.R k).toEuclideanLin (v₁ k)⟫_ℝ
          = ⟪v₂ k, ((P.R k)ᴴ).toEuclideanLin (v₁ k)⟫_ℝ := by rw [hRt]
        _ = ⟪(P.R k).toEuclideanLin (v₂ k), v₁ k⟫_ℝ := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        _ = ⟪v₁ k, (P.R k).toEuclideanLin (v₂ k)⟫_ℝ := real_inner_comm _ _
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hsymm]
    have ha' : a = 1 - b := by linarith
    rw [ha']; ring
  have hquad_pos : ∀ k : Fin N,
      0 ≤ ⟪v₁ k - v₂ k, (P.R k).toEuclideanLin (v₁ k - v₂ k)⟫_ℝ := fun k ↦ by
    have hpos := Matrix.isPositive_toEuclideanLin_iff.mpr (hR k).posSemidef
    rw [real_inner_comm]
    simpa only [RCLike.re_to_real] using hpos.re_inner_nonneg_left _
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin N, v₁ k ≠ v₂ k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hstrict_k₀ : 0 < ⟪v₁ k₀ - v₂ k₀, (P.R k₀).toEuclideanLin (v₁ k₀ - v₂ k₀)⟫_ℝ := by
    have hne0 : (v₁ k₀ - v₂ k₀).ofLp ≠ 0 :=
      fun h0 ↦ hk₀ (sub_eq_zero.mp (by ext i; exact congrFun h0 i))
    have hpd := (hR k₀).dotProduct_mulVec_pos hne0
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct, star_trivial, mul_comm] using hpd
  have hsum_strict :
      ∑ k : Fin N, ⟪(a • v₁ + b • v₂) k, (P.R k).toEuclideanLin ((a • v₁ + b • v₂) k)⟫_ℝ <
      a * (∑ k : Fin N, ⟪v₁ k, (P.R k).toEuclideanLin (v₁ k)⟫_ℝ) +
        b * (∑ k : Fin N, ⟪v₂ k, (P.R k).toEuclideanLin (v₂ k)⟫_ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply]
      have h := hquad_id k
      nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (hquad_pos k)]
    · simp only [Pi.add_apply, Pi.smul_apply]
      have h := hquad_id k₀
      nlinarith [mul_pos (mul_pos ha hb) hstrict_k₀]
  simp only [sdpMeanObjective, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hterm_conv hlam]

/-- Forward map from any randomized policy `π ∈ Π₂` to an SDP feasible point via
Eqs. `\eqref{eq:Pkdef}`, `\eqref{eq:MKdef}`, and `L = (√Σ_d Σ_N √Σ_d)^{1/2}`, preserving
exact objective value `J_SDP(ofRandomized π) = J_NLP(π)`. -/
def SdpFeasible.ofRandomized (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (hSd : P.Sd.PosDef)
    (π : RandomizedPolicy N ι κ) : SdpFeasible P where
  v := π.v
  μ := stateMean P π.v
  Pmat k := π.K k * randStateCov P π.K π.Q k.castSucc
  M k := randControlCov P π.K π.Q k
  S := randStateCov P π.K π.Q
  L := CFC.sqrt (CFC.sqrt P.Sd * randStateCov P π.K π.Q (Fin.last N) * CFC.sqrt P.Sd)
  μ_zero := stateMean_zero P π.v
  μ_succ k := stateMean_succ P π.v k
  S_zero := randStateCov_zero P π.K π.Q
  S_succ k := by
    have hS_symm : (randStateCov P π.K π.Q k.castSucc)ᵀ = randStateCov P π.K π.Q k.castSucc := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_randStateCov P hS₀ hW π.K π.posSemidef_Q k.castSucc).isHermitian.eq
    rw [randStateCov_succ, randControlCov_def]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, hS_symm, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc]
    abel
  lmi_M k := by
    have hS_psd := posSemidef_randStateCov P hS₀ hW π.K π.posSemidef_Q k.castSucc
    have hS_symm : (randStateCov P π.K π.Q k.castSucc)ᵀ = randStateCov P π.K π.Q k.castSucc := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian.eq
    let F : Matrix (κ ⊕ ι) ι ℝ := Matrix.fromRows (π.K k) (1 : Matrix ι ι ℝ)
    have h1 : (F * randStateCov P π.K π.Q k.castSucc * Fᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS_psd.mul_mul_conjTranspose_same F
    have h2 : (Matrix.fromBlocks (π.Q k) (0 : Matrix κ ι ℝ) (0 : Matrix ι κ ℝ)
        (0 : Matrix ι ι ℝ)).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
      · have hQt : (π.Q k)ᵀ = π.Q k := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (π.posSemidef_Q k).isHermitian.eq
        rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
        simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, hQt]
      · have hq : star z ⬝ᵥ Matrix.fromBlocks (π.Q k) 0 0 0 *ᵥ z =
            (z ∘ Sum.inl) ⬝ᵥ (π.Q k *ᵥ (z ∘ Sum.inl)) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
            Finset.sum_const_zero, add_zero, Function.comp_apply]
        rw [hq]
        simpa only [star_trivial] using (π.posSemidef_Q k).dotProduct_mulVec_nonneg (z ∘ Sum.inl)
    have heq : Matrix.fromBlocks (randControlCov P π.K π.Q k)
        (π.K k * randStateCov P π.K π.Q k.castSucc)
        (π.K k * randStateCov P π.K π.Q k.castSucc)ᵀ (randStateCov P π.K π.Q k.castSucc) =
        F * randStateCov P π.K π.Q k.castSucc * Fᵀ +
          Matrix.fromBlocks (π.Q k) 0 0 0 := by
      ext (i | i) (j | j)
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, F, Matrix.fromRows_apply_inl, randControlCov_def]
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, F, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.one_apply, Matrix.zero_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_zero]
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, F, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.one_apply, Matrix.zero_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hts : randStateCov P π.K π.Q k.castSucc t i =
            randStateCov P π.K π.Q k.castSucc i t := by
          simpa only [Matrix.transpose_apply] using congrFun (congrFun hS_symm i) t
        rw [hts, mul_comm]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, F, Matrix.fromRows_apply_inr, Matrix.one_apply,
          Matrix.zero_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_zero]
    rw [heq]
    exact h1.add h2
  lmi_L := (sqrt_bures_mem_buresLmiSet hSd
    (posSemidef_randStateCov P hS₀ hW π.K π.posSemidef_Q (Fin.last N))).2
  posSemidef_L := (sqrt_bures_mem_buresLmiSet hSd
    (posSemidef_randStateCov P hS₀ hW π.K π.posSemidef_Q (Fin.last N))).1
  posSemidef_S := posSemidef_randStateCov P hS₀ hW π.K π.posSemidef_Q
  posSemidef_M := posSemidef_randControlCov P hS₀ hW π.K π.posSemidef_Q

lemma SdpFeasible.ofRandomized_Pmat {P : CovarianceSteeringProblem N ι κ}
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (hSd : P.Sd.PosDef)
    (π : RandomizedPolicy N ι κ) (k : Fin N) :
    (SdpFeasible.ofRandomized P hS₀ hW hSd π).Pmat k =
      π.K k * randStateCov P π.K π.Q k.castSucc := by
  rfl

lemma SdpFeasible.ofRandomized_M {P : CovarianceSteeringProblem N ι κ}
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (hSd : P.Sd.PosDef)
    (π : RandomizedPolicy N ι κ) (k : Fin N) :
    (SdpFeasible.ofRandomized P hS₀ hW hSd π).M k = randControlCov P π.K π.Q k := by
  rfl

lemma SdpFeasible.ofRandomized_S {P : CovarianceSteeringProblem N ι κ}
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (hSd : P.Sd.PosDef)
    (π : RandomizedPolicy N ι κ) (k : Fin (N + 1)) :
    (SdpFeasible.ofRandomized P hS₀ hW hSd π).S k = randStateCov P π.K π.Q k := by
  rfl

/-- Exact objective preservation along `SdpFeasible.ofRandomized`:
`J_SDP(ofRandomized π) = J_NLP(π)`. -/
theorem sdpObjective_ofRandomized (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (hSd : P.Sd.PosDef)
    (π : RandomizedPolicy N ι κ) :
    sdpObjective P (SdpFeasible.ofRandomized P hS₀ hW hSd π) = nlpObjective P π := by
  simp only [sdpObjective, SdpFeasible.ofRandomized, nlpObjective, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- Unconditional backward map from any `x : SdpFeasible P` to a randomized policy `π ∈ Π₂`
using `Matrix.covariancePseudoInverse` (reducing to `K_k = P_k Σ_k⁻¹`,
`Q_k = M_k - P_k Σ_k⁻¹ P_kᵀ` whenever `Σ_k ≻ 0`). -/
def SdpFeasible.toRandomized {P : CovarianceSteeringProblem N ι κ}
    (x : SdpFeasible P) : RandomizedPolicy N ι κ where
  v := x.v
  K k := x.Pmat k * (x.S k.castSucc).covariancePseudoInverse
  Q k := x.M k - x.Pmat k * (x.S k.castSucc).covariancePseudoInverse * (x.Pmat k)ᵀ
  posSemidef_Q k := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (x.lmi_M k).schur_complement₂₂_covariancePseudoInverse

/-- `SdpFeasible.toRandomized` reproduces the exact same state covariance trajectory `Σ_k`. -/
theorem SdpFeasible.randStateCov_toRandomized {P : CovarianceSteeringProblem N ι κ}
    (x : SdpFeasible P) (k : Fin (N + 1)) :
    randStateCov P x.toRandomized.K x.toRandomized.Q k = x.S k := by
  induction k using Fin.induction with
  | zero => rw [randStateCov_zero, x.S_zero]
  | succ k ih =>
    rw [randStateCov_succ, ih, x.S_succ k]
    have hrange : x.Pmat k * (x.S k.castSucc).covariancePseudoInverse * x.S k.castSucc =
        x.Pmat k := (x.lmi_M k).toBlocks₁₂_mul_covariancePseudoInverse_mul
    have hS_symm : (x.S k.castSucc)ᵀ = x.S k.castSucc := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (x.posSemidef_S k.castSucc).isHermitian.eq
    have hpinv_symm : (x.S k.castSucc).covariancePseudoInverseᵀ =
        (x.S k.castSucc).covariancePseudoInverse := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_covariancePseudoInverse (x.S k.castSucc)).isHermitian.eq
    have hKS : x.toRandomized.K k * x.S k.castSucc = x.Pmat k := hrange
    have hSKt : x.S k.castSucc * (x.toRandomized.K k)ᵀ = (x.Pmat k)ᵀ := by
      calc x.S k.castSucc * (x.toRandomized.K k)ᵀ
          = (x.toRandomized.K k * (x.S k.castSucc)ᵀ)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (x.Pmat k)ᵀ := by rw [hS_symm, hKS]
    have hKSKt : x.toRandomized.K k * x.S k.castSucc * (x.toRandomized.K k)ᵀ =
        x.Pmat k * (x.S k.castSucc).covariancePseudoInverse * (x.Pmat k)ᵀ := by
      calc x.toRandomized.K k * x.S k.castSucc * (x.toRandomized.K k)ᵀ
          = x.Pmat k * (x.Pmat k * (x.S k.castSucc).covariancePseudoInverse)ᵀ := by rw [hKS]; rfl
        _ = x.Pmat k * (x.S k.castSucc).covariancePseudoInverse * (x.Pmat k)ᵀ := by
            rw [Matrix.transpose_mul, hpinv_symm, Matrix.mul_assoc]
    have hexp : (P.A k + P.B k * x.toRandomized.K k) * x.S k.castSucc *
        (P.A k + P.B k * x.toRandomized.K k)ᵀ =
        P.A k * x.S k.castSucc * (P.A k)ᵀ +
          P.A k * (x.S k.castSucc * (x.toRandomized.K k)ᵀ) * (P.B k)ᵀ +
          P.B k * (x.toRandomized.K k * x.S k.castSucc) * (P.A k)ᵀ +
          P.B k * (x.toRandomized.K k * x.S k.castSucc * (x.toRandomized.K k)ᵀ) * (P.B k)ᵀ := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc]
      abel
    have hQ : x.toRandomized.Q k =
        x.M k - x.Pmat k * (x.S k.castSucc).covariancePseudoInverse * (x.Pmat k)ᵀ := rfl
    rw [hexp, hKSKt, hKS, hSKt, hQ, Matrix.mul_sub, Matrix.sub_mul]
    abel

/-- `SdpFeasible.toRandomized` reproduces the exact same control covariance `M_k`. -/
theorem SdpFeasible.randControlCov_toRandomized {P : CovarianceSteeringProblem N ι κ}
    (x : SdpFeasible P) (k : Fin N) :
    randControlCov P x.toRandomized.K x.toRandomized.Q k = x.M k := by
  rw [randControlCov_def, x.randStateCov_toRandomized k.castSucc]
  have hrange : x.Pmat k * (x.S k.castSucc).covariancePseudoInverse * x.S k.castSucc =
      x.Pmat k := (x.lmi_M k).toBlocks₁₂_mul_covariancePseudoInverse_mul
  have hpinv_symm : (x.S k.castSucc).covariancePseudoInverseᵀ =
      (x.S k.castSucc).covariancePseudoInverse := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_covariancePseudoInverse (x.S k.castSucc)).isHermitian.eq
  change x.Pmat k * (x.S k.castSucc).covariancePseudoInverse * x.S k.castSucc *
      (x.Pmat k * (x.S k.castSucc).covariancePseudoInverse)ᵀ +
    (x.M k - x.Pmat k * (x.S k.castSucc).covariancePseudoInverse * (x.Pmat k)ᵀ) = x.M k
  rw [hrange, Matrix.transpose_mul, hpinv_symm, ← Matrix.mul_assoc]
  abel

/-- Whenever `Σ_k ≻ 0`, `SdpFeasible.toRandomized` satisfies the exact formulas of Theorem 2:
`K_k = P_k Σ_k⁻¹` and `Q_k = M_k - P_k Σ_k⁻¹ P_kᵀ`. -/
theorem SdpFeasible.toRandomized_eq_inv_of_posDef {P : CovarianceSteeringProblem N ι κ}
    (x : SdpFeasible P) (k : Fin N) (hpd : (x.S k.castSucc).PosDef) :
    x.toRandomized.K k = x.Pmat k * (x.S k.castSucc)⁻¹ ∧
    x.toRandomized.Q k = x.M k - x.Pmat k * (x.S k.castSucc)⁻¹ * (x.Pmat k)ᵀ := by
  have hpinv := Matrix.covariancePseudoInverse_of_posDef hpd
  exact ⟨by dsimp only [SdpFeasible.toRandomized]; rw [hpinv],
    by dsimp only [SdpFeasible.toRandomized]; rw [hpinv]⟩

/-- Objective inequality along `SdpFeasible.toRandomized`:
`J_NLP(toRandomized x) ≤ J_SDP(x)` whenever `Σ_d ≻ 0` and `λ ≥ 0`. -/
theorem nlpObjective_toRandomized_le_sdpObjective {P : CovarianceSteeringProblem N ι κ}
    (hSd : P.Sd.PosDef) (hlam : 0 ≤ P.lam) (x : SdpFeasible P) :
    nlpObjective P x.toRandomized ≤ sdpObjective P x := by
  have hLmem : x.L ∈ buresLmiSet (x.S (Fin.last N)) P.Sd := ⟨x.posSemidef_L, x.lmi_L⟩
  have hbures := buresNegTrace_le_neg_trace_of_mem hSd (x.posSemidef_S (Fin.last N)) hLmem
  rw [buresNegTrace_def] at hbures
  rw [nlpObjective_def, sdpObjective, x.μ_eq_stateMean (Fin.last N),
    x.randStateCov_toRandomized (Fin.last N), Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hsum : (∑ k : Fin N, (⟪x.toRandomized.v k, (P.R k).toEuclideanLin (x.toRandomized.v k)⟫_ℝ +
      (P.R k * randControlCov P x.toRandomized.K x.toRandomized.Q k).trace)) =
      ∑ k : Fin N, (⟪x.v k, (P.R k).toEuclideanLin (x.v k)⟫_ℝ + (P.R k * x.M k).trace) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [x.randControlCov_toRandomized k]; rfl
  have hv_eq : x.toRandomized.v = x.v := rfl
  rw [hsum, hv_eq]
  nlinarith

/-- Theorem 2, infimum form:
`inf_{x ∈ SdpFeasible P} J_SDP(x) = inf_{π ∈ Π₂} J_NLP(π)`. -/
theorem sInf_sdpObjective_eq_sInf_nlpObjective (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (hR : ∀ k, (P.R k).PosSemidef) (hSd : P.Sd.PosDef) (hlam : 0 ≤ P.lam) :
    sInf (Set.range (sdpObjective P)) = sInf (Set.range (nlpObjective P)) := by
  have hnlp_nonneg : ∀ π : RandomizedPolicy N ι κ, 0 ≤ nlpObjective P π := by
    intro π
    rw [← realObjective_randomized_eq_nlpObjective P hS₀ hW hSd.posSemidef π, realObjective_def]
    have hrun : 0 ≤ realRunningCost P (π.toCausalPolicy P) := by
      rw [realRunningCost_def]
      refine Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ ?_
      change 0 ≤ ⟪controlSeq P (π.toCausalPolicy P) ω k,
        (P.R k).toEuclideanLin (controlSeq P (π.toCausalPolicy P) ω k)⟫_ℝ
      have hpos := Matrix.isPositive_toEuclideanLin_iff.mpr (hR k)
      rw [real_inner_comm]
      simpa only [RCLike.re_to_real] using hpos.re_inner_nonneg_left _
    have hterm : 0 ≤ realTerminalCost P (π.toCausalPolicy P) := by
      rw [realTerminalCost_def]; exact mul_nonneg hlam (sq_nonneg _)
    linarith
  have hbdd_nlp : BddBelow (Set.range (nlpObjective P)) :=
    ⟨0, by rintro _ ⟨π, rfl⟩; exact hnlp_nonneg π⟩
  have hbdd_sdp : BddBelow (Set.range (sdpObjective P)) :=
    ⟨0, by
      rintro _ ⟨x, rfl⟩
      exact le_trans (hnlp_nonneg x.toRandomized)
        (nlpObjective_toRandomized_le_sdpObjective hSd hlam x)⟩
  let π₀ : RandomizedPolicy N ι κ :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ Matrix.PosSemidef.zero⟩
  have hne_nlp : (Set.range (nlpObjective P)).Nonempty := ⟨nlpObjective P π₀, ⟨π₀, rfl⟩⟩
  have hne_sdp : (Set.range (sdpObjective P)).Nonempty :=
    ⟨sdpObjective P (SdpFeasible.ofRandomized P hS₀ hW hSd π₀), ⟨_, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_nlp ?_
    rintro _ ⟨π, rfl⟩
    rw [← sdpObjective_ofRandomized P hS₀ hW hSd π]
    exact csInf_le hbdd_sdp ⟨SdpFeasible.ofRandomized P hS₀ hW hSd π, rfl⟩
  · refine le_csInf hne_sdp ?_
    rintro _ ⟨x, rfl⟩
    exact le_trans (csInf_le hbdd_nlp ⟨x.toRandomized, rfl⟩)
      (nlpObjective_toRandomized_le_sdpObjective hSd hlam x)

/-- Theorem 2, minimizer correspondence:
(1) Any SDP minimizer `x⋆` maps via `x⋆.toRandomized` to an NLP minimizer with identical value,
identical mean/state-covariance/control-covariance sequences, and (whenever `Σ_k⋆ ≻ 0`) exact
parameter formulas `K_k = P_k⋆ (Σ_k⋆)⁻¹`, `Q_k = M_k⋆ - P_k⋆ (Σ_k⋆)⁻¹ (P_k⋆)ᵀ`.
(2) Any NLP minimizer `π⋆` maps via `SdpFeasible.ofRandomized` to an SDP minimizer with
identical value and `P_k = K_k Σ_k`, `M_k = K_k Σ_k K_kᵀ + Q_k`,
`L = (√Σ_d Σ_N √Σ_d)^{1/2}`. -/
theorem sdp_nlp_minimizer_equivalence (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (hSd : P.Sd.PosDef) (hlam : 0 ≤ P.lam) :
    (∀ xStar : SdpFeasible P, (∀ x : SdpFeasible P, sdpObjective P xStar ≤ sdpObjective P x) →
      (∀ π : RandomizedPolicy N ι κ, nlpObjective P xStar.toRandomized ≤ nlpObjective P π) ∧
      nlpObjective P xStar.toRandomized = sdpObjective P xStar ∧
      (∀ k, stateMean P xStar.toRandomized.v k = xStar.μ k) ∧
      (∀ k, randStateCov P xStar.toRandomized.K xStar.toRandomized.Q k = xStar.S k) ∧
      (∀ k, randControlCov P xStar.toRandomized.K xStar.toRandomized.Q k = xStar.M k) ∧
      (∀ k, (xStar.S k.castSucc).PosDef →
        xStar.toRandomized.K k = xStar.Pmat k * (xStar.S k.castSucc)⁻¹ ∧
        xStar.toRandomized.Q k =
          xStar.M k - xStar.Pmat k * (xStar.S k.castSucc)⁻¹ * (xStar.Pmat k)ᵀ)) ∧
    (∀ πStar : RandomizedPolicy N ι κ,
      (∀ π : RandomizedPolicy N ι κ, nlpObjective P πStar ≤ nlpObjective P π) →
      let xStar := SdpFeasible.ofRandomized P hS₀ hW hSd πStar
      (∀ x : SdpFeasible P, sdpObjective P xStar ≤ sdpObjective P x) ∧
      sdpObjective P xStar = nlpObjective P πStar) := by
  constructor
  · intro xStar hmin
    have hle := nlpObjective_toRandomized_le_sdpObjective hSd hlam xStar
    have hge : sdpObjective P xStar ≤ nlpObjective P xStar.toRandomized := by
      rw [← sdpObjective_ofRandomized P hS₀ hW hSd xStar.toRandomized]
      exact hmin _
    have heq : nlpObjective P xStar.toRandomized = sdpObjective P xStar := le_antisymm hle hge
    refine ⟨fun π ↦ ?_, heq, fun k ↦ (xStar.μ_eq_stateMean k).symm,
      xStar.randStateCov_toRandomized, xStar.randControlCov_toRandomized,
      fun k hpd ↦ xStar.toRandomized_eq_inv_of_posDef k hpd⟩
    rw [heq, ← sdpObjective_ofRandomized P hS₀ hW hSd π]
    exact hmin _
  · intro πStar hmin
    let xStar := SdpFeasible.ofRandomized P hS₀ hW hSd πStar
    refine ⟨fun x ↦ ?_, sdpObjective_ofRandomized P hS₀ hW hSd πStar⟩
    calc sdpObjective P xStar = nlpObjective P πStar := sdpObjective_ofRandomized P hS₀ hW hSd πStar
      _ ≤ nlpObjective P x.toRandomized := hmin x.toRandomized
      _ ≤ sdpObjective P x := nlpObjective_toRandomized_le_sdpObjective hSd hlam x

/-- Theorem 2, mean uniqueness part:
for ANY NLP minimizer `π'` and ANY SDP minimizer `x''`, `v'_k = v''_k` and `μ'_k = μ''_k`
hold unconditionally (because `J_{SDP,mean}` is strictly convex when `R_k ≻ 0` and `λ ≥ 0`). -/
theorem sdp_nlp_mean_eq_of_minimizers (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (hR : ∀ k, (P.R k).PosDef) (hSd : P.Sd.PosDef) (hlam : 0 ≤ P.lam)
    (π' : RandomizedPolicy N ι κ)
    (hmin_nlp : ∀ π : RandomizedPolicy N ι κ, nlpObjective P π' ≤ nlpObjective P π)
    (x'' : SdpFeasible P)
    (hmin_sdp : ∀ x : SdpFeasible P, sdpObjective P x'' ≤ sdpObjective P x) :
    (∀ k : Fin N, π'.v k = x''.v k) ∧
    (∀ k : Fin (N + 1), stateMean P π'.v k = x''.μ k) := by
  have hsc := strictConvexOn_sdpMeanObjective P hR hlam
  let x' := SdpFeasible.ofRandomized P hS₀ hW hSd π'
  have hmin_x' : ∀ x : SdpFeasible P, sdpObjective P x' ≤ sdpObjective P x :=
    ((sdp_nlp_minimizer_equivalence P hS₀ hW hSd hlam).2 π' hmin_nlp).1
  have hv_min_x' : ∀ v : Fin N → EuclideanSpace ℝ κ,
      sdpMeanObjective P x'.v ≤ sdpMeanObjective P v := fun v ↦ by
    have h := hmin_x' (x'.withMean v)
    rw [sdpObjective_eq_mean_add_cov, sdpObjective_eq_mean_add_cov] at h
    dsimp only [SdpFeasible.withMean] at h
    linarith
  have hv_min_x'' : ∀ v : Fin N → EuclideanSpace ℝ κ,
      sdpMeanObjective P x''.v ≤ sdpMeanObjective P v := fun v ↦ by
    have h := hmin_sdp (x''.withMean v)
    rw [sdpObjective_eq_mean_add_cov, sdpObjective_eq_mean_add_cov] at h
    dsimp only [SdpFeasible.withMean] at h
    linarith
  have hv_eq : x'.v = x''.v := by
    by_contra hne
    have hmid := hsc.2 (Set.mem_univ x'.v) (Set.mem_univ x''.v) hne
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have h1 := hv_min_x' ((1 / 2 : ℝ) • x'.v + (1 / 2 : ℝ) • x''.v)
    have h2 := hv_min_x'' ((1 / 2 : ℝ) • x'.v + (1 / 2 : ℝ) • x''.v)
    have h12 : sdpMeanObjective P x'.v = sdpMeanObjective P x''.v :=
      le_antisymm (hv_min_x' x''.v) (hv_min_x'' x'.v)
    linarith
  have hv_k : ∀ k : Fin N, π'.v k = x''.v k := fun k ↦ congrFun hv_eq k
  refine ⟨hv_k, fun k ↦ ?_⟩
  rw [x''.μ_eq_stateMean k, show π'.v = x''.v from funext hv_k]

/-- Remark 3: the SDP infimum splits cleanly into
the sum of the mean QP infimum and the covariance SDP infimum. -/
theorem sdp_separable_sInf (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (hR : ∀ k, (P.R k).PosSemidef) (hSd : P.Sd.PosDef) (hlam : 0 ≤ P.lam) :
    sInf (Set.range (sdpObjective P)) =
      sInf (Set.range (sdpMeanObjective P)) +
        sInf (Set.range fun x : SdpFeasible P ↦ sdpCovObjective P x.M (x.S (Fin.last N)) x.L) := by
  have hmean_nonneg : ∀ v : Fin N → EuclideanSpace ℝ κ, 0 ≤ sdpMeanObjective P v := fun v ↦ by
    rw [sdpMeanObjective]
    have h1 : 0 ≤ ∑ k : Fin N, ⟪v k, (P.R k).toEuclideanLin (v k)⟫_ℝ :=
      Finset.sum_nonneg fun k _ ↦ by
        have hpos := Matrix.isPositive_toEuclideanLin_iff.mpr (hR k)
        rw [real_inner_comm]
        simpa only [RCLike.re_to_real] using hpos.re_inner_nonneg_left _
    exact add_nonneg h1 (mul_nonneg hlam (sq_nonneg _))
  have hcov_nonneg : ∀ x : SdpFeasible P,
      0 ≤ sdpCovObjective P x.M (x.S (Fin.last N)) x.L := fun x ↦ by
    have hM0 : ∀ k, (P.R k * x.M k).trace ≥ 0 := fun k ↦ (hR k).trace_mul_nonneg (x.posSemidef_M k)
    have hB : 0 ≤ (x.S (Fin.last N) + P.Sd - (2 : ℝ) • x.L).trace := by
      have hb := buresNegTrace_le_neg_trace_of_mem hSd (x.posSemidef_S (Fin.last N))
        ⟨x.posSemidef_L, x.lmi_L⟩
      rw [buresNegTrace_def] at hb
      have hw : 0 ≤ TauCeti.gaussianWassersteinSq 0 0 (x.S (Fin.last N)) P.Sd := by
        have hsq := MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef
          (x.posSemidef_S (Fin.last N)) hSd.posSemidef 0 0
        rw [← hsq]; exact sq_nonneg _
      rw [MeasureTheory.gaussianWassersteinSq_comm (x.posSemidef_S (Fin.last N)) hSd.posSemidef,
        TauCeti.gaussianWassersteinSq_def] at hw
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add] at hw
      rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      linarith
    rw [sdpCovObjective]
    exact add_nonneg (Finset.sum_nonneg fun k _ ↦ hM0 k) (mul_nonneg hlam hB)
  have hbdd_mean : BddBelow (Set.range (sdpMeanObjective P)) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; exact hmean_nonneg v⟩
  have hbdd_cov : BddBelow (Set.range fun x : SdpFeasible P ↦
      sdpCovObjective P x.M (x.S (Fin.last N)) x.L) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact hcov_nonneg x⟩
  let π₀ : RandomizedPolicy N ι κ :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ Matrix.PosSemidef.zero⟩
  let x₀ := SdpFeasible.ofRandomized P hS₀ hW hSd π₀
  have hbdd_sdp : BddBelow (Set.range (sdpObjective P)) :=
    ⟨0, by
      rintro _ ⟨x, rfl⟩
      rw [sdpObjective_eq_mean_add_cov]
      exact add_nonneg (hmean_nonneg x.v) (hcov_nonneg x)⟩
  have hne_sdp : (Set.range (sdpObjective P)).Nonempty := ⟨sdpObjective P x₀, ⟨x₀, rfl⟩⟩
  have hne_mean : (Set.range (sdpMeanObjective P)).Nonempty :=
    ⟨sdpMeanObjective P (fun _ ↦ 0), ⟨fun _ ↦ 0, rfl⟩⟩
  have hne_cov : (Set.range fun x : SdpFeasible P ↦
      sdpCovObjective P x.M (x.S (Fin.last N)) x.L).Nonempty := ⟨_, ⟨x₀, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf hne_mean ?_
    rintro _ ⟨v, rfl⟩
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
    refine le_csInf hne_cov ?_
    rintro _ ⟨x, rfl⟩
    rw [sub_le_iff_le_add, add_comm]
    have hval := sdpObjective_eq_mean_add_cov P (x.withMean v)
    dsimp only [SdpFeasible.withMean] at hval
    rw [← hval]
    exact csInf_le hbdd_sdp ⟨x.withMean v, rfl⟩
  · refine le_csInf hne_sdp ?_
    rintro _ ⟨x, rfl⟩
    rw [sdpObjective_eq_mean_add_cov]
    exact add_le_add (csInf_le hbdd_mean ⟨x.v, rfl⟩) (csInf_le hbdd_cov ⟨x, rfl⟩)

end SdpAndTheorem2

end Papers.arxiv_2205_10740
