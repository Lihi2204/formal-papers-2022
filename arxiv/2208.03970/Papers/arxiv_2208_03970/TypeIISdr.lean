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

public import Papers.arxiv_2208_03970.TypeISdr

import Mathlib.Topology.Order.Compact

/-!
# Type-II Transmit Beamforming SDR, Zero Sensing Optimality, and Rank-One Reconstruction

Semidefinite relaxation `(P2.1)` of the BS transmit beamforming and sensing covariance optimization
subproblem for fixed IRS phase shifts $\boldsymbol{\Phi}$ in the Type-II CU case, convexity,
compactness, and attainment of optimal solutions, rank-one outer-product and EVD equivalences,
optimality of zero dedicated sensing covariance $\boldsymbol{R}_0^{\mathrm{II}*} = \boldsymbol{0}$
on the relaxed subproblem (`Proposition 1`), exact Type-II SINR preservation and zero relaxation
gap under rank-one reconstruction, and dominance of Type-I over Type-II subproblems, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_03970.FeasibleTypeIISdr`,
  `Papers.arxiv_2208_03970.FeasibleTypeIIRankOneSdr`,
  `Papers.arxiv_2208_03970.FeasibleInfoBeamformingSdr`,
  `Papers.arxiv_2208_03970.feasibleTypeIISdr_zero_iff`, and
  `Papers.arxiv_2208_03970.feasibleTypeISdr_zero_iff`: relaxed, rank-one constrained, and
  information-beamforming-only ($\boldsymbol{R}_0 = \boldsymbol{0}$) BS transmission subproblems,
  and coincidence of Type-I and Type-II SDR feasible sets at $\boldsymbol{R}_0 = \boldsymbol{0}$.
- `Papers.arxiv_2208_03970.convex_feasibleTypeIISdr`,
  `Papers.arxiv_2208_03970.isClosed_feasibleTypeIISdr`,
  `Papers.arxiv_2208_03970.isCompact_feasibleTypeIISdr`, and
  `Papers.arxiv_2208_03970.exists_optimal_feasibleTypeIISdr`: convexity, closedness, compactness,
  and global attainment of the relaxed Type-II subproblem.
- `Papers.arxiv_2208_03970.feasibleTypeII_iff_feasibleTypeIIRankOneSdr`,
  `Papers.arxiv_2208_03970.exists_vecMulVec_of_feasibleTypeIIRankOneSdr`, and
  `Papers.arxiv_2208_03970.exists_eigen_beamformer_of_feasibleTypeIIRankOneSdr`: equivalence
  between `(P2)` under fixed $\boldsymbol{\Phi}$ and rank-one `(P2.1)`, plus EVD rank-one
  extraction.
- `Papers.arxiv_2208_03970.absorbSensingCov`,
  `Papers.arxiv_2208_03970.sdpTotalCov_zero_absorbSensingCov`,
  `Papers.arxiv_2208_03970.feasibleTypeIISdr_absorbSensingCov`,
  `Papers.arxiv_2208_03970.prop1_relaxed_exists_zero_sensingCov`, and
  `Papers.arxiv_2208_03970.optValTypeIISdr_eq_optValInfoBeamformingSdr`: covariance-absorption
  construction $\boldsymbol{W}_k^* = \boldsymbol{W}_k + \beta_k \boldsymbol{R}_0$ and proof of
  `Proposition 1`.
- `Papers.arxiv_2208_03970.sinrTypeII_reconstruct_eq`,
  `Papers.arxiv_2208_03970.feasibleTypeII_reconstruct_of_feasibleTypeIISdr`,
  `Papers.arxiv_2208_03970.optValTypeIISdr_eq_optValTypeIIFixedPhase`,
  `Papers.arxiv_2208_03970.typeII_rankOne_reconstruction_optimal`,
  `Papers.arxiv_2208_03970.exists_optimal_feasibleTypeIIFixedPhase`,
  `Papers.arxiv_2208_03970.feasibleTypeISdr_of_feasibleTypeIISdr`,
  `Papers.arxiv_2208_03970.optValTypeIISdr_le_optValTypeISdr`, and
  `Papers.arxiv_2208_03970.optValTypeIIFixedPhase_le_optValTypeIFixedPhase`: exact Type-II SINR
  invariance under rank-one reconstruction, tightness of the SDR relaxation, unconditional fixed-Φ
  attainment, and Type-I over Type-II subproblem dominance.

## Source correspondence

- `arXiv:2208.03970v1`, Section IV.A (`main.tex`, eq. (18), lines 284–309): `FeasibleTypeIISdr`,
  `FeasibleTypeIIRankOneSdr`, `convex_feasibleTypeIISdr`, `isCompact_feasibleTypeIISdr`,
  `exists_optimal_feasibleTypeIISdr`, `feasibleTypeII_iff_feasibleTypeIIRankOneSdr`,
  `exists_eigen_beamformer_of_feasibleTypeIIRankOneSdr`, `sinrTypeII_reconstruct_eq`,
  `feasibleTypeII_reconstruct_of_feasibleTypeIISdr`, `typeII_rankOne_reconstruction_optimal`,
  `optValTypeIISdr_eq_optValTypeIIFixedPhase`, `exists_optimal_feasibleTypeIIFixedPhase`,
  `feasibleTypeISdr_of_feasibleTypeIISdr`, `optValTypeIISdr_le_optValTypeISdr`,
  `optValTypeIIFixedPhase_le_optValTypeIFixedPhase`.
- `arXiv:2208.03970v1`, Section IV.A (`Proposition 1`, lines 300–306) & Appendix B (`main.tex`,
  eqs. (35)–(36), lines 513–537): `FeasibleInfoBeamformingSdr`, `feasibleTypeIISdr_zero_iff`,
  `absorbSensingCov`, `sdpTotalCov_zero_absorbSensingCov`, `feasibleTypeIISdr_absorbSensingCov`,
  `prop1_relaxed_exists_zero_sensingCov`, `optValTypeIISdr_eq_optValInfoBeamformingSdr`.

## Formalization Notes

See `README.md#formalization-notes` (Item 3; see also Item 2 on the Hermitianized real-part
cross-correlation constraint `sdpCrossCorrRe`): in `arXiv:2208.03970v1`, Section IV.A eq. (18b)
(`main.tex`, line 292) places $\boldsymbol{R}_0$ inside the $j \ne k$ summation as
$-\sum_{j=1, j \ne k}^K \mathrm{tr}(\boldsymbol{h}_{\mathrm{CU},k}\boldsymbol{h}_{\mathrm{CU},k}^H
(\boldsymbol{W}_j + \boldsymbol{R}_0))$, giving $\boldsymbol{R}_0$ multiplicity $K - 1$, whereas
the Type-II SINR definition in eq. (5) (`main.tex`, line 120) and the Appendix B derivation in
eq. (36c) (`main.tex`, line 531) have multiplicity $1$ on $\boldsymbol{R}_0$; `FeasibleTypeIISdr`
formalizes the multiplicity-$1$ interference term matching eq. (5) and Appendix B. Likewise, the
inline rank-one beamformer expression in Section IV.A (`main.tex`, line 298) omits the $-1/2$
exponent from Lemma 1 eq. (13), which is included in `reconstructBeamformer`.
-/

@[expose] public section

namespace Papers.arxiv_2208_03970

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Semidefinite-Relaxed Type-II and Information-Beamforming Feasibility -/

/-- Feasibility predicate for the semidefinite-relaxed Type-II BS transmission subproblem under a
fixed IRS phase-shift matrix $\boldsymbol{\Phi}$, where dedicated sensing covariance
$\boldsymbol{R}_0$ contributes uncancelled interference at each communication user. -/
def FeasibleTypeIISdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  R0.PosSemidef ∧
  (∀ k : Fin K, (W k).PosSemidef) ∧
  R0.trace.re + (∑ k : Fin K, (W k).trace.re) ≤ ch.maxPower ∧
  (∀ k : Fin K, 0 ≤
    (1 / ch.sinrThresh k) * quadFormRe (W k) (effectiveCuChannel ch Φ k) -
      ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) (effectiveCuChannel ch Φ k) -
      quadFormRe R0 (effectiveCuChannel ch Φ k) -
      ch.noiseVar k) ∧
  (∀ q : Fin Q, quadFormRe (sdpTotalCov R0 W) (effectiveClutterChannel ch Φ q) ≤
    ch.clutterThresh q) ∧
  sdpCrossCorrRe ch Φ R0 W ≤ ch.crossThresh

@[simp, grind =]
theorem FeasibleTypeIISdr_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) :
    FeasibleTypeIISdr ch Φ W R0 ↔
      R0.PosSemidef ∧
      (∀ k : Fin K, (W k).PosSemidef) ∧
      R0.trace.re + (∑ k : Fin K, (W k).trace.re) ≤ ch.maxPower ∧
      (∀ k : Fin K, 0 ≤
        (1 / ch.sinrThresh k) * quadFormRe (W k) (effectiveCuChannel ch Φ k) -
          ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) (effectiveCuChannel ch Φ k) -
          quadFormRe R0 (effectiveCuChannel ch Φ k) -
          ch.noiseVar k) ∧
      (∀ q : Fin Q, quadFormRe (sdpTotalCov R0 W) (effectiveClutterChannel ch Φ q) ≤
        ch.clutterThresh q) ∧
      sdpCrossCorrRe ch Φ R0 W ≤ ch.crossThresh := Iff.rfl

/-- Feasibility predicate for the rank-one constrained Type-II BS transmission subproblem under a
fixed IRS phase-shift matrix $\boldsymbol{\Phi}$. -/
def FeasibleTypeIIRankOneSdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  FeasibleTypeIISdr ch Φ W R0 ∧ ∀ k : Fin K, (W k).rank ≤ 1

@[simp, grind =]
theorem FeasibleTypeIIRankOneSdr_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) :
    FeasibleTypeIIRankOneSdr ch Φ W R0 ↔
      FeasibleTypeIISdr ch Φ W R0 ∧ ∀ k : Fin K, (W k).rank ≤ 1 := Iff.rfl

/-- Feasibility predicate for the information-beamforming-only semidefinite-relaxed BS transmission
subproblem with zero dedicated sensing covariance ($\boldsymbol{R}_0 = \boldsymbol{0}$). -/
def FeasibleInfoBeamformingSdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  (∀ k : Fin K, (W k).PosSemidef) ∧
  (∑ k : Fin K, (W k).trace.re) ≤ ch.maxPower ∧
  (∀ k : Fin K, 0 ≤
    (1 / ch.sinrThresh k) * quadFormRe (W k) (effectiveCuChannel ch Φ k) -
      ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) (effectiveCuChannel ch Φ k) -
      ch.noiseVar k) ∧
  (∀ q : Fin Q, quadFormRe (sdpTotalCov 0 W) (effectiveClutterChannel ch Φ q) ≤
    ch.clutterThresh q) ∧
  sdpCrossCorrRe ch Φ 0 W ≤ ch.crossThresh

@[simp, grind =]
theorem FeasibleInfoBeamformingSdr_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    FeasibleInfoBeamformingSdr ch Φ W ↔
      (∀ k : Fin K, (W k).PosSemidef) ∧
      (∑ k : Fin K, (W k).trace.re) ≤ ch.maxPower ∧
      (∀ k : Fin K, 0 ≤
        (1 / ch.sinrThresh k) * quadFormRe (W k) (effectiveCuChannel ch Φ k) -
          ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) (effectiveCuChannel ch Φ k) -
          ch.noiseVar k) ∧
      (∀ q : Fin Q, quadFormRe (sdpTotalCov 0 W) (effectiveClutterChannel ch Φ q) ≤
        ch.clutterThresh q) ∧
      sdpCrossCorrRe ch Φ 0 W ≤ ch.crossThresh := Iff.rfl

/-- At zero dedicated sensing covariance ($\boldsymbol{R}_0 = \boldsymbol{0}$), relaxed Type-II
feasibility coincides with information-beamforming-only SDR feasibility. -/
theorem feasibleTypeIISdr_zero_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    FeasibleTypeIISdr ch Φ W 0 ↔ FeasibleInfoBeamformingSdr ch Φ W := by
  simp [Matrix.PosSemidef.zero]

/-- At zero dedicated sensing covariance ($\boldsymbol{R}_0 = \boldsymbol{0}$), relaxed Type-I
feasibility coincides with information-beamforming-only SDR feasibility, and hence with relaxed
Type-II feasibility at $\boldsymbol{R}_0 = \boldsymbol{0}$. -/
theorem feasibleTypeISdr_zero_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    FeasibleTypeISdr ch Φ W 0 ↔ FeasibleInfoBeamformingSdr ch Φ W := by
  simp [Matrix.PosSemidef.zero]

/-- Every feasible design for the semidefinite-relaxed Type-II subproblem is also feasible for the
semidefinite-relaxed Type-I subproblem under the same IRS phase-shift matrix. -/
theorem feasibleTypeISdr_of_feasibleTypeIISdr {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} {Φ : Matrix (Fin N) (Fin N) ℂ}
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (h : FeasibleTypeIISdr ch Φ W R0) :
    FeasibleTypeISdr ch Φ W R0 := by
  rcases h with ⟨hR0, hW, hpow, hsinr, hclut, hcross⟩
  refine ⟨hR0, hW, hpow, fun k ↦ ?_, hclut, hcross⟩
  have hsens : 0 ≤ quadFormRe R0 (effectiveCuChannel ch Φ k) :=
    quadFormRe_posSemidef_nonneg hR0 _
  have hk := hsinr k
  linarith

/-! ### Convexity, Closedness, Compactness, and Global Attainment -/

/-- Convexity of the semidefinite-relaxed Type-II feasible set over `ℝ`. -/
theorem convex_feasibleTypeIISdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    Convex ℝ {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
      FeasibleTypeIISdr ch Φ p.1 p.2} := by
  rintro ⟨W₁, R₁⟩ ⟨hR₁, hW₁, hpow₁, hsinr₁, hclut₁, hcross₁⟩
    ⟨W₂, R₂⟩ ⟨hR₂, hW₂, hpow₂, hsinr₂, hclut₂, hcross₂⟩ a b ha hb hab
  change FeasibleTypeIISdr ch Φ (fun k ↦ a • W₁ k + b • W₂ k) (a • R₁ + b • R₂)
  refine ⟨(hR₁.smul ha).add (hR₂.smul hb),
    fun k ↦ ((hW₁ k).smul ha).add ((hW₂ k).smul hb), ?_, fun k ↦ ?_, fun q ↦ ?_, ?_⟩
  · simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * R₁.trace.re + b * R₂.trace.re +
          (a * ∑ k, (W₁ k).trace.re + b * ∑ k, (W₂ k).trace.re)
        = a * (R₁.trace.re + ∑ k, (W₁ k).trace.re) +
            b * (R₂.trace.re + ∑ k, (W₂ k).trace.re) := by ring
      _ ≤ a * ch.maxPower + b * ch.maxPower :=
          add_le_add (mul_le_mul_of_nonneg_left hpow₁ ha) (mul_le_mul_of_nonneg_left hpow₂ hb)
      _ = ch.maxPower := by rw [← add_mul, hab, one_mul]
  · simp only [quadFormRe_add_matrix, quadFormRe_realSmul_matrix,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hk₁ := mul_nonneg ha (hsinr₁ k)
    have hk₂ := mul_nonneg hb (hsinr₂ k)
    have hnoise_ab : a * ch.noiseVar k + b * ch.noiseVar k = ch.noiseVar k := by
      rw [← add_mul, hab, one_mul]
    linarith
  · rw [sdpTotalCov_real_combo, quadFormRe_add_matrix, quadFormRe_realSmul_matrix,
      quadFormRe_realSmul_matrix]
    calc a * quadFormRe (sdpTotalCov R₁ W₁) (effectiveClutterChannel ch Φ q) +
          b * quadFormRe (sdpTotalCov R₂ W₂) (effectiveClutterChannel ch Φ q)
        ≤ a * ch.clutterThresh q + b * ch.clutterThresh q :=
          add_le_add (mul_le_mul_of_nonneg_left (hclut₁ q) ha)
            (mul_le_mul_of_nonneg_left (hclut₂ q) hb)
      _ = ch.clutterThresh q := by rw [← add_mul, hab, one_mul]
  · rw [sdpCrossCorrRe_combo]
    calc a * sdpCrossCorrRe ch Φ R₁ W₁ + b * sdpCrossCorrRe ch Φ R₂ W₂
        ≤ a * ch.crossThresh + b * ch.crossThresh :=
          add_le_add (mul_le_mul_of_nonneg_left hcross₁ ha) (mul_le_mul_of_nonneg_left hcross₂ hb)
      _ = ch.crossThresh := by rw [← add_mul, hab, one_mul]

/-- Closedness of the semidefinite-relaxed Type-II feasible set. -/
theorem isClosed_feasibleTypeIISdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    IsClosed {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
      FeasibleTypeIISdr ch Φ p.1 p.2} := by
  have hc1 : IsClosed
      {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ | p.2.PosSemidef} :=
    (isClosed_posSemidef M).preimage continuous_snd
  have hc2 : IsClosed
      {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
        ∀ k : Fin K, (p.1 k).PosSemidef} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ (isClosed_posSemidef M).preimage (show Continuous
      (fun p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ ↦ p.1 k) by fun_prop)
  have hc3 : IsClosed
      {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
        p.2.trace.re + ∑ k : Fin K, (p.1 k).trace.re ≤ ch.maxPower} :=
    isClosed_le (continuous_sdpPowerTrace_pair M K) (continuous_const (y := ch.maxPower))
  have hc4 : IsClosed
      {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ | ∀ k : Fin K,
        0 ≤ (1 / ch.sinrThresh k) * quadFormRe (p.1 k) (effectiveCuChannel ch Φ k) -
          ∑ j ∈ Finset.univ.erase k, quadFormRe (p.1 j) (effectiveCuChannel ch Φ k) -
          quadFormRe p.2 (effectiveCuChannel ch Φ k) -
          ch.noiseVar k} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_le (continuous_const (y := (0 : ℝ))) ?_
    fun_prop
  have hc5 : IsClosed {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
      ∀ q : Fin Q, quadFormRe (sdpTotalCov p.2 p.1) (effectiveClutterChannel ch Φ q) ≤
        ch.clutterThresh q} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun q ↦ isClosed_le
      ((continuous_quadFormRe _).comp (continuous_sdpTotalCov_pair M K))
      (continuous_const (y := ch.clutterThresh q))
  have hc6 : IsClosed {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
      sdpCrossCorrRe ch Φ p.2 p.1 ≤ ch.crossThresh} :=
    isClosed_le (continuous_sdpCrossCorrRe_pair ch Φ) (continuous_const (y := ch.crossThresh))
  simp only [FeasibleTypeIISdr_iff, Set.ofPred_and]
  exact hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter hc6))))

/-- Compactness of the semidefinite-relaxed Type-II feasible set. -/
theorem isCompact_feasibleTypeIISdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    IsCompact {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × Matrix (Fin M) (Fin M) ℂ |
      FeasibleTypeIISdr ch Φ p.1 p.2} :=
  (isCompact_feasibleTypeISdr ch Φ).of_isClosed_subset (isClosed_feasibleTypeIISdr ch Φ)
    fun _ hp ↦ feasibleTypeISdr_of_feasibleTypeIISdr hp

/-- Whenever the semidefinite-relaxed Type-II subproblem is feasible, it attains a global
maximum. -/
theorem exists_optimal_feasibleTypeIISdr {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (hfeas : ∃ W R0, FeasibleTypeIISdr ch Φ W R0) :
    ∃ (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ),
      FeasibleTypeIISdr ch Φ W R0 ∧
      ∀ W' R0', FeasibleTypeIISdr ch Φ W' R0' →
        sdpMinBeampatternGain hL ch Φ R0' W' ≤ sdpMinBeampatternGain hL ch Φ R0 W := by
  rcases hfeas with ⟨W₀, R0₀, h0⟩
  obtain ⟨⟨W, R0⟩, hmem, hmax⟩ := (isCompact_feasibleTypeIISdr ch Φ).exists_isMaxOn
    ⟨(W₀, R0₀), h0⟩ (continuous_sdpMinBeampatternGain hL ch Φ).continuousOn
  exact ⟨W, R0, hmem, fun W' R0' h' ↦ @hmax (W', R0') h'⟩

/-! ### Equivalence with Fixed-Phase Type-II Beamforming and Eigenvalue Extraction -/

/-- Exact equivalence between Type-II feasibility under fixed phase shifts
$\boldsymbol{\Phi} = \mathrm{diag}(e^{j\phi_1}, \dots, e^{j\phi_N})$ and rank-one SDR feasibility
via $\boldsymbol{W}_k = \boldsymbol{w}_k \boldsymbol{w}_k^H$. -/
theorem feasibleTypeII_iff_feasibleTypeIIRankOneSdr {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) :
    FeasibleTypeII ch w R0 φ ↔
      FeasibleTypeIIRankOneSdr ch (phaseMatrix φ)
        (fun k ↦ Matrix.vecMulVec (w k) (star (w k))) R0 := by
  rw [FeasibleTypeII_iff, FeasibleTypeIIRankOneSdr_iff, FeasibleTypeIISdr_iff]
  simp only [transmitPower_def, trace_vecMulVec_self, Complex.ofReal_re, sdpTotalCov_vecMulVec,
    clutterPower_def, sdpCrossCorrRe_vecMulVec]
  constructor
  · rintro ⟨hR0, hpow, hsinr, hclut, hcross⟩
    refine ⟨⟨hR0, fun k ↦ Matrix.posSemidef_vecMulVec_self_star (w k), hpow,
      fun k ↦ (sinrTypeII_ge_iff hR0 (hnoise k) (hgamma k) (phaseMatrix φ) w).mp (hsinr k),
      hclut, hcross⟩, fun k ↦ rank_vecMulVec_le_one (w k)⟩
  · rintro ⟨⟨hR0, _, hpow, hsinr, hclut, hcross⟩, _⟩
    exact ⟨hR0, hpow,
      fun k ↦ (sinrTypeII_ge_iff hR0 (hnoise k) (hgamma k) (phaseMatrix φ) w).mpr (hsinr k),
      hclut, hcross⟩

/-- Any feasible solution `(W, R0)` to the rank-one Type-II matrix subproblem factors into
beamformers `W k = w k (w k)ᴴ` that are Type-II feasible at `φ`. -/
theorem exists_vecMulVec_of_feasibleTypeIIRankOneSdr {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ} {φ : Fin N → ℝ}
    (h : FeasibleTypeIIRankOneSdr ch (phaseMatrix φ) W R0) :
    ∃ w : Fin K → Fin M → ℂ,
      (∀ k : Fin K, W k = Matrix.vecMulVec (w k) (star (w k))) ∧
      FeasibleTypeII ch w R0 φ := by
  have hfact : ∀ k : Fin K, ∃ wk : Fin M → ℂ, W k = Matrix.vecMulVec wk (star wk) :=
    fun k ↦ exists_vecMulVec_of_posSemidef_rank_le_one (h.1.2.1 k) (h.2 k)
  choose w hw using hfact
  have hW_eq : W = fun k ↦ Matrix.vecMulVec (w k) (star (w k)) := funext hw
  refine ⟨w, hw, (feasibleTypeII_iff_feasibleTypeIIRankOneSdr hnoise hgamma w R0 φ).mpr ?_⟩
  rwa [← hW_eq]

/-- When every matrix $\boldsymbol{W}_k$ in a feasible solution to the Type-II matrix subproblem
satisfies $\mathrm{rank}(\boldsymbol{W}_k) \le 1$, each $\boldsymbol{W}_k$ decomposes as
$\lambda_k \boldsymbol{v}_k \boldsymbol{v}_k^H$ with maximal eigenvalue $\lambda_k > 0$ and
unit-norm eigenvector $\|\boldsymbol{v}_k\| = 1$, and
$\boldsymbol{w}_k = \sqrt{\lambda_k}\boldsymbol{v}_k$ is Type-II feasible under
$\boldsymbol{\Phi}$. -/
theorem exists_eigen_beamformer_of_feasibleTypeIIRankOneSdr {M N K Q L : ℕ} (hM : 0 < M)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ} {φ : Fin N → ℝ}
    (h : FeasibleTypeIIRankOneSdr ch (phaseMatrix φ) W R0) :
    ∃ (lam : Fin K → ℝ) (v : Fin K → Fin M → ℂ),
      (∀ k : Fin K, 0 < lam k) ∧
      (∀ k : Fin K, (star (v k) ⬝ᵥ v k).re = 1) ∧
      (∀ k : Fin K, W k = (lam k : ℂ) • Matrix.vecMulVec (v k) (star (v k))) ∧
      (∀ k : Fin K, (W k) *ᵥ v k = (lam k : ℂ) • v k) ∧
      (∀ (k : Fin K) (μ : ℝ) (u : Fin M → ℂ), u ≠ 0 → (W k) *ᵥ u = (μ : ℂ) • u → μ ≤ lam k) ∧
      FeasibleTypeII ch (fun k ↦ ((Real.sqrt (lam k) : ℝ) : ℂ) • v k) R0 φ := by
  have hI : FeasibleTypeIRankOneSdr ch (phaseMatrix φ) W R0 :=
    ⟨feasibleTypeISdr_of_feasibleTypeIISdr h.1, h.2⟩
  obtain ⟨lam, v, hpos, hnorm, hW_eq, heigvec, hmax, -⟩ :=
    exists_eigen_beamformer_of_feasibleTypeIRankOneSdr hM hnoise hgamma hI
  have houter : (fun k ↦ Matrix.vecMulVec (((Real.sqrt (lam k) : ℝ) : ℂ) • v k)
      (star (((Real.sqrt (lam k) : ℝ) : ℂ) • v k))) = W := by
    funext k
    rw [hW_eq k]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
      star_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    have hsq : ((Real.sqrt (lam k) : ℝ) : ℂ) * ((Real.sqrt (lam k) : ℝ) : ℂ) = (lam k : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (hpos k).le
    calc ((Real.sqrt (lam k) : ℝ) : ℂ) * v k i * (((Real.sqrt (lam k) : ℝ) : ℂ) * star (v k j))
        = (((Real.sqrt (lam k) : ℝ) : ℂ) * ((Real.sqrt (lam k) : ℝ) : ℂ)) *
            (v k i * star (v k j)) := by ring
      _ = (lam k : ℂ) * (v k i * star (v k j)) := by rw [hsq]
  refine ⟨lam, v, hpos, hnorm, hW_eq, heigvec, hmax,
    (feasibleTypeII_iff_feasibleTypeIIRankOneSdr hnoise hgamma _ R0 φ).mpr ?_⟩
  rwa [houter]

/-! ### Optimality of Zero Dedicated Sensing Covariance on the Relaxed Subproblem -/

/-- Absorption of dedicated sensing covariance $\boldsymbol{R}_0$ into user beamforming matrices
via $\boldsymbol{W}_k^* = \boldsymbol{W}_k + \beta_k \boldsymbol{R}_0$. -/
noncomputable def absorbSensingCov {M K : ℕ} (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (β : Fin K → ℝ) : Fin K → Matrix (Fin M) (Fin M) ℂ :=
  fun k ↦ W k + (β k : ℝ) • R0

@[simp, grind =]
lemma absorbSensingCov_apply {M K : ℕ} (W : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (β : Fin K → ℝ) (k : Fin K) :
    absorbSensingCov W R0 β k = W k + (β k : ℝ) • R0 := rfl

/-- Total BS transmit covariance is preserved when $\boldsymbol{R}_0$ is absorbed into
$\{\boldsymbol{W}_k\}_{k=1}^K$ with unit-sum weights $\sum_{k=1}^K \beta_k = 1$. -/
theorem sdpTotalCov_zero_absorbSensingCov {M K : ℕ}
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    {β : Fin K → ℝ} (hsum : ∑ k : Fin K, β k = 1) :
    sdpTotalCov 0 (absorbSensingCov W R0 β) = sdpTotalCov R0 W := by
  ext i j
  simp only [sdpTotalCov_def, absorbSensingCov_apply, Matrix.zero_apply, zero_add,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum_c : (∑ k : Fin K, (β k : ℂ)) = 1 := by exact_mod_cast hsum
  rw [hsum_c, one_mul, add_comm]

/-- Minimum target beampattern gain is preserved when $\boldsymbol{R}_0$ is absorbed into
$\{\boldsymbol{W}_k\}_{k=1}^K$ with unit-sum weights $\sum_{k=1}^K \beta_k = 1$. -/
theorem sdpMinBeampatternGain_zero_absorbSensingCov {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    {β : Fin K → ℝ} (hsum : ∑ k : Fin K, β k = 1) :
    sdpMinBeampatternGain hL ch Φ 0 (absorbSensingCov W R0 β) =
      sdpMinBeampatternGain hL ch Φ R0 W := by
  simp only [sdpMinBeampatternGain_def, sdpTotalCov_zero_absorbSensingCov W R0 hsum]

/-- Absorbing $\boldsymbol{R}_0$ into $\{\boldsymbol{W}_k\}_{k=1}^K$ via nonnegative unit-sum
weights $\beta_k \ge 0$, $\sum_{k=1}^K \beta_k = 1$, maps any relaxed Type-II feasible pair
$(\boldsymbol{W}, \boldsymbol{R}_0)$ to a zero-sensing-covariance feasible design
$(\boldsymbol{W}^*, \boldsymbol{0})$ with identical target beampattern gain at every target. -/
theorem feasibleTypeIISdr_absorbSensingCov {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {Φ : Matrix (Fin N) (Fin N) ℂ}
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hfeas : FeasibleTypeIISdr ch Φ W R0)
    {β : Fin K → ℝ} (hβ_nonneg : ∀ k : Fin K, 0 ≤ β k) (hβ_sum : ∑ k : Fin K, β k = 1) :
    FeasibleInfoBeamformingSdr ch Φ (absorbSensingCov W R0 β) ∧
    FeasibleTypeIISdr ch Φ (absorbSensingCov W R0 β) 0 ∧
    (∀ l : Fin L,
      quadFormRe (sdpTotalCov 0 (absorbSensingCov W R0 β)) (effectiveTargetChannel ch Φ l) =
        quadFormRe (sdpTotalCov R0 W) (effectiveTargetChannel ch Φ l)) := by
  rcases hfeas with ⟨hR0, hW, hpow, hsinr, hclut, hcross⟩
  set Wstar := absorbSensingCov W R0 β
  have hcov : sdpTotalCov 0 Wstar = sdpTotalCov R0 W :=
    sdpTotalCov_zero_absorbSensingCov W R0 hβ_sum
  have hinfo : FeasibleInfoBeamformingSdr ch Φ Wstar := by
    refine ⟨fun k ↦ (hW k).add (hR0.smul (hβ_nonneg k)), ?_, fun k ↦ ?_, fun q ↦ ?_, ?_⟩
    · have htr_eq : ∑ k : Fin K, (Wstar k).trace.re =
          R0.trace.re + ∑ k : Fin K, (W k).trace.re := by
        simp only [Wstar, absorbSensingCov_apply, Matrix.trace_add, Matrix.trace_smul,
          Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Finset.sum_add_distrib,
          ← Finset.sum_mul, hβ_sum, one_mul]
        ring
      linarith
    · set hk := effectiveCuChannel ch Φ k
      have htot_k : quadFormRe (Wstar k) hk + ∑ j ∈ Finset.univ.erase k, quadFormRe (Wstar j) hk =
          quadFormRe R0 hk + (quadFormRe (W k) hk +
            ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) hk) := by
        have h1 : quadFormRe (Wstar k) hk + ∑ j ∈ Finset.univ.erase k, quadFormRe (Wstar j) hk =
            quadFormRe (sdpTotalCov 0 Wstar) hk := by
          rw [sdpTotalCov_def, zero_add, quadFormRe_sum_matrix,
            Finset.add_sum_erase Finset.univ (fun i ↦ quadFormRe (Wstar i) hk) (Finset.mem_univ k)]
        have h2 : quadFormRe R0 hk +
              (quadFormRe (W k) hk + ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) hk) =
            quadFormRe (sdpTotalCov R0 W) hk := by
          rw [sdpTotalCov_def, quadFormRe_add_matrix, quadFormRe_sum_matrix,
            Finset.add_sum_erase Finset.univ (fun i ↦ quadFormRe (W i) hk) (Finset.mem_univ k)]
        rw [h1, hcov, h2]
      have hWk_le : quadFormRe (W k) hk ≤ quadFormRe (Wstar k) hk := by
        simp only [Wstar, absorbSensingCov_apply, quadFormRe_add_matrix,
          quadFormRe_realSmul_matrix]
        have hsens_nn : 0 ≤ β k * quadFormRe R0 hk :=
          mul_nonneg (hβ_nonneg k) (quadFormRe_posSemidef_nonneg hR0 hk)
        linarith
      have hcoeff_nn : 0 ≤ 1 + 1 / ch.sinrThresh k := by
        have hpos := one_div_pos.mpr (hgamma k)
        linarith
      have hchain :
          (quadFormRe (Wstar k) hk + ∑ j ∈ Finset.univ.erase k, quadFormRe (Wstar j) hk) +
            ch.noiseVar k ≤ (1 + 1 / ch.sinrThresh k) * quadFormRe (Wstar k) hk := by
        calc (quadFormRe (Wstar k) hk + ∑ j ∈ Finset.univ.erase k, quadFormRe (Wstar j) hk) +
              ch.noiseVar k
            = (quadFormRe R0 hk + (quadFormRe (W k) hk +
                ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) hk)) + ch.noiseVar k := by rw [htot_k]
          _ ≤ (1 + 1 / ch.sinrThresh k) * quadFormRe (W k) hk := by linarith [hsinr k]
          _ ≤ (1 + 1 / ch.sinrThresh k) * quadFormRe (Wstar k) hk :=
              mul_le_mul_of_nonneg_left hWk_le hcoeff_nn
      linarith
    · rw [hcov]
      exact hclut q
    · simp only [sdpCrossCorrRe_def, sdpCrossCorrComplex_def, hcov]
      exact hcross
  refine ⟨hinfo, (feasibleTypeIISdr_zero_iff ch Φ Wstar).mpr hinfo, fun l ↦ ?_⟩
  rw [hcov]

/-- Whenever the semidefinite-relaxed Type-II subproblem is feasible with $K > 0$ communication
users and $L > 0$ targets, there exists an optimal solution $(\boldsymbol{W}^*, \boldsymbol{0})$
with zero dedicated sensing covariance $\boldsymbol{R}_0 = \boldsymbol{0}$. -/
theorem prop1_relaxed_exists_zero_sensingCov {M N K Q L : ℕ} (hL : 0 < L) (hK : 0 < K)
    {ch : IrsIsacChannel M N K Q L} (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {Φ : Matrix (Fin N) (Fin N) ℂ} (hfeas : ∃ W₀ R0₀, FeasibleTypeIISdr ch Φ W₀ R0₀) :
    ∃ W : Fin K → Matrix (Fin M) (Fin M) ℂ,
      FeasibleTypeIISdr ch Φ W 0 ∧
      ∀ W' R0', FeasibleTypeIISdr ch Φ W' R0' →
        sdpMinBeampatternGain hL ch Φ R0' W' ≤ sdpMinBeampatternGain hL ch Φ 0 W := by
  obtain ⟨W_opt, R0_opt, hopt_feas, hopt_max⟩ := exists_optimal_feasibleTypeIISdr hL ch Φ hfeas
  let β : Fin K → ℝ := fun _ ↦ (1 : ℝ) / (K : ℝ)
  have hβ_nn : ∀ k : Fin K, 0 ≤ β k := fun _ ↦ by positivity
  have hβ_sum : ∑ k : Fin K, β k = 1 := by
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp only [β, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hK_ne
  refine ⟨absorbSensingCov W_opt R0_opt β,
    (feasibleTypeIISdr_absorbSensingCov hgamma hopt_feas hβ_nn hβ_sum).2.1,
    fun W' R0' h' ↦ ?_⟩
  rw [sdpMinBeampatternGain_zero_absorbSensingCov hL ch Φ W_opt R0_opt hβ_sum]
  exact hopt_max W' R0' h'

/-- Optimal minimum beampattern gain of the semidefinite-relaxed Type-II subproblem under fixed
`Φ`. -/
noncomputable def optValTypeIISdr {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  sSup {v : ℝ | ∃ W R0, FeasibleTypeIISdr ch Φ W R0 ∧ v = sdpMinBeampatternGain hL ch Φ R0 W}

/-- Optimal minimum beampattern gain of the information-beamforming-only semidefinite-relaxed
subproblem ($\boldsymbol{R}_0 = \boldsymbol{0}$) under fixed `Φ`. -/
noncomputable def optValInfoBeamformingSdr {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (Φ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  sSup {v : ℝ | ∃ W, FeasibleInfoBeamformingSdr ch Φ W ∧ v = sdpMinBeampatternGain hL ch Φ 0 W}

/-- Removing the dedicated sensing covariance ($\boldsymbol{R}_0 = \boldsymbol{0}$) incurs zero
loss of optimality on the semidefinite-relaxed Type-II subproblem for $K > 0$ and $L > 0$. -/
theorem optValTypeIISdr_eq_optValInfoBeamformingSdr {M N K Q L : ℕ} (hL : 0 < L) (hK : 0 < K)
    (ch : IrsIsacChannel M N K Q L) (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    optValTypeIISdr hL ch Φ = optValInfoBeamformingSdr hL ch Φ := by
  rw [optValTypeIISdr, optValInfoBeamformingSdr]
  congr 1
  ext v
  let β : Fin K → ℝ := fun _ ↦ (1 : ℝ) / (K : ℝ)
  have hβ_nn : ∀ k : Fin K, 0 ≤ β k := fun _ ↦ by positivity
  have hβ_sum : ∑ k : Fin K, β k = 1 := by
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp only [β, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hK_ne
  constructor
  · rintro ⟨W, R0, hfeas, rfl⟩
    exact ⟨absorbSensingCov W R0 β,
      (feasibleTypeIISdr_absorbSensingCov hgamma hfeas hβ_nn hβ_sum).1,
      (sdpMinBeampatternGain_zero_absorbSensingCov hL ch Φ W R0 hβ_sum).symm⟩
  · rintro ⟨W, hinfo, rfl⟩
    exact ⟨W, 0, (feasibleTypeIISdr_zero_iff ch Φ W).mpr hinfo, rfl⟩

/-! ### Type-II Rank-One Reconstruction, Zero Relaxation Gap, and Dominance -/

/-- Exact Type-II SINR invariance under rank-one reconstruction: both the desired signal power and
the total multi-user plus dedicated-sensing interference power at communication user `k` are
identically preserved when $\boldsymbol{W}_k \succeq \boldsymbol{0}$. -/
theorem sinrTypeII_reconstruct_eq {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {W : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (R0 : Matrix (Fin M) (Fin M) ℂ) {k : Fin K} (hWk : (W k).PosSemidef) :
    sinrTypeII ch Φ (reconstructBeamformer ch Φ W) (reconstructSensingCov ch Φ W R0) k =
      quadFormRe (W k) (effectiveCuChannel ch Φ k) /
        (∑ j ∈ Finset.univ.erase k, quadFormRe (W j) (effectiveCuChannel ch Φ k) +
          quadFormRe R0 (effectiveCuChannel ch Φ k) + ch.noiseVar k) := by
  set hk := effectiveCuChannel ch Φ k
  set wTilde := reconstructBeamformer ch Φ W
  set R0Tilde := reconstructSensingCov ch Φ W R0
  have hnum : quadFormRe (Matrix.vecMulVec (wTilde k) (star (wTilde k))) hk =
      quadFormRe (W k) hk :=
    quadFormRe_reconstructBeamformer_eq ch Φ hWk
  have htot : quadFormRe (totalCov R0Tilde wTilde) hk = quadFormRe (sdpTotalCov R0 W) hk := by
    rw [totalCov_reconstructSensingCov]
  have hlhs : quadFormRe (totalCov R0Tilde wTilde) hk =
      quadFormRe R0Tilde hk + (quadFormRe (Matrix.vecMulVec (wTilde k) (star (wTilde k))) hk +
        ∑ j ∈ Finset.univ.erase k,
          quadFormRe (Matrix.vecMulVec (wTilde j) (star (wTilde j))) hk) := by
    rw [totalCov_def, quadFormRe_add_matrix, quadFormRe_sum_matrix,
      Finset.add_sum_erase Finset.univ
        (fun i ↦ quadFormRe (Matrix.vecMulVec (wTilde i) (star (wTilde i))) hk)
        (Finset.mem_univ k)]
  have hrhs : quadFormRe (sdpTotalCov R0 W) hk =
      quadFormRe R0 hk + (quadFormRe (W k) hk +
        ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) hk) := by
    rw [sdpTotalCov_def, quadFormRe_add_matrix, quadFormRe_sum_matrix,
      Finset.add_sum_erase Finset.univ (fun i ↦ quadFormRe (W i) hk) (Finset.mem_univ k)]
  have hden : (∑ j ∈ Finset.univ.erase k,
        quadFormRe (Matrix.vecMulVec (wTilde j) (star (wTilde j))) hk) +
        quadFormRe R0Tilde hk + ch.noiseVar k =
      (∑ j ∈ Finset.univ.erase k, quadFormRe (W j) hk) +
        quadFormRe R0 hk + ch.noiseVar k := by
    linarith [htot, hlhs, hrhs, hnum]
  rw [sinrTypeII_def, hnum, hden]

/-- For any feasible solution $(\{\boldsymbol{W}_k\}_{k=1}^K, \boldsymbol{R}_0)$ to the
semidefinite-relaxed Type-II subproblem under fixed phase shifts $\boldsymbol{\Phi}$, the
reconstructed rank-one pair $(\{\tilde{\boldsymbol{w}}_k\}_{k=1}^K, \tilde{\boldsymbol{R}}_0)$ is
Type-II feasible under $\boldsymbol{\Phi}$ and achieves the exact same sensing beampattern gain at
every target. -/
theorem feasibleTypeII_reconstruct_of_feasibleTypeIISdr {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ} {φ : Fin N → ℝ}
    (hfeas : FeasibleTypeIISdr ch (phaseMatrix φ) W R0) :
    FeasibleTypeII ch (reconstructBeamformer ch (phaseMatrix φ) W)
      (reconstructSensingCov ch (phaseMatrix φ) W R0) φ ∧
    (∀ l : Fin L,
      beampatternGain ch (phaseMatrix φ) (reconstructSensingCov ch (phaseMatrix φ) W R0)
        (reconstructBeamformer ch (phaseMatrix φ) W) l =
      quadFormRe (sdpTotalCov R0 W) (effectiveTargetChannel ch (phaseMatrix φ) l)) := by
  have hrecI := feasibleTypeI_reconstruct_of_feasibleTypeISdr hnoise hgamma
    (feasibleTypeISdr_of_feasibleTypeIISdr hfeas)
  rcases hfeas with ⟨hR0, hW, _, hsinr, _, _⟩
  refine ⟨⟨hrecI.1.1, hrecI.1.2.1, fun k ↦ ?_, hrecI.1.2.2.2.1, hrecI.1.2.2.2.2⟩, hrecI.2⟩
  rw [sinrTypeII_reconstruct_eq ch (phaseMatrix φ) R0 (hW k)]
  set hk := effectiveCuChannel ch (phaseMatrix φ) k
  set interf := ∑ j ∈ Finset.univ.erase k, quadFormRe (W j) hk
  set sens := quadFormRe R0 hk
  have hinterf : 0 ≤ interf :=
    Finset.sum_nonneg fun j _ ↦ quadFormRe_posSemidef_nonneg (hW j) hk
  have hsens : 0 ≤ sens := quadFormRe_posSemidef_nonneg hR0 hk
  have hden : 0 < interf + sens + ch.noiseVar k := by linarith [hnoise k]
  rw [le_div_iff₀ hden]
  have hk_sinr := hsinr k
  rw [one_div, inv_mul_eq_div] at hk_sinr
  have hmul := (le_div_iff₀ (hgamma k)).mp
    (by linarith : interf + sens + ch.noiseVar k ≤ quadFormRe (W k) hk / ch.sinrThresh k)
  linarith

/-- Optimal Type-II minimum beampattern gain for fixed IRS phase angles `φ`. -/
noncomputable def optValTypeIIFixedPhase {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (φ : Fin N → ℝ) : ℝ :=
  sSup {v : ℝ |
    ∃ w R0, FeasibleTypeII ch w R0 φ ∧ v = minBeampatternGain hL ch (phaseMatrix φ) R0 w}

/-- Under fixed IRS phase shifts $\boldsymbol{\Phi}$, the optimal objective value of the
semidefinite-relaxed Type-II subproblem equals that of the original rank-one Type-II problem. -/
theorem optValTypeIISdr_eq_optValTypeIIFixedPhase {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k) (φ : Fin N → ℝ) :
    optValTypeIISdr hL ch (phaseMatrix φ) = optValTypeIIFixedPhase hL ch φ := by
  rw [optValTypeIISdr, optValTypeIIFixedPhase]
  congr 1
  ext v
  constructor
  · rintro ⟨W, R0, hfeas, rfl⟩
    exact ⟨reconstructBeamformer ch (phaseMatrix φ) W,
      reconstructSensingCov ch (phaseMatrix φ) W R0,
      (feasibleTypeII_reconstruct_of_feasibleTypeIISdr hnoise hgamma hfeas).1,
      (minBeampatternGain_reconstruct_eq hL ch (phaseMatrix φ) W R0).symm⟩
  · rintro ⟨w, R0, hfeas, rfl⟩
    exact ⟨fun k ↦ Matrix.vecMulVec (w k) (star (w k)), R0,
      ((feasibleTypeII_iff_feasibleTypeIIRankOneSdr hnoise hgamma w R0 φ).mp hfeas).1,
      (sdpMinBeampatternGain_vecMulVec hL ch (phaseMatrix φ) R0 w).symm⟩

/-- If $(\{\boldsymbol{W}_k\}_{k=1}^K, \boldsymbol{R}_0)$ is an optimal solution to the
semidefinite-relaxed Type-II subproblem under fixed phase shifts $\boldsymbol{\Phi}$, then
$(\{\tilde{\boldsymbol{w}}_k\}_{k=1}^K, \tilde{\boldsymbol{R}}_0)$ is optimal for the Type-II
problem under $\boldsymbol{\Phi}$, and its rank-one outer-product lift is optimal among all
rank-one Type-II matrix solutions. -/
theorem typeII_rankOne_reconstruction_optimal {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ} {φ : Fin N → ℝ}
    (hfeas : FeasibleTypeIISdr ch (phaseMatrix φ) W R0)
    (hopt : ∀ W' R0', FeasibleTypeIISdr ch (phaseMatrix φ) W' R0' →
      sdpMinBeampatternGain hL ch (phaseMatrix φ) R0' W' ≤
        sdpMinBeampatternGain hL ch (phaseMatrix φ) R0 W) :
    let wTilde := reconstructBeamformer ch (phaseMatrix φ) W
    let R0Tilde := reconstructSensingCov ch (phaseMatrix φ) W R0
    FeasibleTypeII ch wTilde R0Tilde φ ∧
    (∀ w' R0', FeasibleTypeII ch w' R0' φ →
      minBeampatternGain hL ch (phaseMatrix φ) R0' w' ≤
        minBeampatternGain hL ch (phaseMatrix φ) R0Tilde wTilde) ∧
    FeasibleTypeIIRankOneSdr ch (phaseMatrix φ)
      (fun k ↦ Matrix.vecMulVec (wTilde k) (star (wTilde k))) R0Tilde ∧
    (∀ W' R0', FeasibleTypeIIRankOneSdr ch (phaseMatrix φ) W' R0' →
      sdpMinBeampatternGain hL ch (phaseMatrix φ) R0' W' ≤
        sdpMinBeampatternGain hL ch (phaseMatrix φ) R0Tilde
          (fun k ↦ Matrix.vecMulVec (wTilde k) (star (wTilde k)))) := by
  intro wTilde R0Tilde
  have hrec := (feasibleTypeII_reconstruct_of_feasibleTypeIISdr hnoise hgamma hfeas).1
  have hobj_eq : minBeampatternGain hL ch (phaseMatrix φ) R0Tilde wTilde =
      sdpMinBeampatternGain hL ch (phaseMatrix φ) R0 W :=
    minBeampatternGain_reconstruct_eq hL ch (phaseMatrix φ) W R0
  have hopt_w : ∀ w' R0', FeasibleTypeII ch w' R0' φ →
      minBeampatternGain hL ch (phaseMatrix φ) R0' w' ≤
        minBeampatternGain hL ch (phaseMatrix φ) R0Tilde wTilde := by
    intro w' R0' hw'
    have hsdr' := ((feasibleTypeII_iff_feasibleTypeIIRankOneSdr hnoise hgamma w' R0' φ).mp hw').1
    rw [hobj_eq, ← sdpMinBeampatternGain_vecMulVec hL ch (phaseMatrix φ) R0' w']
    exact hopt _ R0' hsdr'
  have hrank1 :=
    (feasibleTypeII_iff_feasibleTypeIIRankOneSdr hnoise hgamma wTilde R0Tilde φ).mp hrec
  refine ⟨hrec, hopt_w, hrank1, fun W' R0' hW' ↦ ?_⟩
  rw [sdpMinBeampatternGain_vecMulVec, hobj_eq]
  exact hopt W' R0' hW'.1

/-- Whenever the Type-II problem is feasible at fixed IRS phase angles `φ`, an optimal BS
beamforming and sensing covariance pair `(w*, R0*)` exists unconditionally. -/
theorem exists_optimal_feasibleTypeIIFixedPhase {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k) {φ : Fin N → ℝ}
    (hfeas : ∃ w₀ R0₀, FeasibleTypeII ch w₀ R0₀ φ) :
    ∃ (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ),
      FeasibleTypeII ch w R0 φ ∧
      ∀ w' R0', FeasibleTypeII ch w' R0' φ →
        minBeampatternGain hL ch (phaseMatrix φ) R0' w' ≤
          minBeampatternGain hL ch (phaseMatrix φ) R0 w := by
  rcases hfeas with ⟨w₀, R0₀, h0⟩
  have hsdr₀ := ((feasibleTypeII_iff_feasibleTypeIIRankOneSdr hnoise hgamma w₀ R0₀ φ).mp h0).1
  obtain ⟨W, R0, hW_feas, hW_opt⟩ := exists_optimal_feasibleTypeIISdr hL ch (phaseMatrix φ)
    ⟨_, R0₀, hsdr₀⟩
  have hlem := typeII_rankOne_reconstruction_optimal hL hnoise hgamma hW_feas hW_opt
  exact ⟨_, _, hlem.1, hlem.2.1⟩

/-- Whenever the semidefinite-relaxed Type-II subproblem is feasible under $\boldsymbol{\Phi}$, the
semidefinite-relaxed Type-I subproblem achieves at least as large an optimal minimum sensing
beampattern gain. -/
theorem optValTypeIISdr_le_optValTypeISdr {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} {Φ : Matrix (Fin N) (Fin N) ℂ}
    (hfeas : ∃ W₀ R0₀, FeasibleTypeIISdr ch Φ W₀ R0₀) :
    optValTypeIISdr hL ch Φ ≤ optValTypeISdr hL ch Φ := by
  rcases hfeas with ⟨W₀, R0₀, h0⟩
  obtain ⟨W₁, R0₁, _, hmax₁⟩ := exists_optimal_feasibleTypeISdr hL ch Φ
    ⟨W₀, R0₀, feasibleTypeISdr_of_feasibleTypeIISdr h0⟩
  have hbdd : BddAbove
      {v : ℝ | ∃ W R0, FeasibleTypeISdr ch Φ W R0 ∧ v = sdpMinBeampatternGain hL ch Φ R0 W} := by
    refine ⟨sdpMinBeampatternGain hL ch Φ R0₁ W₁, ?_⟩
    rintro v ⟨W, R0, hI, rfl⟩
    exact hmax₁ W R0 hI
  refine csSup_le ⟨sdpMinBeampatternGain hL ch Φ R0₀ W₀, W₀, R0₀, h0, rfl⟩ ?_
  rintro v ⟨W, R0, hII, rfl⟩
  exact le_csSup hbdd ⟨W, R0, feasibleTypeISdr_of_feasibleTypeIISdr hII, rfl⟩

/-- Whenever the Type-II problem is feasible at fixed IRS phase angles `φ`, the Type-I problem at
`φ` achieves at least as large an optimal minimum sensing beampattern gain. -/
theorem optValTypeIIFixedPhase_le_optValTypeIFixedPhase {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    {φ : Fin N → ℝ} (hfeas : ∃ w₀ R0₀, FeasibleTypeII ch w₀ R0₀ φ) :
    optValTypeIIFixedPhase hL ch φ ≤ optValTypeIFixedPhase hL ch φ := by
  rcases hfeas with ⟨w₀, R0₀, h0⟩
  have hP0 : 0 ≤ ch.maxPower := (transmitPower_nonneg h0.1 w₀).trans h0.2.1
  obtain ⟨B, hB⟩ := bddAbove_objTypeI hL ch hP0
  have hbdd : BddAbove {v : ℝ | ∃ w R0,
      FeasibleTypeI ch w R0 φ ∧ v = minBeampatternGain hL ch (phaseMatrix φ) R0 w} := by
    refine ⟨B, ?_⟩
    rintro v ⟨w, R0, hI, rfl⟩
    exact hB ⟨w, R0, φ, hI, rfl⟩
  refine csSup_le ⟨minBeampatternGain hL ch (phaseMatrix φ) R0₀ w₀, w₀, R0₀, h0, rfl⟩ ?_
  rintro v ⟨w, R0, hII, rfl⟩
  exact le_csSup hbdd ⟨w, R0, feasibleTypeI_of_feasibleTypeII hnoise hII, rfl⟩

end Papers.arxiv_2208_03970
