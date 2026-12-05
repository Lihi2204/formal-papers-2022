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

public import Papers.arxiv_2208_03970.AlternatingAlgorithms

/-!
# Concrete Intended-Domain Witnesses and Compiled Source Discrepancy Counterexamples

Non-vacuity witnesses on concrete physical IRS-assisted ISAC channels (`M = 2, N = 2, K = 2,
Q = 2, L = 2` and `K = 3`) verifying that all standing physicality conditions
(`IrsIsacChannel.IsPhysical`), Type-I and Type-II feasibility constraints, positive minimum
target beampattern gain, strict dedicated-sensing gain for Type-I CUs, and
alternating-optimization algorithm invariants are jointly inhabited, together with compiling
counterexamples on physical channels for every compiled source discrepancy documented in
`README.md#formalization-notes`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_03970.witnessChannel` and
  `Papers.arxiv_2208_03970.witnessChannel_isPhysical`: concrete physical IRS-assisted ISAC
  channel with $M = 2$ BS antennas, $N = 2$ IRS elements, $K = 2$ CUs, $Q = 2$ clutters, and
  $L = 2$ targets.
- `Papers.arxiv_2208_03970.witness_feasibleTypeII`,
  `Papers.arxiv_2208_03970.witness_feasibleTypeI`, and
  `Papers.arxiv_2208_03970.witness_dedicated_sensing_strict_gain`: joint non-vacuity of `(P1)`
  and `(P2)` and strict improvement of minimum target beampattern gain from dedicated sensing
  covariance $\boldsymbol{R}_0 \succ \boldsymbol{0}$ in the Type-I regime.
- `Papers.arxiv_2208_03970.erratum1_unconjugated_phase_counterexample`,
  `Papers.arxiv_2208_03970.erratum2_complex_crossCorr_counterexample`,
  `Papers.arxiv_2208_03970.erratum3_typeIISdr_multiplicity_counterexample`, and
  `Papers.arxiv_2208_03970.erratum4_typeIIPhaseRhs_counterexample`: compiling counterexamples on
  physical channels for `README.md#formalization-notes` Items 1–4.

## Source correspondence

- `arXiv:2208.03970v1`, Section II (`main.tex`, lines 83–185) & Section V (`main.tex`, lines
  389–476): physical parameter regime and dedicated-sensing gain.
- `arXiv:2208.03970v1`, Section II.B eq. (8), Section III.B eqs. (14)–(15), Section IV.A eq.
  (18b), and Section IV.B eq. (20): compiled source discrepancies verified by counterexample.

## Formalization Notes

Formalizes compiling counterexamples for all four items in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_03970

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Joint Intended-Domain Non-Vacuity Witness (`M = 2, N = 2, K = 2, Q = 2, L = 2`) -/

/-- Concrete IRS-assisted ISAC channel with $M = 2$ BS antennas, $N = 2$ IRS elements, $K = 2$ CUs,
$Q = 2$ clutters, and $L = 2$ targets at angles $\theta_0 = -\pi/6$ and $\theta_1 = \pi/6$. -/
noncomputable def witnessChannel : IrsIsacChannel 2 2 2 2 2 where
  bsToIrs := 1
  bsToCu := ![ ![1, 0], ![0, 1] ]
  irsToCu := ![ ![1, 0], ![0, 1] ]
  bsToClutter := ![ ![1, 0], ![0, 1] ]
  irsToClutter := ![ ![1, 0], ![0, 1] ]
  targetAngle := ![ -(Real.pi / 6), Real.pi / 6 ]
  elementSpacing := 1
  wavelength := 2
  noiseVar := ![1, 1]
  maxPower := 10
  sinrThresh := ![1, 1]
  clutterThresh := ![10, 10]
  crossThresh := 10

/-- `witnessChannel` satisfies every physicality condition of `IrsIsacChannel.IsPhysical`. -/
theorem witnessChannel_isPhysical : witnessChannel.IsPhysical where
  one_lt_M := by decide
  one_lt_N := by decide
  zero_lt_K := by decide
  zero_lt_Q := by decide
  one_lt_L := by decide
  targetAngle_mem l := by
    fin_cases l
    · change -(Real.pi / 6) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
      constructor <;> linarith [Real.pi_pos]
    · change Real.pi / 6 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
      constructor <;> linarith [Real.pi_pos]
  elementSpacing_pos := by norm_num [witnessChannel]
  wavelength_pos := by norm_num [witnessChannel]
  noiseVar_pos k := by
    fin_cases k <;> norm_num [witnessChannel]
  maxPower_pos := by norm_num [witnessChannel]
  sinrThresh_pos k := by
    fin_cases k <;> norm_num [witnessChannel]
  clutterThresh_pos q := by
    fin_cases q <;> norm_num [witnessChannel]

/-- Concrete BS communication beamforming vectors $\boldsymbol{w}_0 = [1, 0]^T$,
$\boldsymbol{w}_1 = [0, 1]^T$. -/
def witnessW : Fin 2 → Fin 2 → ℂ :=
  ![ ![1, 0], ![0, 1] ]

/-- Concrete positive-definite dedicated sensing covariance
$\boldsymbol{R}_0 = \frac{1}{2}\boldsymbol{I}_2$. -/
noncomputable def witnessR0 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Concrete IRS phase vector $\boldsymbol{\varphi} = [2\pi, 2\pi]^T \in (0, 2\pi]^2$, for which
$\boldsymbol{\Phi} = \boldsymbol{I}_2$. -/
noncomputable def witnessPhi : Fin 2 → ℝ :=
  ![2 * Real.pi, 2 * Real.pi]

private lemma phaseMatrix_witnessPhi : phaseMatrix witnessPhi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessPhi, Complex.exp_two_pi_mul_I]

private lemma steeringVec_witnessChannel_0 :
    steeringVec witnessChannel 0 = ![1, -Complex.I] := by
  ext n
  fin_cases n
  · dsimp; simp [steeringVec_apply, witnessChannel]
  · dsimp
    rw [steeringVec_apply]
    have harg :
        (((2 * Real.pi * ((1 : Fin 2) : ℝ) * witnessChannel.elementSpacing /
          witnessChannel.wavelength) * Real.sin (witnessChannel.targetAngle 0) : ℝ) : ℂ) *
          Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) := by
      simp only [witnessChannel, Fin.val_one, Nat.cast_one, Matrix.cons_val_zero,
        Real.sin_neg, Real.sin_pi_div_six]
      push_cast
      ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private lemma steeringVec_witnessChannel_1 :
    steeringVec witnessChannel 1 = ![1, Complex.I] := by
  ext n
  fin_cases n
  · dsimp; simp [steeringVec_apply, witnessChannel]
  · dsimp
    rw [steeringVec_apply]
    have harg :
        (((2 * Real.pi * ((1 : Fin 2) : ℝ) * witnessChannel.elementSpacing /
          witnessChannel.wavelength) * Real.sin (witnessChannel.targetAngle 1) : ℝ) : ℂ) *
          Complex.I = ((Real.pi / 2 : ℂ) * Complex.I) := by
      have hang : witnessChannel.targetAngle 1 = Real.pi / 6 := rfl
      rw [hang, Real.sin_pi_div_six]
      simp only [witnessChannel, Fin.val_one, Nat.cast_one]
      push_cast
      ring
    rw [harg, Complex.exp_pi_div_two_mul_I]

private lemma witnessR0_posSemidef : witnessR0.PosSemidef :=
  Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

private lemma effectiveCuChannel_witness_0 :
    effectiveCuChannel witnessChannel (phaseMatrix witnessPhi) 0 = ![2, 0] := by
  ext m
  fin_cases m
  · dsimp; simp [effectiveCuChannel_def, phaseMatrix_witnessPhi, witnessChannel]; norm_num
  · dsimp; simp [effectiveCuChannel_def, phaseMatrix_witnessPhi, witnessChannel]

private lemma effectiveCuChannel_witness_1 :
    effectiveCuChannel witnessChannel (phaseMatrix witnessPhi) 1 = ![0, 2] := by
  ext m
  fin_cases m
  · dsimp; simp [effectiveCuChannel_def, phaseMatrix_witnessPhi, witnessChannel]
  · dsimp; simp [effectiveCuChannel_def, phaseMatrix_witnessPhi, witnessChannel]; norm_num

private lemma effectiveClutterChannel_witness_0 :
    effectiveClutterChannel witnessChannel (phaseMatrix witnessPhi) 0 = ![2, 0] := by
  ext m
  fin_cases m
  · dsimp; simp [effectiveClutterChannel_def, phaseMatrix_witnessPhi, witnessChannel]; norm_num
  · dsimp; simp [effectiveClutterChannel_def, phaseMatrix_witnessPhi, witnessChannel]

private lemma effectiveClutterChannel_witness_1 :
    effectiveClutterChannel witnessChannel (phaseMatrix witnessPhi) 1 = ![0, 2] := by
  ext m
  fin_cases m
  · dsimp; simp [effectiveClutterChannel_def, phaseMatrix_witnessPhi, witnessChannel]
  · dsimp; simp [effectiveClutterChannel_def, phaseMatrix_witnessPhi, witnessChannel]; norm_num

private lemma effectiveTargetChannel_witness_0 :
    effectiveTargetChannel witnessChannel (phaseMatrix witnessPhi) 0 = ![1, -Complex.I] := by
  rw [effectiveTargetChannel_def, phaseMatrix_witnessPhi, steeringVec_witnessChannel_0]
  simp [witnessChannel]

private lemma effectiveTargetChannel_witness_1 :
    effectiveTargetChannel witnessChannel (phaseMatrix witnessPhi) 1 = ![1, Complex.I] := by
  rw [effectiveTargetChannel_def, phaseMatrix_witnessPhi, steeringVec_witnessChannel_1]
  simp [witnessChannel]

/-- Joint feasibility of `(witnessW, witnessR0, witnessPhi)` for problem `(P2)` (Type-II CUs)
on `witnessChannel`. -/
theorem witness_feasibleTypeII :
    FeasibleTypeII witnessChannel witnessW witnessR0 witnessPhi := by
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine ⟨witnessR0_posSemidef, ?_, ?_, ?_, ?_⟩
  · simp [transmitPower_def, witnessR0, witnessW, witnessChannel, dotProduct]
    norm_num
  · intro k
    fin_cases k
    · dsimp
      rw [sinrTypeII_def, effectiveCuChannel_witness_0, herase0]
      simp only [Finset.sum_singleton, quadFormRe_vecMulVec]
      simp [witnessW, witnessR0, witnessChannel, quadFormRe_def, quadForm_def,
        dotProduct, Matrix.mulVec]
      norm_num
    · dsimp
      rw [sinrTypeII_def, effectiveCuChannel_witness_1, herase1]
      simp only [Finset.sum_singleton, quadFormRe_vecMulVec]
      simp [witnessW, witnessR0, witnessChannel, quadFormRe_def, quadForm_def,
        dotProduct, Matrix.mulVec]
      norm_num
  · intro q
    fin_cases q
    · dsimp
      rw [clutterPower_def, effectiveClutterChannel_witness_0]
      simp only [totalCov_def, quadFormRe_add_matrix,
        quadFormRe_vecMulVec, Fin.sum_univ_two]
      simp [witnessW, witnessR0, witnessChannel, quadFormRe_def, quadForm_def,
        dotProduct, Matrix.mulVec]
      norm_num
    · dsimp
      rw [clutterPower_def, effectiveClutterChannel_witness_1]
      simp only [totalCov_def, quadFormRe_add_matrix,
        quadFormRe_vecMulVec, Fin.sum_univ_two]
      simp [witnessW, witnessR0, witnessChannel, quadFormRe_def, quadForm_def,
        dotProduct, Matrix.mulVec]
      norm_num
  · rw [crossCorrRe_def, crossCorrComplex_def]
    have hfilt0 :
        Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) < i) = {1} := by decide
    have hfilt1 :
        Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) < i) = ∅ := by decide
    simp only [Fin.sum_univ_two, hfilt0, hfilt1, Finset.sum_singleton, Finset.sum_empty, add_zero,
      crossCorrCoeff_def, effectiveTargetChannel_witness_0, effectiveTargetChannel_witness_1,
      totalCov_def, bilinearForm_add_matrix, bilinearForm_vecMulVec]
    simp [witnessW, witnessR0, witnessChannel, bilinearForm_def, dotProduct, Matrix.mulVec]

/-- Joint feasibility of `(witnessW, witnessR0, witnessPhi)` for problem `(P1)` (Type-I CUs)
on `witnessChannel`. -/
theorem witness_feasibleTypeI :
    FeasibleTypeI witnessChannel witnessW witnessR0 witnessPhi :=
  feasibleTypeI_of_feasibleTypeII witnessChannel_isPhysical.noiseVar_pos witness_feasibleTypeII

/-- Strictly positive minimum target beampattern gain achieved by
`(witnessW, witnessR0, witnessPhi)` on `witnessChannel`, together with strict improvement over
zero dedicated sensing covariance $\boldsymbol{R}_0 = \boldsymbol{0}$. -/
theorem witness_dedicated_sensing_strict_gain :
    minBeampatternGain (by decide) witnessChannel (phaseMatrix witnessPhi) 0 witnessW = 2 ∧
    minBeampatternGain (by decide)
      witnessChannel (phaseMatrix witnessPhi) witnessR0 witnessW = 3 := by
  constructor
  · have hgain : ∀ l : Fin 2,
        beampatternGain witnessChannel (phaseMatrix witnessPhi) 0 witnessW l = 2 := by
      intro l
      fin_cases l
      · dsimp
        rw [beampatternGain_def, effectiveTargetChannel_witness_0]
        simp only [totalCov_def, quadFormRe_add_matrix,
          quadFormRe_vecMulVec, Fin.sum_univ_two]
        simp [witnessW, dotProduct]
        norm_num
      · dsimp
        rw [beampatternGain_def, effectiveTargetChannel_witness_1]
        simp only [totalCov_def, quadFormRe_add_matrix,
          quadFormRe_vecMulVec, Fin.sum_univ_two]
        simp [witnessW, dotProduct]
        norm_num
    simp only [minBeampatternGain_def, hgain]
    exact Finset.inf'_const _ 2
  · have hgain : ∀ l : Fin 2,
        beampatternGain witnessChannel (phaseMatrix witnessPhi) witnessR0 witnessW l = 3 := by
      intro l
      fin_cases l
      · dsimp
        rw [beampatternGain_def, effectiveTargetChannel_witness_0]
        simp only [totalCov_def, quadFormRe_add_matrix,
          quadFormRe_vecMulVec, Fin.sum_univ_two]
        simp [witnessW, witnessR0, quadFormRe_def, quadForm_def, dotProduct, Matrix.mulVec]
        norm_num
      · dsimp
        rw [beampatternGain_def, effectiveTargetChannel_witness_1]
        simp only [totalCov_def, quadFormRe_add_matrix,
          quadFormRe_vecMulVec, Fin.sum_univ_two]
        simp [witnessW, witnessR0, quadFormRe_def, quadForm_def, dotProduct, Matrix.mulVec]
        norm_num
    simp only [minBeampatternGain_def, hgain]
    exact Finset.inf'_const _ 3

/-! ### Compiling Counterexamples for Compiled Source Discrepancies (`README.md#formalization-notes`
Items 1–4) -/

/-- **Erratum 1 Counterexample (`README.md#formalization-notes` Item 1)**: on the physical channel
`witnessChannel`,
evaluating the augmented target quadratic form $\bar{\boldsymbol{\phi}}^H
\bar{\boldsymbol{R}}^{\mathrm{target}}(\theta_0) \bar{\boldsymbol{\phi}}$ with the un-conjugated
phase vector $\boldsymbol{\phi} = [e^{j\phi_1}, \dots, e^{j\phi_N}]^T$ (eqs. (14)–(15), `main.tex`
lines 227, 242) at $\boldsymbol{\varphi} = [\pi/2, 0]^T$ and $\boldsymbol{w}_0 = [1, 1]^T$ gives
`0`, whereas the true target beampattern gain $\rho(\theta_0)$ is `4`. -/
theorem erratum1_unconjugated_phase_counterexample :
    let φ : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let w : Fin 2 → Fin 2 → ℂ := ![ ![1, 1], 0 ]
    let unconjAug : Fin 3 → ℂ :=
      augVec (fun n ↦ Complex.exp ((φ n : ℂ) * Complex.I))
    quadFormRe (augTargetPhaseMatrix witnessChannel (totalCov 0 w) 0) unconjAug = 0 ∧
    beampatternGain witnessChannel (phaseMatrix φ) 0 w 0 = 4 := by
  intro φ w unconjAug
  have hphi : conjPhaseVec φ = ![-Complex.I, 1] := by
    ext n
    fin_cases n
    · dsimp
      simp [conjPhaseVec_apply, φ, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    · dsimp; simp [conjPhaseVec_apply, φ]
  have htarget :
      effectiveTargetChannel witnessChannel (phaseMatrix φ) 0 = ![-Complex.I, -Complex.I] := by
    rw [effectiveTargetChannel_eq_mulVec, hphi, steeringVec_witnessChannel_0, witnessChannel]
    ext m
    fin_cases m <;> dsimp <;> simp [Matrix.mulVec, dotProduct]
  have haug_eq : unconjAug = augPhaseVec (![-(Real.pi / 2), 0]) := by
    ext p
    induction p using Fin.lastCases with
    | last => simp only [unconjAug, augPhaseVec_def, augVec_last]
    | cast n =>
      simp only [unconjAug, augPhaseVec_def, augVec_castSucc]
      fin_cases n
      · dsimp; simp [conjPhaseVec_apply, φ]
      · dsimp; simp [conjPhaseVec_apply, φ]
  have htarget_neg :
      effectiveTargetChannel witnessChannel (phaseMatrix (![-(Real.pi / 2), 0])) 0 =
        ![Complex.I, -Complex.I] := by
    rw [effectiveTargetChannel_eq_mulVec, steeringVec_witnessChannel_0, witnessChannel]
    ext m
    fin_cases m <;> dsimp <;> simp [conjPhaseVec_apply, Matrix.mulVec, dotProduct]
  constructor
  · rw [haug_eq, ← beampatternGain_eq_quadFormRe_augTarget witnessChannel _
      Matrix.isHermitian_zero w 0, beampatternGain_def, htarget_neg]
    simp only [totalCov_def, quadFormRe_add_matrix, quadFormRe_vecMulVec, Fin.sum_univ_two]
    simp [w, dotProduct]
  · rw [beampatternGain_def, htarget]
    simp only [totalCov_def, quadFormRe_add_matrix, quadFormRe_vecMulVec, Fin.sum_univ_two]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_zero,
      Complex.normSq_zero, add_zero]
    have hdot : star (![-Complex.I, -Complex.I] : Fin 2 → ℂ) ⬝ᵥ ![1, 1] =
        ((2 : ℝ) : ℂ) * Complex.I := by
      simp [dotProduct, Fin.sum_univ_two]
      ring
    rw [hdot, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I]
    norm_num

/-- **Erratum 2 Counterexample (`README.md#formalization-notes` Item 2)**: on a physical channel
with target angles
$\theta_0 = 0$ and $\theta_1 = \pi/6$, the upper-triangular cross-correlation pattern
$P^{\mathrm{cross}} = \frac{2}{L(L-1)} \sum_{l < i} P(\theta_l, \theta_i)$ (eq. (8), `main.tex`
line 141) has imaginary part `1 ≠ 0`, so $P^{\mathrm{cross}} \notin \mathbb{R}$. -/
theorem erratum2_complex_crossCorr_counterexample :
    let ch : IrsIsacChannel 2 2 2 2 2 :=
      { witnessChannel with targetAngle := ![0, Real.pi / 6] }
    ch.IsPhysical ∧
    (crossCorrComplex ch (phaseMatrix witnessPhi) 0 witnessW).im = 1 := by
  intro ch
  refine ⟨{ witnessChannel_isPhysical with
    targetAngle_mem := fun l ↦ by
      fin_cases l
      · change (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
        constructor <;> linarith [Real.pi_pos]
      · change Real.pi / 6 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
        constructor <;> linarith [Real.pi_pos] }, ?_⟩
  have hst0 : steeringVec ch 0 = ![1, 1] := by
    ext n; fin_cases n <;> dsimp <;> simp [steeringVec_apply, ch]
  have hst1 : steeringVec ch 1 = ![1, Complex.I] := by
    ext n
    fin_cases n
    · dsimp; simp [steeringVec_apply, ch]
    · dsimp
      rw [steeringVec_apply]
      have harg :
          (((2 * Real.pi * ((1 : Fin 2) : ℝ) * ch.elementSpacing / ch.wavelength) *
            Real.sin (ch.targetAngle 1) : ℝ) : ℂ) * Complex.I =
            ((Real.pi / 2 : ℂ) * Complex.I) := by
        have hang : ch.targetAngle 1 = Real.pi / 6 := rfl
        rw [hang, Real.sin_pi_div_six]
        simp only [ch, witnessChannel, Fin.val_one, Nat.cast_one]
        push_cast
        ring
      rw [harg, Complex.exp_pi_div_two_mul_I]
  have ht0 : effectiveTargetChannel ch (phaseMatrix witnessPhi) 0 = ![1, 1] := by
    rw [effectiveTargetChannel_def, phaseMatrix_witnessPhi, hst0]
    simp [ch, witnessChannel]
  have ht1 : effectiveTargetChannel ch (phaseMatrix witnessPhi) 1 = ![1, Complex.I] := by
    rw [effectiveTargetChannel_def, phaseMatrix_witnessPhi, hst1]
    simp [ch, witnessChannel]
  rw [crossCorrComplex_def]
  have hfilt0 :
      Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) < i) = {1} := by decide
  have hfilt1 :
      Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) < i) = ∅ := by decide
  simp only [ch, Fin.sum_univ_two, hfilt0, hfilt1, Finset.sum_singleton, Finset.sum_empty, add_zero,
    crossCorrCoeff_def, ht0, ht1, totalCov_def, bilinearForm_add_matrix,
    bilinearForm_vecMulVec]
  simp [witnessW, bilinearForm_def, dotProduct]
  norm_num

/-- **Erratum 3 Counterexample (`README.md#formalization-notes` Item 3)**: on a physical channel
with $K = 3$ Type-II
CUs, a design satisfying $\gamma_0^{\mathrm{II}} = 1 \ge \Gamma_0 = 1$ (eq. (5)) violates the
paper's eq. (18b) (`main.tex` line 292) where $\boldsymbol{R}_0$ is summed $K - 1 = 2$ times,
yielding `-1 < 0`. -/
theorem erratum3_typeIISdr_multiplicity_counterexample :
    let ch : IrsIsacChannel 2 2 3 2 2 :=
      { bsToIrs := 0
        bsToCu := ![ ![1, 0], ![0, 1], ![1, 0] ]
        irsToCu := ![0, 0, 0]
        bsToClutter := ![ ![1, 0], ![0, 1] ]
        irsToClutter := ![0, 0]
        targetAngle := ![ -(Real.pi / 6), Real.pi / 6 ]
        elementSpacing := 1
        wavelength := 2
        noiseVar := ![1, 1, 1]
        maxPower := 10
        sinrThresh := ![1, 1, 1]
        clutterThresh := ![10, 10]
        crossThresh := 10 }
    let w : Fin 3 → Fin 2 → ℂ := ![ ![(Real.sqrt 2 : ℂ), 0], ![0, 1], 0 ]
    let R0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let W : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ Matrix.vecMulVec (w k) (star (w k))
    ch.IsPhysical ∧
    ch.sinrThresh 0 ≤ sinrTypeII ch (phaseMatrix witnessPhi) w R0 0 ∧
    (1 / ch.sinrThresh 0) * quadFormRe (W 0) (effectiveCuChannel ch (phaseMatrix witnessPhi) 0) -
      ∑ j ∈ Finset.univ.erase (0 : Fin 3),
        quadFormRe (W j + R0) (effectiveCuChannel ch (phaseMatrix witnessPhi) 0) -
      ch.noiseVar 0 = -1 := by
  intro ch w R0 W
  have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  refine ⟨{ witnessChannel_isPhysical with
    zero_lt_K := by decide
    noiseVar_pos := fun k ↦ by fin_cases k <;> norm_num [ch]
    sinrThresh_pos := fun k ↦ by fin_cases k <;> norm_num [ch] }, ?_, ?_⟩
  · rw [sinrTypeII_def, herase]
    simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), quadFormRe_vecMulVec]
    simp [ch, w, R0, effectiveCuChannel_def, quadFormRe_def, quadForm_def, dotProduct,
      Matrix.mulVec]
    norm_num
  · rw [herase]
    simp only [W, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), quadFormRe_add_matrix,
      quadFormRe_vecMulVec]
    simp [ch, w, R0, effectiveCuChannel_def, quadFormRe_def, quadForm_def, dotProduct,
      Matrix.mulVec]
    norm_num

/-- **Erratum 4 Counterexample (`README.md#formalization-notes` Item 4)**: on a physical channel
with direct BS-to-CU
sensing interference $\boldsymbol{h}_{bu,0}^H \boldsymbol{R}_0 \boldsymbol{h}_{bu,0} = 1 > 0$,
a design satisfies the un-shifted Type-II phase inequality using $c_0^{\mathrm{I}}$ (`main.tex`
line 343) while violating $\gamma_0^{\mathrm{II}} \ge \Gamma_0$. -/
theorem erratum4_typeIIPhaseRhs_counterexample :
    let ch : IrsIsacChannel 2 2 2 2 2 :=
      { witnessChannel with bsToIrs := 0 }
    let R0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    ch.IsPhysical ∧
    typeIPhaseRhs ch witnessW 0 ≤
      (1 / ch.sinrThresh 0) * quadFormRe (augCuPhaseMatrix ch witnessW 0 0)
        (augPhaseVec witnessPhi) -
      (∑ j ∈ Finset.univ.erase (0 : Fin 2),
        quadFormRe (augCuPhaseMatrix ch witnessW 0 j) (augPhaseVec witnessPhi)) -
      quadFormRe (augCuSensingPhaseMatrix ch R0 0) (augPhaseVec witnessPhi) ∧
    ¬ FeasibleTypeII ch witnessW R0 witnessPhi := by
  intro ch R0
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  refine ⟨{ witnessChannel_isPhysical with }, ?_, ?_⟩
  · have hcu : ∀ j : Fin 2, augCuPhaseMatrix ch witnessW 0 j = 0 := by
      intro j
      ext p q
      rw [augCuPhaseMatrix_def, cuPhaseMatrix_def, cuPhaseCrossVec_def]
      induction p using Fin.lastCases <;> induction q using Fin.lastCases <;>
        simp only [augBlockMatrix_last_last, augBlockMatrix_last_castSucc,
          augBlockMatrix_castSucc_last, augBlockMatrix_castSucc_castSucc,
          Pi.zero_apply, star_zero, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul,
          Matrix.zero_mulVec, ch]
    have hsens : augCuSensingPhaseMatrix ch R0 0 = 0 := by
      ext p q
      rw [augCuSensingPhaseMatrix_def, augCuSensingPhaseMatrixPair_def,
        cuSensingPhaseMatrix_def, cuSensingPhaseCrossVec_def]
      induction p using Fin.lastCases <;> induction q using Fin.lastCases <;>
        simp only [augBlockMatrix_last_last, augBlockMatrix_last_castSucc,
          augBlockMatrix_castSucc_last, augBlockMatrix_castSucc_castSucc,
          Pi.zero_apply, star_zero, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul,
          Matrix.zero_mulVec, ch]
    simp only [hcu, hsens, quadFormRe_zero_matrix, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [typeIPhaseRhs_def, herase0]
    simp only [Finset.sum_singleton, quadFormRe_vecMulVec]
    simp [ch, witnessChannel, witnessW, dotProduct]
  · intro hfeas
    have hsinr0 := hfeas.2.2.1 0
    rw [sinrTypeII_def, herase0] at hsinr0
    simp only [Finset.sum_singleton, quadFormRe_vecMulVec] at hsinr0
    simp [ch, witnessChannel, witnessW, R0, effectiveCuChannel_def, quadFormRe_def, quadForm_def,
      dotProduct, Matrix.mulVec] at hsinr0
    norm_num at hsinr0

end Papers.arxiv_2208_03970
