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

public import Papers.arxiv_2208_03970.TypeIPhaseOpt

import Mathlib.Topology.Order.Compact

/-!
# Type-II IRS Phase-Shift Optimization `(P2.2)`

Sensing-interference $(N+1) \times (N+1)$ Hermitian block matrices, repaired direct-link SINR
threshold constants $c_k^{\mathrm{II}}$, exact quadratic-form reformulation `(P2.2)` and its
semidefinite relaxation, convexity, compactness, global maximum attainment, feasible-set inclusion
into the Type-I SDP phase relaxation, and rank-one unit-diagonal phase extraction into
$(0, 2\pi]^N$ for Type-II CUs, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_03970.cuSensingPhaseMatrix`,
  `Papers.arxiv_2208_03970.cuSensingPhaseCrossVec`,
  `Papers.arxiv_2208_03970.augCuSensingPhaseMatrixPair`,
  `Papers.arxiv_2208_03970.augCuSensingPhaseMatrix`, and
  `Papers.arxiv_2208_03970.quadFormRe_cu_sensing_eq_augCuSensing`: Type-II sensing-interference
  phase matrices and augmented $(N+1) \times (N+1)$ quadratic-form lifting identity.
- `Papers.arxiv_2208_03970.typeIIPhaseRhs`,
  `Papers.arxiv_2208_03970.FeasibleTypeIIPhaseAngles`,
  `Papers.arxiv_2208_03970.FeasibleTypeIIPhaseSdr`,
  `Papers.arxiv_2208_03970.convex_feasibleTypeIIPhaseSdr`,
  `Papers.arxiv_2208_03970.isCompact_feasibleTypeIIPhaseSdr`, and
  `Papers.arxiv_2208_03970.exists_optimal_feasibleTypeIIPhaseSdr`: repaired Type-II phase
  subproblem `(P2.2)` and its SDP relaxation, convexity, compactness, and attainment.
- `Papers.arxiv_2208_03970.trace_augCuSensingPhaseMatrix_add_direct_nonneg` and
  `Papers.arxiv_2208_03970.feasibleTypeIPhaseSdr_of_feasibleTypeIIPhaseSdr`: nonnegativity of the
  lifted sensing-interference trace plus direct-link power and inclusion of the Type-II SDP phase
  relaxation inside the Type-I SDP phase relaxation.
- `Papers.arxiv_2208_03970.feasibleTypeII_iff_feasibleTypeIIPhaseAngles`,
  `Papers.arxiv_2208_03970.feasibleTypeIIPhaseSdr_vecMulVec_augPhaseVec`,
  `Papers.arxiv_2208_03970.feasibleTypeII_of_feasibleTypeIIPhaseSdr_rankOne`, and
  `Papers.arxiv_2208_03970.optimal_feasibleTypeII_of_optimal_phaseSdr_rankOne`: exact
  reformulation equivalence and rank-one tightness into $(0, 2\pi]^N$.

## Source correspondence

- `arXiv:2208.03970v1`, Section IV.B (`main.tex`, eqs. (19)–(20), lines 325–344):
  `cuSensingPhaseMatrix`, `cuSensingPhaseCrossVec`, `augCuSensingPhaseMatrixPair`,
  `augCuSensingPhaseMatrix`, `typeIIPhaseRhs`, `FeasibleTypeIIPhaseAngles`,
  `FeasibleTypeIIPhaseSdr`, `feasibleTypeII_iff_feasibleTypeIIPhaseAngles`,
  `convex_feasibleTypeIIPhaseSdr`, `exists_optimal_feasibleTypeIIPhaseSdr`,
  `feasibleTypeII_of_feasibleTypeIIPhaseSdr_rankOne`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) regarding the conjugate phase vector
$\boldsymbol{\psi} = \boldsymbol{\phi}^*$ in the augmented quadratic forms, and
`README.md#formalization-notes` (Item 4) regarding the direct-link sensing-interference term
$+\mathrm{Re}(\boldsymbol{h}_{bu,k}^H \boldsymbol{R}_0 \boldsymbol{h}_{bu,k})$ in
$c_k^{\mathrm{II}}$ in eq. (20) (`main.tex`, line 343), which is required for exact equivalence
with the Type-II SINR constraint under fixed $(\{\boldsymbol{w}_k\}, \boldsymbol{R}_0)$.
-/

@[expose] public section

namespace Papers.arxiv_2208_03970

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Sensing-Interference Phase Matrices -/

/-- Dedicated-sensing cascaded phase matrix $\boldsymbol{F}_{k,j}^{\mathrm{CU}} =
\mathrm{diag}(\boldsymbol{h}_{iu,k})^H \boldsymbol{G}\boldsymbol{R}_0\boldsymbol{G}^H
\mathrm{diag}(\boldsymbol{h}_{iu,j})$. -/
noncomputable def cuSensingPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (k j : Fin K) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.diagonal (ch.irsToCu k))ᴴ * ch.bsToIrs * R0 * ch.bsToIrsᴴ *
    Matrix.diagonal (ch.irsToCu j)

lemma cuSensingPhaseMatrix_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (k j : Fin K) :
    cuSensingPhaseMatrix ch R0 k j =
      (Matrix.diagonal (ch.irsToCu k))ᴴ * ch.bsToIrs * R0 * ch.bsToIrsᴴ *
        Matrix.diagonal (ch.irsToCu j) := rfl

@[simp]
theorem cuSensingPhaseMatrix_zero_sensingCov {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (k j : Fin K) :
    cuSensingPhaseMatrix ch 0 k j = 0 := by
  simp [cuSensingPhaseMatrix_def]

/-- Conjugate-transpose symmetry $(\boldsymbol{F}_{k,j}^{\mathrm{CU}})^H =
\boldsymbol{F}_{j,k}^{\mathrm{CU}}$ when $\boldsymbol{R}_0$ is Hermitian. -/
theorem conjTranspose_cuSensingPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.IsHermitian) (k j : Fin K) :
    (cuSensingPhaseMatrix ch R0 k j)ᴴ = cuSensingPhaseMatrix ch R0 j k := by
  simp only [cuSensingPhaseMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hR0.eq, Matrix.mul_assoc]

/-- Diagonal sensing-interference matrix $\boldsymbol{F}_{k,k}^{\mathrm{CU}}$ is Hermitian whenever
$\boldsymbol{R}_0$ is Hermitian. -/
theorem isHermitian_cuSensingPhaseMatrix_diag {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.IsHermitian) (k : Fin K) :
    (cuSensingPhaseMatrix ch R0 k k).IsHermitian :=
  conjTranspose_cuSensingPhaseMatrix ch hR0 k k

/-- Diagonal sensing-interference matrix $\boldsymbol{F}_{k,k}^{\mathrm{CU}}$ is positive
semidefinite whenever $\boldsymbol{R}_0 \succeq \boldsymbol{0}$. -/
theorem posSemidef_cuSensingPhaseMatrix_diag {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.PosSemidef) (k : Fin K) :
    (cuSensingPhaseMatrix ch R0 k k).PosSemidef := by
  have hEq : cuSensingPhaseMatrix ch R0 k k =
      (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k))ᴴ * R0 *
        (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k)) := by
    simp only [cuSensingPhaseMatrix_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hEq]
  exact hR0.conjTranspose_mul_mul_same _

/-- Dedicated-sensing cross-link vector $\boldsymbol{e}_k^{\mathrm{CU}} =
\mathrm{diag}(\boldsymbol{h}_{iu,k})^H \boldsymbol{G}\boldsymbol{R}_0 \boldsymbol{h}_{bu,k}$. -/
noncomputable def cuSensingPhaseCrossVec {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) : Fin N → ℂ :=
  ((Matrix.diagonal (ch.irsToCu k))ᴴ * ch.bsToIrs * R0) *ᵥ ch.bsToCu k

lemma cuSensingPhaseCrossVec_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    cuSensingPhaseCrossVec ch R0 k =
      ((Matrix.diagonal (ch.irsToCu k))ᴴ * ch.bsToIrs * R0) *ᵥ ch.bsToCu k := rfl

@[simp]
theorem cuSensingPhaseCrossVec_zero_sensingCov {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (k : Fin K) :
    cuSensingPhaseCrossVec ch 0 k = 0 := by
  simp [cuSensingPhaseCrossVec_def]

/-- Augmented $(N+1) \times (N+1)$ sensing-interference block matrix
$\bar{\boldsymbol{F}}_{k,j}^{\mathrm{CU}} =
[\boldsymbol{F}_{k,j}^{\mathrm{CU}}, \boldsymbol{e}_k^{\mathrm{CU}};
(\boldsymbol{e}_k^{\mathrm{CU}})^H, 0]$. -/
noncomputable def augCuSensingPhaseMatrixPair {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (k j : Fin K) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  augBlockMatrix (cuSensingPhaseMatrix ch R0 k j) (cuSensingPhaseCrossVec ch R0 k)

lemma augCuSensingPhaseMatrixPair_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (k j : Fin K) :
    augCuSensingPhaseMatrixPair ch R0 k j =
      augBlockMatrix (cuSensingPhaseMatrix ch R0 k j) (cuSensingPhaseCrossVec ch R0 k) := rfl

private lemma augBlockMatrix_zero_zero {N : ℕ} :
    augBlockMatrix (0 : Matrix (Fin N) (Fin N) ℂ) 0 = 0 := by
  ext p q
  induction p using Fin.lastCases <;> induction q using Fin.lastCases <;> simp

@[simp]
theorem augCuSensingPhaseMatrixPair_zero_sensingCov {M N K Q L : ℕ}
    (ch : IrsIsacChannel M N K Q L) (k j : Fin K) :
    augCuSensingPhaseMatrixPair ch 0 k j = 0 := by
  rw [augCuSensingPhaseMatrixPair_def, cuSensingPhaseMatrix_zero_sensingCov,
    cuSensingPhaseCrossVec_zero_sensingCov, augBlockMatrix_zero_zero]

/-- Augmented $(N+1) \times (N+1)$ diagonal sensing-interference block matrix
$\bar{\boldsymbol{F}}_k^{\mathrm{CU}} = \bar{\boldsymbol{F}}_{k,k}^{\mathrm{CU}}$ for user `k`. -/
noncomputable def augCuSensingPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  augCuSensingPhaseMatrixPair ch R0 k k

lemma augCuSensingPhaseMatrix_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    augCuSensingPhaseMatrix ch R0 k = augCuSensingPhaseMatrixPair ch R0 k k := rfl

@[simp]
theorem augCuSensingPhaseMatrix_zero_sensingCov {M N K Q L : ℕ}
    (ch : IrsIsacChannel M N K Q L) (k : Fin K) :
    augCuSensingPhaseMatrix ch 0 k = 0 :=
  augCuSensingPhaseMatrixPair_zero_sensingCov ch k k

/-- `augCuSensingPhaseMatrix ch R0 k` is Hermitian whenever $\boldsymbol{R}_0$ is Hermitian. -/
theorem isHermitian_augCuSensingPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.IsHermitian) (k : Fin K) :
    (augCuSensingPhaseMatrix ch R0 k).IsHermitian :=
  isHermitian_augBlockMatrix (isHermitian_cuSensingPhaseMatrix_diag ch hR0 k)
    (cuSensingPhaseCrossVec ch R0 k)

/-- Exact CU dedicated-sensing interference quadratic form identity:
$\mathrm{Re}(\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{R}_0 \boldsymbol{h}_{\mathrm{CU},k}) =
\mathrm{Re}(\bar{\boldsymbol{\psi}}^H \bar{\boldsymbol{F}}_k^{\mathrm{CU}} \bar{\boldsymbol{\psi}})
+ \mathrm{Re}(\boldsymbol{h}_{bu,k}^H \boldsymbol{R}_0 \boldsymbol{h}_{bu,k})$. -/
theorem quadFormRe_cu_sensing_eq_augCuSensing {M N K Q L : ℕ}
    (ch : IrsIsacChannel M N K Q L) (φ : Fin N → ℝ)
    {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.IsHermitian) (k : Fin K) :
    quadFormRe R0 (effectiveCuChannel ch (phaseMatrix φ) k) =
      quadFormRe (augCuSensingPhaseMatrix ch R0 k) (augPhaseVec φ) +
        quadFormRe R0 (ch.bsToCu k) := by
  rw [effectiveCuChannel_eq_mulVec_add]
  have hB : (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k))ᴴ * R0 *
      (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k)) = cuSensingPhaseMatrix ch R0 k k := by
    simp only [cuSensingPhaseMatrix_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hb : ((ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k))ᴴ * R0) *ᵥ ch.bsToCu k =
      cuSensingPhaseCrossVec ch R0 k := by
    simp only [cuSensingPhaseCrossVec_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [quadFormRe_affine_eq_augBlockMatrix hR0, hB, hb, ← augPhaseVec_def,
    ← augCuSensingPhaseMatrixPair_def, ← augCuSensingPhaseMatrix_def]

/-! ### Repaired Type-II SINR Constant & Phase Subproblem -/

/-- Direct-link Type-II SINR threshold constant
$c_k^{\mathrm{II}} = c_k^{\mathrm{I}} +
\mathrm{Re}(\boldsymbol{h}_{bu,k}^H \boldsymbol{R}_0 \boldsymbol{h}_{bu,k}) =
\sum_{j \ne k} |\boldsymbol{h}_{bu,k}^H \boldsymbol{w}_j|^2 -
\frac{1}{\Gamma_k} |\boldsymbol{h}_{bu,k}^H \boldsymbol{w}_k|^2 + \sigma_k^2 +
\mathrm{Re}(\boldsymbol{h}_{bu,k}^H \boldsymbol{R}_0 \boldsymbol{h}_{bu,k})$. -/
noncomputable def typeIIPhaseRhs {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) : ℝ :=
  typeIPhaseRhs ch w k + quadFormRe R0 (ch.bsToCu k)

lemma typeIIPhaseRhs_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    typeIIPhaseRhs ch w R0 k = typeIPhaseRhs ch w k + quadFormRe R0 (ch.bsToCu k) := rfl

/-- Explicit direct-link expansion of `typeIIPhaseRhs` in terms of `ch.bsToCu k`. -/
theorem typeIIPhaseRhs_expand {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    typeIIPhaseRhs ch w R0 k =
      ∑ j ∈ Finset.univ.erase k,
        quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (ch.bsToCu k) -
        (1 / ch.sinrThresh k) *
          quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (ch.bsToCu k) +
        ch.noiseVar k + quadFormRe R0 (ch.bsToCu k) := rfl

/-- When the dedicated sensing covariance is zero, `typeIIPhaseRhs` reduces to `typeIPhaseRhs`. -/
@[simp]
theorem typeIIPhaseRhs_zero_sensingCov {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (k : Fin K) :
    typeIIPhaseRhs ch w 0 k = typeIPhaseRhs ch w k := by
  simp [typeIIPhaseRhs_def]

/-- For any positive-semidefinite sensing covariance $\boldsymbol{R}_0 \succeq \boldsymbol{0}$,
the Type-II direct-link constant dominates the Type-I direct-link constant:
`typeIPhaseRhs ch w k ≤ typeIIPhaseRhs ch w R0 k`. -/
theorem le_typeIIPhaseRhs_of_posSemidef {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.PosSemidef) (k : Fin K) :
    typeIPhaseRhs ch w k ≤ typeIIPhaseRhs ch w R0 k := by
  rw [typeIIPhaseRhs_def]
  linarith [quadFormRe_posSemidef_nonneg hR0 (ch.bsToCu k)]

/-- Feasibility predicate for the Type-II IRS phase subproblem in terms of phase angles `φ`. -/
def FeasibleTypeIIPhaseAngles {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) : Prop :=
  let R := totalCov R0 w
  let ψbar := augPhaseVec φ
  (∀ k : Fin K, typeIIPhaseRhs ch w R0 k ≤
    (1 / ch.sinrThresh k) * quadFormRe (augCuPhaseMatrix ch w k k) ψbar -
      (∑ j ∈ Finset.univ.erase k, quadFormRe (augCuPhaseMatrix ch w k j) ψbar) -
      quadFormRe (augCuSensingPhaseMatrix ch R0 k) ψbar) ∧
  (∀ q : Fin Q, quadFormRe (augClutterPhaseMatrix ch R q) ψbar ≤ clutterPhaseRhs ch R q) ∧
  ((2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
    ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
      quadForm (augCrossTargetPhaseMatrix ch R l i) ψbar).re ≤ ch.crossThresh

@[simp, grind =]
theorem FeasibleTypeIIPhaseAngles_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) :
    FeasibleTypeIIPhaseAngles ch w R0 φ ↔
      (∀ k : Fin K, typeIIPhaseRhs ch w R0 k ≤
        (1 / ch.sinrThresh k) * quadFormRe (augCuPhaseMatrix ch w k k) (augPhaseVec φ) -
          (∑ j ∈ Finset.univ.erase k, quadFormRe (augCuPhaseMatrix ch w k j) (augPhaseVec φ)) -
          quadFormRe (augCuSensingPhaseMatrix ch R0 k) (augPhaseVec φ)) ∧
      (∀ q : Fin Q, quadFormRe (augClutterPhaseMatrix ch (totalCov R0 w) q) (augPhaseVec φ) ≤
        clutterPhaseRhs ch (totalCov R0 w) q) ∧
      ((2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
        ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
          quadForm (augCrossTargetPhaseMatrix ch (totalCov R0 w) l i) (augPhaseVec φ)).re ≤
        ch.crossThresh := Iff.rfl

/-- When the dedicated sensing covariance is zero, Type-II phase-angle feasibility coincides with
Type-I phase-angle feasibility. -/
theorem feasibleTypeIIPhaseAngles_zero_sensingCov {M N K Q L : ℕ}
    (ch : IrsIsacChannel M N K Q L) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℝ) :
    FeasibleTypeIIPhaseAngles ch w 0 φ ↔ FeasibleTypeIPhaseAngles ch w 0 φ := by
  simp [FeasibleTypeIIPhaseAngles_iff, FeasibleTypeIPhaseAngles_iff]

/-- Feasibility predicate for the SDP-relaxed Type-II IRS phase subproblem over $(N+1) \times (N+1)$
matrices $\boldsymbol{V} \succeq \boldsymbol{0}$ with unit diagonal $\boldsymbol{V}_{n,n} = 1$. -/
def FeasibleTypeIIPhaseSdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : Prop :=
  let R := totalCov R0 w
  V.PosSemidef ∧
  (∀ n : Fin (N + 1), V n n = 1) ∧
  (∀ k : Fin K, typeIIPhaseRhs ch w R0 k ≤
    (1 / ch.sinrThresh k) * (augCuPhaseMatrix ch w k k * V).trace.re -
      (∑ j ∈ Finset.univ.erase k, (augCuPhaseMatrix ch w k j * V).trace.re) -
      (augCuSensingPhaseMatrix ch R0 k * V).trace.re) ∧
  (∀ q : Fin Q, (augClutterPhaseMatrix ch R q * V).trace.re ≤ clutterPhaseRhs ch R q) ∧
  ((2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
    ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
      (augCrossTargetPhaseMatrix ch R l i * V).trace).re ≤ ch.crossThresh

@[simp, grind =]
theorem FeasibleTypeIIPhaseSdr_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    FeasibleTypeIIPhaseSdr ch w R0 V ↔
      V.PosSemidef ∧
      (∀ n : Fin (N + 1), V n n = 1) ∧
      (∀ k : Fin K, typeIIPhaseRhs ch w R0 k ≤
        (1 / ch.sinrThresh k) * (augCuPhaseMatrix ch w k k * V).trace.re -
          (∑ j ∈ Finset.univ.erase k, (augCuPhaseMatrix ch w k j * V).trace.re) -
          (augCuSensingPhaseMatrix ch R0 k * V).trace.re) ∧
      (∀ q : Fin Q, (augClutterPhaseMatrix ch (totalCov R0 w) q * V).trace.re ≤
        clutterPhaseRhs ch (totalCov R0 w) q) ∧
      ((2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
        ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
          (augCrossTargetPhaseMatrix ch (totalCov R0 w) l i * V).trace).re ≤
        ch.crossThresh := Iff.rfl

/-- When the dedicated sensing covariance is zero, Type-II SDP phase feasibility coincides with
Type-I SDP phase feasibility. -/
theorem feasibleTypeIIPhaseSdr_zero_sensingCov {M N K Q L : ℕ}
    (ch : IrsIsacChannel M N K Q L) (w : Fin K → Fin M → ℂ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    FeasibleTypeIIPhaseSdr ch w 0 V ↔ FeasibleTypeIPhaseSdr ch w 0 V := by
  simp [FeasibleTypeIIPhaseSdr_iff, FeasibleTypeIPhaseSdr_iff]

/-! ### Convexity, Compactness, Attainment, Inclusion, and Rank-One Phase Tightness -/

/-- Convexity of the SDP-relaxed Type-II IRS phase feasible set over `ℝ`. -/
theorem convex_feasibleTypeIIPhaseSdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) :
    Convex ℝ {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ | FeasibleTypeIIPhaseSdr ch w R0 V} := by
  rintro V₁ ⟨hV₁, hdiag₁, hsinr₁, hclut₁, hcross₁⟩
    V₂ ⟨hV₂, hdiag₂, hsinr₂, hclut₂, hcross₂⟩ a b ha hb hab
  refine ⟨(hV₁.smul ha).add (hV₂.smul hb), fun n ↦ ?_, fun k ↦ ?_, fun q ↦ ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, hdiag₁ n, hdiag₂ n, Complex.real_smul, mul_one]
    exact_mod_cast hab
  · simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hk₁ := mul_le_mul_of_nonneg_left (hsinr₁ k) ha
    have hk₂ := mul_le_mul_of_nonneg_left (hsinr₂ k) hb
    have hrhs : a * typeIIPhaseRhs ch w R0 k + b * typeIIPhaseRhs ch w R0 k =
        typeIIPhaseRhs ch w R0 k := by
      rw [← add_mul, hab, one_mul]
    linarith
  · simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    have hq₁ := mul_le_mul_of_nonneg_left (hclut₁ q) ha
    have hq₂ := mul_le_mul_of_nonneg_left (hclut₂ q) hb
    have hrhs : a * clutterPhaseRhs ch (totalCov R0 w) q +
        b * clutterPhaseRhs ch (totalCov R0 w) q = clutterPhaseRhs ch (totalCov R0 w) q := by
      rw [← add_mul, hab, one_mul]
    linarith
  · simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Complex.real_smul, Finset.sum_add_distrib, ← Finset.mul_sum]
    set c : ℂ := (2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1))
    set S₁ : ℂ := ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i ↦ l < i),
      (augCrossTargetPhaseMatrix ch (totalCov R0 w) l i * V₁).trace
    set S₂ : ℂ := ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i ↦ l < i),
      (augCrossTargetPhaseMatrix ch (totalCov R0 w) l i * V₂).trace
    have hmul : c * ((a : ℂ) * S₁ + (b : ℂ) * S₂) = (a : ℂ) * (c * S₁) + (b : ℂ) * (c * S₂) := by
      ring
    rw [hmul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have h₁ := mul_le_mul_of_nonneg_left hcross₁ ha
    have h₂ := mul_le_mul_of_nonneg_left hcross₂ hb
    have hrhs : a * ch.crossThresh + b * ch.crossThresh = ch.crossThresh := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- Compactness of the SDP-relaxed Type-II IRS phase feasible set. -/
theorem isCompact_feasibleTypeIIPhaseSdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) :
    IsCompact {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ | FeasibleTypeIIPhaseSdr ch w R0 V} := by
  let M_V := Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ
  have htr_cont : ∀ A : M_V, Continuous (fun V : M_V ↦ (A * V).trace) := fun A ↦ by
    simp only [Matrix.trace, Matrix.diag_apply]
    fun_prop
  have hc1 : IsClosed {V : M_V | V.PosSemidef} := isClosed_posSemidef (N + 1)
  have hc2 : IsClosed {V : M_V | ∀ n : Fin (N + 1), V n n = 1} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_eq (by fun_prop) (continuous_const (y := (1 : ℂ)))
  have hc3 : IsClosed {V : M_V | ∀ k : Fin K, typeIIPhaseRhs ch w R0 k ≤
      (1 / ch.sinrThresh k) * (augCuPhaseMatrix ch w k k * V).trace.re -
        (∑ j ∈ Finset.univ.erase k, (augCuPhaseMatrix ch w k j * V).trace.re) -
        (augCuSensingPhaseMatrix ch R0 k * V).trace.re} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_le (continuous_const (y := typeIIPhaseRhs ch w R0 k)) ?_
    have hre : ∀ j : Fin K, Continuous (fun V : M_V ↦
        (augCuPhaseMatrix ch w k j * V).trace.re) := fun j ↦
      Complex.continuous_re.comp (htr_cont _)
    have hsens : Continuous (fun V : M_V ↦
        (augCuSensingPhaseMatrix ch R0 k * V).trace.re) :=
      Complex.continuous_re.comp (htr_cont _)
    fun_prop
  have hc4 : IsClosed {V : M_V | ∀ q : Fin Q,
      (augClutterPhaseMatrix ch (totalCov R0 w) q * V).trace.re ≤
        clutterPhaseRhs ch (totalCov R0 w) q} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun q ↦
      isClosed_le (Complex.continuous_re.comp (htr_cont _))
        (continuous_const (y := clutterPhaseRhs ch (totalCov R0 w) q))
  have hc5 : IsClosed {V : M_V | ((2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
      ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
        (augCrossTargetPhaseMatrix ch (totalCov R0 w) l i * V).trace).re ≤
      ch.crossThresh} := by
    refine isClosed_le ?_ (continuous_const (y := ch.crossThresh))
    have hsum := htr_cont
    fun_prop
  have hclosed : IsClosed {V : M_V | FeasibleTypeIIPhaseSdr ch w R0 V} := by
    simp only [FeasibleTypeIIPhaseSdr_iff, Set.ofPred_and]
    exact hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))
  exact (isCompact_posSemidef_unitDiag (N + 1)).of_isClosed_subset hclosed
    fun V ⟨hV, hdiag, _⟩ ↦ ⟨hV, hdiag⟩

/-- Whenever the SDP-relaxed Type-II IRS phase subproblem is feasible, it attains a global
maximum. -/
theorem exists_optimal_feasibleTypeIIPhaseSdr {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (hfeas : ∃ V₀, FeasibleTypeIIPhaseSdr ch w R0 V₀) :
    ∃ V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
      FeasibleTypeIIPhaseSdr ch w R0 V ∧
      ∀ V', FeasibleTypeIIPhaseSdr ch w R0 V' →
        sdpPhaseMinBeampatternGain hL ch (totalCov R0 w) V' ≤
          sdpPhaseMinBeampatternGain hL ch (totalCov R0 w) V := by
  rcases hfeas with ⟨V₀, h0⟩
  obtain ⟨V, hmem, hmax⟩ := (isCompact_feasibleTypeIIPhaseSdr ch w R0).exists_isMaxOn ⟨V₀, h0⟩
    (continuous_sdpPhaseMinBeampatternGain hL ch (totalCov R0 w)).continuousOn
  exact ⟨V, hmem, fun V' h' ↦ hmax h'⟩

/-- Universal nonnegativity of the lifted affine block-matrix trace plus constant quadratic form:
for any $\boldsymbol{A} \succeq \boldsymbol{0}$ and any $\boldsymbol{V} \succeq \boldsymbol{0}$
with bottom-right entry $\boldsymbol{V}_{N+1, N+1} = 1$,
$0 \le \mathrm{Re}\,\mathrm{tr}\!\left(\begin{bmatrix} \boldsymbol{B}^H\boldsymbol{A}\boldsymbol{B}
& \boldsymbol{B}^H\boldsymbol{A}\boldsymbol{c} \\ (\boldsymbol{B}^H\boldsymbol{A}\boldsymbol{c})^H
& 0 \end{bmatrix} \boldsymbol{V}\right) + \mathrm{Re}(\boldsymbol{c}^H\boldsymbol{A}
\boldsymbol{c})$. -/
theorem trace_augBlockMatrix_add_quadFormRe_nonneg {M N : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef)
    (B : Matrix (Fin M) (Fin N) ℂ) (c : Fin M → ℂ)
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hV : V.PosSemidef)
    (hlast : V (Fin.last N) (Fin.last N) = 1) :
    0 ≤ (augBlockMatrix (Bᴴ * A * B) ((Bᴴ * A) *ᵥ c) * V).trace.re + quadFormRe A c := by
  let U : Matrix (Fin M) (Fin (N + 1)) ℂ :=
    Matrix.of fun m ↦ Fin.lastCases (c m) (fun n ↦ B m n)
  let E : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    Matrix.of fun p q ↦ if p = Fin.last N ∧ q = Fin.last N then quadForm A c else 0
  have hA_symm : ∀ m₁ m₂ : Fin M, star (A m₂ m₁) = A m₁ m₂ := fun m₁ m₂ ↦ by
    have h := congr_fun (congr_fun hA.isHermitian.eq m₁) m₂
    simpa [Matrix.conjTranspose_apply] using h
  have hdecomp : Uᴴ * A * U = augBlockMatrix (Bᴴ * A * B) ((Bᴴ * A) *ᵥ c) + E := by
    ext p q
    induction p using Fin.lastCases <;> induction q using Fin.lastCases
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, E, Matrix.of_apply,
        Fin.lastCases_last, Matrix.add_apply, augBlockMatrix_last_last, zero_add, and_self,
         ↓reduceIte, quadForm_def, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · rename_i j
      have hne : Fin.castSucc j ≠ Fin.last N := Fin.castSucc_ne_last j
      have hrhs : ((Bᴴ * A) *ᵥ c) j =
          ∑ m₂ : Fin M, (∑ m₁ : Fin M, star (B m₁ j) * A m₁ m₂) * c m₂ := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, E, Matrix.of_apply,
        Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.add_apply, augBlockMatrix_last_castSucc,
        hne, and_false, ↓reduceIte, add_zero, hrhs, star_sum, star_mul', star_star,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [hA_symm m₂ m₁]
      ring
    · rename_i i
      have hne : Fin.castSucc i ≠ Fin.last N := Fin.castSucc_ne_last i
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, U, E, hne, Matrix.mulVec, dotProduct]
    · rename_i i j
      have hne : Fin.castSucc i ≠ Fin.last N := Fin.castSucc_ne_last i
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, U, E, hne]
  have hE_tr : (E * V).trace = quadForm A c := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, E, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.last N)]
    · rw [Finset.sum_eq_single (Fin.last N)]
      · simp [hlast]
      · intro q _ hq
        simp [hq]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · intro p _ hp
      exact Finset.sum_eq_zero fun q _ ↦ by simp [hp]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hpsd_trace : 0 ≤ ((Uᴴ * A * U * V).trace).re := by
    rw [← Matrix.hermTraceInner_def]
    exact (hA.conjTranspose_mul_mul_same U).hermTraceInner_nonneg hV
  rwa [hdecomp, Matrix.add_mul, Matrix.trace_add, Complex.add_re, hE_tr, ← quadFormRe_def]
    at hpsd_trace

/-- For any $\boldsymbol{R}_0 \succeq \boldsymbol{0}$ and $\boldsymbol{V} \succeq \boldsymbol{0}$
with $\boldsymbol{V}_{N+1, N+1} = 1$, the lifted sensing-interference trace plus direct-link
sensing power is nonnegative:
$0 \le \mathrm{Re}(\mathrm{tr}(\bar{\boldsymbol{F}}_k^{\mathrm{CU}} \boldsymbol{V})) +
\mathrm{Re}(\boldsymbol{h}_{bu,k}^H \boldsymbol{R}_0 \boldsymbol{h}_{bu,k})$. -/
theorem trace_augCuSensingPhaseMatrix_add_direct_nonneg {M N K Q L : ℕ}
    (ch : IrsIsacChannel M N K Q L) {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.PosSemidef)
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hV : V.PosSemidef)
    (hlast : V (Fin.last N) (Fin.last N) = 1) (k : Fin K) :
    0 ≤ (augCuSensingPhaseMatrix ch R0 k * V).trace.re + quadFormRe R0 (ch.bsToCu k) := by
  have hB : (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k))ᴴ * R0 *
      (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k)) = cuSensingPhaseMatrix ch R0 k k := by
    simp only [cuSensingPhaseMatrix_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hb : ((ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k))ᴴ * R0) *ᵥ ch.bsToCu k =
      cuSensingPhaseCrossVec ch R0 k := by
    simp only [cuSensingPhaseCrossVec_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h := trace_augBlockMatrix_add_quadFormRe_nonneg hR0
    (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k)) (ch.bsToCu k) hV hlast
  rwa [hB, hb, ← augCuSensingPhaseMatrixPair_def, ← augCuSensingPhaseMatrix_def] at h

/-- When $\boldsymbol{R}_0 \succeq \boldsymbol{0}$, every matrix `V` feasible for the Type-II SDP
phase relaxation is also feasible for the Type-I SDP phase relaxation. -/
theorem feasibleTypeIPhaseSdr_of_feasibleTypeIIPhaseSdr {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} {w : Fin K → Fin M → ℂ}
    {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.PosSemidef)
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (h : FeasibleTypeIIPhaseSdr ch w R0 V) :
    FeasibleTypeIPhaseSdr ch w R0 V := by
  rcases h with ⟨hV, hdiag, hsinr, hclut, hcross⟩
  refine ⟨hV, hdiag, fun k ↦ ?_, hclut, hcross⟩
  have hk := hsinr k
  rw [typeIIPhaseRhs_def] at hk
  have hsens := trace_augCuSensingPhaseMatrix_add_direct_nonneg ch hR0 hV (hdiag (Fin.last N)) k
  linarith

/-- Every feasible angle vector `φ` for the Type-II phase subproblem lifts to a feasible rank-one
matrix $\boldsymbol{V} = \bar{\boldsymbol{\psi}}\bar{\boldsymbol{\psi}}^H$ for the Type-II SDP
phase relaxation with identical objective. -/
theorem feasibleTypeIIPhaseSdr_vecMulVec_augPhaseVec {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin N → ℝ) (hfeas : FeasibleTypeIIPhaseAngles ch w R0 φ) :
    let V := Matrix.vecMulVec (augPhaseVec φ) (star (augPhaseVec φ))
    FeasibleTypeIIPhaseSdr ch w R0 V ∧
    sdpPhaseMinBeampatternGain hL ch (totalCov R0 w) V =
      Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        (fun l ↦ quadFormRe (augTargetPhaseMatrix ch (totalCov R0 w) l) (augPhaseVec φ)) := by
  intro V
  have htr : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
      (A * V).trace = quadForm A (augPhaseVec φ) := fun A ↦ by
    rw [Matrix.trace_mul_comm, trace_vecMulVec_mul]
  rcases hfeas with ⟨hsinr, hclut, hcross⟩
  refine ⟨⟨Matrix.posSemidef_vecMulVec_self_star _, vecMulVec_augPhaseVec_diag φ,
    ?_, ?_, ?_⟩, ?_⟩
  · intro k
    simpa only [htr, quadFormRe_def] using hsinr k
  · intro q
    simpa only [htr, quadFormRe_def] using hclut q
  · simpa only [htr] using hcross
  · simp only [sdpPhaseMinBeampatternGain_def, htr, quadFormRe_def]

/-- When $\boldsymbol{R}_0 \succeq \boldsymbol{0}$, every phase vector `φ` feasible for the Type-II
phase subproblem is also feasible for the Type-I phase subproblem. -/
theorem feasibleTypeIPhaseAngles_of_feasibleTypeIIPhaseAngles {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} {w : Fin K → Fin M → ℂ}
    {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.PosSemidef) {φ : Fin N → ℝ}
    (h : FeasibleTypeIIPhaseAngles ch w R0 φ) :
    FeasibleTypeIPhaseAngles ch w R0 φ := by
  rcases h with ⟨hsinr, hclut, hcross⟩
  refine ⟨fun k ↦ ?_, hclut, hcross⟩
  have hk := hsinr k
  rw [typeIIPhaseRhs_def] at hk
  have hsens : 0 ≤ quadFormRe (augCuSensingPhaseMatrix ch R0 k) (augPhaseVec φ) +
      quadFormRe R0 (ch.bsToCu k) := by
    rw [← quadFormRe_cu_sensing_eq_augCuSensing ch φ hR0.isHermitian k]
    exact quadFormRe_posSemidef_nonneg hR0 _
  linarith

/-- Exact equivalence between Type-II feasibility for fixed `(w, R0)` (with `R0 ⪰ 0` and BS power
satisfied) and Type-II IRS phase subproblem feasibility `FeasibleTypeIIPhaseAngles ch w R0 φ`. -/
theorem feasibleTypeII_iff_feasibleTypeIIPhaseAngles {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {w : Fin K → Fin M → ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hR0 : R0.PosSemidef) (hpow : transmitPower R0 w ≤ ch.maxPower) (φ : Fin N → ℝ) :
    FeasibleTypeII ch w R0 φ ↔ FeasibleTypeIIPhaseAngles ch w R0 φ := by
  constructor
  · intro hII
    have hI_ang := (feasibleTypeI_iff_feasibleTypeIPhaseAngles hnoise hgamma hR0 hpow φ).mp
      (feasibleTypeI_of_feasibleTypeII hnoise hII)
    rcases (FeasibleTypeII_iff ch w R0 φ).mp hII with ⟨_, _, hsinr, _, _⟩
    refine ⟨fun k ↦ ?_, hI_ang.2.1, hI_ang.2.2⟩
    have hk := (sinrTypeII_ge_iff hR0 (hnoise k) (hgamma k) (phaseMatrix φ) w).mp (hsinr k)
    simp_rw [quadFormRe_cu_beamformer_eq_augCu ch φ w k] at hk
    rw [quadFormRe_cu_sensing_eq_augCuSensing ch φ hR0.isHermitian k, Finset.sum_add_distrib] at hk
    rw [typeIIPhaseRhs_expand]
    linarith
  · intro hII_ang
    have hI := (feasibleTypeI_iff_feasibleTypeIPhaseAngles hnoise hgamma hR0 hpow φ).mpr
      (feasibleTypeIPhaseAngles_of_feasibleTypeIIPhaseAngles hR0 hII_ang)
    rcases (FeasibleTypeI_iff ch w R0 φ).mp hI with ⟨_, _, _, hclut, hcross⟩
    rw [FeasibleTypeII_iff]
    refine ⟨hR0, hpow,
      fun k ↦ (sinrTypeII_ge_iff hR0 (hnoise k) (hgamma k) (phaseMatrix φ) w).mpr ?_,
      hclut, hcross⟩
    have hk := hII_ang.1 k
    rw [typeIIPhaseRhs_expand] at hk
    simp_rw [quadFormRe_cu_beamformer_eq_augCu ch φ w k]
    rw [quadFormRe_cu_sensing_eq_augCuSensing ch φ hR0.isHermitian k, Finset.sum_add_distrib]
    linarith

/-- Whenever a feasible solution $\boldsymbol{V}^*$ to the SDP-relaxed Type-II phase subproblem
satisfies $\mathrm{rank}(\boldsymbol{V}^*) \le 1$, phase extraction yields a feasible IRS phase
vector $\boldsymbol{\varphi} \in (0, 2\pi]^N$ achieving the exact same minimum target beampattern
gain. -/
theorem feasibleTypeII_of_feasibleTypeIIPhaseSdr_rankOne {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {w : Fin K → Fin M → ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hR0 : R0.PosSemidef) (hpow : transmitPower R0 w ≤ ch.maxPower)
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hfeas : FeasibleTypeIIPhaseSdr ch w R0 V) (hrank : V.rank ≤ 1) :
    ∃ φ : Fin N → ℝ,
      (∀ n : Fin N, φ n ∈ Set.Ioc 0 (2 * Real.pi)) ∧
      Matrix.vecMulVec (augPhaseVec φ) (star (augPhaseVec φ)) = V ∧
      FeasibleTypeII ch w R0 φ ∧
      minBeampatternGain hL ch (phaseMatrix φ) R0 w =
        sdpPhaseMinBeampatternGain hL ch (totalCov R0 w) V := by
  obtain ⟨φ, hφ_mem, hV⟩ :=
    exists_augPhaseVec_of_posSemidef_unitDiag_rankOne hfeas.1 hfeas.2.1 hrank
  have htr : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
      quadForm A (augPhaseVec φ) = (A * V).trace := fun A ↦ by
    rw [← hV, Matrix.trace_mul_comm, trace_vecMulVec_mul]
  have hphase : FeasibleTypeIIPhaseAngles ch w R0 φ := by
    rcases hfeas with ⟨_, _, hsinr, hclut, hcross⟩
    refine ⟨fun k ↦ ?_, fun q ↦ ?_, ?_⟩
    · simpa only [quadFormRe_def, htr] using hsinr k
    · simpa only [quadFormRe_def, htr] using hclut q
    · simpa only [htr] using hcross
  refine ⟨φ, hφ_mem, hV,
    (feasibleTypeII_iff_feasibleTypeIIPhaseAngles hnoise hgamma hR0 hpow φ).mpr hphase, ?_⟩
  rw [minBeampatternGain_eq_augTargetQuad hL ch φ hR0.isHermitian w]
  simp only [sdpPhaseMinBeampatternGain_def, quadFormRe_def, htr]

/-- Whenever an optimal solution $\boldsymbol{V}^*$ to the SDP-relaxed Type-II phase subproblem
satisfies $\mathrm{rank}(\boldsymbol{V}^*) \le 1$, phase extraction yields a globally optimal
IRS phase vector $\boldsymbol{\varphi}^* \in (0, 2\pi]^N$ for the Type-II problem under fixed
$(\{\boldsymbol{w}_k\}, \boldsymbol{R}_0)$ with zero SDP relaxation gap. -/
theorem optimal_feasibleTypeII_of_optimal_phaseSdr_rankOne {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {w : Fin K → Fin M → ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hR0 : R0.PosSemidef) (hpow : transmitPower R0 w ≤ ch.maxPower)
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hfeas : FeasibleTypeIIPhaseSdr ch w R0 V) (hrank : V.rank ≤ 1)
    (hopt : ∀ V', FeasibleTypeIIPhaseSdr ch w R0 V' →
      sdpPhaseMinBeampatternGain hL ch (totalCov R0 w) V' ≤
        sdpPhaseMinBeampatternGain hL ch (totalCov R0 w) V) :
    ∃ φ : Fin N → ℝ,
      (∀ n : Fin N, φ n ∈ Set.Ioc 0 (2 * Real.pi)) ∧
      Matrix.vecMulVec (augPhaseVec φ) (star (augPhaseVec φ)) = V ∧
      FeasibleTypeII ch w R0 φ ∧
      minBeampatternGain hL ch (phaseMatrix φ) R0 w =
        sdpPhaseMinBeampatternGain hL ch (totalCov R0 w) V ∧
      ∀ φ' : Fin N → ℝ, FeasibleTypeII ch w R0 φ' →
        minBeampatternGain hL ch (phaseMatrix φ') R0 w ≤
          minBeampatternGain hL ch (phaseMatrix φ) R0 w := by
  obtain ⟨φ, hφ_mem, hV, hφ_feas, hφ_obj⟩ :=
    feasibleTypeII_of_feasibleTypeIIPhaseSdr_rankOne hL hnoise hgamma hR0 hpow hfeas hrank
  refine ⟨φ, hφ_mem, hV, hφ_feas, hφ_obj, fun φ' hφ' ↦ ?_⟩
  have hang' := (feasibleTypeII_iff_feasibleTypeIIPhaseAngles hnoise hgamma hR0 hpow φ').mp hφ'
  have ⟨hV'_feas, hV'_obj⟩ := feasibleTypeIIPhaseSdr_vecMulVec_augPhaseVec hL ch w R0 φ' hang'
  rw [hφ_obj, minBeampatternGain_eq_augTargetQuad hL ch φ' hR0.isHermitian w, ← hV'_obj]
  exact hopt _ hV'_feas

end Papers.arxiv_2208_03970
