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

public import Papers.arxiv_2208_03970.PhaseLifting
public import Papers.arxiv_2208_03970.TypeISdr

import Mathlib.Topology.Order.Compact

/-!
# Type-I IRS Phase-Shift Optimization `(P1.2)` and `(P1.3)`

Augmented $(N+1) \times (N+1)$ Hermitian block-matrix reformulation `(P1.2)`, semidefinite
relaxation `(P1.3)`, convexity, compactness, attainment of optimal SDP phase matrices, and
rank-one unit-diagonal phase tightness for Type-I CUs, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_03970.augTargetPhaseMatrix`, `Papers.arxiv_2208_03970.augCuPhaseMatrix`,
  `Papers.arxiv_2208_03970.augClutterPhaseMatrix`, and
  `Papers.arxiv_2208_03970.augCrossTargetPhaseMatrix`: augmented $(N+1) \times (N+1)$ phase
  matrices.
- `Papers.arxiv_2208_03970.FeasibleTypeIPhaseAngles`,
  `Papers.arxiv_2208_03970.FeasibleTypeIPhaseSdr`,
  `Papers.arxiv_2208_03970.convex_feasibleTypeIPhaseSdr`,
  `Papers.arxiv_2208_03970.isCompact_feasibleTypeIPhaseSdr`, and
  `Papers.arxiv_2208_03970.exists_optimal_feasibleTypeIPhaseSdr`: phase subproblem `(P1.2)` and
  its SDP relaxation `(P1.3)`, convexity, compactness, and attainment.
- `Papers.arxiv_2208_03970.feasibleTypeI_iff_feasibleTypeIPhaseAngles` and
  `Papers.arxiv_2208_03970.feasibleTypeI_of_feasibleTypeIPhaseSdr_rankOne`: exact reformulation
  equivalence and rank-one tightness into $(0, 2\pi]^N$.

## Source correspondence

- `arXiv:2208.03970v1`, Section III.B (`main.tex`, eqs. (14)–(16), lines 223–262):
  `augTargetPhaseMatrix`, `augCuPhaseMatrix`, `augClutterPhaseMatrix`, `augCrossTargetPhaseMatrix`,
  `FeasibleTypeIPhaseAngles`, `FeasibleTypeIPhaseSdr`, `feasibleTypeI_iff_feasibleTypeIPhaseAngles`,
  `convex_feasibleTypeIPhaseSdr`, `exists_optimal_feasibleTypeIPhaseSdr`,
  `feasibleTypeI_of_feasibleTypeIPhaseSdr_rankOne`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) regarding the conjugate phase vector
$\boldsymbol{\psi} = \boldsymbol{\phi}^*$ in eqs. (14)–(15).
-/

@[expose] public section

namespace Papers.arxiv_2208_03970

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Augmented Phase Matrices -/

/-- Target phase matrix $\boldsymbol{R}^{\mathrm{target}}(\theta_l) =
\mathrm{diag}(\boldsymbol{\alpha}(\theta_l))^H \boldsymbol{G}\boldsymbol{R}\boldsymbol{G}^H
\mathrm{diag}(\boldsymbol{\alpha}(\theta_l))$. -/
noncomputable def targetPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R : Matrix (Fin M) (Fin M) ℂ) (l : Fin L) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.diagonal (steeringVec ch l))ᴴ * ch.bsToIrs * R * ch.bsToIrsᴴ *
    Matrix.diagonal (steeringVec ch l)

/-- Communication phase matrix $\boldsymbol{R}_{k,j}^{\mathrm{CU}} =
\mathrm{diag}(\boldsymbol{h}_{iu,k})^H \boldsymbol{G}\boldsymbol{w}_j\boldsymbol{w}_j^H
\boldsymbol{G}^H \mathrm{diag}(\boldsymbol{h}_{iu,k})$. -/
noncomputable def cuPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (k j : Fin K) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.diagonal (ch.irsToCu k))ᴴ * ch.bsToIrs *
    Matrix.vecMulVec (w j) (star (w j)) * ch.bsToIrsᴴ *
    Matrix.diagonal (ch.irsToCu k)

lemma cuPhaseMatrix_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (k j : Fin K) :
    cuPhaseMatrix ch w k j =
      (Matrix.diagonal (ch.irsToCu k))ᴴ * ch.bsToIrs *
        Matrix.vecMulVec (w j) (star (w j)) * ch.bsToIrsᴴ *
        Matrix.diagonal (ch.irsToCu k) := rfl

/-- Clutter phase matrix $\boldsymbol{R}_q^{\mathrm{clutter}} =
\mathrm{diag}(\boldsymbol{g}_{ic,q})^H \boldsymbol{G}\boldsymbol{R}\boldsymbol{G}^H
\mathrm{diag}(\boldsymbol{g}_{ic,q})$. -/
noncomputable def clutterPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R : Matrix (Fin M) (Fin M) ℂ) (q : Fin Q) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.diagonal (ch.irsToClutter q))ᴴ * ch.bsToIrs * R * ch.bsToIrsᴴ *
    Matrix.diagonal (ch.irsToClutter q)

/-- Communication linear-term vector $\boldsymbol{b}_{k,j}^{\mathrm{CU}} =
\mathrm{diag}(\boldsymbol{h}_{iu,k})^H \boldsymbol{G}\boldsymbol{w}_j\boldsymbol{w}_j^H
\boldsymbol{h}_{bu,k}$. -/
noncomputable def cuPhaseCrossVec {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (k j : Fin K) : Fin N → ℂ :=
  ((Matrix.diagonal (ch.irsToCu k))ᴴ * ch.bsToIrs *
    Matrix.vecMulVec (w j) (star (w j))) *ᵥ ch.bsToCu k

lemma cuPhaseCrossVec_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (k j : Fin K) :
    cuPhaseCrossVec ch w k j =
      ((Matrix.diagonal (ch.irsToCu k))ᴴ * ch.bsToIrs *
        Matrix.vecMulVec (w j) (star (w j))) *ᵥ ch.bsToCu k := rfl

/-- Clutter linear-term vector $\boldsymbol{b}_q^{\mathrm{clutter}} =
\mathrm{diag}(\boldsymbol{g}_{ic,q})^H \boldsymbol{G}\boldsymbol{R}\boldsymbol{g}_{bc,q}$. -/
noncomputable def clutterPhaseCrossVec {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R : Matrix (Fin M) (Fin M) ℂ) (q : Fin Q) : Fin N → ℂ :=
  ((Matrix.diagonal (ch.irsToClutter q))ᴴ * ch.bsToIrs * R) *ᵥ ch.bsToClutter q

/-- Cross-target phase matrix $\boldsymbol{R}_{l,i}^{\mathrm{target}} =
\mathrm{diag}(\boldsymbol{\alpha}(\theta_l))^H \boldsymbol{G}\boldsymbol{R}\boldsymbol{G}^H
\mathrm{diag}(\boldsymbol{\alpha}(\theta_i))$. -/
noncomputable def crossTargetPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R : Matrix (Fin M) (Fin M) ℂ) (l i : Fin L) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.diagonal (steeringVec ch l))ᴴ * ch.bsToIrs * R * ch.bsToIrsᴴ *
    Matrix.diagonal (steeringVec ch i)

/-- Augmented $(N+1) \times (N+1)$ target matrix $\bar{\boldsymbol{R}}^{\mathrm{target}}
(\theta_l)$. -/
noncomputable def augTargetPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R : Matrix (Fin M) (Fin M) ℂ) (l : Fin L) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  augBlockMatrix (targetPhaseMatrix ch R l) 0

/-- Augmented $(N+1) \times (N+1)$ CU communication matrix
$\bar{\boldsymbol{R}}_{k,j}^{\mathrm{CU}}$. -/
noncomputable def augCuPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (k j : Fin K) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  augBlockMatrix (cuPhaseMatrix ch w k j) (cuPhaseCrossVec ch w k j)

lemma augCuPhaseMatrix_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (k j : Fin K) :
    augCuPhaseMatrix ch w k j =
      augBlockMatrix (cuPhaseMatrix ch w k j) (cuPhaseCrossVec ch w k j) := rfl

/-- Augmented $(N+1) \times (N+1)$ clutter interference matrix
$\bar{\boldsymbol{R}}_q^{\mathrm{clutter}}$. -/
noncomputable def augClutterPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R : Matrix (Fin M) (Fin M) ℂ) (q : Fin Q) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  augBlockMatrix (clutterPhaseMatrix ch R q) (clutterPhaseCrossVec ch R q)

/-- Augmented $(N+1) \times (N+1)$ off-diagonal target cross-correlation matrix
$\bar{\boldsymbol{R}}_{l,i}^{\mathrm{target}}$. -/
noncomputable def augCrossTargetPhaseMatrix {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R : Matrix (Fin M) (Fin M) ℂ) (l i : Fin L) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  augBlockMatrix (crossTargetPhaseMatrix ch R l i) 0

/-- Exact target beampattern gain identity:
$\rho(\theta_l) = \mathrm{Re}(\bar{\boldsymbol{\psi}}^H
\bar{\boldsymbol{R}}^{\mathrm{target}}(\theta_l) \bar{\boldsymbol{\psi}})$. -/
theorem beampatternGain_eq_quadFormRe_augTarget {M N K Q L : ℕ}
    (ch : IrsIsacChannel M N K Q L) (φ : Fin N → ℝ)
    {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.IsHermitian)
    (w : Fin K → Fin M → ℂ) (l : Fin L) :
    beampatternGain ch (phaseMatrix φ) R0 w l =
      quadFormRe (augTargetPhaseMatrix ch (totalCov R0 w) l) (augPhaseVec φ) := by
  rw [beampatternGain_def, effectiveTargetChannel_eq_mulVec]
  have hB : (ch.bsToIrsᴴ * Matrix.diagonal (steeringVec ch l))ᴴ * totalCov R0 w *
      (ch.bsToIrsᴴ * Matrix.diagonal (steeringVec ch l)) =
      targetPhaseMatrix ch (totalCov R0 w) l := by
    simp only [targetPhaseMatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [quadFormRe_linear_eq_augBlockMatrix (isHermitian_totalCov hR0 w), hB]
  rfl

/-- Exact CU received signal/interference quadratic form identity:
$\|\boldsymbol{h}_{\mathrm{CU},k}^H \boldsymbol{w}_j\|^2 =
\mathrm{Re}(\bar{\boldsymbol{\psi}}^H \bar{\boldsymbol{R}}_{k,j}^{\mathrm{CU}}
\bar{\boldsymbol{\psi}}) + \|\boldsymbol{h}_{bu,k}^H \boldsymbol{w}_j\|^2$. -/
theorem quadFormRe_cu_beamformer_eq_augCu {M N K Q L : ℕ}
    (ch : IrsIsacChannel M N K Q L) (φ : Fin N → ℝ)
    (w : Fin K → Fin M → ℂ) (k j : Fin K) :
    quadFormRe (Matrix.vecMulVec (w j) (star (w j)))
        (effectiveCuChannel ch (phaseMatrix φ) k) =
      quadFormRe (augCuPhaseMatrix ch w k j) (augPhaseVec φ) +
        quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (ch.bsToCu k) := by
  have hWj : (Matrix.vecMulVec (w j) (star (w j))).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star (w j)).isHermitian
  rw [effectiveCuChannel_eq_mulVec_add]
  have hB : (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k))ᴴ *
      Matrix.vecMulVec (w j) (star (w j)) *
      (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k)) = cuPhaseMatrix ch w k j := by
    simp only [cuPhaseMatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hb : ((ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToCu k))ᴴ *
      Matrix.vecMulVec (w j) (star (w j))) *ᵥ ch.bsToCu k = cuPhaseCrossVec ch w k j := by
    simp only [cuPhaseCrossVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [quadFormRe_affine_eq_augBlockMatrix hWj, hB, hb]
  rfl

/-- Exact clutter interference quadratic form identity:
$P_q^{\mathrm{clutter}} = \mathrm{Re}(\bar{\boldsymbol{\psi}}^H
\bar{\boldsymbol{R}}_q^{\mathrm{clutter}} \bar{\boldsymbol{\psi}}) +
\mathrm{Re}(\boldsymbol{g}_{bc,q}^H \boldsymbol{R} \boldsymbol{g}_{bc,q})$. -/
theorem clutterPower_eq_quadFormRe_augClutter {M N K Q L : ℕ}
    (ch : IrsIsacChannel M N K Q L) (φ : Fin N → ℝ)
    {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.IsHermitian)
    (w : Fin K → Fin M → ℂ) (q : Fin Q) :
    clutterPower ch (phaseMatrix φ) R0 w q =
      quadFormRe (augClutterPhaseMatrix ch (totalCov R0 w) q) (augPhaseVec φ) +
        quadFormRe (totalCov R0 w) (ch.bsToClutter q) := by
  rw [clutterPower_def, effectiveClutterChannel_eq_mulVec_add]
  have hB : (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToClutter q))ᴴ * totalCov R0 w *
      (ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToClutter q)) =
      clutterPhaseMatrix ch (totalCov R0 w) q := by
    simp only [clutterPhaseMatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hb : ((ch.bsToIrsᴴ * Matrix.diagonal (ch.irsToClutter q))ᴴ * totalCov R0 w) *ᵥ
      ch.bsToClutter q = clutterPhaseCrossVec ch (totalCov R0 w) q := by
    simp only [clutterPhaseCrossVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [quadFormRe_affine_eq_augBlockMatrix (isHermitian_totalCov hR0 w), hB, hb]
  rfl

/-- Exact target cross-correlation bilinear form identity:
$P(\theta_l, \theta_i) = \bar{\boldsymbol{\psi}}^H
\bar{\boldsymbol{R}}_{l,i}^{\mathrm{target}} \bar{\boldsymbol{\psi}}$. -/
theorem crossCorrCoeff_eq_quadForm_augCrossTarget {M N K Q L : ℕ}
    (ch : IrsIsacChannel M N K Q L) (φ : Fin N → ℝ)
    (R0 : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) (l i : Fin L) :
    crossCorrCoeff ch (phaseMatrix φ) R0 w l i =
      quadForm (augCrossTargetPhaseMatrix ch (totalCov R0 w) l i) (augPhaseVec φ) := by
  rw [crossCorrCoeff_def, effectiveTargetChannel_eq_mulVec, effectiveTargetChannel_eq_mulVec]
  have hB : (ch.bsToIrsᴴ * Matrix.diagonal (steeringVec ch l))ᴴ * totalCov R0 w *
      (ch.bsToIrsᴴ * Matrix.diagonal (steeringVec ch i)) =
      crossTargetPhaseMatrix ch (totalCov R0 w) l i := by
    simp only [crossTargetPhaseMatrix, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← bilinearForm_self, bilinearForm_linear_eq_augBlockMatrix, hB]
  rfl

/-! ### Phase Subproblems `(P1.2)` and `(P1.3)`: Convexity, Compactness, and Attainment -/

/-- Direct-link Type-I SINR constant
$c_k^{\mathrm{I}} = \sum_{j \ne k} \|\boldsymbol{h}_{bu,k}^H \boldsymbol{w}_j\|^2 -
\frac{1}{\Gamma_k} \|\boldsymbol{h}_{bu,k}^H \boldsymbol{w}_k\|^2 + \sigma_k^2$. -/
noncomputable def typeIPhaseRhs {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.erase k,
    quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (ch.bsToCu k) -
    (1 / ch.sinrThresh k) *
      quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (ch.bsToCu k) +
    ch.noiseVar k

lemma typeIPhaseRhs_def {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (k : Fin K) :
    typeIPhaseRhs ch w k =
      ∑ j ∈ Finset.univ.erase k,
        quadFormRe (Matrix.vecMulVec (w j) (star (w j))) (ch.bsToCu k) -
        (1 / ch.sinrThresh k) *
          quadFormRe (Matrix.vecMulVec (w k) (star (w k))) (ch.bsToCu k) +
        ch.noiseVar k := rfl

/-- Direct-link clutter threshold
$\eta_q - \mathrm{Re}(\boldsymbol{g}_{bc,q}^H \boldsymbol{R} \boldsymbol{g}_{bc,q})$. -/
noncomputable def clutterPhaseRhs {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (R : Matrix (Fin M) (Fin M) ℂ) (q : Fin Q) : ℝ :=
  ch.clutterThresh q - quadFormRe R (ch.bsToClutter q)

/-- Feasibility predicate for the Type-I IRS phase subproblem in terms of phase angles `φ`. -/
def FeasibleTypeIPhaseAngles {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) : Prop :=
  let R := totalCov R0 w
  let ψbar := augPhaseVec φ
  (∀ k : Fin K, typeIPhaseRhs ch w k ≤
    (1 / ch.sinrThresh k) * quadFormRe (augCuPhaseMatrix ch w k k) ψbar -
      ∑ j ∈ Finset.univ.erase k, quadFormRe (augCuPhaseMatrix ch w k j) ψbar) ∧
  (∀ q : Fin Q, quadFormRe (augClutterPhaseMatrix ch R q) ψbar ≤ clutterPhaseRhs ch R q) ∧
  ((2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
    ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
      quadForm (augCrossTargetPhaseMatrix ch R l i) ψbar).re ≤ ch.crossThresh

@[simp, grind =]
theorem FeasibleTypeIPhaseAngles_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) (φ : Fin N → ℝ) :
    FeasibleTypeIPhaseAngles ch w R0 φ ↔
      (∀ k : Fin K, typeIPhaseRhs ch w k ≤
        (1 / ch.sinrThresh k) * quadFormRe (augCuPhaseMatrix ch w k k) (augPhaseVec φ) -
          ∑ j ∈ Finset.univ.erase k, quadFormRe (augCuPhaseMatrix ch w k j) (augPhaseVec φ)) ∧
      (∀ q : Fin Q, quadFormRe (augClutterPhaseMatrix ch (totalCov R0 w) q) (augPhaseVec φ) ≤
        clutterPhaseRhs ch (totalCov R0 w) q) ∧
      ((2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
        ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
          quadForm (augCrossTargetPhaseMatrix ch (totalCov R0 w) l i) (augPhaseVec φ)).re ≤
        ch.crossThresh := Iff.rfl

/-- Feasibility predicate for the SDP-relaxed Type-I IRS phase subproblem over $(N+1) \times (N+1)$
matrices $\boldsymbol{V} \succeq \boldsymbol{0}$ with unit diagonal $\boldsymbol{V}_{n,n} = 1$. -/
def FeasibleTypeIPhaseSdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : Prop :=
  let R := totalCov R0 w
  V.PosSemidef ∧
  (∀ n : Fin (N + 1), V n n = 1) ∧
  (∀ k : Fin K, typeIPhaseRhs ch w k ≤
    (1 / ch.sinrThresh k) * (augCuPhaseMatrix ch w k k * V).trace.re -
      ∑ j ∈ Finset.univ.erase k, (augCuPhaseMatrix ch w k j * V).trace.re) ∧
  (∀ q : Fin Q, (augClutterPhaseMatrix ch R q * V).trace.re ≤ clutterPhaseRhs ch R q) ∧
  ((2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
    ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
      (augCrossTargetPhaseMatrix ch R l i * V).trace).re ≤ ch.crossThresh

@[simp, grind =]
theorem FeasibleTypeIPhaseSdr_iff {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    FeasibleTypeIPhaseSdr ch w R0 V ↔
      V.PosSemidef ∧
      (∀ n : Fin (N + 1), V n n = 1) ∧
      (∀ k : Fin K, typeIPhaseRhs ch w k ≤
        (1 / ch.sinrThresh k) * (augCuPhaseMatrix ch w k k * V).trace.re -
          ∑ j ∈ Finset.univ.erase k, (augCuPhaseMatrix ch w k j * V).trace.re) ∧
      (∀ q : Fin Q, (augClutterPhaseMatrix ch (totalCov R0 w) q * V).trace.re ≤
        clutterPhaseRhs ch (totalCov R0 w) q) ∧
      ((2 : ℂ) / ((L : ℂ) * ((L : ℂ) - 1)) *
        ∑ l : Fin L, ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ l < i),
          (augCrossTargetPhaseMatrix ch (totalCov R0 w) l i * V).trace).re ≤
        ch.crossThresh := Iff.rfl

/-- Minimum target beampattern gain objective of the SDP phase relaxation as a function of `V`. -/
noncomputable def sdpPhaseMinBeampatternGain {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (R : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    (fun l ↦ (augTargetPhaseMatrix ch R l * V).trace.re)

lemma sdpPhaseMinBeampatternGain_def {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (R : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    sdpPhaseMinBeampatternGain hL ch R V =
      Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        (fun l ↦ (augTargetPhaseMatrix ch R l * V).trace.re) := rfl

/-- Continuity of `sdpPhaseMinBeampatternGain` in the $(N+1) \times (N+1)$ matrix `V`. -/
theorem continuous_sdpPhaseMinBeampatternGain {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (R : Matrix (Fin M) (Fin M) ℂ) :
    Continuous (fun V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦
      sdpPhaseMinBeampatternGain hL ch R V) := by
  have haux : ∀ (s : Finset (Fin L)) (hs : s.Nonempty),
      Continuous (fun V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦
        s.inf' hs (fun l ↦ (augTargetPhaseMatrix ch R l * V).trace.re)) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => exact False.elim (Finset.not_nonempty_empty hs)
    | cons a t hat ih =>
      have ha : Continuous (fun V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦
          (augTargetPhaseMatrix ch R a * V).trace.re) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        fun_prop
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa only [Finset.cons_empty, Finset.inf'_singleton] using ha
      · have hEq : (fun V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ↦
            (Finset.cons a t hat).inf' hs (fun l ↦ (augTargetPhaseMatrix ch R l * V).trace.re)) =
            fun V ↦ min ((augTargetPhaseMatrix ch R a * V).trace.re)
              (t.inf' ht (fun l ↦ (augTargetPhaseMatrix ch R l * V).trace.re)) := by
          ext V
          exact Finset.inf'_cons ht _
        rw [hEq]
        exact ha.min (ih ht)
  exact haux Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩

/-- Convexity of the SDP-relaxed Type-I IRS phase feasible set over `ℝ`. -/
theorem convex_feasibleTypeIPhaseSdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) :
    Convex ℝ {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ | FeasibleTypeIPhaseSdr ch w R0 V} := by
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
    have hrhs : a * typeIPhaseRhs ch w k + b * typeIPhaseRhs ch w k = typeIPhaseRhs ch w k := by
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

/-- Compactness of the SDP-relaxed Type-I IRS phase feasible set. -/
theorem isCompact_feasibleTypeIPhaseSdr {M N K Q L : ℕ} (ch : IrsIsacChannel M N K Q L)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ) :
    IsCompact {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ | FeasibleTypeIPhaseSdr ch w R0 V} := by
  let M_V := Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ
  have htr_cont : ∀ A : M_V, Continuous (fun V : M_V ↦ (A * V).trace) := fun A ↦ by
    simp only [Matrix.trace, Matrix.diag_apply]
    fun_prop
  have hc1 : IsClosed {V : M_V | V.PosSemidef} := isClosed_posSemidef (N + 1)
  have hc2 : IsClosed {V : M_V | ∀ n : Fin (N + 1), V n n = 1} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_eq (by fun_prop) (continuous_const (y := (1 : ℂ)))
  have hc3 : IsClosed {V : M_V | ∀ k : Fin K, typeIPhaseRhs ch w k ≤
      (1 / ch.sinrThresh k) * (augCuPhaseMatrix ch w k k * V).trace.re -
        ∑ j ∈ Finset.univ.erase k, (augCuPhaseMatrix ch w k j * V).trace.re} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun k ↦ isClosed_le (continuous_const (y := typeIPhaseRhs ch w k)) ?_
    have hre : ∀ j : Fin K, Continuous (fun V : M_V ↦
        (augCuPhaseMatrix ch w k j * V).trace.re) := fun j ↦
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
  have hclosed : IsClosed {V : M_V | FeasibleTypeIPhaseSdr ch w R0 V} := by
    simp only [FeasibleTypeIPhaseSdr_iff, Set.ofPred_and]
    exact hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))
  exact (isCompact_posSemidef_unitDiag (N + 1)).of_isClosed_subset hclosed
    fun V ⟨hV, hdiag, _⟩ ↦ ⟨hV, hdiag⟩

/-- Whenever the SDP-relaxed Type-I IRS phase subproblem is feasible, it attains a global
maximum. -/
theorem exists_optimal_feasibleTypeIPhaseSdr {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (hfeas : ∃ V₀, FeasibleTypeIPhaseSdr ch w R0 V₀) :
    ∃ V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
      FeasibleTypeIPhaseSdr ch w R0 V ∧
      ∀ V', FeasibleTypeIPhaseSdr ch w R0 V' →
        sdpPhaseMinBeampatternGain hL ch (totalCov R0 w) V' ≤
          sdpPhaseMinBeampatternGain hL ch (totalCov R0 w) V := by
  rcases hfeas with ⟨V₀, h0⟩
  obtain ⟨V, hmem, hmax⟩ := (isCompact_feasibleTypeIPhaseSdr ch w R0).exists_isMaxOn ⟨V₀, h0⟩
    (continuous_sdpPhaseMinBeampatternGain hL ch (totalCov R0 w)).continuousOn
  exact ⟨V, hmem, fun V' h' ↦ hmax h'⟩

/-- Exact equivalence between Type-I feasibility for fixed `(w, R0)` (with `R0 ⪰ 0` and BS power
satisfied) and Type-I IRS phase subproblem feasibility `FeasibleTypeIPhaseAngles ch w R0 φ`. -/
theorem feasibleTypeI_iff_feasibleTypeIPhaseAngles {M N K Q L : ℕ}
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {w : Fin K → Fin M → ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hR0 : R0.PosSemidef) (hpow : transmitPower R0 w ≤ ch.maxPower) (φ : Fin N → ℝ) :
    FeasibleTypeI ch w R0 φ ↔ FeasibleTypeIPhaseAngles ch w R0 φ := by
  rw [FeasibleTypeI_iff, FeasibleTypeIPhaseAngles_iff]
  constructor
  · rintro ⟨_, _, hsinr, hclut, hcross⟩
    refine ⟨fun k ↦ ?_, fun q ↦ ?_, ?_⟩
    · have hk := (sinrTypeI_ge_iff (hnoise k) (hgamma k) (phaseMatrix φ) w).mp (hsinr k)
      simp_rw [quadFormRe_cu_beamformer_eq_augCu ch φ w k] at hk
      rw [Finset.sum_add_distrib] at hk
      dsimp only [typeIPhaseRhs]
      linarith
    · have hq := hclut q
      rw [clutterPower_eq_quadFormRe_augClutter ch φ hR0.isHermitian w q] at hq
      dsimp only [clutterPhaseRhs]
      linarith
    · simpa only [crossCorrRe_def, crossCorrComplex_def, crossCorrCoeff_eq_quadForm_augCrossTarget]
        using hcross
  · rintro ⟨hsinr, hclut, hcross⟩
    refine ⟨hR0, hpow,
      fun k ↦ (sinrTypeI_ge_iff (hnoise k) (hgamma k) (phaseMatrix φ) w).mpr ?_,
      fun q ↦ ?_, ?_⟩
    · have hk := hsinr k
      simp_rw [quadFormRe_cu_beamformer_eq_augCu ch φ w k]
      rw [Finset.sum_add_distrib]
      dsimp only [typeIPhaseRhs] at hk
      linarith
    · have hq := hclut q
      rw [clutterPower_eq_quadFormRe_augClutter ch φ hR0.isHermitian w q]
      dsimp only [clutterPhaseRhs] at hq
      linarith
    · simpa only [crossCorrRe_def, crossCorrComplex_def, crossCorrCoeff_eq_quadForm_augCrossTarget]
        using hcross

/-- Exact equality between the Type-I minimum target beampattern gain and the lifted `(P1.2)`
minimum quadratic-form objective. -/
theorem minBeampatternGain_eq_augTargetQuad {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (φ : Fin N → ℝ)
    {R0 : Matrix (Fin M) (Fin M) ℂ} (hR0 : R0.IsHermitian) (w : Fin K → Fin M → ℂ) :
    minBeampatternGain hL ch (phaseMatrix φ) R0 w =
      Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        (fun l ↦ quadFormRe (augTargetPhaseMatrix ch (totalCov R0 w) l) (augPhaseVec φ)) := by
  simp only [minBeampatternGain_def, beampatternGain_eq_quadFormRe_augTarget ch φ hR0 w]

/-- Every feasible angle vector `φ` lifts to a feasible rank-one matrix
$\boldsymbol{V} = \bar{\boldsymbol{\psi}}\bar{\boldsymbol{\psi}}^H$ for the SDP phase relaxation
with identical objective. -/
theorem feasibleTypeIPhaseSdr_vecMulVec_augPhaseVec {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin N → ℝ) (hfeas : FeasibleTypeIPhaseAngles ch w R0 φ) :
    let V := Matrix.vecMulVec (augPhaseVec φ) (star (augPhaseVec φ))
    FeasibleTypeIPhaseSdr ch w R0 V ∧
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

/-- Whenever a feasible solution $\boldsymbol{V}^*$ to the SDP-relaxed Type-I phase subproblem
satisfies $\mathrm{rank}(\boldsymbol{V}^*) \le 1$, phase extraction yields a feasible IRS phase
vector $\boldsymbol{\varphi} \in (0, 2\pi]^N$ achieving the exact same minimum target beampattern
gain. -/
theorem feasibleTypeI_of_feasibleTypeIPhaseSdr_rankOne {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    {w : Fin K → Fin M → ℂ} {R0 : Matrix (Fin M) (Fin M) ℂ}
    (hR0 : R0.PosSemidef) (hpow : transmitPower R0 w ≤ ch.maxPower)
    {V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hfeas : FeasibleTypeIPhaseSdr ch w R0 V) (hrank : V.rank ≤ 1) :
    ∃ φ : Fin N → ℝ,
      (∀ n : Fin N, φ n ∈ Set.Ioc 0 (2 * Real.pi)) ∧
      Matrix.vecMulVec (augPhaseVec φ) (star (augPhaseVec φ)) = V ∧
      FeasibleTypeI ch w R0 φ ∧
      minBeampatternGain hL ch (phaseMatrix φ) R0 w =
        sdpPhaseMinBeampatternGain hL ch (totalCov R0 w) V := by
  obtain ⟨φ, hφ_mem, hV⟩ :=
    exists_augPhaseVec_of_posSemidef_unitDiag_rankOne hfeas.1 hfeas.2.1 hrank
  have htr : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
      quadForm A (augPhaseVec φ) = (A * V).trace := fun A ↦ by
    rw [← hV, Matrix.trace_mul_comm, trace_vecMulVec_mul]
  have hphase : FeasibleTypeIPhaseAngles ch w R0 φ := by
    rcases hfeas with ⟨_, _, hsinr, hclut, hcross⟩
    refine ⟨fun k ↦ ?_, fun q ↦ ?_, ?_⟩
    · simpa only [quadFormRe_def, htr] using hsinr k
    · simpa only [quadFormRe_def, htr] using hclut q
    · simpa only [htr] using hcross
  refine ⟨φ, hφ_mem, hV,
    (feasibleTypeI_iff_feasibleTypeIPhaseAngles hnoise hgamma hR0 hpow φ).mpr hphase, ?_⟩
  rw [minBeampatternGain_eq_augTargetQuad hL ch φ hR0.isHermitian w]
  simp only [sdpPhaseMinBeampatternGain_def, quadFormRe_def, htr]

end Papers.arxiv_2208_03970
