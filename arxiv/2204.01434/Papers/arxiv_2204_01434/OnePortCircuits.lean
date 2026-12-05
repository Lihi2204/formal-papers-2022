module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaffey, Alberto Padoan, "Circuit
   Model Reduction with Scaled Relative Graphs", arXiv:2204.01434 (v1),
   https://arxiv.org/abs/2204.01434. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01434.IncrementalPositivity

/-!
# Nested Series/Parallel One-Port Circuits, Truncations, and Strict Positivity Preservation

Formalization of Sections II, III-B, III-C, and V circuit constructions and Proposition 1 of
Thomas Chaffey and Alberto Padoan,
*"Circuit Model Reduction with Scaled Relative Graphs"* (`arXiv:2204.01434v1`):

- Nested series/parallel ladder circuits (`seriesParallelStep`, `admittanceStep`,
  `nestedLadderImpedance`, `nestedLadderAdmittance`, `circuitImpedance`, `circuitAdmittance`),
  continued-fraction truncations (`truncatedCircuitImpedance`, `truncatedCircuitAdmittance`), and
  modified-termination truncations (`modifiedTruncatedCircuitImpedance`).
- Preservation of regular and strict incremental positivity under series/parallel nesting and
  truncation (`strictIncrementalPositivity_circuit`,
  `isOutputStrictlyIncrementallyPositive_circuitImpedance`,
  `isStrictlyOutputPositive_truncatedCircuitImpedance`,
  `strictIncrementalPositivity_circuit_l2Signal`).
- Closed-form continued-fraction evaluation for linear one-ports (`linearImpedance`), complex
  transfer-function evaluation (`complexImpedance`, `circuitComplexTransfer`,
  `circuitImpedance_complexImpedance_eq`), and non-degenerate `L2Signal` non-vacuity
  (`exists_nondegenerate_strictlyPositive_circuit_l2Signal`).
- Recursive nonlinear RC lattice circuit (`latticeSecantGain`, `latticeStep`,
  `generalLatticeImpedance`, `latticeImpedance`, `latticeAdmittance`), capacitor-removed truncation
  (`capacitorTruncatedLatticeImpedance`, `capacitorTruncatedLatticeAdmittance`), lumped resistive
  tail decomposition (`capacitorTruncatedLatticeImpedance_eq_lumped`,
  `capacitorTruncatedLatticeAdmittance_eq_opInv_lumped`), and embedding of Figure 1 into Figure 3
  (`latticeImpedance_eq_circuitImpedance`).

## Main declarations
- `seriesParallelStep`, `admittanceStep`, `nestedLadderImpedance`, `nestedLadderAdmittance`,
  `circuitImpedance`, `circuitAdmittance`, `truncatedCircuitImpedance`,
  `truncatedCircuitAdmittance`, `modifiedTruncatedCircuitImpedance`
- `seriesParallelSecantGain`, `ladderSecantGain`, `circuitSecantGain`,
  `isOutputStrictlyIncrementallyPositive_circuitImpedance`,
  `isStrictlyOutputPositive_circuitImpedance`, `strictIncrementalPositivity_circuit`,
  `isStrictlyOutputPositive_truncatedCircuitImpedance`,
  `exists_nondegenerate_strictlyPositive_circuit_l2Signal`
- `complexImpedance`, `seriesParallelComplexTransfer`, `ladderComplexTransfer`,
  `circuitComplexTransfer`, `circuitImpedance_complexImpedance_eq`
- `latticeSecantGain`, `latticeStep`, `latticeWrapper`, `generalLatticeImpedance`,
  `latticeImpedance`, `latticeAdmittance`, `latticeAdmittance_succ`,
  `capacitorTruncatedLatticeImpedance`, `capacitorTruncatedLatticeImpedance_self`,
  `capacitorTruncatedLatticeImpedance_eq_lumped`, `capacitorTruncatedLatticeAdmittance`,
  `capacitorTruncatedLatticeAdmittance_self`, `capacitorTruncatedLatticeAdmittance_succ_eq_opAdd`,
  `capacitorTruncatedLatticeAdmittance_eq_opInv_lumped`, `latticeImpedance_eq_circuitImpedance`

## Source correspondence
- Section III-B (Figure 3  and complex continued fraction):
  `seriesParallelStep`, `nestedLadderImpedance`, `circuitImpedance`, `circuitAdmittance`,
  `complexImpedance`, `circuitComplexTransfer`, `circuitImpedance_complexImpedance_eq`,
  `latticeImpedance_eq_circuitImpedance`.
- Section III-C (eq. , Proposition 1
  ): `truncatedCircuitImpedance`, `truncatedCircuitAdmittance`,
  `modifiedTruncatedCircuitImpedance`, `strictIncrementalPositivity_circuit`,
  `isStrictlyOutputPositive_truncatedCircuitImpedance`.
- Section II (, Figure 1 ) and Section V:
  `latticeSecantGain`, `latticeStep`, `latticeImpedance`, `latticeAdmittance`,
  `capacitorTruncatedLatticeImpedance`, `capacitorTruncatedLatticeImpedance_eq_lumped`,
  `capacitorTruncatedLatticeAdmittance`, `capacitorTruncatedLatticeAdmittance_eq_opInv_lumped`.

## Formalization Notes
None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2204_01434

/-! ### Nested Series/Parallel One-Port Circuits and Continued-Fraction Truncation -/

section NestedCircuits
variable {H : Type*}
/-- Single stage of a series/parallel ladder circuit: $R + (G + Z^{-1})^{-1}$. -/
def seriesParallelStep [Add H] (R G Z : H → Set H) : H → Set H :=
  MonotoneOperator.opAdd R (MonotoneOperator.opInv (MonotoneOperator.opAdd G
    (MonotoneOperator.opInv Z)))
/-- Definitional expansion of `seriesParallelStep`. -/
theorem seriesParallelStep_def [Add H] (R G Z : H → Set H) :
    seriesParallelStep R G Z = MonotoneOperator.opAdd R
      (MonotoneOperator.opInv (MonotoneOperator.opAdd G (MonotoneOperator.opInv Z))) := rfl
/-- Dual admittance stage combinator $(R + (G + Y)^{-1})^{-1}$. -/
def admittanceStep [Add H] (R G Y : H → Set H) : H → Set H :=
  MonotoneOperator.opInv (MonotoneOperator.opAdd R
    (MonotoneOperator.opInv (MonotoneOperator.opAdd G Y)))
/-- Definitional expansion of `admittanceStep`. -/
theorem admittanceStep_def [Add H] (R G Y : H → Set H) :
    admittanceStep R G Y = MonotoneOperator.opInv (MonotoneOperator.opAdd R
      (MonotoneOperator.opInv (MonotoneOperator.opAdd G Y))) := rfl
/-- Duality between `admittanceStep` and `seriesParallelStep` under relational inversion. -/
theorem admittanceStep_opInv [Add H] (R G Z : H → Set H) :
    admittanceStep R G (MonotoneOperator.opInv Z) =
      MonotoneOperator.opInv (seriesParallelStep R G Z) := rfl
/-- Open-circuit parallel branch (`G = zeroRelation H`) reduces `seriesParallelStep` to $R + Z$. -/
@[simp] theorem seriesParallelStep_zeroRelation_mid [AddZeroClass H] (R Z : H → Set H) :
    seriesParallelStep R (zeroRelation H) Z = MonotoneOperator.opAdd R Z := by
  simp [seriesParallelStep_def]
/-- Short-circuit series branch (`R = zeroRelation H`) reduces `seriesParallelStep`. -/
@[simp] theorem seriesParallelStep_zeroRelation_left [AddZeroClass H] (G Z : H → Set H) :
    seriesParallelStep (zeroRelation H) G Z =
      MonotoneOperator.opInv (MonotoneOperator.opAdd G (MonotoneOperator.opInv Z)) := by
  simp [seriesParallelStep_def]
/-- List-indexed nested series/parallel ladder impedance folding `seriesParallelStep`. -/
def nestedLadderImpedance [Add H] (stages : List ((H → Set H) × (H → Set H)))
    (Z_term : H → Set H) : H → Set H :=
  stages.foldr (fun stage Z ↦ seriesParallelStep stage.1 stage.2 Z) Z_term
/-- Definitional expansion of `nestedLadderImpedance`. -/
theorem nestedLadderImpedance_def [Add H] (stages : List ((H → Set H) × (H → Set H)))
    (Z_term : H → Set H) : nestedLadderImpedance stages Z_term =
      stages.foldr (fun stage Z ↦ seriesParallelStep stage.1 stage.2 Z) Z_term := rfl
@[simp] theorem nestedLadderImpedance_nil [Add H] (Z_term : H → Set H) :
    nestedLadderImpedance [] Z_term = Z_term := rfl
@[simp] theorem nestedLadderImpedance_cons [Add H] (stage : (H → Set H) × (H → Set H))
    (stages : List ((H → Set H) × (H → Set H))) (Z_term : H → Set H) :
    nestedLadderImpedance (stage :: stages) Z_term =
      seriesParallelStep stage.1 stage.2 (nestedLadderImpedance stages Z_term) := rfl
/-- Appending stages in `nestedLadderImpedance` composes the continued-fraction expansions. -/
theorem nestedLadderImpedance_append [Add H]
    (stages₁ stages₂ : List ((H → Set H) × (H → Set H))) (Z_term : H → Set H) :
    nestedLadderImpedance (stages₁ ++ stages₂) Z_term =
      nestedLadderImpedance stages₁ (nestedLadderImpedance stages₂ Z_term) := by
  simp [nestedLadderImpedance_def]
/-- Dual list-indexed nested series/parallel ladder admittance folding `admittanceStep`. -/
def nestedLadderAdmittance [Add H] (stages : List ((H → Set H) × (H → Set H)))
    (Y_term : H → Set H) : H → Set H :=
  stages.foldr (fun stage Y ↦ admittanceStep stage.1 stage.2 Y) Y_term
/-- Definitional expansion of `nestedLadderAdmittance`. -/
theorem nestedLadderAdmittance_def [Add H] (stages : List ((H → Set H) × (H → Set H)))
    (Y_term : H → Set H) : nestedLadderAdmittance stages Y_term =
      stages.foldr (fun stage Y ↦ admittanceStep stage.1 stage.2 Y) Y_term := rfl
@[simp] theorem nestedLadderAdmittance_nil [Add H] (Y_term : H → Set H) :
    nestedLadderAdmittance [] Y_term = Y_term := rfl
@[simp] theorem nestedLadderAdmittance_cons [Add H] (stage : (H → Set H) × (H → Set H))
    (stages : List ((H → Set H) × (H → Set H))) (Y_term : H → Set H) :
    nestedLadderAdmittance (stage :: stages) Y_term =
      admittanceStep stage.1 stage.2 (nestedLadderAdmittance stages Y_term) := rfl
/-- `nestedLadderAdmittance` with $Z_{\mathrm{term}}^{-1}$ is `(nestedLadderImpedance)⁻¹`. -/
theorem nestedLadderAdmittance_eq_opInv [Add H]
    (stages : List ((H → Set H) × (H → Set H))) (Z_term : H → Set H) :
    nestedLadderAdmittance stages (MonotoneOperator.opInv Z_term) =
      MonotoneOperator.opInv (nestedLadderImpedance stages Z_term) := by
  induction stages with
  | nil => rfl
  | cons stage stages ih =>
    rw [nestedLadderAdmittance_cons, ih, admittanceStep_opInv, nestedLadderImpedance_cons]
/-- First `n` series/parallel stages `[(R 0, G 0), ..., (R (n - 1), G (n - 1))]`. -/
def circuitStages (R G : ℕ → H → Set H) (n : ℕ) : List ((H → Set H) × (H → Set H)) :=
  (List.range n).map (fun j ↦ (R j, G j))
/-- Definitional expansion of `circuitStages`. -/
theorem circuitStages_def (R G : ℕ → H → Set H) (n : ℕ) :
    circuitStages R G n = (List.range n).map (fun j ↦ (R j, G j)) := rfl
@[simp] theorem circuitStages_zero (R G : ℕ → H → Set H) : circuitStages R G 0 = [] := rfl
/-- Appending the `n`-th stage to `circuitStages R G n`. -/
theorem circuitStages_succ (R G : ℕ → H → Set H) (n : ℕ) :
    circuitStages R G (n + 1) = circuitStages R G n ++ [(R n, G n)] := by
  simp [circuitStages_def, List.range_succ]
/-- Truncated circuit impedance of order `r` with modified terminal impedance `R_hat` replacing
$R_r$ in Figure 3: `R_hat` at `r = 0`, and
$R_0 + (G_0 + (\dots + (R_{r-1} + \hat{R}_r)^{-1} \dots)^{-1})^{-1}$ at `r = k + 1`. -/
def modifiedTruncatedCircuitImpedance [Add H] (R G : ℕ → H → Set H) :
    ℕ → (H → Set H) → H → Set H
  | 0, R_hat => R_hat
  | k + 1, R_hat =>
      nestedLadderImpedance (circuitStages R G k) (MonotoneOperator.opAdd (R k) R_hat)
/-- Definitional expansion of `modifiedTruncatedCircuitImpedance` at `0`. -/
@[simp] theorem modifiedTruncatedCircuitImpedance_zero [Add H] (R G : ℕ → H → Set H)
    (R_hat : H → Set H) : modifiedTruncatedCircuitImpedance R G 0 R_hat = R_hat := rfl
/-- Definitional expansion of `modifiedTruncatedCircuitImpedance` at `k + 1`. -/
@[simp] theorem modifiedTruncatedCircuitImpedance_succ [Add H] (R G : ℕ → H → Set H) (k : ℕ)
    (R_hat : H → Set H) :
    modifiedTruncatedCircuitImpedance R G (k + 1) R_hat =
      nestedLadderImpedance (circuitStages R G k) (MonotoneOperator.opAdd (R k) R_hat) := rfl
/-- Current-to-voltage relation (port impedance) $C$ of the depth-`n` series/parallel circuit of
Figure 3: $R_0$ for `n = 0`, and
$R_0 + (G_0 + (\dots + (R_{n-1} + R_n)^{-1} \dots)^{-1})^{-1}$ for `n ≥ 1`. -/
def circuitImpedance [Add H] (R G : ℕ → H → Set H) (n : ℕ) : H → Set H :=
  modifiedTruncatedCircuitImpedance R G n (R n)
/-- Definitional expansion of `circuitImpedance`. -/
theorem circuitImpedance_def [Add H] (R G : ℕ → H → Set H) (n : ℕ) :
    circuitImpedance R G n = modifiedTruncatedCircuitImpedance R G n (R n) := rfl
@[simp] theorem circuitImpedance_zero [Add H] (R G : ℕ → H → Set H) :
    circuitImpedance R G 0 = R 0 := rfl
@[simp] theorem circuitImpedance_one [Add H] (R G : ℕ → H → Set H) :
    circuitImpedance R G 1 = MonotoneOperator.opAdd (R 0) (R 1) := rfl
@[simp] theorem circuitImpedance_two [Add H] (R G : ℕ → H → Set H) :
    circuitImpedance R G 2 =
      seriesParallelStep (R 0) (G 0) (MonotoneOperator.opAdd (R 1) (R 2)) := rfl
/-- Explicit nested-ladder form of `circuitImpedance R G (n + 1)`. -/
theorem circuitImpedance_succ [Add H] (R G : ℕ → H → Set H) (n : ℕ) :
    circuitImpedance R G (n + 1) =
      nestedLadderImpedance (circuitStages R G n) (MonotoneOperator.opAdd (R n) (R (n + 1))) := rfl
/-- Voltage-to-current relation (port admittance) $C^{-1}$ of the depth-`n` circuit. -/
def circuitAdmittance [Add H] (R G : ℕ → H → Set H) (n : ℕ) : H → Set H :=
  MonotoneOperator.opInv (circuitImpedance R G n)
/-- Definitional expansion of `circuitAdmittance`. -/
theorem circuitAdmittance_def [Add H] (R G : ℕ → H → Set H) (n : ℕ) :
    circuitAdmittance R G n = MonotoneOperator.opInv (circuitImpedance R G n) := rfl
/-- `circuitAdmittance R G (n + 1)` equals `nestedLadderAdmittance` terminated by
$(R_n + R_{n+1})^{-1}$. -/
theorem circuitAdmittance_succ_eq_nestedLadderAdmittance [Add H] (R G : ℕ → H → Set H) (n : ℕ) :
    circuitAdmittance R G (n + 1) =
      nestedLadderAdmittance (circuitStages R G n)
        (MonotoneOperator.opInv (MonotoneOperator.opAdd (R n) (R (n + 1)))) :=
  (nestedLadderAdmittance_eq_opInv (circuitStages R G n)
    (MonotoneOperator.opAdd (R n) (R (n + 1)))).symm
/-- Truncated circuit current-to-voltage relation $\hat{C}$ of order `r`
(`\eqref{eq:truncated_circuit}`). -/
def truncatedCircuitImpedance [Add H] (R G : ℕ → H → Set H) (r : ℕ) : H → Set H :=
  circuitImpedance R G r
/-- Definitional expansion of `truncatedCircuitImpedance`. -/
theorem truncatedCircuitImpedance_def [Add H] (R G : ℕ → H → Set H) (r : ℕ) :
    truncatedCircuitImpedance R G r = circuitImpedance R G r := rfl
/-- Truncated circuit voltage-to-current relation $\hat{C}^{-1}$ of order `r`. -/
def truncatedCircuitAdmittance [Add H] (R G : ℕ → H → Set H) (r : ℕ) : H → Set H :=
  MonotoneOperator.opInv (truncatedCircuitImpedance R G r)
/-- Definitional expansion of `truncatedCircuitAdmittance`. -/
theorem truncatedCircuitAdmittance_def [Add H] (R G : ℕ → H → Set H) (r : ℕ) :
    truncatedCircuitAdmittance R G r =
      MonotoneOperator.opInv (truncatedCircuitImpedance R G r) := rfl
/-- Truncating the admittance continued fraction $C^{-1}$ at order `r + 1` gives $\hat{C}^{-1}$. -/
theorem truncatedCircuitAdmittance_succ_eq_nestedLadderAdmittance [Add H] (R G : ℕ → H → Set H)
    (r : ℕ) :
    nestedLadderAdmittance (circuitStages R G r)
        (MonotoneOperator.opInv (MonotoneOperator.opAdd (R r) (R (r + 1)))) =
      truncatedCircuitAdmittance R G (r + 1) :=
  nestedLadderAdmittance_eq_opInv (circuitStages R G r)
    (MonotoneOperator.opAdd (R r) (R (r + 1)))
@[simp] theorem modifiedTruncatedCircuitImpedance_self [Add H] (R G : ℕ → H → Set H) (r : ℕ) :
    modifiedTruncatedCircuitImpedance R G r (R r) = truncatedCircuitImpedance R G r := rfl
/-- Voltage-to-current relation (port admittance) of the modified-termination truncated circuit. -/
def modifiedTruncatedCircuitAdmittance [Add H] (R G : ℕ → H → Set H) (r : ℕ)
    (R_hat : H → Set H) : H → Set H :=
  MonotoneOperator.opInv (modifiedTruncatedCircuitImpedance R G r R_hat)
/-- Definitional expansion of `modifiedTruncatedCircuitAdmittance`. -/
theorem modifiedTruncatedCircuitAdmittance_def [Add H] (R G : ℕ → H → Set H) (r : ℕ)
    (R_hat : H → Set H) : modifiedTruncatedCircuitAdmittance R G r R_hat =
      MonotoneOperator.opInv (modifiedTruncatedCircuitImpedance R G r R_hat) := rfl
/-- Dual admittance ladder terminated by $(R_r + \hat{R})^{-1}$ equals
`modifiedTruncatedCircuitAdmittance R G (r + 1) R_hat`. -/
theorem modifiedTruncatedCircuitAdmittance_succ_eq_nestedLadderAdmittance [Add H]
    (R G : ℕ → H → Set H) (r : ℕ) (R_hat : H → Set H) :
    nestedLadderAdmittance (circuitStages R G r)
        (MonotoneOperator.opInv (MonotoneOperator.opAdd (R r) R_hat)) =
      modifiedTruncatedCircuitAdmittance R G (r + 1) R_hat :=
  nestedLadderAdmittance_eq_opInv (circuitStages R G r) (MonotoneOperator.opAdd (R r) R_hat)
end NestedCircuits

/-! ### Preservation of Regular and Strict Incremental Positivity in Nested Circuits -/

section CircuitPositivity
/-- Single-stage secant gain combinator $\gamma_R + (\mu_G + \gamma_Z^{-1})^{-1}$. -/
noncomputable def seriesParallelSecantGain (γR μG γZ : ℝ) : ℝ := γR + (μG + γZ⁻¹)⁻¹
/-- Definitional expansion of `seriesParallelSecantGain`. -/
theorem seriesParallelSecantGain_def (γR μG γZ : ℝ) :
    seriesParallelSecantGain γR μG γZ = γR + (μG + γZ⁻¹)⁻¹ := rfl
/-- Positivity of `seriesParallelSecantGain` for $\gamma_R \ge 0$ and $\mu_G, \gamma_Z > 0$. -/
theorem seriesParallelSecantGain_pos {γR μG γZ : ℝ} (hγR : 0 ≤ γR) (hμG : 0 < μG)
    (hγZ : 0 < γZ) : 0 < seriesParallelSecantGain γR μG γZ := by
  rw [seriesParallelSecantGain_def]; positivity
/-- List-indexed quantitative secant gain recursion for a nested series/parallel ladder. -/
noncomputable def ladderSecantGain (gains : List (ℝ × ℝ)) (γ_term : ℝ) : ℝ :=
  gains.foldr (fun g γ ↦ seriesParallelSecantGain g.1 g.2 γ) γ_term
/-- Definitional expansion of `ladderSecantGain`. -/
theorem ladderSecantGain_def (gains : List (ℝ × ℝ)) (γ_term : ℝ) : ladderSecantGain gains γ_term =
      gains.foldr (fun g γ ↦ seriesParallelSecantGain g.1 g.2 γ) γ_term := rfl
@[simp] theorem ladderSecantGain_nil (γ_term : ℝ) : ladderSecantGain [] γ_term = γ_term := rfl
@[simp] theorem ladderSecantGain_cons (g : ℝ × ℝ) (gains : List (ℝ × ℝ)) (γ_term : ℝ) :
    ladderSecantGain (g :: gains) γ_term =
      seriesParallelSecantGain g.1 g.2 (ladderSecantGain gains γ_term) := rfl
/-- Sequence-indexed quantitative secant gain for the Figure 3 circuit of order `n` with terminal
secant gain `γ_term`. -/
noncomputable def circuitSecantGain (γR μG : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, γ_term => γ_term
  | k + 1, γ_term =>
      ladderSecantGain ((List.range k).map (fun j ↦ (γR j, μG j))) (γR k + γ_term)
@[simp] theorem circuitSecantGain_zero (γR μG : ℕ → ℝ) (γ_term : ℝ) :
    circuitSecantGain γR μG 0 γ_term = γ_term := rfl
@[simp] theorem circuitSecantGain_succ (γR μG : ℕ → ℝ) (k : ℕ) (γ_term : ℝ) :
    circuitSecantGain γR μG (k + 1) γ_term =
      ladderSecantGain ((List.range k).map (fun j ↦ (γR j, μG j))) (γR k + γ_term) := rfl

private lemma forall_mem_circuitStages {H : Type*} {P Q : (H → Set H) → Prop}
    {R G : ℕ → H → Set H} {n : ℕ} (hR : ∀ j < n, P (R j)) (hG : ∀ j < n, Q (G j)) :
    ∀ s ∈ circuitStages R G n, P s.1 ∧ Q s.2 := by
  intro s hs; rw [circuitStages_def, List.mem_map] at hs
  obtain ⟨j, hj, rfl⟩ := hs; rw [List.mem_range] at hj; exact ⟨hR j hj, hG j hj⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- `seriesParallelStep` preserves incremental positivity when `R`, `G`, and `Z` are positive. -/
theorem IsIncrementallyPositive.seriesParallelStep {R G Z : H → Set H}
    (hR : IsIncrementallyPositive R) (hG : IsIncrementallyPositive G)
    (hZ : IsIncrementallyPositive Z) : IsIncrementallyPositive (seriesParallelStep R G Z) :=
  hR.opAdd (hG.opAdd hZ.opInv).opInv
/-- `nestedLadderImpedance` preserves incremental positivity when all components are positive. -/
theorem isIncrementallyPositive_nestedLadderImpedance
    {stages : List ((H → Set H) × (H → Set H))} {Z_term : H → Set H}
    (hstages : ∀ s ∈ stages, IsIncrementallyPositive s.1 ∧ IsIncrementallyPositive s.2)
    (hZ : IsIncrementallyPositive Z_term) :
    IsIncrementallyPositive (nestedLadderImpedance stages Z_term) := by
  induction stages with
  | nil => exact hZ
  | cons s stages ih =>
    obtain ⟨hR, hG⟩ := hstages s List.mem_cons_self
    exact hR.seriesParallelStep hG (ih fun t ht ↦ hstages t (List.mem_cons_of_mem s ht))
/-- Incremental positivity of `modifiedTruncatedCircuitImpedance R G r R_hat`. -/
theorem isIncrementallyPositive_modifiedTruncatedCircuitImpedance {R G : ℕ → H → Set H} {r : ℕ}
    {R_hat : H → Set H} (hR : ∀ j < r, IsIncrementallyPositive (R j))
    (hG : ∀ j < r - 1, IsIncrementallyPositive (G j)) (hR_hat : IsIncrementallyPositive R_hat) :
    IsIncrementallyPositive (modifiedTruncatedCircuitImpedance R G r R_hat) := by
  rcases r with _ | k
  · exact hR_hat
  · exact isIncrementallyPositive_nestedLadderImpedance
      (forall_mem_circuitStages (fun j hj ↦ hR j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hG j (by simpa using hj)))
      ((hR k (Nat.lt_succ_self k)).opAdd hR_hat)
/-- Incremental positivity of `circuitImpedance R G n` when all $R_j$ ($j \le n$) and $G_j$
($j < n - 1$) are incrementally positive. -/
theorem isIncrementallyPositive_circuitImpedance {R G : ℕ → H → Set H} {n : ℕ}
    (hR : ∀ j ≤ n, IsIncrementallyPositive (R j))
    (hG : ∀ j < n - 1, IsIncrementallyPositive (G j)) :
    IsIncrementallyPositive (circuitImpedance R G n) :=
  isIncrementallyPositive_modifiedTruncatedCircuitImpedance
    (fun j hj ↦ hR j (Nat.le_of_lt hj)) hG (hR n le_rfl)
/-- Incremental positivity of `circuitAdmittance R G n` when all $R_j$ and $G_j$ are positive. -/
theorem isIncrementallyPositive_circuitAdmittance {R G : ℕ → H → Set H} {n : ℕ}
    (hR : ∀ j ≤ n, IsIncrementallyPositive (R j))
    (hG : ∀ j < n - 1, IsIncrementallyPositive (G j)) :
    IsIncrementallyPositive (circuitAdmittance R G n) :=
  (isIncrementallyPositive_circuitImpedance hR hG).opInv
/-- Incremental positivity of `truncatedCircuitImpedance R G r` ($r \le n$). -/
theorem isIncrementallyPositive_truncatedCircuitImpedance {R G : ℕ → H → Set H} {r n : ℕ}
    (hr : r ≤ n) (hR : ∀ j ≤ n, IsIncrementallyPositive (R j))
    (hG : ∀ j < n - 1, IsIncrementallyPositive (G j)) :
    IsIncrementallyPositive (truncatedCircuitImpedance R G r) :=
  isIncrementallyPositive_circuitImpedance
    (fun j hj ↦ hR j (hj.trans hr))
    (fun j hj ↦ hG j (lt_of_lt_of_le hj (Nat.sub_le_sub_right hr 1)))
/-- Quantitative strict positivity of `seriesParallelStep` for $\gamma_R \ge 0$. -/
theorem IsOutputStrictlyIncrementallyPositive.seriesParallelStep_of_nonneg {γR μG γZ : ℝ}
    (hγR : 0 ≤ γR) (hμG : 0 < μG) (hγZ : 0 < γZ) {R G Z : H → Set H}
    (hR : IsOutputStrictlyIncrementallyPositive γR R) (hRp : IsIncrementallyPositive R)
    (hG : IsInputStrictlyIncrementallyPositive μG G)
    (hZ : IsOutputStrictlyIncrementallyPositive γZ Z) :
    IsOutputStrictlyIncrementallyPositive (seriesParallelSecantGain γR μG γZ)
      (seriesParallelStep R G Z) := by
  have hμZ_pos : 0 < μG + γZ⁻¹ := add_pos hμG (inv_pos.mpr hγZ)
  have hGZ_inv : IsOutputStrictlyIncrementallyPositive (μG + γZ⁻¹)⁻¹
      (MonotoneOperator.opInv (MonotoneOperator.opAdd G (MonotoneOperator.opInv Z))) :=
    (hG.opAdd (hZ.opInv hγZ)).opInv hμZ_pos
  exact hR.opAdd_of_isIncrementallyPositive hγR (inv_pos.mpr hμZ_pos).le hGZ_inv hRp
    (hGZ_inv.isIncrementallyPositive (inv_pos.mpr hμZ_pos))
/-- Quantitative strict positivity of `seriesParallelStep` for $\gamma_R, \mu_G, \gamma_Z > 0$. -/
theorem IsOutputStrictlyIncrementallyPositive.seriesParallelStep {γR μG γZ : ℝ}
    (hγR : 0 < γR) (hμG : 0 < μG) (hγZ : 0 < γZ) {R G Z : H → Set H}
    (hR : IsOutputStrictlyIncrementallyPositive γR R)
    (hG : IsInputStrictlyIncrementallyPositive μG G)
    (hZ : IsOutputStrictlyIncrementallyPositive γZ Z) :
    IsOutputStrictlyIncrementallyPositive (seriesParallelSecantGain γR μG γZ)
      (seriesParallelStep R G Z) :=
  hR.seriesParallelStep_of_nonneg hγR.le hμG hγZ (hR.isIncrementallyPositive hγR) hG hZ
/-- Existential output-strict incremental positivity of `seriesParallelStep R G Z`. -/
theorem IsStrictlyOutputPositive.seriesParallelStep {R G Z : H → Set H}
    (hR : IsStrictlyOutputPositive R) (hG : IsStrictlyInputPositive G)
    (hZ : IsStrictlyOutputPositive Z) : IsStrictlyOutputPositive (seriesParallelStep R G Z) :=
  hR.opAdd (hG.opAdd hZ.opInv).opInv
/-- Existential input-strict incremental positivity of `admittanceStep R G Y`. -/
theorem IsStrictlyInputPositive.admittanceStep {R G Y : H → Set H}
    (hR : IsStrictlyOutputPositive R) (hG : IsStrictlyInputPositive G)
    (hY : IsStrictlyInputPositive Y) : IsStrictlyInputPositive (admittanceStep R G Y) :=
  (hR.opAdd (hG.opAdd hY).opInv).opInv
/-- Strict positivity preservation for `nestedLadderImpedance` and its relational inverse. -/
theorem isStrictlyOutputPositive_nestedLadderImpedance
    {stages : List ((H → Set H) × (H → Set H))} {Z_term : H → Set H}
    (hstages : ∀ s ∈ stages, IsStrictlyOutputPositive s.1 ∧ IsStrictlyInputPositive s.2)
    (hZ : IsStrictlyOutputPositive Z_term) :
    IsStrictlyOutputPositive (nestedLadderImpedance stages Z_term) ∧
      IsStrictlyInputPositive (MonotoneOperator.opInv (nestedLadderImpedance stages Z_term)) := by
  have hout : IsStrictlyOutputPositive (nestedLadderImpedance stages Z_term) := by
    induction stages with
    | nil => exact hZ
    | cons s stages ih =>
      obtain ⟨hR, hG⟩ := hstages s List.mem_cons_self
      exact hR.seriesParallelStep hG (ih fun t ht ↦ hstages t (List.mem_cons_of_mem s ht))
  exact ⟨hout, hout.opInv⟩

private lemma isOutputStrictlyIncrementallyPositive_nestedLadder_range
    {R G : ℕ → H → Set H} {γR μG : ℕ → ℝ} {k : ℕ} {Z_term : H → Set H} {γ_term : ℝ}
    (hγR : ∀ j < k, 0 ≤ γR j) (hR : ∀ j < k, IsOutputStrictlyIncrementallyPositive (γR j) (R j))
    (hRp : ∀ j < k, IsIncrementallyPositive (R j)) (hμG : ∀ j < k, 0 < μG j)
    (hG : ∀ j < k, IsInputStrictlyIncrementallyPositive (μG j) (G j)) (hγ_term : 0 < γ_term)
    (hZ : IsOutputStrictlyIncrementallyPositive γ_term Z_term) :
    0 < ladderSecantGain ((List.range k).map (fun j ↦ (γR j, μG j))) γ_term ∧
      IsOutputStrictlyIncrementallyPositive
        (ladderSecantGain ((List.range k).map (fun j ↦ (γR j, μG j))) γ_term)
        (nestedLadderImpedance (circuitStages R G k) Z_term) := by
  induction k generalizing Z_term γ_term with
  | zero => exact ⟨hγ_term, hZ⟩
  | succ k ih =>
    have hlt : k < k + 1 := Nat.lt_succ_self k
    have hγ_step := seriesParallelSecantGain_pos (hγR k hlt) (hμG k hlt) hγ_term
    have hZ_step := (hR k hlt).seriesParallelStep_of_nonneg (hγR k hlt) (hμG k hlt) hγ_term
      (hRp k hlt) (hG k hlt) hZ
    have hstep := ih (fun j hj ↦ hγR j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hR j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hRp j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hμG j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hG j (Nat.lt_succ_of_lt hj))
      hγ_step hZ_step
    rw [circuitStages_succ, nestedLadderImpedance_append, List.range_succ, List.map_append,
      ladderSecantGain_def, List.foldr_append]
    simpa [ladderSecantGain_def] using hstep

/-- Quantitative strict positivity for `modifiedTruncatedCircuitImpedance` and its admittance. -/
theorem isOutputStrictlyIncrementallyPositive_modifiedTruncatedCircuitImpedance
    {R G : ℕ → H → Set H} {γR μG : ℕ → ℝ} {n : ℕ} {Z_term : H → Set H} {γ_term : ℝ}
    (hγR : ∀ j < n, 0 ≤ γR j) (hR : ∀ j < n, IsOutputStrictlyIncrementallyPositive (γR j) (R j))
    (hRp : ∀ j < n, IsIncrementallyPositive (R j)) (hμG : ∀ j < n - 1, 0 < μG j)
    (hG : ∀ j < n - 1, IsInputStrictlyIncrementallyPositive (μG j) (G j)) (hγ_term : 0 < γ_term)
    (hZ : IsOutputStrictlyIncrementallyPositive γ_term Z_term) :
    0 < circuitSecantGain γR μG n γ_term ∧
      IsOutputStrictlyIncrementallyPositive (circuitSecantGain γR μG n γ_term)
        (modifiedTruncatedCircuitImpedance R G n Z_term) ∧
      IsInputStrictlyIncrementallyPositive (circuitSecantGain γR μG n γ_term)⁻¹
        (modifiedTruncatedCircuitAdmittance R G n Z_term) := by
  rcases n with _ | k
  · exact ⟨hγ_term, hZ, hZ.opInv hγ_term⟩
  · have hk_lt : k < k + 1 := Nat.lt_succ_self k
    have hsum_pos : 0 < γR k + γ_term := add_pos_of_nonneg_of_pos (hγR k hk_lt) hγ_term
    have hsum_out : IsOutputStrictlyIncrementallyPositive (γR k + γ_term)
        (MonotoneOperator.opAdd (R k) Z_term) :=
      (hR k hk_lt).opAdd_of_isIncrementallyPositive (hγR k hk_lt) hγ_term.le hZ (hRp k hk_lt)
        (hZ.isIncrementallyPositive hγ_term)
    obtain ⟨hpos, hout⟩ := isOutputStrictlyIncrementallyPositive_nestedLadder_range
      (fun j hj ↦ hγR j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hR j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hRp j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hμG j (by simpa using hj))
      (fun j hj ↦ hG j (by simpa using hj)) hsum_pos hsum_out
    exact ⟨hpos, hout, hout.opInv hpos⟩
/-- Quantitative strict positivity for `circuitImpedance R G n` and `circuitAdmittance R G n`. -/
theorem isOutputStrictlyIncrementallyPositive_circuitImpedance
    {R G : ℕ → H → Set H} {γR μG : ℕ → ℝ} {n : ℕ}
    (hγR : ∀ j ≤ n, 0 < γR j) (hR : ∀ j ≤ n, IsOutputStrictlyIncrementallyPositive (γR j) (R j))
    (hμG : ∀ j < n - 1, 0 < μG j)
    (hG : ∀ j < n - 1, IsInputStrictlyIncrementallyPositive (μG j) (G j)) :
    0 < circuitSecantGain γR μG n (γR n) ∧
      IsOutputStrictlyIncrementallyPositive (circuitSecantGain γR μG n (γR n))
        (circuitImpedance R G n) ∧
      IsInputStrictlyIncrementallyPositive (circuitSecantGain γR μG n (γR n))⁻¹
        (circuitAdmittance R G n) :=
  isOutputStrictlyIncrementallyPositive_modifiedTruncatedCircuitImpedance
    (fun j hj ↦ (hγR j (Nat.le_of_lt hj)).le) (fun j hj ↦ hR j (Nat.le_of_lt hj))
    (fun j hj ↦ (hR j (Nat.le_of_lt hj)).isIncrementallyPositive (hγR j (Nat.le_of_lt hj)))
    hμG hG (hγR n le_rfl) (hR n le_rfl)
/-- Modified-termination truncation preserves output-strict incremental positivity of impedance. -/
theorem isStrictlyOutputPositive_modifiedTruncatedCircuitImpedance {R G : ℕ → H → Set H} {r : ℕ}
    {R_hat : H → Set H} (hR : ∀ j < r, IsStrictlyOutputPositive (R j))
    (hG : ∀ j < r - 1, IsStrictlyInputPositive (G j)) (hR_hat : IsStrictlyOutputPositive R_hat) :
    IsStrictlyOutputPositive (modifiedTruncatedCircuitImpedance R G r R_hat) := by
  rcases r with _ | k
  · exact hR_hat
  · exact (isStrictlyOutputPositive_nestedLadderImpedance
      (forall_mem_circuitStages (fun j hj ↦ hR j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hG j (by simpa using hj)))
      ((hR k (Nat.lt_succ_self k)).opAdd hR_hat)).1
/-- Modified-termination truncation preserves input-strict incremental positivity of admittance. -/
theorem isStrictlyInputPositive_modifiedTruncatedCircuitAdmittance {R G : ℕ → H → Set H} {r : ℕ}
    {R_hat : H → Set H} (hR : ∀ j < r, IsStrictlyOutputPositive (R j))
    (hG : ∀ j < r - 1, IsStrictlyInputPositive (G j)) (hR_hat : IsStrictlyOutputPositive R_hat) :
    IsStrictlyInputPositive (modifiedTruncatedCircuitAdmittance R G r R_hat) :=
  (isStrictlyOutputPositive_modifiedTruncatedCircuitImpedance hR hG hR_hat).opInv
/-- Preservation of output-strict incremental positivity for `circuitImpedance R G n`. -/
theorem isStrictlyOutputPositive_circuitImpedance {R G : ℕ → H → Set H} {n : ℕ}
    (hR : ∀ j ≤ n, IsStrictlyOutputPositive (R j))
    (hG : ∀ j < n - 1, IsStrictlyInputPositive (G j)) :
    IsStrictlyOutputPositive (circuitImpedance R G n) :=
  isStrictlyOutputPositive_modifiedTruncatedCircuitImpedance
    (fun j hj ↦ hR j (Nat.le_of_lt hj)) hG (hR n le_rfl)
/-- Preservation of input-strict incremental positivity for `circuitAdmittance R G n`. -/
theorem isStrictlyInputPositive_circuitAdmittance {R G : ℕ → H → Set H} {n : ℕ}
    (hR : ∀ j ≤ n, IsStrictlyOutputPositive (R j))
    (hG : ∀ j < n - 1, IsStrictlyInputPositive (G j)) :
    IsStrictlyInputPositive (circuitAdmittance R G n) :=
  (isStrictlyOutputPositive_circuitImpedance hR hG).opInv
/-- Combined strict incremental positivity preservation for a depth-`n` series/parallel circuit
(Proposition 1, ). -/
theorem strictIncrementalPositivity_circuit {R G : ℕ → H → Set H} {n : ℕ}
    (hR : ∀ j ≤ n, IsStrictlyOutputPositive (R j))
    (hG : ∀ j < n - 1, IsStrictlyInputPositive (G j)) :
    IsStrictlyOutputPositive (circuitImpedance R G n) ∧
      IsStrictlyInputPositive (circuitAdmittance R G n) :=
  ⟨isStrictlyOutputPositive_circuitImpedance hR hG, isStrictlyInputPositive_circuitAdmittance hR hG⟩
/-- Truncating a circuit to order $r \le n$ preserves output-strict positivity of impedance. -/
theorem isStrictlyOutputPositive_truncatedCircuitImpedance {R G : ℕ → H → Set H} {r n : ℕ}
    (hr : r ≤ n) (hR : ∀ j ≤ n, IsStrictlyOutputPositive (R j))
    (hG : ∀ j < n - 1, IsStrictlyInputPositive (G j)) :
    IsStrictlyOutputPositive (truncatedCircuitImpedance R G r) :=
  isStrictlyOutputPositive_circuitImpedance
    (fun j hj ↦ hR j (hj.trans hr))
    (fun j hj ↦ hG j (lt_of_lt_of_le hj (Nat.sub_le_sub_right hr 1)))
/-- Truncating a circuit to order $r \le n$ preserves input-strict positivity of admittance. -/
theorem isStrictlyInputPositive_truncatedCircuitAdmittance {R G : ℕ → H → Set H} {r n : ℕ}
    (hr : r ≤ n) (hR : ∀ j ≤ n, IsStrictlyOutputPositive (R j))
    (hG : ∀ j < n - 1, IsStrictlyInputPositive (G j)) :
    IsStrictlyInputPositive (truncatedCircuitAdmittance R G r) :=
  (isStrictlyOutputPositive_truncatedCircuitImpedance hr hR hG).opInv
/-- Strict incremental positivity preservation for one-port circuits on `L2Signal`. -/
theorem strictIncrementalPositivity_circuit_l2Signal {R G : ℕ → L2Signal → Set L2Signal} {n : ℕ}
    (hR : ∀ j ≤ n, IsStrictlyOutputPositive (R j))
    (hG : ∀ j < n - 1, IsStrictlyInputPositive (G j)) :
    IsStrictlyOutputPositive (circuitImpedance R G n) ∧
      IsStrictlyInputPositive (circuitAdmittance R G n) := strictIncrementalPositivity_circuit hR hG
/-- Truncated-circuit strict incremental positivity preservation on `L2Signal`. -/
theorem strictIncrementalPositivity_truncatedCircuit_l2Signal
    {R G : ℕ → L2Signal → Set L2Signal} {r n : ℕ} (hr : r ≤ n)
    (hR : ∀ j ≤ n, IsStrictlyOutputPositive (R j))
    (hG : ∀ j < n - 1, IsStrictlyInputPositive (G j)) :
    IsStrictlyOutputPositive (truncatedCircuitImpedance R G r) ∧
      IsStrictlyInputPositive (truncatedCircuitAdmittance R G r) :=
  ⟨isStrictlyOutputPositive_truncatedCircuitImpedance hr hR hG,
    isStrictlyInputPositive_truncatedCircuitAdmittance hr hR hG⟩
end CircuitPositivity

/-! ### Linear One-Port Elements, Continued-Fraction Evaluation, and `L2Signal` Non-Vacuity -/

section LinearImpedanceAlgebra
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
/-- Linear scaling one-port relation $u \mapsto \{r \cdot u\}$ with parameter $r \in \mathbb{R}$. -/
def linearImpedance (r : ℝ) : H → Set H := MonotoneOperator.ofFun (fun u : H ↦ r • u)
/-- Definitional expansion of `linearImpedance`. -/
theorem linearImpedance_def (r : ℝ) :
    linearImpedance (H := H) r = MonotoneOperator.ofFun (fun u : H ↦ r • u) := rfl
/-- Membership characterization for `linearImpedance r`. -/
@[simp, grind =] theorem mem_linearImpedance_iff {r : ℝ} {u y : H} :
    y ∈ linearImpedance r u ↔ y = r • u := Iff.rfl
@[simp] theorem linearImpedance_zero : linearImpedance (H := H) 0 = zeroRelation H := by
  funext u; ext y; simp [linearImpedance_def]
/-- Pointwise addition of two linear one-port relations adds their parameters. -/
@[simp] theorem opAdd_linearImpedance (r₁ r₂ : ℝ) :
    MonotoneOperator.opAdd (linearImpedance (H := H) r₁) (linearImpedance r₂) =
      linearImpedance (r₁ + r₂) := by funext u; ext y; simp [linearImpedance_def, add_smul]
/-- Relational inverse of a nonzero linear one-port relation inverts its parameter. -/
theorem opInv_linearImpedance {r : ℝ} (hr : r ≠ 0) :
    MonotoneOperator.opInv (linearImpedance (H := H) r) = linearImpedance r⁻¹ :=
  opInv_ofFun_eq_ofFun_inv (fun u ↦ inv_smul_smul₀ hr u) (fun y ↦ smul_inv_smul₀ hr y)
/-- Single series/parallel stage of positive linear one-ports evaluates to `linearImpedance`. -/
theorem seriesParallelStep_linearImpedance {r g z : ℝ} (hg : 0 < g) (hz : 0 < z) :
    seriesParallelStep (linearImpedance (H := H) r) (linearImpedance g) (linearImpedance z) =
      linearImpedance (seriesParallelSecantGain r g z) := by
  have hz_ne : z ≠ 0 := hz.ne'; have hgz_pos : 0 < g + z⁻¹ := add_pos hg (inv_pos.mpr hz)
  rw [seriesParallelStep_def, opInv_linearImpedance hz_ne, opAdd_linearImpedance,
    opInv_linearImpedance hgz_pos.ne', opAdd_linearImpedance, seriesParallelSecantGain_def]

private lemma nestedLadderImpedance_linearImpedance_range {r g : ℕ → ℝ} {k : ℕ} {z_term : ℝ}
    (hr : ∀ j < k, 0 ≤ r j) (hg : ∀ j < k, 0 < g j) (hz : 0 < z_term) :
    nestedLadderImpedance
      (circuitStages (fun j ↦ linearImpedance (H := H) (r j))
        (fun j ↦ linearImpedance (H := H) (g j)) k)
      (linearImpedance z_term) =
      linearImpedance (ladderSecantGain ((List.range k).map (fun j ↦ (r j, g j))) z_term) := by
  induction k generalizing z_term with
  | zero => rfl
  | succ k ih =>
    rw [circuitStages_succ, nestedLadderImpedance_append, List.range_succ, List.map_append,
      ladderSecantGain_def, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      nestedLadderImpedance_cons, nestedLadderImpedance_nil]
    rw [seriesParallelStep_linearImpedance (hg k (Nat.lt_succ_self k)) hz]
    exact ih (fun j hj ↦ hr j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hg j (Nat.lt_succ_of_lt hj))
      (seriesParallelSecantGain_pos (hr k (Nat.lt_succ_self k)) (hg k (Nat.lt_succ_self k)) hz)

/-- Closed-form evaluation of a depth-`n` linear series/parallel ladder to `linearImpedance`. -/
theorem modifiedTruncatedCircuitImpedance_linearImpedance_eq {r g : ℕ → ℝ} {n : ℕ} {z_term : ℝ}
    (hr : ∀ j < n, 0 ≤ r j) (hg : ∀ j < n - 1, 0 < g j) (hz : 0 < z_term) :
    modifiedTruncatedCircuitImpedance
      (fun j ↦ linearImpedance (H := H) (r j)) (fun j ↦ linearImpedance (H := H) (g j))
      n (linearImpedance z_term) = linearImpedance (circuitSecantGain r g n z_term) := by
  rcases n with _ | k
  · rfl
  · rw [modifiedTruncatedCircuitImpedance_succ, circuitSecantGain_succ, opAdd_linearImpedance]
    exact nestedLadderImpedance_linearImpedance_range
      (fun j hj ↦ hr j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hg j (by simpa using hj))
      (add_pos_of_nonneg_of_pos (hr k (Nat.lt_succ_self k)) hz)
/-- Exact continued-fraction evaluation of `circuitImpedance` for positive linear one-ports. -/
theorem circuitImpedance_linearImpedance_eq {r g : ℕ → ℝ} {n : ℕ}
    (hr : ∀ j ≤ n, 0 < r j) (hg : ∀ j < n - 1, 0 < g j) : circuitImpedance
      (fun j ↦ linearImpedance (H := H) (r j)) (fun j ↦ linearImpedance (H := H) (g j)) n =
      linearImpedance (circuitSecantGain r g n (r n)) :=
  modifiedTruncatedCircuitImpedance_linearImpedance_eq
    (fun j hj ↦ (hr j (Nat.le_of_lt hj)).le) hg (hr n le_rfl)
end LinearImpedanceAlgebra

section LinearImpedancePositivity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Every linear one-port `linearImpedance r` satisfies the Hilbert-space sector bound $[r, r]$. -/
theorem satisfiesHilbertSectorBound_linearImpedance (r : ℝ) :
    SatisfiesHilbertSectorBound r r (linearImpedance (H := H) r) := by
  intro u₁ u₂ y₁ y₂ hy₁ hy₂; rw [mem_linearImpedance_iff] at hy₁ hy₂; subst hy₁; subst hy₂
  rw [← smul_sub, sub_self, inner_zero_left]
/-- For any $r \in \mathbb{R}$, `linearImpedance r` is $r$-input strictly incrementally positive. -/
theorem isInputStrictlyIncrementallyPositive_linearImpedance (r : ℝ) :
    IsInputStrictlyIncrementallyPositive r (linearImpedance (H := H) r) :=
  (satisfiesHilbertSectorBound_linearImpedance r).isInputStrictlyIncrementallyPositive le_rfl
/-- For $r \ge 0$, `linearImpedance r` is $1/r$-output strictly incrementally positive. -/
theorem isOutputStrictlyIncrementallyPositive_linearImpedance {r : ℝ} (hr : 0 ≤ r) :
    IsOutputStrictlyIncrementallyPositive r (linearImpedance (H := H) r) :=
  (satisfiesHilbertSectorBound_linearImpedance r).isOutputStrictlyIncrementallyPositive hr le_rfl
/-- For $r > 0$, `linearImpedance r` is both input-strictly and output-strictly positive. -/
theorem isStrictlyPositive_linearImpedance {r : ℝ} (hr : 0 < r) :
    IsStrictlyInputPositive (linearImpedance (H := H) r) ∧
      IsStrictlyOutputPositive (linearImpedance (H := H) r) :=
  ⟨⟨r, hr, isInputStrictlyIncrementallyPositive_linearImpedance r⟩,
    ⟨r, hr, isOutputStrictlyIncrementallyPositive_linearImpedance hr.le⟩⟩
/-- Non-vacuity and sharpness witness for depth-`n` series/parallel circuits on `L2Signal`. -/
theorem exists_nondegenerate_strictlyPositive_circuit_l2Signal (n : ℕ) :
    ∃ (R G : ℕ → L2Signal → Set L2Signal) (v : L2Signal),
      (∀ j ≤ n, IsStrictlyOutputPositive (R j)) ∧ (∀ j < n - 1, IsStrictlyInputPositive (G j)) ∧
      IsStrictlyOutputPositive (circuitImpedance R G n) ∧
      IsStrictlyInputPositive (circuitAdmittance R G n) ∧
      MonotoneOperator.effectiveDomain (circuitImpedance R G n) = Set.univ ∧
      (0 : L2Signal) ∈ circuitImpedance R G n 0 ∧
      v ∈ circuitImpedance R G n unitPulseL2Signal ∧ v ≠ 0 := by
  let r : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
  let R : ℕ → L2Signal → Set L2Signal := fun j ↦ linearImpedance (r j)
  have hr_pos : ∀ j : ℕ, 0 < r j := fun j ↦ by dsimp [r]; positivity
  have hR_out : ∀ j ≤ n, IsStrictlyOutputPositive (R j) :=
    fun j _ ↦ (isStrictlyPositive_linearImpedance (hr_pos j)).2
  have hG_in : ∀ j < n - 1, IsStrictlyInputPositive (R j) :=
    fun j _ ↦ (isStrictlyPositive_linearImpedance (hr_pos j)).1
  have hgain_pos : 0 < circuitSecantGain r r n (r n) :=
    (isOutputStrictlyIncrementallyPositive_circuitImpedance (H := L2Signal) (R := R) (G := R)
      (fun j _ ↦ hr_pos j)
      (fun j _ ↦ isOutputStrictlyIncrementallyPositive_linearImpedance (hr_pos j).le)
      (fun j _ ↦ hr_pos j)
      (fun j _ ↦ isInputStrictlyIncrementallyPositive_linearImpedance (r j))).1
  have heq : circuitImpedance R R n = linearImpedance (circuitSecantGain r r n (r n)) :=
    circuitImpedance_linearImpedance_eq (fun j _ ↦ hr_pos j) (fun j _ ↦ hr_pos j)
  refine ⟨R, R, circuitSecantGain r r n (r n) • unitPulseL2Signal, hR_out, hG_in,
    isStrictlyOutputPositive_circuitImpedance hR_out hG_in,
    isStrictlyInputPositive_circuitAdmittance hR_out hG_in,
    by rw [heq, linearImpedance_def, MonotoneOperator.effectiveDomain_ofFun],
    by rw [heq, mem_linearImpedance_iff, smul_zero], by rw [heq, mem_linearImpedance_iff],
    smul_ne_zero hgain_pos.ne' unitPulseL2Signal_ne_zero⟩
end LinearImpedancePositivity

/-! ### Complex Transfer-Function Continued Fraction for LTI Circuits (Section III-B) -/

section ComplexTransferFunctions
/-- Linear complex impedance operator $w \mapsto \{z \cdot w\}$ on $\mathbb{C}$. -/
def complexImpedance (z : ℂ) : ℂ → Set ℂ := MonotoneOperator.ofFun (fun w ↦ z * w)
/-- Definitional expansion of `complexImpedance`. -/
theorem complexImpedance_def (z : ℂ) :
    complexImpedance z = MonotoneOperator.ofFun (fun w ↦ z * w) := rfl
/-- Membership characterization for `complexImpedance z`. -/
@[simp, grind =] theorem mem_complexImpedance_iff {z w y : ℂ} :
    y ∈ complexImpedance z w ↔ y = z * w := Iff.rfl
/-- Pointwise addition of two complex impedance operators adds their complex values. -/
@[simp] theorem opAdd_complexImpedance (z₁ z₂ : ℂ) :
    MonotoneOperator.opAdd (complexImpedance z₁) (complexImpedance z₂) =
      complexImpedance (z₁ + z₂) := by
  funext w; ext y
  simp only [MonotoneOperator.mem_opAdd_iff, mem_complexImpedance_iff]
  exact ⟨fun ⟨_, hu, _, hv, hy⟩ ↦ by rw [← hy, hu, hv, add_mul],
    fun hy ↦ ⟨z₁ * w, rfl, z₂ * w, rfl, by rw [hy, add_mul]⟩⟩
/-- Relational inverse of a nonzero complex impedance operator inverts its complex value. -/
theorem opInv_complexImpedance {z : ℂ} (hz : z ≠ 0) :
    MonotoneOperator.opInv (complexImpedance z) = complexImpedance z⁻¹ :=
  opInv_ofFun_eq_ofFun_inv (inv_mul_cancel_left₀ hz) (mul_inv_cancel_left₀ hz)
/-- Single-stage complex transfer function $R + (G + Z^{-1})^{-1}$. -/
noncomputable def seriesParallelComplexTransfer (r g z : ℂ) : ℂ := r + (g + z⁻¹)⁻¹
/-- Definitional expansion of `seriesParallelComplexTransfer`. -/
theorem seriesParallelComplexTransfer_def (r g z : ℂ) :
    seriesParallelComplexTransfer r g z = r + (g + z⁻¹)⁻¹ := rfl
/-- List-indexed complex continued-fraction transfer function for a nested series/parallel
ladder. -/
noncomputable def ladderComplexTransfer (stages : List (ℂ × ℂ)) (z_term : ℂ) : ℂ :=
  stages.foldr (fun s z ↦ seriesParallelComplexTransfer s.1 s.2 z) z_term
/-- Definitional expansion of `ladderComplexTransfer`. -/
theorem ladderComplexTransfer_def (stages : List (ℂ × ℂ)) (z_term : ℂ) :
    ladderComplexTransfer stages z_term =
      stages.foldr (fun s z ↦ seriesParallelComplexTransfer s.1 s.2 z) z_term := rfl
@[simp] theorem ladderComplexTransfer_nil (z_term : ℂ) :
    ladderComplexTransfer [] z_term = z_term := rfl
@[simp] theorem ladderComplexTransfer_cons (s : ℂ × ℂ) (stages : List (ℂ × ℂ)) (z_term : ℂ) :
    ladderComplexTransfer (s :: stages) z_term =
      seriesParallelComplexTransfer s.1 s.2 (ladderComplexTransfer stages z_term) := rfl
/-- Sequence-indexed complex transfer function for the depth-`n` Figure 3 circuit. -/
noncomputable def circuitComplexTransfer (r g : ℕ → ℂ) : ℕ → ℂ → ℂ
  | 0, z_term => z_term
  | k + 1, z_term =>
      ladderComplexTransfer ((List.range k).map (fun j ↦ (r j, g j))) (r k + z_term)
@[simp] theorem circuitComplexTransfer_zero (r g : ℕ → ℂ) (z_term : ℂ) :
    circuitComplexTransfer r g 0 z_term = z_term := rfl
@[simp] theorem circuitComplexTransfer_succ (r g : ℕ → ℂ) (k : ℕ) (z_term : ℂ) :
    circuitComplexTransfer r g (k + 1) z_term =
      ladderComplexTransfer ((List.range k).map (fun j ↦ (r j, g j))) (r k + z_term) := rfl
/-- Single series/parallel stage of nonzero complex impedances evaluates to
`complexImpedance (seriesParallelComplexTransfer r g z)`. -/
theorem seriesParallelStep_complexImpedance {r g z : ℂ} (hg : g + z⁻¹ ≠ 0) (hz : z ≠ 0) :
    seriesParallelStep (complexImpedance r) (complexImpedance g) (complexImpedance z) =
      complexImpedance (seriesParallelComplexTransfer r g z) := by
  rw [seriesParallelStep_def, opInv_complexImpedance hz, opAdd_complexImpedance,
    opInv_complexImpedance hg, opAdd_complexImpedance, seriesParallelComplexTransfer_def]
private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
private lemma inv_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z⁻¹).re := by
  rw [Complex.inv_re]; exact div_pos hz (Complex.normSq_pos.mpr (ne_zero_of_re_pos hz))
private lemma nestedLadderImpedance_complexImpedance_range {r g : ℕ → ℂ} {k : ℕ}
    {z_term : ℂ} (hr : ∀ j < k, 0 ≤ (r j).re) (hg : ∀ j < k, 0 < (g j).re)
    (hz : 0 < z_term.re) :
    nestedLadderImpedance
      (circuitStages (fun j ↦ complexImpedance (r j))
        (fun j ↦ complexImpedance (g j)) k)
      (complexImpedance z_term) =
      complexImpedance
        (ladderComplexTransfer ((List.range k).map (fun j ↦ (r j, g j))) z_term) := by
  induction k generalizing z_term with
  | zero => rfl
  | succ k ih =>
    rw [circuitStages_succ, nestedLadderImpedance_append, List.range_succ, List.map_append,
      ladderComplexTransfer_def, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      nestedLadderImpedance_cons, nestedLadderImpedance_nil]
    have hk_lt : k < k + 1 := Nat.lt_succ_self k
    have hgz_re : 0 < (g k + z_term⁻¹).re := by
      rw [Complex.add_re]; exact add_pos (hg k hk_lt) (inv_re_pos hz)
    have hstep_re : 0 < (seriesParallelComplexTransfer (r k) (g k) z_term).re := by
      rw [seriesParallelComplexTransfer_def, Complex.add_re]
      exact add_pos_of_nonneg_of_pos (hr k hk_lt) (inv_re_pos hgz_re)
    rw [seriesParallelStep_complexImpedance (ne_zero_of_re_pos hgz_re) (ne_zero_of_re_pos hz)]
    exact ih (fun j hj ↦ hr j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hg j (Nat.lt_succ_of_lt hj)) hstep_re
/-- Closed-form evaluation of a depth-`n` complex series/parallel ladder to `complexImpedance`. -/
theorem modifiedTruncatedCircuitImpedance_complexImpedance_eq {r g : ℕ → ℂ} {n : ℕ}
    {z_term : ℂ} (hr : ∀ j < n, 0 ≤ (r j).re) (hg : ∀ j < n - 1, 0 < (g j).re)
    (hz : 0 < z_term.re) :
    modifiedTruncatedCircuitImpedance
      (fun j ↦ complexImpedance (r j)) (fun j ↦ complexImpedance (g j))
      n (complexImpedance z_term) =
      complexImpedance (circuitComplexTransfer r g n z_term) := by
  rcases n with _ | k
  · rfl
  · rw [modifiedTruncatedCircuitImpedance_succ, circuitComplexTransfer_succ,
      opAdd_complexImpedance]
    have hsum_re : 0 < (r k + z_term).re := by
      rw [Complex.add_re]; exact add_pos_of_nonneg_of_pos (hr k (Nat.lt_succ_self k)) hz
    exact nestedLadderImpedance_complexImpedance_range
      (fun j hj ↦ hr j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hg j (by omega)) hsum_re
/-- Exact complex transfer-function continued-fraction evaluation of `circuitImpedance` for
LTI one-ports with positive real parts (`paper.tex:318-322`). -/
theorem circuitImpedance_complexImpedance_eq {r g : ℕ → ℂ} {n : ℕ}
    (hr : ∀ j ≤ n, 0 < (r j).re) (hg : ∀ j < n - 1, 0 < (g j).re) :
    circuitImpedance (fun j ↦ complexImpedance (r j))
      (fun j ↦ complexImpedance (g j)) n =
      complexImpedance (circuitComplexTransfer r g n (r n)) :=
  modifiedTruncatedCircuitImpedance_complexImpedance_eq
    (fun j hj ↦ (hr j (Nat.le_of_lt hj)).le) hg (hr n le_rfl)
end ComplexTransferFunctions

/-! ### Recursive Lattice Circuit and Secant Gain Sequence (Sections II and V) -/

section LatticeCircuitDefs
variable {H : Type*}

/-- Recursive secant gain sequence $\lambda_n$ for the $n$-unit RC/nonlinear-resistor lattice
circuit with resistor sector upper bound $\lambda$, satisfying $\lambda_0 = 1$,
$\lambda_1 = (1 + (\lambda + 1)^{-1})^{-1}$, and
$\lambda_{n+1} = (1 + (\lambda + \lambda_n)^{-1})^{-1}$. -/
noncomputable def latticeSecantGain (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 + (lam + latticeSecantGain lam n)⁻¹)⁻¹
@[simp] theorem latticeSecantGain_zero (lam : ℝ) : latticeSecantGain lam 0 = 1 := rfl
@[simp] theorem latticeSecantGain_succ (lam : ℝ) (n : ℕ) :
    latticeSecantGain lam (n + 1) = (1 + (lam + latticeSecantGain lam n)⁻¹)⁻¹ := rfl
/-- Explicit closed form for $\lambda_1$. -/
theorem latticeSecantGain_one (lam : ℝ) :
    latticeSecantGain lam 1 = 1 / (1 + 1 / (lam + 1)) := by
  simp [one_div]
/-- Recursive division formula for $\lambda_n$ when $n > 1$. -/
theorem latticeSecantGain_of_gt_one (lam : ℝ) {n : ℕ} (hn : 1 < n) :
    latticeSecantGain lam n = 1 / (1 + 1 / (lam + latticeSecantGain lam (n - 1))) := by
  rcases n with _ | n
  · omega
  · simp [one_div]

/-- Single recursive unit $(G_{\mathrm{shunt}} + (R_{\mathrm{ser}} + Z)^{-1})^{-1}$ of the
nonlinear RC lattice circuit. -/
def latticeStep [Add H] (G_shunt R_ser Z : H → Set H) : H → Set H :=
  MonotoneOperator.opInv (MonotoneOperator.opAdd G_shunt
    (MonotoneOperator.opInv (MonotoneOperator.opAdd R_ser Z)))
/-- Definitional expansion of `latticeStep`. -/
theorem latticeStep_def [Add H] (G_shunt R_ser Z : H → Set H) :
    latticeStep G_shunt R_ser Z = MonotoneOperator.opInv (MonotoneOperator.opAdd G_shunt
      (MonotoneOperator.opInv (MonotoneOperator.opAdd R_ser Z))) := rfl
/-- Iterated outer `r`-unit lattice wrapper applying `latticeStep G_RC R` `r` times to `Z_term`. -/
def latticeWrapper [Add H] (G_RC R : H → Set H) : ℕ → (H → Set H) → (H → Set H)
  | 0, Z_term => Z_term
  | k + 1, Z_term => latticeStep G_RC R (latticeWrapper G_RC R k Z_term)
@[simp] theorem latticeWrapper_zero [Add H] (G_RC R Z_term : H → Set H) :
    latticeWrapper G_RC R 0 Z_term = Z_term := rfl
@[simp] theorem latticeWrapper_succ [Add H] (G_RC R : H → Set H) (k : ℕ) (Z_term : H → Set H) :
    latticeWrapper G_RC R (k + 1) Z_term =
      latticeStep G_RC R (latticeWrapper G_RC R k Z_term) := rfl
/-- `latticeWrapper` matches `nestedLadderAdmittance` on `List.replicate k (G_RC, R)`. -/
theorem latticeWrapper_eq_nestedLadderAdmittance [Add H] (G_RC R : H → Set H) (k : ℕ)
    (Z_term : H → Set H) :
    latticeWrapper G_RC R k Z_term =
      nestedLadderAdmittance (List.replicate k (G_RC, R)) Z_term := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [latticeWrapper_succ, ih, List.replicate_succ, nestedLadderAdmittance_cons]; rfl

/-- Stage-indexed $n$-unit lattice circuit current-to-voltage relation, starting from terminal
impedance $(G_{\mathrm{stage}}(0))^{-1}$ and applying `latticeStep (G_stage (k + 1)) R` at each
stage. -/
def generalLatticeImpedance [Add H] (G_stage : ℕ → H → Set H) (R : H → Set H) :
    ℕ → H → Set H
  | 0 => MonotoneOperator.opInv (G_stage 0)
  | n + 1 => latticeStep (G_stage (n + 1)) R (generalLatticeImpedance G_stage R n)
@[simp] theorem generalLatticeImpedance_zero [Add H] (G_stage : ℕ → H → Set H) (R : H → Set H) :
    generalLatticeImpedance G_stage R 0 = MonotoneOperator.opInv (G_stage 0) := rfl
@[simp] theorem generalLatticeImpedance_succ [Add H] (G_stage : ℕ → H → Set H) (R : H → Set H)
    (n : ℕ) :
    generalLatticeImpedance G_stage R (n + 1) =
      latticeStep (G_stage (n + 1)) R (generalLatticeImpedance G_stage R n) := rfl

private lemma generalLatticeImpedance_congr [Add H] {G₁ G₂ : ℕ → H → Set H} {R : H → Set H} :
    ∀ {m : ℕ}, (∀ k ≤ m, G₁ k = G₂ k) →
      generalLatticeImpedance G₁ R m = generalLatticeImpedance G₂ R m
  | 0, h => by simp [h 0 le_rfl]
  | m + 1, h => by
    rw [generalLatticeImpedance_succ, generalLatticeImpedance_succ, h (m + 1) le_rfl,
      generalLatticeImpedance_congr (fun k hk ↦ h k (Nat.le_succ_of_le hk))]

private lemma generalLatticeImpedance_add_eq_wrapper [Add H] (G_stage : ℕ → H → Set H)
    (G_RC R : H → Set H) (m : ℕ) : ∀ k : ℕ, (∀ j < k, G_stage (m + j + 1) = G_RC) →
      generalLatticeImpedance G_stage R (m + k) =
        latticeWrapper G_RC R k (generalLatticeImpedance G_stage R m)
  | 0, _ => rfl
  | k + 1, h => by
    rw [← Nat.add_assoc, generalLatticeImpedance_succ, h k (Nat.lt_succ_self k),
      latticeWrapper_succ, generalLatticeImpedance_add_eq_wrapper G_stage G_RC R m k
        (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))]

/-- Current-to-voltage relation $C_n$ of the $n$-unit nonlinear RC lattice circuit with repeated
shunt admittance `G_RC` and series nonlinear resistor `R`. -/
def latticeImpedance [Add H] (G_RC R : H → Set H) (n : ℕ) : H → Set H :=
  generalLatticeImpedance (fun _ ↦ G_RC) R n
/-- Definitional expansion of `latticeImpedance`. -/
theorem latticeImpedance_def [Add H] (G_RC R : H → Set H) (n : ℕ) :
    latticeImpedance G_RC R n = generalLatticeImpedance (fun _ ↦ G_RC) R n := rfl
@[simp] theorem latticeImpedance_zero [Add H] (G_RC R : H → Set H) :
    latticeImpedance G_RC R 0 = MonotoneOperator.opInv G_RC := rfl
@[simp] theorem latticeImpedance_succ [Add H] (G_RC R : H → Set H) (n : ℕ) :
    latticeImpedance G_RC R (n + 1) = latticeStep G_RC R (latticeImpedance G_RC R n) := rfl

/-- Voltage-to-current relation $C_n^{-1}$ of the $n$-unit nonlinear RC lattice circuit. -/
def latticeAdmittance [Add H] (G_RC R : H → Set H) (n : ℕ) : H → Set H :=
  MonotoneOperator.opInv (latticeImpedance G_RC R n)
/-- Definitional expansion of `latticeAdmittance`. -/
theorem latticeAdmittance_def [Add H] (G_RC R : H → Set H) (n : ℕ) :
    latticeAdmittance G_RC R n = MonotoneOperator.opInv (latticeImpedance G_RC R n) := rfl

/-- Capacitor-removed truncated lattice circuit $\hat{C}$ of total length `n` and retained
capacitor order `r`, where the furthest `n - r` shunt branches (`k < n - r`) have their capacitors
removed (leaving linear conductance `G_lin`) while the stages closest to the port retain `G_RC`. -/
def capacitorTruncatedLatticeImpedance [Add H] (G_RC G_lin R : H → Set H) (n r : ℕ) :
    H → Set H :=
  generalLatticeImpedance (fun k ↦ if k < n - r then G_lin else G_RC) R n
/-- Definitional expansion of `capacitorTruncatedLatticeImpedance`. -/
theorem capacitorTruncatedLatticeImpedance_def [Add H] (G_RC G_lin R : H → Set H) (n r : ℕ) :
    capacitorTruncatedLatticeImpedance G_RC G_lin R n r =
      generalLatticeImpedance (fun k ↦ if k < n - r then G_lin else G_RC) R n := rfl
/-- When $r = n$ (no capacitors removed), `capacitorTruncatedLatticeImpedance` recovers
`latticeImpedance`. -/
@[simp] theorem capacitorTruncatedLatticeImpedance_self [Add H] (G_RC G_lin R : H → Set H)
    (n : ℕ) :
    capacitorTruncatedLatticeImpedance G_RC G_lin R n n = latticeImpedance G_RC R n := by
  rw [capacitorTruncatedLatticeImpedance_def, latticeImpedance_def]
  exact generalLatticeImpedance_congr (fun k _ ↦ by simp)
/-- Voltage-to-current relation $\hat{C}^{-1}$ of the capacitor-removed truncated lattice circuit
of total length `n` and retained capacitor order `r`. -/
def capacitorTruncatedLatticeAdmittance [Add H] (G_RC G_lin R : H → Set H) (n r : ℕ) :
    H → Set H :=
  MonotoneOperator.opInv (capacitorTruncatedLatticeImpedance G_RC G_lin R n r)
/-- Definitional expansion of `capacitorTruncatedLatticeAdmittance`. -/
theorem capacitorTruncatedLatticeAdmittance_def [Add H] (G_RC G_lin R : H → Set H) (n r : ℕ) :
    capacitorTruncatedLatticeAdmittance G_RC G_lin R n r =
      MonotoneOperator.opInv (capacitorTruncatedLatticeImpedance G_RC G_lin R n r) := rfl
/-- When $r = n$ (no capacitors removed), `capacitorTruncatedLatticeAdmittance` recovers
`latticeAdmittance`. -/
@[simp] theorem capacitorTruncatedLatticeAdmittance_self [Add H] (G_RC G_lin R : H → Set H)
    (n : ℕ) :
    capacitorTruncatedLatticeAdmittance G_RC G_lin R n n = latticeAdmittance G_RC R n := by
  rw [capacitorTruncatedLatticeAdmittance_def, capacitorTruncatedLatticeImpedance_self,
    latticeAdmittance_def]
/-- Recursive step for the $v$-$i$ lattice admittance $C_{m+1}^{-1} = G_{RC} + (R + C_m)^{-1}$. -/
theorem latticeAdmittance_succ [Add H] (G_RC R : H → Set H) (m : ℕ) :
    latticeAdmittance G_RC R (m + 1) =
      MonotoneOperator.opAdd G_RC (MonotoneOperator.opInv (MonotoneOperator.opAdd R
        (latticeImpedance G_RC R m))) := by
  rw [latticeAdmittance_def, latticeImpedance_succ, latticeStep_def, MonotoneOperator.opInv_opInv]
/-- Recursive step for the capacitor-removed truncated $v$-$i$ lattice admittance at order
`m + 1`: since the port stage `m + 1` always satisfies `¬ (m + 1 < (m + 1) - r)`, its outer
shunt admittance is `G_RC`. -/
theorem capacitorTruncatedLatticeAdmittance_succ_eq_opAdd [Add H] (G_RC G_lin R : H → Set H)
    (m r : ℕ) :
    capacitorTruncatedLatticeAdmittance G_RC G_lin R (m + 1) r =
      MonotoneOperator.opAdd G_RC (MonotoneOperator.opInv (MonotoneOperator.opAdd R
        (generalLatticeImpedance (fun k ↦ if k < (m + 1) - r then G_lin else G_RC) R m))) := by
  rw [capacitorTruncatedLatticeAdmittance_def, capacitorTruncatedLatticeImpedance_def,
    generalLatticeImpedance_succ, latticeStep_def, MonotoneOperator.opInv_opInv]
  have hnot : ¬ (m + 1 < (m + 1) - r) := by omega
  simp [hnot]
/-- Lumped resistive-tail characterization: for `r < n`, removing the furthest `n - r` capacitors
resolves the resistive tail into a single lumped nonlinear resistor
$\hat{R} = R + \mathrm{latticeImpedance}\ G_{\mathrm{lin}}\ R\ (n - r - 1)$ in parallel with the
innermost retained $G_{RC}$ stage, wrapped by the `r` outer RC stages. -/
theorem capacitorTruncatedLatticeImpedance_eq_lumped [Add H] (G_RC G_lin R : H → Set H)
    {n r : ℕ} (hrn : r < n) :
    capacitorTruncatedLatticeImpedance G_RC G_lin R n r =
      latticeWrapper G_RC R r
        (latticeStep G_RC R (latticeImpedance G_lin R (n - r - 1))) := by
  let G_stage : ℕ → H → Set H := fun k ↦ if k < n - r then G_lin else G_RC
  have hm_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
  have hm_add : (n - r) + r = n := Nat.sub_add_cancel hrn.le
  have hwrap : generalLatticeImpedance G_stage R ((n - r) + r) =
      latticeWrapper G_RC R r (generalLatticeImpedance G_stage R (n - r)) :=
    generalLatticeImpedance_add_eq_wrapper G_stage G_RC R (n - r) r
      (fun j _ ↦ by dsimp [G_stage]; simp [show ¬ ((n - r) + j + 1 < n - r) by omega])
  have htail_pred : generalLatticeImpedance G_stage R (n - r - 1) =
      latticeImpedance G_lin R (n - r - 1) := by
    rw [latticeImpedance_def]
    exact generalLatticeImpedance_congr (fun k hk ↦ by
      dsimp [G_stage]; simp [show k < n - r by omega])
  have hstage_m : generalLatticeImpedance G_stage R (n - r) =
      latticeStep G_RC R (latticeImpedance G_lin R (n - r - 1)) := by
    conv_lhs => rw [show n - r = (n - r - 1) + 1 by omega]
    rw [generalLatticeImpedance_succ, htail_pred]
    have hfalse : ¬ ((n - r - 1) + 1 < n - r) := by omega
    simp [G_stage, hfalse]
  rw [capacitorTruncatedLatticeImpedance_def]
  change generalLatticeImpedance G_stage R n = _
  conv_lhs => rw [← hm_add, hwrap, hstage_m]
/-- Lumped resistive-tail characterization for the $v$-$i$ truncated lattice admittance when
`r < n`. -/
theorem capacitorTruncatedLatticeAdmittance_eq_opInv_lumped [Add H] (G_RC G_lin R : H → Set H)
    {n r : ℕ} (hrn : r < n) :
    capacitorTruncatedLatticeAdmittance G_RC G_lin R n r =
      MonotoneOperator.opInv (latticeWrapper G_RC R r
        (latticeStep G_RC R (latticeImpedance G_lin R (n - r - 1)))) := by
  rw [capacitorTruncatedLatticeAdmittance_def]
  exact congrArg MonotoneOperator.opInv
    (capacitorTruncatedLatticeImpedance_eq_lumped G_RC G_lin R hrn)

private lemma replicate_append_singleton {α : Type*} (x : α) :
    ∀ k : ℕ, List.replicate k x ++ [x] = x :: List.replicate k x
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, List.cons_append, replicate_append_singleton x k]
private lemma circuitStages_lattice (R₁ : ℕ → H → Set H) (G_RC R : H → Set H) :
    ∀ k : ℕ, (∀ j < k, R₁ (j + 1) = R) →
      circuitStages R₁ (fun _ ↦ G_RC) (k + 1) = (R₁ 0, G_RC) :: List.replicate k (R, G_RC)
  | 0, _ => by rw [circuitStages_succ, circuitStages_zero]; rfl
  | k + 1, h => by
    rw [circuitStages_succ, circuitStages_lattice R₁ G_RC R k
      (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k),
      List.cons_append, replicate_append_singleton, ← List.replicate_succ]
private lemma opAdd_latticeImpedance_eq_nestedLadder [Add H] (G_RC R : H → Set H) :
    ∀ k : ℕ, MonotoneOperator.opAdd R (latticeImpedance G_RC R k) =
      nestedLadderImpedance (List.replicate k (R, G_RC))
        (MonotoneOperator.opAdd R (MonotoneOperator.opInv G_RC))
  | 0 => rfl
  | k + 1 => by
    rw [latticeImpedance_succ, latticeStep_def, List.replicate_succ, nestedLadderImpedance_cons,
      seriesParallelStep_def, ← opAdd_latticeImpedance_eq_nestedLadder G_RC R k]
private lemma nestedLadderImpedance_cons_pair [Add H] (R G : H → Set H)
    (stages : List ((H → Set H) × (H → Set H))) (Z_term : H → Set H) :
    nestedLadderImpedance ((R, G) :: stages) Z_term =
      seriesParallelStep R G (nestedLadderImpedance stages Z_term) := rfl
/-- Embedding of the $n$-unit nonlinear RC lattice circuit of Figure 1 (`latticeImpedance`,
) into the depth-`(n + 1)` series/parallel circuit of Figure 3
(`circuitImpedance`, ) by setting the port series
impedance $R_0$ to the short-circuit relation `zeroRelation H` (`paper.tex:299-302`). -/
theorem latticeImpedance_eq_circuitImpedance [AddZeroClass H] (G_RC R : H → Set H) (n : ℕ) :
    latticeImpedance G_RC R n =
      circuitImpedance
        (fun j ↦ if j = 0 then zeroRelation H
          else if j = n + 1 then MonotoneOperator.opInv G_RC else R)
        (fun _ ↦ G_RC) (n + 1) := by
  let R_seq : ℕ → H → Set H :=
    fun j ↦ if j = 0 then zeroRelation H
      else if j = n + 1 then MonotoneOperator.opInv G_RC else R
  rcases n with _ | k
  · change latticeImpedance G_RC R 0 = circuitImpedance R_seq (fun _ ↦ G_RC) 1
    rw [latticeImpedance_zero, circuitImpedance_one]
    have h0 : R_seq 0 = zeroRelation H := rfl
    have h1 : R_seq 1 = MonotoneOperator.opInv G_RC := rfl
    rw [h0, h1, zeroRelation_opAdd]
  · change latticeImpedance G_RC R (k + 1) = circuitImpedance R_seq (fun _ ↦ G_RC) (k + 2)
    rw [circuitImpedance_succ,
      circuitStages_lattice R_seq G_RC R k (fun j hj ↦ by
        dsimp [R_seq]; split_ifs <;> first | rfl | omega),
      nestedLadderImpedance_cons_pair]
    have h0 : R_seq 0 = zeroRelation H := rfl
    have hk1 : R_seq (k + 1) = R := by dsimp [R_seq]; split_ifs <;> first | rfl | omega
    have hk2 : R_seq (k + 2) = MonotoneOperator.opInv G_RC := by
      dsimp [R_seq]; split_ifs <;> first | rfl | omega
    rw [h0, hk1, hk2, seriesParallelStep_zeroRelation_left,
      ← opAdd_latticeImpedance_eq_nestedLadder G_RC R k, ← latticeStep_def, ← latticeImpedance_succ]
end LatticeCircuitDefs
end Papers.arxiv_2204_01434
