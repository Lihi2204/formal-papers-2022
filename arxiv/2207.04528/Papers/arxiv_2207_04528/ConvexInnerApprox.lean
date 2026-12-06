module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Nazir and Mads Almassalkhi,
   "Market mechanism to enable grid-aware dispatch of Aggregators in radial distribution networks",
   arXiv:2207.04528 (v1, 2022-07-10), https://arxiv.org/abs/2207.04528.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04528.RadialNetwork
public import Papers.arxiv_2207_04528.CurrentBounds

import PaperLib.Topology.FixedPoint.TychonoffBox

/-!
# Convex Inner Approximation (CIA) of the DistFlow Equations

Formalization of the network-level Convex Inner Approximation (CIA) proxy bounds
`(eq:CIA_bounds)` (`(eq:P_relation_1)`–`(eq:V_relation_2)`), exact *DistFlow* state enclosure,
full CIA constraint sets `IsCIAFeasible` and `IsCIASoundFeasible`, convexity proofs
(`convex_isCIAFeasible`, `convex_isCIASoundFeasible`), nominal-operating-point admissibility,
branch-current interval soundness, Brouwer fixed-point existence of exact nonlinear *DistFlow*
solutions, and hyper-rectangle active-power admissibility from Section III of Nazir and Almassalkhi
(`arXiv:2207.04528v1`, `bare_conf.tex`).

## Main declarations

- `Papers.arxiv_2207_04528.RadialNetwork.ciaUpperP`, `ciaLowerP`, `ciaUpperQ`, `ciaLowerQ`,
  `ciaUpperV`, `ciaLowerV`: Proxy upper/lower bounds `(eq:P_relation_1)`–`(eq:V_relation_2)`.
- `Papers.arxiv_2207_04528.RadialNetwork.cia_encloses_distFlow`, `cia_bounds_ordered`:
  Sound enclosure of any *DistFlow* solution `(v, P, Q)` whenever `lLb ≤ l ≤ lUb`.
- `Papers.arxiv_2207_04528.RadialNetwork.IsCIAFeasible`, `IsCIASoundFeasible`,
  `IsCIASoundFeasible.lLb_le_lUb`, `IsCIASoundFeasible.bounds_ordered`: Literal and sound
  network CIA constraint systems `(eq:CIA_bounds)`, `(eq:l_upper)`, `(eq:l_lower)` and their
  automatic interval ordering.
- `Papers.arxiv_2207_04528.RadialNetwork.convex_isCIAFeasible`,
  `Papers.arxiv_2207_04528.RadialNetwork.convex_isCIASoundFeasible`: Convexity (`Convex ℝ`) of
  the CIA feasible sets in `(p, q, lLb, lUb)`.
- `Papers.arxiv_2207_04528.RadialNetwork.nominal_isCIASoundFeasible`: Every exact *DistFlow*
  operating point satisfies `IsCIASoundFeasible` (and `IsCIAFeasible`) at zero deviation.
- `Papers.arxiv_2207_04528.RadialNetwork.IsCIASoundFeasible.branchCurrent_in_interval`,
  `Papers.arxiv_2207_04528.RadialNetwork.IsCIASoundFeasible.exists_distFlowSolution`,
  `Papers.arxiv_2207_04528.RadialNetwork.IsCIASoundFeasible.mem_hyperrectangle`,
  `Papers.arxiv_2207_04528.RadialNetwork.IsCIASoundFeasible.mem_hyperrectangle_distFlow`:
  Sound nonlinear branch-current enclosure on `v⁰ ≤ v`, Brouwer fixed-point existence of exact
  nonlinear *DistFlow* solutions, and hyper-rectangle active-power admissibility from corner points.

## Source correspondence

- `bare_conf.tex` Section III, `(eq:CIA_bounds)` (`(eq:P_relation_1)`–`(eq:V_relation_2)`),
  `(eq:l_upper)`, `(eq:l_lower)`, and line 752: `ciaUpperP`, `ciaLowerP`, `ciaUpperQ`,
  `ciaLowerQ`, `ciaUpperV`, `ciaLowerV`, `cia_encloses_distFlow`, `IsCIAFeasible`,
  `IsCIASoundFeasible`, `convex_isCIAFeasible`, `convex_isCIASoundFeasible`,
  `IsCIASoundFeasible.branchCurrent_in_interval`,
  `IsCIASoundFeasible.exists_distFlowSolution`,
  `IsCIASoundFeasible.mem_hyperrectangle`,
  `IsCIASoundFeasible.mem_hyperrectangle_distFlow`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Item 1) for `IsCIAFeasible` vs `IsCIASoundFeasible` and
the overvoltage Brouwer fixed-point existence bridge.
-/

namespace Papers.arxiv_2207_04528

open scoped Matrix BigOperators

public section

/-! ### Full Network Convex Inner Approximation -/

namespace RadialNetwork

variable {N : ℕ} (net : RadialNetwork N)

/-- Proxy upper bound `P⁺ := C p - D_R l_lb` on branch active power flows. -/
noncomputable def ciaUpperP (p lLb : Fin N → ℝ) : Fin N → ℝ :=
  net.matrixC *ᵥ p - net.matrixDR *ᵥ lLb

/-- Proxy lower bound `P⁻ := C p - D_R l_ub` on branch active power flows. -/
noncomputable def ciaLowerP (p lUb : Fin N → ℝ) : Fin N → ℝ :=
  net.matrixC *ᵥ p - net.matrixDR *ᵥ lUb

/-- Proxy upper bound `Q⁺ := C q - D_{X+} l_lb - D_{X-} l_ub` on branch reactive power flows. -/
noncomputable def ciaUpperQ (q lLb lUb : Fin N → ℝ) : Fin N → ℝ :=
  net.matrixC *ᵥ q - posPartMatrix net.matrixDX *ᵥ lLb - negPartMatrix net.matrixDX *ᵥ lUb

/-- Proxy lower bound `Q⁻ := C q - D_{X+} l_ub - D_{X-} l_lb` on branch reactive power flows. -/
noncomputable def ciaLowerQ (q lLb lUb : Fin N → ℝ) : Fin N → ℝ :=
  net.matrixC *ᵥ q - posPartMatrix net.matrixDX *ᵥ lUb - negPartMatrix net.matrixDX *ᵥ lLb

/-- Proxy upper bound `V⁺ := v₀ 1 + M_p p + M_q q - H_+ l_lb - H_- l_ub` on squared nodal
voltages. -/
noncomputable def ciaUpperV (p q lLb lUb : Fin N → ℝ) : Fin N → ℝ :=
  (fun _ ↦ net.v0) + net.matrixMp *ᵥ p + net.matrixMq *ᵥ q -
    posPartMatrix net.matrixH *ᵥ lLb - negPartMatrix net.matrixH *ᵥ lUb

/-- Proxy lower bound `V⁻ := v₀ 1 + M_p p + M_q q - H_+ l_ub - H_- l_lb` on squared nodal
voltages. -/
noncomputable def ciaLowerV (p q lLb lUb : Fin N → ℝ) : Fin N → ℝ :=
  (fun _ ↦ net.v0) + net.matrixMp *ᵥ p + net.matrixMq *ᵥ q -
    posPartMatrix net.matrixH *ᵥ lUb - negPartMatrix net.matrixH *ᵥ lLb

theorem ciaUpperP_def (p lLb : Fin N → ℝ) :
    net.ciaUpperP p lLb = net.matrixC *ᵥ p - net.matrixDR *ᵥ lLb := by rfl

theorem ciaLowerP_def (p lUb : Fin N → ℝ) :
    net.ciaLowerP p lUb = net.matrixC *ᵥ p - net.matrixDR *ᵥ lUb := by rfl

theorem ciaUpperQ_def (q lLb lUb : Fin N → ℝ) :
    net.ciaUpperQ q lLb lUb =
      net.matrixC *ᵥ q - posPartMatrix net.matrixDX *ᵥ lLb -
        negPartMatrix net.matrixDX *ᵥ lUb := by rfl

theorem ciaLowerQ_def (q lLb lUb : Fin N → ℝ) :
    net.ciaLowerQ q lLb lUb =
      net.matrixC *ᵥ q - posPartMatrix net.matrixDX *ᵥ lUb -
        negPartMatrix net.matrixDX *ᵥ lLb := by rfl

theorem ciaUpperV_def (p q lLb lUb : Fin N → ℝ) :
    net.ciaUpperV p q lLb lUb =
      (fun _ ↦ net.v0) + net.matrixMp *ᵥ p + net.matrixMq *ᵥ q -
        posPartMatrix net.matrixH *ᵥ lLb - negPartMatrix net.matrixH *ᵥ lUb := by rfl

theorem ciaLowerV_def (p q lLb lUb : Fin N → ℝ) :
    net.ciaLowerV p q lLb lUb =
      (fun _ ↦ net.v0) + net.matrixMp *ᵥ p + net.matrixMq *ᵥ q -
        posPartMatrix net.matrixH *ᵥ lUb - negPartMatrix net.matrixH *ᵥ lLb := by rfl

/-- Sound enclosure of any linear *DistFlow* state `(v, P, Q)` by the CIA proxy bounds
`P⁻ ≤ P ≤ P⁺`, `Q⁻ ≤ Q ≤ Q⁺`, and `V⁻ ≤ v ≤ V⁺` whenever `l_lb ≤ l ≤ l_ub`. -/
theorem cia_encloses_distFlow {p q v P Q l lLb lUb : Fin N → ℝ}
    (hlin : net.SatisfiesVoltRel v P Q l ∧
      net.SatisfiesRealPowerRel p P l ∧
      net.SatisfiesReacPowerRel q Q l)
    (hlo : ∀ j, lLb j ≤ l j) (hhi : ∀ j, l j ≤ lUb j) :
    (∀ j, net.ciaLowerP p lUb j ≤ P j ∧ P j ≤ net.ciaUpperP p lLb j) ∧
    (∀ j, net.ciaLowerQ q lLb lUb j ≤ Q j ∧ Q j ≤ net.ciaUpperQ q lLb lUb j) ∧
    (∀ j, net.ciaLowerV p q lLb lUb j ≤ v j ∧ v j ≤ net.ciaUpperV p q lLb lUb j) := by
  obtain ⟨hv, hP, hQ⟩ := (net.distFlowLinear_iff_vectorForm p q v P Q l).mp hlin
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hP, ciaLowerP_def, ciaUpperP_def]
    simp only [Pi.sub_apply]
    have hDRlo : (net.matrixDR *ᵥ lLb) j ≤ (net.matrixDR *ᵥ l) j := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlo k) (net.matrixDR_nonneg j k)
    have hDRhi : (net.matrixDR *ᵥ l) j ≤ (net.matrixDR *ᵥ lUb) j := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hhi k) (net.matrixDR_nonneg j k)
    exact ⟨by linarith, by linarith⟩
  · rw [hQ, ciaLowerQ_def, ciaUpperQ_def]
    have hDX := mulVec_le_pos_neg_split net.matrixDX hlo hhi j
    simp only [Pi.sub_apply, Pi.add_apply] at hDX ⊢
    exact ⟨by linarith [hDX.2], by linarith [hDX.1]⟩
  · rw [hv, ciaLowerV_def, ciaUpperV_def]
    have hH := mulVec_le_pos_neg_split net.matrixH hlo hhi j
    simp only [Pi.sub_apply, Pi.add_apply] at hH ⊢
    exact ⟨by linarith [hH.2], by linarith [hH.1]⟩

/-- When `l_lb ≤ l_ub`, the CIA proxy bounds satisfy `P⁻ ≤ P⁺`, `Q⁻ ≤ Q⁺`, and `V⁻ ≤ V⁺`. -/
theorem cia_bounds_ordered {p q lLb lUb : Fin N → ℝ} (hle : ∀ j, lLb j ≤ lUb j) :
    (∀ j, net.ciaLowerP p lUb j ≤ net.ciaUpperP p lLb j) ∧
    (∀ j, net.ciaLowerQ q lLb lUb j ≤ net.ciaUpperQ q lLb lUb j) ∧
    (∀ j, net.ciaLowerV p q lLb lUb j ≤ net.ciaUpperV p q lLb lUb j) := by
  have hP : net.SatisfiesRealPowerRel p (net.matrixC *ᵥ p - net.matrixDR *ᵥ lLb) lLb :=
    (net.satisfiesRealPowerRel_iff_vectorForm _ _ _).mpr rfl
  have hQ : net.SatisfiesReacPowerRel q (net.matrixC *ᵥ q - net.matrixDX *ᵥ lLb) lLb :=
    (net.satisfiesReacPowerRel_iff_vectorForm _ _ _).mpr rfl
  have hv : net.SatisfiesVoltRel
      ((fun _ ↦ net.v0) + net.matrixMp *ᵥ p + net.matrixMq *ᵥ q - net.matrixH *ᵥ lLb)
      (net.matrixC *ᵥ p - net.matrixDR *ᵥ lLb)
      (net.matrixC *ᵥ q - net.matrixDX *ᵥ lLb) lLb :=
    ((net.distFlowLinear_iff_vectorForm p q _ _ _ lLb).mpr ⟨rfl, rfl, rfl⟩).1
  have henc := net.cia_encloses_distFlow ⟨hv, hP, hQ⟩ (fun _ ↦ le_rfl) hle
  exact ⟨fun j ↦ le_trans (henc.1 j).1 (henc.1 j).2,
    fun j ↦ le_trans (henc.2.1 j).1 (henc.2.1 j).2,
    fun j ↦ le_trans (henc.2.2 j).1 (henc.2.2 j).2⟩

/-- Upper deviation vector `δ⁺_{ij}` evaluated at `(P⁺_{ij}, Q⁺_{ij}, V⁺_j)` relative to
`x⁰_{ij}`. -/
noncomputable def ciaDeltaHi (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ)
    (j : Fin N) : Fin 3 → ℝ :=
  (x0 j).delta (net.ciaUpperP p lLb j) (net.ciaUpperQ q lLb lUb j) (net.ciaUpperV p q lLb lUb j)

theorem ciaDeltaHi_def (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ) (j : Fin N) :
    net.ciaDeltaHi x0 p q lLb lUb j =
      (x0 j).delta (net.ciaUpperP p lLb j) (net.ciaUpperQ q lLb lUb j)
        (net.ciaUpperV p q lLb lUb j) := by rfl

/-- Lower deviation vector `δ⁻_{ij}` evaluated at `(P⁻_{ij}, Q⁻_{ij}, V⁻_j)` relative to
`x⁰_{ij}`. -/
noncomputable def ciaDeltaLo (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ)
    (j : Fin N) : Fin 3 → ℝ :=
  (x0 j).delta (net.ciaLowerP p lUb j) (net.ciaLowerQ q lLb lUb j) (net.ciaLowerV p q lLb lUb j)

theorem ciaDeltaLo_def (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ) (j : Fin N) :
    net.ciaDeltaLo x0 p q lLb lUb j =
      (x0 j).delta (net.ciaLowerP p lUb j) (net.ciaLowerQ q lLb lUb j)
        (net.ciaLowerV p q lLb lUb j) := by rfl

/-- One-sided upper-bound right-hand side `l⁰_{ij} + max(2 |J₊ᵀ δ⁺ + J₋ᵀ δ⁻|, ψ_{ij})` for
squared branch current on branch `j`. -/
noncomputable def ciaUpperCurrentRHS (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ)
    (j : Fin N) : ℝ :=
  let δLo := net.ciaDeltaLo x0 p q lLb lUb j
  let δHi := net.ciaDeltaHi x0 p q lLb lUb j
  (x0 j).l0 + max
    (2 * |posPartVec (x0 j).jacobian ⬝ᵥ δHi + negPartVec (x0 j).jacobian ⬝ᵥ δLo|)
    ((x0 j).psi δLo δHi)

/-- Sound symmetric upper-bound right-hand side
`l⁰_{ij} + max(2 max(|J₊ᵀ δ⁺ + J₋ᵀ δ⁻|, |J₊ᵀ δ⁻ + J₋ᵀ δ⁺|), ψ_{ij})` for squared branch current
on branch `j`. -/
noncomputable def ciaSoundUpperCurrentRHS (x0 : Fin N → NominalBranchPoint)
    (p q lLb lUb : Fin N → ℝ) (j : Fin N) : ℝ :=
  let δLo := net.ciaDeltaLo x0 p q lLb lUb j
  let δHi := net.ciaDeltaHi x0 p q lLb lUb j
  (x0 j).l0 + max
    (2 * max |posPartVec (x0 j).jacobian ⬝ᵥ δHi + negPartVec (x0 j).jacobian ⬝ᵥ δLo|
             |posPartVec (x0 j).jacobian ⬝ᵥ δLo + negPartVec (x0 j).jacobian ⬝ᵥ δHi|)
    ((x0 j).psi δLo δHi)

/-- Lower-bound right-hand side `l⁰_{ij} + J₊ᵀ δ⁻ + J₋ᵀ δ⁺` for squared branch current on
branch `j`. -/
noncomputable def ciaLowerCurrentRHS (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ)
    (j : Fin N) : ℝ :=
  let δLo := net.ciaDeltaLo x0 p q lLb lUb j
  let δHi := net.ciaDeltaHi x0 p q lLb lUb j
  (x0 j).l0 + posPartVec (x0 j).jacobian ⬝ᵥ δLo + negPartVec (x0 j).jacobian ⬝ᵥ δHi

theorem ciaUpperCurrentRHS_def (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ)
    (j : Fin N) :
    net.ciaUpperCurrentRHS x0 p q lLb lUb j =
      (x0 j).l0 + max
        (2 * |posPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaHi x0 p q lLb lUb j +
              negPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaLo x0 p q lLb lUb j|)
        ((x0 j).psi (net.ciaDeltaLo x0 p q lLb lUb j) (net.ciaDeltaHi x0 p q lLb lUb j)) := by rfl

theorem ciaSoundUpperCurrentRHS_def (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ)
    (j : Fin N) :
    net.ciaSoundUpperCurrentRHS x0 p q lLb lUb j =
      (x0 j).l0 + max
        (2 * max |posPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaHi x0 p q lLb lUb j +
                  negPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaLo x0 p q lLb lUb j|
                 |posPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaLo x0 p q lLb lUb j +
                  negPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaHi x0 p q lLb lUb j|)
        ((x0 j).psi (net.ciaDeltaLo x0 p q lLb lUb j) (net.ciaDeltaHi x0 p q lLb lUb j)) := by rfl

theorem ciaLowerCurrentRHS_def (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ)
    (j : Fin N) :
    net.ciaLowerCurrentRHS x0 p q lLb lUb j =
      (x0 j).l0 +
        posPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaLo x0 p q lLb lUb j +
        negPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaHi x0 p q lLb lUb j := by rfl

/-- Literal CIA constraint system: for each branch `j`,
`ciaUpperCurrentRHS j ≤ lUb j` and `lLb j = ciaLowerCurrentRHS j`. -/
def IsCIAFeasible (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ) : Prop :=
  ∀ j : Fin N,
    net.ciaUpperCurrentRHS x0 p q lLb lUb j ≤ lUb j ∧
    lLb j = net.ciaLowerCurrentRHS x0 p q lLb lUb j

theorem isCIAFeasible_iff (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ) :
    net.IsCIAFeasible x0 p q lLb lUb ↔
      ∀ j : Fin N,
        net.ciaUpperCurrentRHS x0 p q lLb lUb j ≤ lUb j ∧
        lLb j = net.ciaLowerCurrentRHS x0 p q lLb lUb j := by rfl

/-- Sound symmetric CIA constraint system using `ciaSoundUpperCurrentRHS` for the squared-current
upper bound and `ciaLowerCurrentRHS` for the squared-current lower bound. -/
def IsCIASoundFeasible (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ) : Prop :=
  ∀ j : Fin N,
    net.ciaSoundUpperCurrentRHS x0 p q lLb lUb j ≤ lUb j ∧
    lLb j = net.ciaLowerCurrentRHS x0 p q lLb lUb j

theorem isCIASoundFeasible_iff (x0 : Fin N → NominalBranchPoint) (p q lLb lUb : Fin N → ℝ) :
    net.IsCIASoundFeasible x0 p q lLb lUb ↔
      ∀ j : Fin N,
        net.ciaSoundUpperCurrentRHS x0 p q lLb lUb j ≤ lUb j ∧
        lLb j = net.ciaLowerCurrentRHS x0 p q lLb lUb j := by rfl

/-- Every `IsCIASoundFeasible` tuple is also `IsCIAFeasible`. -/
theorem IsCIASoundFeasible.toIsCIAFeasible {x0 : Fin N → NominalBranchPoint}
    {p q lLb lUb : Fin N → ℝ} (h : net.IsCIASoundFeasible x0 p q lLb lUb) :
    net.IsCIAFeasible x0 p q lLb lUb := by
  intro j
  refine ⟨le_trans ?_ (h j).1, (h j).2⟩
  simp only [ciaUpperCurrentRHS, ciaSoundUpperCurrentRHS]
  refine add_le_add le_rfl (max_le_max ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)

/-- Every `IsCIASoundFeasible` tuple automatically satisfies `l_lb ≤ l_ub` branchwise. -/
theorem IsCIASoundFeasible.lLb_le_lUb {x0 : Fin N → NominalBranchPoint}
    {p q lLb lUb : Fin N → ℝ} (h : net.IsCIASoundFeasible x0 p q lLb lUb) (j : Fin N) :
    lLb j ≤ lUb j := by
  have hlo := (h j).2
  have hhi := (h j).1
  rw [ciaLowerCurrentRHS_def] at hlo
  rw [ciaSoundUpperCurrentRHS_def] at hhi
  set b := posPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaLo x0 p q lLb lUb j +
    negPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaHi x0 p q lLb lUb j
  have hb1 : b ≤ |b| := le_abs_self b
  have hb2 : |b| ≤ 2 * |b| := le_mul_of_one_le_left (abs_nonneg b) (by norm_num)
  have hb3 : 2 * |b| ≤ 2 * max
      |posPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaHi x0 p q lLb lUb j +
        negPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaLo x0 p q lLb lUb j|
      |b| := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hb4 : 2 * max
      |posPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaHi x0 p q lLb lUb j +
        negPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaLo x0 p q lLb lUb j|
      |b| ≤
      max (2 * max
        |posPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaHi x0 p q lLb lUb j +
          negPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaLo x0 p q lLb lUb j|
        |b|)
        ((x0 j).psi (net.ciaDeltaLo x0 p q lLb lUb j) (net.ciaDeltaHi x0 p q lLb lUb j)) :=
    le_max_left _ _
  linarith

/-- Every `IsCIASoundFeasible` tuple automatically orders all CIA proxy intervals:
`P⁻ ≤ P⁺`, `Q⁻ ≤ Q⁺`, and `V⁻ ≤ V⁺`. -/
theorem IsCIASoundFeasible.bounds_ordered {x0 : Fin N → NominalBranchPoint}
    {p q lLb lUb : Fin N → ℝ} (h : net.IsCIASoundFeasible x0 p q lLb lUb) :
    (∀ j, net.ciaLowerP p lUb j ≤ net.ciaUpperP p lLb j) ∧
    (∀ j, net.ciaLowerQ q lLb lUb j ≤ net.ciaUpperQ q lLb lUb j) ∧
    (∀ j, net.ciaLowerV p q lLb lUb j ≤ net.ciaUpperV p q lLb lUb j) :=
  net.cia_bounds_ordered h.lLb_le_lUb

/-! ### Convexity of the CIA Constraint Set -/

/-- Convenience carrier for the CIA decision tuple `(p, q, l_lb, l_ub)`. -/
abbrev CIATuple (N : ℕ) := (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)

private theorem ciaUpperP_combo (a b : ℝ) (p₁ p₂ l₁ l₂ : Fin N → ℝ) :
    net.ciaUpperP (a • p₁ + b • p₂) (a • l₁ + b • l₂) =
      a • net.ciaUpperP p₁ l₁ + b • net.ciaUpperP p₂ l₂ := by
  ext j; simp only [ciaUpperP_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem ciaLowerP_combo (a b : ℝ) (p₁ p₂ l₁ l₂ : Fin N → ℝ) :
    net.ciaLowerP (a • p₁ + b • p₂) (a • l₁ + b • l₂) =
      a • net.ciaLowerP p₁ l₁ + b • net.ciaLowerP p₂ l₂ := by
  ext j; simp only [ciaLowerP_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem ciaUpperQ_combo (a b : ℝ) (q₁ q₂ lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) :
    net.ciaUpperQ (a • q₁ + b • q₂) (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) =
      a • net.ciaUpperQ q₁ lb₁ ub₁ + b • net.ciaUpperQ q₂ lb₂ ub₂ := by
  ext j; simp only [ciaUpperQ_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem ciaLowerQ_combo (a b : ℝ) (q₁ q₂ lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) :
    net.ciaLowerQ (a • q₁ + b • q₂) (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) =
      a • net.ciaLowerQ q₁ lb₁ ub₁ + b • net.ciaLowerQ q₂ lb₂ ub₂ := by
  ext j; simp only [ciaLowerQ_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem ciaUpperV_combo {a b : ℝ} (hab : a + b = 1)
    (p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) :
    net.ciaUpperV (a • p₁ + b • p₂) (a • q₁ + b • q₂) (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) =
      a • net.ciaUpperV p₁ q₁ lb₁ ub₁ + b • net.ciaUpperV p₂ q₂ lb₂ ub₂ := by
  ext j
  simp only [ciaUpperV_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination -net.v0 * hab

private theorem ciaLowerV_combo {a b : ℝ} (hab : a + b = 1)
    (p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) :
    net.ciaLowerV (a • p₁ + b • p₂) (a • q₁ + b • q₂) (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) =
      a • net.ciaLowerV p₁ q₁ lb₁ ub₁ + b • net.ciaLowerV p₂ q₂ lb₂ ub₂ := by
  ext j
  simp only [ciaLowerV_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination -net.v0 * hab

private theorem ciaDeltaHi_combo (x0 : Fin N → NominalBranchPoint) {a b : ℝ} (hab : a + b = 1)
    (p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) (j : Fin N) :
    net.ciaDeltaHi x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
        (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j =
      a • net.ciaDeltaHi x0 p₁ q₁ lb₁ ub₁ j + b • net.ciaDeltaHi x0 p₂ q₂ lb₂ ub₂ j := by
  ext k
  fin_cases k
  · simp only [ciaDeltaHi, Fin.zero_eta, NominalBranchPoint.delta_zero, net.ciaUpperP_combo,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x0 j).P0 * hab
  · simp only [ciaDeltaHi, Fin.mk_one, NominalBranchPoint.delta_one, net.ciaUpperQ_combo,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x0 j).Q0 * hab
  · simp only [ciaDeltaHi, Fin.reduceFinMk, NominalBranchPoint.delta_two, net.ciaUpperV_combo hab,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x0 j).v0 * hab

private theorem ciaDeltaLo_combo (x0 : Fin N → NominalBranchPoint) {a b : ℝ} (hab : a + b = 1)
    (p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) (j : Fin N) :
    net.ciaDeltaLo x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
        (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j =
      a • net.ciaDeltaLo x0 p₁ q₁ lb₁ ub₁ j + b • net.ciaDeltaLo x0 p₂ q₂ lb₂ ub₂ j := by
  ext k
  fin_cases k
  · simp only [ciaDeltaLo, Fin.zero_eta, NominalBranchPoint.delta_zero, net.ciaLowerP_combo,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x0 j).P0 * hab
  · simp only [ciaDeltaLo, Fin.mk_one, NominalBranchPoint.delta_one, net.ciaLowerQ_combo,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x0 j).Q0 * hab
  · simp only [ciaDeltaLo, Fin.reduceFinMk, NominalBranchPoint.delta_two, net.ciaLowerV_combo hab,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x0 j).v0 * hab

private theorem ciaLowerCurrentRHS_combo (x0 : Fin N → NominalBranchPoint)
    {a b : ℝ} (hab : a + b = 1)
    (p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) (j : Fin N) :
    net.ciaLowerCurrentRHS x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
        (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j =
      a * net.ciaLowerCurrentRHS x0 p₁ q₁ lb₁ ub₁ j +
      b * net.ciaLowerCurrentRHS x0 p₂ q₂ lb₂ ub₂ j := by
  simp only [ciaLowerCurrentRHS, net.ciaDeltaLo_combo x0 hab, net.ciaDeltaHi_combo x0 hab,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  linear_combination -(x0 j).l0 * hab

private theorem dot_delta_combo (w₁ w₂ : Fin 3 → ℝ) (x0 : Fin N → NominalBranchPoint)
    {a b : ℝ} (hab : a + b = 1) (p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) (j : Fin N) :
    w₁ ⬝ᵥ net.ciaDeltaHi x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
        (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j +
      w₂ ⬝ᵥ net.ciaDeltaLo x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
        (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j =
      a * (w₁ ⬝ᵥ net.ciaDeltaHi x0 p₁ q₁ lb₁ ub₁ j + w₂ ⬝ᵥ net.ciaDeltaLo x0 p₁ q₁ lb₁ ub₁ j) +
      b * (w₁ ⬝ᵥ net.ciaDeltaHi x0 p₂ q₂ lb₂ ub₂ j + w₂ ⬝ᵥ net.ciaDeltaLo x0 p₂ q₂ lb₂ ub₂ j) := by
  simp only [net.ciaDeltaHi_combo x0 hab, net.ciaDeltaLo_combo x0 hab,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

private theorem abs_dot_delta_combo_le (w₁ w₂ : Fin 3 → ℝ) (x0 : Fin N → NominalBranchPoint)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) (j : Fin N) :
    |w₁ ⬝ᵥ net.ciaDeltaHi x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
        (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j +
      w₂ ⬝ᵥ net.ciaDeltaLo x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
        (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j| ≤
      a * |w₁ ⬝ᵥ net.ciaDeltaHi x0 p₁ q₁ lb₁ ub₁ j + w₂ ⬝ᵥ net.ciaDeltaLo x0 p₁ q₁ lb₁ ub₁ j| +
      b * |w₁ ⬝ᵥ net.ciaDeltaHi x0 p₂ q₂ lb₂ ub₂ j + w₂ ⬝ᵥ net.ciaDeltaLo x0 p₂ q₂ lb₂ ub₂ j| := by
  rw [net.dot_delta_combo w₁ w₂ x0 hab]
  calc |a * _ + b * _| ≤ |a * _| + |b * _| := abs_add_le _ _
    _ = a * |_| + b * |_| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma add_max_le_combo {l0 a b X Y X₁ X₂ Y₁ Y₂ A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hX : X ≤ a * X₁ + b * X₂) (hY : Y ≤ a * Y₁ + b * Y₂)
    (hX1 : X₁ ≤ A) (hX2 : X₂ ≤ B) (hY1 : Y₁ ≤ A) (hY2 : Y₂ ≤ B) :
    l0 + max X Y ≤ a * (l0 + A) + b * (l0 + B) := by
  have hconst : l0 = a * l0 + b * l0 := by linear_combination -l0 * hab
  rw [add_max]
  refine max_le ?_ ?_
  · have := add_le_add (mul_le_mul_of_nonneg_left hX1 ha) (mul_le_mul_of_nonneg_left hX2 hb)
    linarith
  · have := add_le_add (mul_le_mul_of_nonneg_left hY1 ha) (mul_le_mul_of_nonneg_left hY2 hb)
    linarith

private theorem psi_ciaDelta_combo (x0 : Fin N → NominalBranchPoint)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ : Fin N → ℝ) (j : Fin N) :
    (x0 j).psi
        (net.ciaDeltaLo x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
          (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j)
        (net.ciaDeltaHi x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
          (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j) ≤
      a * (x0 j).psi (net.ciaDeltaLo x0 p₁ q₁ lb₁ ub₁ j)
            (net.ciaDeltaHi x0 p₁ q₁ lb₁ ub₁ j) +
      b * (x0 j).psi (net.ciaDeltaLo x0 p₂ q₂ lb₂ ub₂ j)
            (net.ciaDeltaHi x0 p₂ q₂ lb₂ ub₂ j) := by
  rw [net.ciaDeltaLo_combo x0 hab, net.ciaDeltaHi_combo x0 hab]
  exact (x0 j).psi_combo_le ha hb hab _ _ _ _

/-- Direct convex-combination closure for `IsCIAFeasible`. -/
theorem IsCIAFeasible.convex_combo {x0 : Fin N → NominalBranchPoint}
    {p₁ q₁ lb₁ ub₁ p₂ q₂ lb₂ ub₂ : Fin N → ℝ} {a b : ℝ}
    (h₁ : net.IsCIAFeasible x0 p₁ q₁ lb₁ ub₁) (h₂ : net.IsCIAFeasible x0 p₂ q₂ lb₂ ub₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    net.IsCIAFeasible x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
      (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) := by
  intro j
  constructor
  · have habs := net.abs_dot_delta_combo_le (posPartVec (x0 j).jacobian)
      (negPartVec (x0 j).jacobian) x0 ha hb hab p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ j
    have hpsi := net.psi_ciaDelta_combo x0 ha hb hab p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ j
    have hbound :
        net.ciaUpperCurrentRHS x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
          (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j ≤
        a * net.ciaUpperCurrentRHS x0 p₁ q₁ lb₁ ub₁ j +
        b * net.ciaUpperCurrentRHS x0 p₂ q₂ lb₂ ub₂ j :=
      add_max_le_combo ha hb hab (by linarith) hpsi
        (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)
    have hub : a * net.ciaUpperCurrentRHS x0 p₁ q₁ lb₁ ub₁ j +
        b * net.ciaUpperCurrentRHS x0 p₂ q₂ lb₂ ub₂ j ≤ (a • ub₁ + b • ub₂) j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h₁ j).1 ha)
        (mul_le_mul_of_nonneg_left (h₂ j).1 hb)
    exact le_trans hbound hub
  · rw [net.ciaLowerCurrentRHS_combo x0 hab]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [(h₁ j).2, (h₂ j).2]

/-- Convexity of the literal CIA constraint set in `(p, q, l_lb, l_ub)`. -/
theorem convex_isCIAFeasible (x0 : Fin N → NominalBranchPoint) :
    Convex ℝ {t : CIATuple N | net.IsCIAFeasible x0 t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  rintro ⟨p₁, q₁, lb₁, ub₁⟩ h₁ ⟨p₂, q₂, lb₂, ub₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk] at h₁ h₂ ⊢
  exact IsCIAFeasible.convex_combo net h₁ h₂ ha hb hab

/-- Direct convex-combination closure for the sound symmetric CIA constraint set. -/
theorem IsCIASoundFeasible.convex_combo {x0 : Fin N → NominalBranchPoint}
    {p₁ q₁ lb₁ ub₁ p₂ q₂ lb₂ ub₂ : Fin N → ℝ} {a b : ℝ}
    (h₁ : net.IsCIASoundFeasible x0 p₁ q₁ lb₁ ub₁) (h₂ : net.IsCIASoundFeasible x0 p₂ q₂ lb₂ ub₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    net.IsCIASoundFeasible x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
      (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) := by
  intro j
  constructor
  · have habsHi := net.abs_dot_delta_combo_le (posPartVec (x0 j).jacobian)
      (negPartVec (x0 j).jacobian) x0 ha hb hab p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ j
    have habsLo :
        |posPartVec (x0 j).jacobian ⬝ᵥ
            net.ciaDeltaLo x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
              (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j +
          negPartVec (x0 j).jacobian ⬝ᵥ
            net.ciaDeltaHi x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
              (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j| ≤
        a * |posPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaLo x0 p₁ q₁ lb₁ ub₁ j +
             negPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaHi x0 p₁ q₁ lb₁ ub₁ j| +
        b * |posPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaLo x0 p₂ q₂ lb₂ ub₂ j +
             negPartVec (x0 j).jacobian ⬝ᵥ net.ciaDeltaHi x0 p₂ q₂ lb₂ ub₂ j| := by
      simpa only [add_comm] using net.abs_dot_delta_combo_le (negPartVec (x0 j).jacobian)
        (posPartVec (x0 j).jacobian) x0 ha hb hab p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ j
    have hpsi := net.psi_ciaDelta_combo x0 ha hb hab p₁ p₂ q₁ q₂ lb₁ lb₂ ub₁ ub₂ j
    have h2max_aux : ∀ {A B A₁ B₁ A₂ B₂ : ℝ}, A ≤ a * A₁ + b * A₂ → B ≤ a * B₁ + b * B₂ →
        2 * max A B ≤ a * (2 * max A₁ B₁) + b * (2 * max A₂ B₂) := by
      intro A B A₁ B₁ A₂ B₂ hA hB
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      refine max_le ?_ ?_
      · calc 2 * A ≤ 2 * (a * A₁ + b * A₂) := mul_le_mul_of_nonneg_left hA (by norm_num)
          _ = a * (2 * A₁) + b * (2 * A₂) := by ring
          _ ≤ a * (2 * max A₁ B₁) + b * (2 * max A₂ B₂) := by gcongr <;> exact le_max_left _ _
      · calc 2 * B ≤ 2 * (a * B₁ + b * B₂) := mul_le_mul_of_nonneg_left hB (by norm_num)
          _ = a * (2 * B₁) + b * (2 * B₂) := by ring
          _ ≤ a * (2 * max A₁ B₁) + b * (2 * max A₂ B₂) := by gcongr <;> exact le_max_right _ _
    have hbound :
        net.ciaSoundUpperCurrentRHS x0 (a • p₁ + b • p₂) (a • q₁ + b • q₂)
          (a • lb₁ + b • lb₂) (a • ub₁ + b • ub₂) j ≤
        a * net.ciaSoundUpperCurrentRHS x0 p₁ q₁ lb₁ ub₁ j +
        b * net.ciaSoundUpperCurrentRHS x0 p₂ q₂ lb₂ ub₂ j :=
      add_max_le_combo ha hb hab (h2max_aux habsHi habsLo) hpsi
        (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)
    have hub : a * net.ciaSoundUpperCurrentRHS x0 p₁ q₁ lb₁ ub₁ j +
        b * net.ciaSoundUpperCurrentRHS x0 p₂ q₂ lb₂ ub₂ j ≤ (a • ub₁ + b • ub₂) j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h₁ j).1 ha)
        (mul_le_mul_of_nonneg_left (h₂ j).1 hb)
    exact le_trans hbound hub
  · rw [net.ciaLowerCurrentRHS_combo x0 hab]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [(h₁ j).2, (h₂ j).2]

/-- Convexity of the sound symmetric CIA constraint set in `(p, q, l_lb, l_ub)`. -/
theorem convex_isCIASoundFeasible (x0 : Fin N → NominalBranchPoint) :
    Convex ℝ {t : CIATuple N | net.IsCIASoundFeasible x0 t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  rintro ⟨p₁, q₁, lb₁, ub₁⟩ h₁ ⟨p₂, q₂, lb₂, ub₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk] at h₁ h₂ ⊢
  exact IsCIASoundFeasible.convex_combo net h₁ h₂ ha hb hab

/-- At the nominal operating point `x⁰` generated by a *DistFlow* solution
`(p⁰, q⁰, v⁰, P⁰, Q⁰, l⁰)` with `l_lb = l_ub = l⁰`, all deviations vanish (`δ⁺ = δ⁻ = 0`,
`ψ = 0`), so `(p⁰, q⁰, l⁰, l⁰)` is `IsCIASoundFeasible` (and hence `IsCIAFeasible`). -/
theorem nominal_isCIASoundFeasible {p0 q0 v0 P0 Q0 l0 : Fin N → ℝ}
    (hsol : net.IsDistFlowSolution p0 q0 v0 P0 Q0 l0) :
    let x0 : Fin N → NominalBranchPoint :=
      fun j ↦ ⟨P0 j, Q0 j, v0 j,
        ((satisfiesCurrRel_iff v0 P0 Q0 l0).mp
          ((net.isDistFlowSolution_iff p0 q0 v0 P0 Q0 l0).mp hsol).2.2.2 j).1⟩
    net.IsCIASoundFeasible x0 p0 q0 l0 l0 := by
  obtain ⟨hvolt, hreal, hreac, hcurr⟩ :=
    (net.isDistFlowSolution_iff p0 q0 v0 P0 Q0 l0).mp hsol
  rw [satisfiesCurrRel_iff] at hcurr
  intro x0 j
  obtain ⟨hv, hP, hQ⟩ := (net.distFlowLinear_iff_vectorForm p0 q0 v0 P0 Q0 l0).mp
    ⟨hvolt, hreal, hreac⟩
  have hPu : net.ciaUpperP p0 l0 j = P0 j := by rw [hP, ciaUpperP_def]
  have hPl : net.ciaLowerP p0 l0 j = P0 j := by rw [hP, ciaLowerP_def]
  have hQu : net.ciaUpperQ q0 l0 l0 j = Q0 j := by
    rw [hQ, ciaUpperQ_def]
    have h := congrFun (congrArg (· *ᵥ l0) (posPartMatrix_add_negPartMatrix net.matrixDX)) j
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply] at h ⊢; linarith
  have hQl : net.ciaLowerQ q0 l0 l0 j = Q0 j := by
    rw [hQ, ciaLowerQ_def]
    have h := congrFun (congrArg (· *ᵥ l0) (posPartMatrix_add_negPartMatrix net.matrixDX)) j
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply] at h ⊢; linarith
  have hVu : net.ciaUpperV p0 q0 l0 l0 j = v0 j := by
    rw [hv, ciaUpperV_def]
    have h := congrFun (congrArg (· *ᵥ l0) (posPartMatrix_add_negPartMatrix net.matrixH)) j
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply] at h ⊢; linarith
  have hVl : net.ciaLowerV p0 q0 l0 l0 j = v0 j := by
    rw [hv, ciaLowerV_def]
    have h := congrFun (congrArg (· *ᵥ l0) (posPartMatrix_add_negPartMatrix net.matrixH)) j
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply] at h ⊢; linarith
  have hδHi : net.ciaDeltaHi x0 p0 q0 l0 l0 j = 0 := by
    ext k; fin_cases k <;> simp [ciaDeltaHi, x0, hPu, hQu, hVu]
  have hδLo : net.ciaDeltaLo x0 p0 q0 l0 l0 j = 0 := by
    ext k; fin_cases k <;> simp [ciaDeltaLo, x0, hPl, hQl, hVl]
  have hl0eq : (x0 j).l0 = l0 j := by
    rw [NominalBranchPoint.l0_def]; exact (hcurr j).2.symm
  constructor
  · simp only [ciaSoundUpperCurrentRHS, hδHi, hδLo, dotProduct_zero, add_zero, abs_zero,
      max_self, mul_zero, (x0 j).psi_zero, hl0eq, le_refl]
  · simp only [ciaLowerCurrentRHS, hδHi, hδLo, dotProduct_zero, add_zero, hl0eq]

/-! ### Branch-Current Soundness and Hyper-Rectangle Admissibility -/

/-- Under the overvoltage regime `v⁰_j ≤ v_j`, any `IsCIASoundFeasible` tuple encloses the exact
nonlinear squared branch current `l(P_j, Q_j, v_j) = (P_j² + Q_j²) / v_j` inside
`[l_{lb,j}, l_{ub,j}]` for every linear *DistFlow* state `(v, P, Q, l)` with `l_{lb} ≤ l ≤ l_{ub}`.
-/
theorem IsCIASoundFeasible.branchCurrent_in_interval {x0 : Fin N → NominalBranchPoint}
    {p q v P Q l lLb lUb : Fin N → ℝ}
    (hcia : net.IsCIASoundFeasible x0 p q lLb lUb)
    (hlin : net.SatisfiesVoltRel v P Q l ∧
      net.SatisfiesRealPowerRel p P l ∧
      net.SatisfiesReacPowerRel q Q l)
    (hlo : ∀ j, lLb j ≤ l j) (hhi : ∀ j, l j ≤ lUb j)
    (hv0 : ∀ j, (x0 j).v0 ≤ v j) (j : Fin N) :
    lLb j ≤ branchCurrentFn (P j) (Q j) (v j) ∧
    branchCurrentFn (P j) (Q j) (v j) ≤ lUb j := by
  obtain ⟨hP, hQ, hv⟩ := net.cia_encloses_distFlow hlin hlo hhi
  have hδlo : ∀ k, net.ciaDeltaLo x0 p q lLb lUb j k ≤ (x0 j).delta (P j) (Q j) (v j) k := by
    intro k; fin_cases k <;> simp only [ciaDeltaLo_def, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, NominalBranchPoint.delta_zero, NominalBranchPoint.delta_one,
      NominalBranchPoint.delta_two] <;> linarith [(hP j).1, (hQ j).1, (hv j).1]
  have hδhi : ∀ k, (x0 j).delta (P j) (Q j) (v j) k ≤ net.ciaDeltaHi x0 p q lLb lUb j k := by
    intro k; fin_cases k <;> simp only [ciaDeltaHi_def, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, NominalBranchPoint.delta_zero, NominalBranchPoint.delta_one,
      NominalBranchPoint.delta_two] <;> linarith [(hP j).2, (hQ j).2, (hv j).2]
  have hv_pos : 0 < v j := lt_of_lt_of_le (x0 j).v0_pos (hv0 j)
  refine ⟨?_, le_trans ((x0 j).branchCurrentFn_le_soundUpper_of_v0_le (hv0 j) hδlo hδhi) (hcia j).1⟩
  rw [(hcia j).2]
  exact (x0 j).ciaLower_le_branchCurrentFn hv_pos hδlo hδhi

/-- Exact nonlinear *DistFlow* fixed-point existence from `IsCIASoundFeasible`: whenever
`hcia : net.IsCIASoundFeasible x0 p q lLb lUb` and the CIA lower voltage envelope satisfies the
overvoltage condition `(x0 j).v0 ≤ net.ciaLowerV p q lLb lUb j` on every branch `j`, Brouwer's
fixed-point theorem on `[l_lb, l_ub]` yields an exact nonlinear AC *DistFlow* solution
`(v, P, Q, l)` enclosed within all CIA proxy bounds `[P⁻, P⁺]`, `[Q⁻, Q⁺]`, `[V⁻, V⁺]`,
and `[l_lb, l_ub]`. -/
theorem IsCIASoundFeasible.exists_distFlowSolution {x0 : Fin N → NominalBranchPoint}
    {p q lLb lUb : Fin N → ℝ} (hcia : net.IsCIASoundFeasible x0 p q lLb lUb)
    (hv0 : ∀ j : Fin N, (x0 j).v0 ≤ net.ciaLowerV p q lLb lUb j) :
    ∃ v P Q l : Fin N → ℝ,
      net.IsDistFlowSolution p q v P Q l ∧
      (∀ j, lLb j ≤ l j ∧ l j ≤ lUb j) ∧
      (∀ j, net.ciaLowerP p lUb j ≤ P j ∧ P j ≤ net.ciaUpperP p lLb j) ∧
      (∀ j, net.ciaLowerQ q lLb lUb j ≤ Q j ∧ Q j ≤ net.ciaUpperQ q lLb lUb j) ∧
      (∀ j, net.ciaLowerV p q lLb lUb j ≤ v j ∧ v j ≤ net.ciaUpperV p q lLb lUb j) := by
  let vOf : (Fin N → ℝ) → (Fin N → ℝ) :=
    fun l ↦ (fun _ ↦ net.v0) + net.matrixMp *ᵥ p + net.matrixMq *ᵥ q - net.matrixH *ᵥ l
  let POf : (Fin N → ℝ) → (Fin N → ℝ) :=
    fun l ↦ net.matrixC *ᵥ p - net.matrixDR *ᵥ l
  let QOf : (Fin N → ℝ) → (Fin N → ℝ) :=
    fun l ↦ net.matrixC *ᵥ q - net.matrixDX *ᵥ l
  let T : (Fin N → ℝ) → (Fin N → ℝ) :=
    fun l j ↦ branchCurrentFn (POf l j) (QOf l j) (vOf l j)
  have hlin : ∀ l : Fin N → ℝ,
      net.SatisfiesVoltRel (vOf l) (POf l) (QOf l) l ∧
      net.SatisfiesRealPowerRel p (POf l) l ∧
      net.SatisfiesReacPowerRel q (QOf l) l := fun l ↦
    (net.distFlowLinear_iff_vectorForm p q (vOf l) (POf l) (QOf l) l).mpr ⟨rfl, rfl, rfl⟩
  have hbox_v : ∀ l ∈ FixedPoint.coordBox lLb lUb, ∀ j : Fin N, (x0 j).v0 ≤ vOf l j := by
    intro l hl j
    rw [FixedPoint.mem_coordBox_iff_le] at hl
    have henc := net.cia_encloses_distFlow (hlin l) (fun k ↦ (hl k).1) (fun k ↦ (hl k).2)
    exact le_trans (hv0 j) (henc.2.2 j).1
  have hmaps : Set.MapsTo T (FixedPoint.coordBox lLb lUb) (FixedPoint.coordBox lLb lUb) := by
    intro l hl
    have hl_box := FixedPoint.mem_coordBox_iff_le.mp hl
    rw [FixedPoint.mem_coordBox_iff_le]
    intro j
    exact IsCIASoundFeasible.branchCurrent_in_interval net hcia (hlin l)
      (fun k ↦ (hl_box k).1) (fun k ↦ (hl_box k).2) (hbox_v l hl) j
  have hmulVec_cont : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (j : Fin N),
      Continuous fun l : Fin N → ℝ ↦ (M *ᵥ l) j := by
    intro M j
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.univ.induction_on
      (by simpa using (continuous_const : Continuous fun _ : Fin N → ℝ ↦ (0 : ℝ)))
      fun k s hk ih ↦ ?_
    refine (((continuous_const (y := M j k)).mul (continuous_apply k)).add ih).congr fun l ↦ ?_
    simp only [Finset.sum_insert hk, Pi.add_apply, Pi.mul_apply]
  have hcont : ContinuousOn T (FixedPoint.coordBox lLb lUb) := by
    dsimp only [T]
    simp only [branchCurrentFn_def]
    refine continuousOn_pi.mpr fun j ↦ ?_
    have hP_cont : Continuous fun l : Fin N → ℝ ↦ POf l j :=
      continuous_const.sub (hmulVec_cont net.matrixDR j)
    have hQ_cont : Continuous fun l : Fin N → ℝ ↦ QOf l j :=
      continuous_const.sub (hmulVec_cont net.matrixDX j)
    have hv_cont : Continuous fun l : Fin N → ℝ ↦ vOf l j :=
      continuous_const.sub (hmulVec_cont net.matrixH j)
    have hnum : ContinuousOn (fun l : Fin N → ℝ ↦ POf l j ^ 2 + QOf l j ^ 2)
        (FixedPoint.coordBox lLb lUb) :=
      ((hP_cont.pow 2).add (hQ_cont.pow 2)).continuousOn
    refine hnum.div hv_cont.continuousOn fun l hl ↦ ?_
    exact ne_of_gt (lt_of_lt_of_le (x0 j).v0_pos (hbox_v l hl j))
  obtain ⟨l, hl_box, hl_fix⟩ :=
    FixedPoint.exists_fixedPt_coordBox hcia.lLb_le_lUb hcont hmaps
  rw [FixedPoint.mem_coordBox_iff_le] at hl_box
  have henc := net.cia_encloses_distFlow (hlin l) (fun k ↦ (hl_box k).1) (fun k ↦ (hl_box k).2)
  refine ⟨vOf l, POf l, QOf l, l, ?_, hl_box, henc⟩
  rw [net.isDistFlowSolution_iff, satisfiesCurrRel_iff]
  refine ⟨(hlin l).1, (hlin l).2.1, (hlin l).2.2, fun j ↦ ?_⟩
  have hv_pos : 0 < vOf l j :=
    lt_of_lt_of_le (x0 j).v0_pos (le_trans (hv0 j) (henc.2.2 j).1)
  have hj : ((POf l j) ^ 2 + (QOf l j) ^ 2) / vOf l j = l j := by
    simpa only [T, branchCurrentFn_def] using congrFun hl_fix j
  exact ⟨hv_pos, hj.symm⟩

private theorem mem_hyperrectangle_aux {x0 : Fin N → NominalBranchPoint}
    {lim : NetworkLimits N} {pLo pHi q : Fin N → ℝ}
    (VFloor : Fin N → ℝ)
    (hcorners : ∀ c : Fin N → Bool,
      ∃ lLb lUb : Fin N → ℝ,
        let pc : Fin N → ℝ := fun i ↦ if c i then pHi i else pLo i
        net.IsCIASoundFeasible x0 pc q lLb lUb ∧
        (∀ i, lim.vMin i ≤ net.ciaLowerV pc q lLb lUb i ∧
              net.ciaUpperV pc q lLb lUb i ≤ lim.vMax i) ∧
        (∀ j, VFloor j ≤ net.ciaLowerV pc q lLb lUb j) ∧
        (∀ j, lUb j ≤ lim.lMax j))
    {p : Fin N → ℝ} (hlo : ∀ i, pLo i ≤ p i) (hhi : ∀ i, p i ≤ pHi i) :
    ∃ lLb lUb : Fin N → ℝ,
      net.IsCIASoundFeasible x0 p q lLb lUb ∧
      (∀ i, lim.vMin i ≤ net.ciaLowerV p q lLb lUb i ∧
            net.ciaUpperV p q lLb lUb i ≤ lim.vMax i) ∧
      (∀ j, VFloor j ≤ net.ciaLowerV p q lLb lUb j) ∧
      (∀ j, lUb j ≤ lim.lMax j) := by
  let Adm : (Fin N → ℝ) → Prop := fun p' ↦
    ∃ lLb lUb : Fin N → ℝ,
      net.IsCIASoundFeasible x0 p' q lLb lUb ∧
      (∀ i, lim.vMin i ≤ net.ciaLowerV p' q lLb lUb i ∧
            net.ciaUpperV p' q lLb lUb i ≤ lim.vMax i) ∧
      (∀ j, VFloor j ≤ net.ciaLowerV p' q lLb lUb j) ∧
      (∀ j, lUb j ≤ lim.lMax j)
  have hAdm_combo : ∀ {p₁ p₂ : Fin N → ℝ} {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      a + b = 1 → Adm p₁ → Adm p₂ → Adm (a • p₁ + b • p₂) := by
    rintro p₁ p₂ a b ha hb hab ⟨lb₁, ub₁, h1, hv1, hfl1, hl1⟩
      ⟨lb₂, ub₂, h2, hv2, hfl2, hl2⟩
    have hq : a • q + b • q = q := by rw [← add_smul, hab, one_smul]
    refine ⟨a • lb₁ + b • lb₂, a • ub₁ + b • ub₂, ?_,
      fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [← hq]; exact IsCIASoundFeasible.convex_combo net h1 h2 ha hb hab
    · constructor
      · conv_lhs => rw [show lim.vMin i = a * lim.vMin i + b * lim.vMin i by
          linear_combination -lim.vMin i * hab]
        conv_rhs => rw [← hq]; simp only [net.ciaLowerV_combo hab, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hv1 i).1 ha)
          (mul_le_mul_of_nonneg_left (hv2 i).1 hb)
      · conv_lhs => rw [← hq]; simp only [net.ciaUpperV_combo hab, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [show lim.vMax i = a * lim.vMax i + b * lim.vMax i by
          linear_combination -lim.vMax i * hab]
        exact add_le_add (mul_le_mul_of_nonneg_left (hv1 i).2 ha)
          (mul_le_mul_of_nonneg_left (hv2 i).2 hb)
    · conv_lhs => rw [show VFloor j = a * VFloor j + b * VFloor j by
        linear_combination -VFloor j * hab]
      conv_rhs => rw [← hq]; simp only [net.ciaLowerV_combo hab, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hfl1 j) ha)
        (mul_le_mul_of_nonneg_left (hfl2 j) hb)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show lim.lMax j = a * lim.lMax j + b * lim.lMax j by
        linear_combination -lim.lMax j * hab]
      exact add_le_add (mul_le_mul_of_nonneg_left (hl1 j) ha)
        (mul_le_mul_of_nonneg_left (hl2 j) hb)
  have hind : ∀ k : ℕ, k ≤ N →
      ∀ p' : Fin N → ℝ,
        (∀ i : Fin N, i.val < k → p' i = p i) →
        (∀ i : Fin N, k ≤ i.val → p' i = pLo i ∨ p' i = pHi i) →
        Adm p' := by
    intro k
    induction k with
    | zero =>
      intro _ p' _ hcorner
      classical
      let c : Fin N → Bool := fun i ↦ decide (p' i = pHi i)
      have hpc : p' = fun i ↦ if c i then pHi i else pLo i := by
        ext i
        by_cases hpi : p' i = pHi i
        · simp [c, hpi]
        · simp [c, (hcorner i (Nat.zero_le _)).resolve_right hpi]
      rw [hpc]
      exact hcorners c
    | succ k ih =>
      intro hk p' hagree hcorner
      let idx : Fin N := ⟨k, Nat.lt_of_succ_le hk⟩
      have hlo_idx : pLo idx ≤ p' idx := by
        rw [hagree idx (Nat.lt_succ_self k)]; exact hlo idx
      have hhi_idx : p' idx ≤ pHi idx := by
        rw [hagree idx (Nat.lt_succ_self k)]; exact hhi idx
      have hupd_adm : ∀ v : ℝ, v = pLo idx ∨ v = pHi idx → Adm (Function.update p' idx v) := by
        intro v hv
        refine ih (Nat.le_of_succ_le hk) _ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
        · have hne : i ≠ idx := fun h ↦ Nat.ne_of_lt hi (congrArg Fin.val h)
          rw [Function.update_of_ne hne]; exact hagree i (Nat.lt_succ_of_lt hi)
        · by_cases hidx : i = idx
          · subst hidx; simpa using hv
          · rw [Function.update_of_ne hidx]
            exact hcorner i (Nat.succ_le_of_lt (lt_of_le_of_ne hi (fun h ↦ hidx (Fin.ext h.symm))))
      by_cases heq : pLo idx = pHi idx
      · have hpi : p' idx = pLo idx := le_antisymm (heq ▸ hhi_idx) hlo_idx
        have hupd : Function.update p' idx (pLo idx) = p' :=
          Function.update_eq_self_iff.mpr hpi.symm
        rw [← hupd]; exact hupd_adm (pLo idx) (Or.inl rfl)
      · have hpos : 0 < pHi idx - pLo idx :=
          sub_pos.mpr (lt_of_le_of_ne (le_trans hlo_idx hhi_idx) heq)
        set t : ℝ := (p' idx - pLo idx) / (pHi idx - pLo idx)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo_idx) (le_of_lt hpos)
        have ht1 : 0 ≤ 1 - t := by
          rw [sub_nonneg]; exact (div_le_one hpos).mpr (sub_le_sub_right hhi_idx _)
        have hcomb : (1 - t) • Function.update p' idx (pLo idx) +
            t • Function.update p' idx (pHi idx) = p' := by
          ext i
          by_cases hidx : i = idx
          · subst hidx
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, t]
            field_simp [ne_of_gt hpos]; ring
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hidx]; ring
        rw [← hcomb]
        exact hAdm_combo ht1 ht0 (by ring)
          (hupd_adm (pLo idx) (Or.inl rfl)) (hupd_adm (pHi idx) (Or.inr rfl))
  exact hind N le_rfl p (fun _ _ ↦ rfl) (fun i hi ↦ absurd i.isLt (not_lt.mpr hi))

/-- Hyper-rectangle characterization of admissible active-power injections (`bare_conf.tex:752`):
if all `2^N` corner injections `p_c ∈ {p̲, p̄}^N` admit voltage- and current-safe
`IsCIASoundFeasible` certificates `(l_{lb}, l_{ub})` for fixed reactive injections `q`, then every
active injection `p ∈ [p̲, p̄]` in the hyper-rectangle admits such a certificate. -/
theorem IsCIASoundFeasible.mem_hyperrectangle {x0 : Fin N → NominalBranchPoint}
    {lim : NetworkLimits N} {pLo pHi q : Fin N → ℝ}
    (hcorners : ∀ c : Fin N → Bool,
      ∃ lLb lUb : Fin N → ℝ,
        let pc : Fin N → ℝ := fun i ↦ if c i then pHi i else pLo i
        net.IsCIASoundFeasible x0 pc q lLb lUb ∧
        (∀ i, lim.vMin i ≤ net.ciaLowerV pc q lLb lUb i ∧
              net.ciaUpperV pc q lLb lUb i ≤ lim.vMax i) ∧
        (∀ j, lUb j ≤ lim.lMax j))
    {p : Fin N → ℝ} (hlo : ∀ i, pLo i ≤ p i) (hhi : ∀ i, p i ≤ pHi i) :
    ∃ lLb lUb : Fin N → ℝ,
      net.IsCIASoundFeasible x0 p q lLb lUb ∧
      (∀ i, lim.vMin i ≤ net.ciaLowerV p q lLb lUb i ∧
            net.ciaUpperV p q lLb lUb i ≤ lim.vMax i) ∧
      (∀ j, lUb j ≤ lim.lMax j) := by
  obtain ⟨lLb, lUb, hcia, hv, _, hl⟩ := net.mem_hyperrectangle_aux lim.vMin
    (fun c ↦ by
      obtain ⟨lLb, lUb, hcia, hv, hl⟩ := hcorners c
      exact ⟨lLb, lUb, hcia, hv, fun j ↦ (hv j).1, hl⟩) hlo hhi
  exact ⟨lLb, lUb, hcia, hv, hl⟩

/-- Exact nonlinear *DistFlow* hyper-rectangle admissibility (`bare_conf.tex:752`):
when all `2^N` corner injections `p_c ∈ {p̲, p̄}^N` admit voltage- and current-safe
`IsCIASoundFeasible` certificates satisfying `(x0 j).v0 ≤ V⁻` and `lim.lMin = 0`, every active
injection `p ∈ [p̲, p̄]` in the hyper-rectangle admits an **exact nonlinear AC *DistFlow*
solution** `(v, P, Q, l)` within all operational voltage and current limits. -/
theorem IsCIASoundFeasible.mem_hyperrectangle_distFlow {x0 : Fin N → NominalBranchPoint}
    {lim : NetworkLimits N} {pLo pHi q : Fin N → ℝ}
    (hlMin : ∀ j, lim.lMin j = 0)
    (hcorners : ∀ c : Fin N → Bool,
      ∃ lLb lUb : Fin N → ℝ,
        let pc : Fin N → ℝ := fun i ↦ if c i then pHi i else pLo i
        net.IsCIASoundFeasible x0 pc q lLb lUb ∧
        (∀ i, lim.vMin i ≤ net.ciaLowerV pc q lLb lUb i ∧
              net.ciaUpperV pc q lLb lUb i ≤ lim.vMax i) ∧
        (∀ j, (x0 j).v0 ≤ net.ciaLowerV pc q lLb lUb j) ∧
        (∀ j, lUb j ≤ lim.lMax j))
    {p : Fin N → ℝ} (hlo : ∀ i, pLo i ≤ p i) (hhi : ∀ i, p i ≤ pHi i) :
    ∃ v P Q l : Fin N → ℝ,
      net.IsDistFlowSolution p q v P Q l ∧
      (∀ i, lim.vMin i ≤ v i ∧ v i ≤ lim.vMax i) ∧
      (∀ j, lim.lMin j ≤ l j ∧ l j ≤ lim.lMax j) := by
  obtain ⟨lLb, lUb, hcia, hv_lim, hv0, hlMax⟩ :=
    net.mem_hyperrectangle_aux (fun j ↦ (x0 j).v0) hcorners hlo hhi
  obtain ⟨v, P, Q, l, hsol, hl_box, _, _, hv_box⟩ :=
    IsCIASoundFeasible.exists_distFlowSolution net hcia hv0
  have hl_nn := hsol.l_nonneg net
  exact ⟨v, P, Q, l, hsol,
    fun i ↦ ⟨le_trans (hv_lim i).1 (hv_box i).1, le_trans (hv_box i).2 (hv_lim i).2⟩,
    fun j ↦ ⟨(hlMin j).symm ▸ hl_nn j, le_trans (hl_box j).2 (hlMax j)⟩⟩

end RadialNetwork

end

end Papers.arxiv_2207_04528
