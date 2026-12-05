module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Wan, L. Jeff Hong, "Large-Scale
   Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach",
   arXiv:2201.05868v1, https://arxiv.org/abs/2201.05868. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05868.Defs

/-!
# IPA Forward-Mode Jacobian and Back-Propagation Adjoint Definitions

This module defines the forward-mode Infinitesimal Perturbation Analysis (IPA) procedure
(Algorithm 2, `alg:IPA`) and the two-part reverse-mode Back-Propagation (BP) procedure
(Algorithms 3 and 4, `alg:bp-part1` and `alg:bp-part2`) from Tan Wang and L. Jeff Hong,
*Large-Scale Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach*
(`arXiv:2201.05868v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_05868.diagNegIndLtZero`, `diagIndGtZero`, `diagNegIndLeZero`,
  `diagFillDerivI0`, `diagFillDerivINeed`, `diagFillDerivINeedLiteral`, `minFillIndicatorVec`:
  local piecewise-smooth Jacobian operators.
* `Papers.arxiv_2201_05868.IPAVariables`, `iterOrderJacobian`, `ipaStep`, `ipaRun`,
  `ipaGradient`: Algorithm 2 (`alg:IPA`) forward-mode Jacobian propagation.
* `Papers.arxiv_2201_05868.BPRecordedTape`, `BPAdjointVariables`, `bpPart1`, `bpPart1Literal`,
  `bpInnerOrderLoop`, `bpPart2Step`, `bpPart2`, `bpGradient`, `bpGradientLiteral`:
  Algorithms 3 and 4 (`alg:bp-part1`, `alg:bp-part2`) reverse-mode back-propagation.

## Source correspondence

* Section 5.1.1 (`subsubsec:ipa`), Algorithm 2 (`alg:IPA`): `main.tex:451-501`.
* Section 5.1.2 (`subsubsec:bp`), Algorithms 3–4 (`alg:bp-part1`, `alg:bp-part2`):
  `main.tex:517-611`.

## Formalization Notes

* Algorithm 3 (`main.tex:548`) omits the leading minus sign on
  $\partial r_t / \partial I_t^{\mathrm{need}}$; `bpPart1` / `bpGradient` record
  `diagFillDerivINeed` matching Algorithm 2 (`main.tex:486`), while `bpPart1Literal` /
  `bpGradientLiteral` record `diagFillDerivINeedLiteral` for counterexample verification.
-/

public section

namespace Papers.arxiv_2201_05868

open Matrix BigOperators

/-! ### Local Diagonal Jacobian Operators -/

/-- Diagonal matrix $\mathrm{diag}(-1_{\{v < 0\}})$ of local derivatives of
$x \mapsto -\min(0, x)$. -/
noncomputable def diagNegIndLtZero {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.diagonal (fun i ↦ if v i < 0 then (-1 : ℝ) else 0)

@[simp]
theorem diagNegIndLtZero_apply_same {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    diagNegIndLtZero v i i = (by classical exact if v i < 0 then (-1 : ℝ) else 0) := by
  classical
  change Matrix.diagonal (fun k ↦ if v k < 0 then (-1 : ℝ) else 0) i i = _
  simp

theorem diagNegIndLtZero_apply_of_ne {n : ℕ} (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    diagNegIndLtZero v i j = 0 := by
  classical
  change Matrix.diagonal (fun k ↦ if v k < 0 then (-1 : ℝ) else 0) i j = 0
  simp [hij]

/-- Diagonal matrix $\mathrm{diag}(1_{\{v > 0\}})$ of local derivatives of
$x \mapsto \max(0, x)$. -/
noncomputable def diagIndGtZero {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.diagonal (fun i ↦ if 0 < v i then (1 : ℝ) else 0)

@[simp]
theorem diagIndGtZero_apply_same {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    diagIndGtZero v i i = (by classical exact if 0 < v i then (1 : ℝ) else 0) := by
  classical
  change Matrix.diagonal (fun k ↦ if 0 < v k then (1 : ℝ) else 0) i i = _
  simp

theorem diagIndGtZero_apply_of_ne {n : ℕ} (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    diagIndGtZero v i j = 0 := by
  classical
  change Matrix.diagonal (fun k ↦ if 0 < v k then (1 : ℝ) else 0) i j = 0
  simp [hij]

/-- Diagonal matrix $\mathrm{diag}(-1_{\{v \le 0\}})$ of local derivatives of
$x \mapsto -\min(0, x)$ used in $B_t^{\mathrm{out}}$. -/
noncomputable def diagNegIndLeZero {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.diagonal (fun i ↦ if v i ≤ 0 then (-1 : ℝ) else 0)

@[simp]
theorem diagNegIndLeZero_apply_same {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    diagNegIndLeZero v i i = (by classical exact if v i ≤ 0 then (-1 : ℝ) else 0) := by
  classical
  change Matrix.diagonal (fun k ↦ if v k ≤ 0 then (-1 : ℝ) else 0) i i = _
  simp

theorem diagNegIndLeZero_apply_of_ne {n : ℕ} (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    diagNegIndLeZero v i j = 0 := by
  classical
  change Matrix.diagonal (fun k ↦ if v k ≤ 0 then (-1 : ℝ) else 0) i j = 0
  simp [hij]

/-- Diagonal matrix $\partial r_t / \partial I_t^0 = \mathrm{diag}(1_{\{I_t^0 / I_t^{\mathrm{need}}
< 1\}}) \mathrm{diag}(1 / I_t^{\mathrm{need}})$, guarded by $0 < I_{t,i}^{\mathrm{need}}$. -/
noncomputable def diagFillDerivI0 {n : ℕ} (i0 iNeed : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.diagonal (fun i ↦
    if 0 < iNeed i ∧ i0 i / iNeed i < 1 then 1 / iNeed i else 0)

@[simp]
theorem diagFillDerivI0_apply_same {n : ℕ} (i0 iNeed : Fin n → ℝ) (i : Fin n) :
    diagFillDerivI0 i0 iNeed i i =
      (by classical exact if 0 < iNeed i ∧ i0 i / iNeed i < 1 then 1 / iNeed i else 0) := by
  classical
  change Matrix.diagonal _ i i = _
  simp

theorem diagFillDerivI0_apply_of_ne {n : ℕ} (i0 iNeed : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    diagFillDerivI0 i0 iNeed i j = 0 := by
  classical
  change Matrix.diagonal _ i j = 0
  simp [hij]

/-- Negated diagonal matrix $\partial r_t / \partial I_t^{\mathrm{need}} =
-\mathrm{diag}(1_{\{I_t^0 / I_t^{\mathrm{need}} < 1\}}) \mathrm{diag}(1 / I_t^{\mathrm{need}})
\mathrm{diag}(I_t^0 / I_t^{\mathrm{need}})$ matching Algorithm 2 (`line-ipa:rt`). -/
noncomputable def diagFillDerivINeed {n : ℕ} (i0 iNeed : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.diagonal (fun i ↦
    if 0 < iNeed i ∧ i0 i / iNeed i < 1 then -(1 / iNeed i) * (i0 i / iNeed i) else 0)

@[simp]
theorem diagFillDerivINeed_apply_same {n : ℕ} (i0 iNeed : Fin n → ℝ) (i : Fin n) :
    diagFillDerivINeed i0 iNeed i i = (by
      classical
      exact if 0 < iNeed i ∧ i0 i / iNeed i < 1 then
        -(1 / iNeed i) * (i0 i / iNeed i) else 0) := by
  classical
  change Matrix.diagonal _ i i = _
  simp

theorem diagFillDerivINeed_apply_of_ne {n : ℕ} (i0 iNeed : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    diagFillDerivINeed i0 iNeed i j = 0 := by
  classical
  change Matrix.diagonal _ i j = 0
  simp [hij]

/-- Literal unsigned diagonal matrix recorded in Algorithm 3 (`main.tex:548`) without the leading
minus sign, retained solely for counterexample verification in `ErrataCounterexamples`. -/
noncomputable def diagFillDerivINeedLiteral {n : ℕ} (i0 iNeed : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.diagonal (fun i ↦
    if 0 < iNeed i ∧ i0 i / iNeed i < 1 then (1 / iNeed i) * (i0 i / iNeed i) else 0)

@[simp]
theorem diagFillDerivINeedLiteral_apply_same {n : ℕ} (i0 iNeed : Fin n → ℝ) (i : Fin n) :
    diagFillDerivINeedLiteral i0 iNeed i i = (by
      classical
      exact if 0 < iNeed i ∧ i0 i / iNeed i < 1 then
        (1 / iNeed i) * (i0 i / iNeed i) else 0) := by
  classical
  change Matrix.diagonal _ i i = _
  simp

theorem diagFillDerivINeedLiteral_apply_of_ne {n : ℕ} (i0 iNeed : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    diagFillDerivINeedLiteral i0 iNeed i j = 0 := by
  classical
  change Matrix.diagonal _ i j = 0
  simp [hij]

/-- Upstream active-minimizer indicator vector $(1_{\{r_{t,j} = k_{t,i},\, A_{j,i} \ne 0\}})_j$
from Algorithm 2 (`line-ipa:kti`) and Algorithm 3 (`main.tex:553`). -/
noncomputable def minFillIndicatorVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (i : Fin n) : Fin n → ℝ := by
  classical
  let k_i := minUpstreamFillRate A r i
  exact fun j ↦ if r j = k_i ∧ A j i ≠ 0 then 1 else 0

@[simp]
theorem minFillIndicatorVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (i j : Fin n) :
    minFillIndicatorVec A r i j =
      (by classical exact if r j = minUpstreamFillRate A r i ∧ A j i ≠ 0 then 1 else 0) := by
  rfl

/-! ### Algorithm 2 (`alg:IPA`): Forward-Mode Infinitesimal Perturbation Analysis -/

/-- Iterated Jacobian $\partial O_t^{(k)} / \partial S$ along the inner replenishment loop of
Algorithm 2 (`line-ipa:Ot1`–`line-ipa:Ot2`). -/
noncomputable def iterOrderJacobian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s : Fin n → ℝ) (dIP : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => diagNegIndLtZero (ip - dOut - s) * (dIP - 1)
  | k + 1 =>
      let oPrev := iterOrderVec A ip dOut s k
      let ipTemp := ip - dOut - (oPrev ᵥ* Aᵀ)
      let dIPTemp := dIP - A * iterOrderJacobian A ip dOut s dIP k
      diagNegIndLtZero (ipTemp - s) * (dIPTemp - 1)

@[simp]
theorem iterOrderJacobian_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s : Fin n → ℝ) (dIP : Matrix (Fin n) (Fin n) ℝ) :
    iterOrderJacobian A ip dOut s dIP 0 = diagNegIndLtZero (ip - dOut - s) * (dIP - 1) := by
  rfl

@[simp]
theorem iterOrderJacobian_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s : Fin n → ℝ) (dIP : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    iterOrderJacobian A ip dOut s dIP (k + 1) =
      diagNegIndLtZero (ip - dOut - (iterOrderVec A ip dOut s k ᵥ* Aᵀ) - s) *
        (dIP - A * iterOrderJacobian A ip dOut s dIP k - 1) := by
  rfl

/-- Period-level Jacobian matrices and cumulative cost gradient of Algorithm 2 (`alg:IPA`),
where entry `(i, m)` of each $n \times n$ matrix represents $\partial X_{t,i} / \partial S_m$. -/
@[ext]
structure IPAVariables (n : ℕ) where
  /-- Jacobian $\partial IP_t / \partial S$. -/
  dIP : Matrix (Fin n) (Fin n) ℝ
  /-- Jacobian $\partial I_t / \partial S$. -/
  dI : Matrix (Fin n) (Fin n) ℝ
  /-- Jacobian $\partial O_t / \partial S$. -/
  dO : Matrix (Fin n) (Fin n) ℝ
  /-- Jacobian $\partial B_t^{\mathrm{out}} / \partial S$. -/
  dBOut : Matrix (Fin n) (Fin n) ℝ
  /-- Jacobian $\partial O_t^b / \partial S$. -/
  dOB : Matrix (Fin n) (Fin n) ℝ
  /-- Jacobian $\partial M_t / \partial S$. -/
  dM : Matrix (Fin n) (Fin n) ℝ
  /-- Scheduled arrival Jacobians $\partial P_\tau / \partial S$. -/
  dP : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- Period cost gradient $\partial C_t / \partial S$. -/
  dC : Fin n → ℝ
  /-- Cumulative cost gradient $\partial C_t^{\mathrm{sum}} / \partial S$. -/
  dCSum : Fin n → ℝ

/-- Initial period-$0$ zero Jacobians of Algorithm 2 (`alg:IPA` Initialization). -/
def initIPAVariables (n : ℕ) : IPAVariables n where
  dIP := 0
  dI := 0
  dO := 0
  dBOut := 0
  dOB := 0
  dM := 0
  dP := 0
  dC := 0
  dCSum := 0

@[simp] theorem initIPAVariables_dIP (n : ℕ) : (initIPAVariables n).dIP = 0 := by rfl
@[simp] theorem initIPAVariables_dI (n : ℕ) : (initIPAVariables n).dI = 0 := by rfl
@[simp] theorem initIPAVariables_dO (n : ℕ) : (initIPAVariables n).dO = 0 := by rfl
@[simp] theorem initIPAVariables_dBOut (n : ℕ) : (initIPAVariables n).dBOut = 0 := by rfl
@[simp] theorem initIPAVariables_dOB (n : ℕ) : (initIPAVariables n).dOB = 0 := by rfl
@[simp] theorem initIPAVariables_dM (n : ℕ) : (initIPAVariables n).dM = 0 := by rfl
@[simp] theorem initIPAVariables_dP (n : ℕ) : (initIPAVariables n).dP = 0 := by rfl
@[simp] theorem initIPAVariables_dCSum (n : ℕ) : (initIPAVariables n).dCSum = 0 := by rfl

/-- Single period $t \ge 1$ forward Jacobian update of Algorithm 2 (`alg:IPA`). -/
noncomputable def ipaStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (numInner : ℕ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (prevSim curSim : PeriodVariables n) (prevIPA : IPAVariables n) : IPAVariables n := by
  classical
  let dIP_t := prevIPA.dIP + prevIPA.dO - A * prevIPA.dO
  let dO_t := iterOrderJacobian A curSim.ip (dOut t) s.ofLp dIP_t numInner
  let dITemp_t := prevIPA.dI + prevIPA.dP t - prevIPA.dBOut
  let dI0_t := diagIndGtZero curSim.iTemp * dITemp_t
  let dBOut_t := diagNegIndLeZero curSim.iTemp * dITemp_t
  let dINeed_t := A * (dO_t + prevIPA.dOB)
  let dr_t :=
    diagFillDerivI0 curSim.i0 curSim.iNeed * dI0_t +
      diagFillDerivINeed curSim.i0 curSim.iNeed * dINeed_t
  let dM_t : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i m ↦
    if (upstreamItems A i).Nonempty then
      let dk_i := minFillIndicatorVec A curSim.fill i ᵥ* dr_t
      let k_i := minUpstreamFillRate A curSim.fill i
      (curSim.ord i + prevSim.ordBacklog i) * dk_i m +
        k_i * (dO_t i m + prevIPA.dOB i m)
    else 0
  let dShip_t : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i m ↦
    if (upstreamItems A i).Nonempty then dM_t i m else dO_t i m
  let nextDP := fun τ ↦
    prevIPA.dP τ + Matrix.of fun i m ↦ if τ = t + leadTime t i then dShip_t i m else 0
  let dI_t := dI0_t - A * dM_t
  let dOB_t := dO_t + prevIPA.dOB - dM_t
  let dC_t := h ᵥ* dI_t + p ᵥ* dBOut_t
  exact
    { dIP := dIP_t, dI := dI_t, dO := dO_t, dBOut := dBOut_t, dOB := dOB_t,
      dM := dM_t, dP := nextDP, dC := dC_t, dCSum := prevIPA.dCSum + dC_t }

theorem ipaStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (numInner : ℕ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (prevSim curSim : PeriodVariables n) (prevIPA : IPAVariables n) :
    ipaStep A numInner dOut leadTime h p s t prevSim curSim prevIPA = (by
      classical
      let dIP_t := prevIPA.dIP + prevIPA.dO - A * prevIPA.dO
      let dO_t := iterOrderJacobian A curSim.ip (dOut t) s.ofLp dIP_t numInner
      let dITemp_t := prevIPA.dI + prevIPA.dP t - prevIPA.dBOut
      let dI0_t := diagIndGtZero curSim.iTemp * dITemp_t
      let dBOut_t := diagNegIndLeZero curSim.iTemp * dITemp_t
      let dINeed_t := A * (dO_t + prevIPA.dOB)
      let dr_t :=
        diagFillDerivI0 curSim.i0 curSim.iNeed * dI0_t +
          diagFillDerivINeed curSim.i0 curSim.iNeed * dINeed_t
      let dM_t : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i m ↦
        if (upstreamItems A i).Nonempty then
          let dk_i := minFillIndicatorVec A curSim.fill i ᵥ* dr_t
          let k_i := minUpstreamFillRate A curSim.fill i
          (curSim.ord i + prevSim.ordBacklog i) * dk_i m +
            k_i * (dO_t i m + prevIPA.dOB i m)
        else 0
      let dShip_t : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i m ↦
        if (upstreamItems A i).Nonempty then dM_t i m else dO_t i m
      let nextDP := fun τ ↦
        prevIPA.dP τ + Matrix.of fun i m ↦ if τ = t + leadTime t i then dShip_t i m else 0
      let dI_t := dI0_t - A * dM_t
      let dOB_t := dO_t + prevIPA.dOB - dM_t
      let dC_t := h ᵥ* dI_t + p ᵥ* dBOut_t
      exact
        { dIP := dIP_t, dI := dI_t, dO := dO_t, dBOut := dBOut_t, dOB := dOB_t,
          dM := dM_t, dP := nextDP, dC := dC_t, dCSum := prevIPA.dCSum + dC_t }) := by
  rfl

/-- Multi-period trajectory (`t = 0, 1, ..., T`) of Algorithm 2 (`alg:IPA`). -/
noncomputable def ipaRun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) : ℕ → IPAVariables n
  | 0 => initIPAVariables n
  | t + 1 =>
      ipaStep A (bomLayerCount A - 1) dOut leadTime h p s (t + 1)
        (tensorizedSimRun A iInit dOut leadTime h p s t)
        (tensorizedSimRun A iInit dOut leadTime h p s (t + 1))
        (ipaRun A iInit dOut leadTime h p s t)

@[simp]
theorem ipaRun_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    ipaRun A iInit dOut leadTime h p s 0 = initIPAVariables n := by
  rfl

@[simp]
theorem ipaRun_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ipaRun A iInit dOut leadTime h p s (t + 1) =
      ipaStep A (bomLayerCount A - 1) dOut leadTime h p s (t + 1)
        (tensorizedSimRun A iInit dOut leadTime h p s t)
        (tensorizedSimRun A iInit dOut leadTime h p s (t + 1))
        (ipaRun A iInit dOut leadTime h p s t) := by
  rfl

/-- IPA sample-path cumulative cost gradient $\partial C_T^{\mathrm{sum}} / \partial S$ produced by
Algorithm 2 (`alg:IPA`). -/
noncomputable def ipaGradient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) (s : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  (ipaRun A iInit dOut leadTime h p s T).dCSum

theorem ipaGradient_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) (s : EuclideanSpace ℝ (Fin n)) :
    ipaGradient A iInit dOut leadTime h p T s =
      (ipaRun A iInit dOut leadTime h p s T).dCSum := by
  rfl

/-! ### Algorithms 3 & 4 (`alg:bp-part1`, `alg:bp-part2`): Reverse-Mode Back-Propagation -/

/-- Forward-pass local derivative tape recorded by Algorithm 3 (`alg:bp-part1`), including the
LIFO stack `stack1` of inner-loop diagonal Jacobians and arrival lists `List1`–`List4`. -/
@[ext]
structure BPRecordedTape (n : ℕ) where
  /-- LIFO stack (`Stack1`) storing pushed diagonal order Jacobians across periods and layers. -/
  stack1 : List (Matrix (Fin n) (Fin n) ℝ)
  /-- Recorded $\partial I_t^0 / \partial I_t^{\mathrm{temp}}$ per period $t$. -/
  dI0_dITemp : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- Recorded $\partial B_t^{\mathrm{out}} / \partial I_t^{\mathrm{temp}}$ per period $t$. -/
  dBOut_dITemp : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- Recorded procurement arrival pairs `(i, l_{u,i})` (`List1` and `List2`) indexed by arrival
  period $t = u + l_{u,i}$. -/
  procArrivals : ℕ → List (Fin n × ℕ)
  /-- Recorded $\partial r_t / \partial I_t^0$ per period $t$. -/
  dr_dI0 : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- Recorded $\partial r_t / \partial I_t^{\mathrm{need}}$ per period $t$. -/
  dr_dINeed : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- Recorded production arrival pairs `(i, l_{u,i})` (`List3` and `List4`) indexed by arrival
  period $t = u + l_{u,i}$. -/
  prodArrivals : ℕ → List (Fin n × ℕ)
  /-- Recorded active production items in period $t$ whose started production $M_{t,i} \ne 0$. -/
  activeProdItems : ℕ → List (Fin n)
  /-- Recorded bottleneck fill rate $k_{t,i}$ per period $t$ and item $i$. -/
  kVal : ℕ → Fin n → ℝ
  /-- Recorded $\partial M_{t,i} / \partial r_t$ per period $t$ and item $i$. -/
  dM_dr : ℕ → Fin n → (Fin n → ℝ)

/-- Diagonal order Jacobians pushed onto `Stack1` in a single period $t$ (with head equal to the
last pushed matrix for LIFO popping). -/
noncomputable def periodOrderStackPushes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s : Fin n → ℝ) : ℕ → List (Matrix (Fin n) (Fin n) ℝ)
  | 0 => [diagNegIndLtZero (ip - dOut - s)]
  | k + 1 =>
      let oPrev := iterOrderVec A ip dOut s k
      let ipTemp := ip - dOut - (oPrev ᵥ* Aᵀ)
      diagNegIndLtZero (ipTemp - s) :: periodOrderStackPushes A ip dOut s k

@[simp]
theorem periodOrderStackPushes_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s : Fin n → ℝ) :
    periodOrderStackPushes A ip dOut s 0 = [diagNegIndLtZero (ip - dOut - s)] := by
  rfl

@[simp]
theorem periodOrderStackPushes_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ip dOut s : Fin n → ℝ) (k : ℕ) :
    periodOrderStackPushes A ip dOut s (k + 1) =
      diagNegIndLtZero (ip - dOut - (iterOrderVec A ip dOut s k ᵥ* Aᵀ) - s) ::
        periodOrderStackPushes A ip dOut s k := by
  rfl

/-- Empty initial tape prior to period $1$ in Algorithm 3 (`alg:bp-part1`). -/
def initBPRecordedTape (n : ℕ) : BPRecordedTape n where
  stack1 := []
  dI0_dITemp := 0
  dBOut_dITemp := 0
  procArrivals := fun _ ↦ []
  dr_dI0 := 0
  dr_dINeed := 0
  prodArrivals := fun _ ↦ []
  activeProdItems := fun _ ↦ []
  kVal := 0
  dM_dr := 0

@[simp] theorem initBPRecordedTape_stack1 (n : ℕ) : (initBPRecordedTape n).stack1 = [] := by rfl
@[simp] theorem initBPRecordedTape_procArrivals (n : ℕ) (τ : ℕ) :
    (initBPRecordedTape n).procArrivals τ = [] := by rfl
@[simp] theorem initBPRecordedTape_prodArrivals (n : ℕ) (τ : ℕ) :
    (initBPRecordedTape n).prodArrivals τ = [] := by rfl

/-- Single-period forward recording step of Algorithm 3 (`alg:bp-part1`), parameterized by the
fill-rate need derivative `fillNeedDeriv`. -/
noncomputable def bpPart1StepAux {n : ℕ}
    (fillNeedDeriv : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (numInner : ℕ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (s : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (prevSim curSim : PeriodVariables n) (tape : BPRecordedTape n) : BPRecordedTape n := by
  classical
  let pushed := periodOrderStackPushes A curSim.ip (dOut t) s.ofLp numInner
  let rawActive : List (Fin n) :=
    (List.finRange n).filter (fun i ↦ ¬ (upstreamItems A i).Nonempty ∧ curSim.ord i ≠ 0)
  let prodActive : List (Fin n) :=
    (List.finRange n).filter (fun i ↦ (upstreamItems A i).Nonempty ∧ curSim.prod i ≠ 0)
  let nextProcArr := fun τ ↦
    tape.procArrivals τ ++
      (rawActive.filter (fun i ↦ t + leadTime t i = τ)).map (fun i ↦ (i, leadTime t i))
  let nextProdArr := fun τ ↦
    tape.prodArrivals τ ++
      (prodActive.filter (fun i ↦ t + leadTime t i = τ)).map (fun i ↦ (i, leadTime t i))
  let k_t : Fin n → ℝ := fun i ↦
    if (upstreamItems A i).Nonempty ∧ curSim.prod i ≠ 0 then
      minUpstreamFillRate A curSim.fill i
    else 0
  let dM_dr_t : Fin n → (Fin n → ℝ) := fun i ↦
    if (upstreamItems A i).Nonempty ∧ curSim.prod i ≠ 0 then
      fun j ↦ (curSim.ord i + prevSim.ordBacklog i) * minFillIndicatorVec A curSim.fill i j
    else 0
  exact
    { stack1 := pushed ++ tape.stack1
      dI0_dITemp := Function.update tape.dI0_dITemp t (diagIndGtZero curSim.iTemp)
      dBOut_dITemp := Function.update tape.dBOut_dITemp t (diagNegIndLeZero curSim.iTemp)
      procArrivals := nextProcArr
      dr_dI0 := Function.update tape.dr_dI0 t (diagFillDerivI0 curSim.i0 curSim.iNeed)
      dr_dINeed := Function.update tape.dr_dINeed t (fillNeedDeriv curSim.i0 curSim.iNeed)
      prodArrivals := nextProdArr
      activeProdItems := Function.update tape.activeProdItems t prodActive
      kVal := Function.update tape.kVal t k_t
      dM_dr := Function.update tape.dM_dr t dM_dr_t }

theorem bpPart1StepAux_def {n : ℕ}
    (fillNeedDeriv : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (numInner : ℕ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (s : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (prevSim curSim : PeriodVariables n) (tape : BPRecordedTape n) :
    bpPart1StepAux fillNeedDeriv A numInner dOut leadTime s t prevSim curSim tape = (by
      classical
      let pushed := periodOrderStackPushes A curSim.ip (dOut t) s.ofLp numInner
      let rawActive : List (Fin n) :=
        (List.finRange n).filter (fun i ↦ ¬ (upstreamItems A i).Nonempty ∧ curSim.ord i ≠ 0)
      let prodActive : List (Fin n) :=
        (List.finRange n).filter (fun i ↦ (upstreamItems A i).Nonempty ∧ curSim.prod i ≠ 0)
      let nextProcArr := fun τ ↦
        tape.procArrivals τ ++
          (rawActive.filter (fun i ↦ t + leadTime t i = τ)).map (fun i ↦ (i, leadTime t i))
      let nextProdArr := fun τ ↦
        tape.prodArrivals τ ++
          (prodActive.filter (fun i ↦ t + leadTime t i = τ)).map (fun i ↦ (i, leadTime t i))
      let k_t : Fin n → ℝ := fun i ↦
        if (upstreamItems A i).Nonempty ∧ curSim.prod i ≠ 0 then
          minUpstreamFillRate A curSim.fill i
        else 0
      let dM_dr_t : Fin n → (Fin n → ℝ) := fun i ↦
        if (upstreamItems A i).Nonempty ∧ curSim.prod i ≠ 0 then
          fun j ↦ (curSim.ord i + prevSim.ordBacklog i) * minFillIndicatorVec A curSim.fill i j
        else 0
      exact
        { stack1 := pushed ++ tape.stack1
          dI0_dITemp := Function.update tape.dI0_dITemp t (diagIndGtZero curSim.iTemp)
          dBOut_dITemp := Function.update tape.dBOut_dITemp t (diagNegIndLeZero curSim.iTemp)
          procArrivals := nextProcArr
          dr_dI0 := Function.update tape.dr_dI0 t (diagFillDerivI0 curSim.i0 curSim.iNeed)
          dr_dINeed := Function.update tape.dr_dINeed t (fillNeedDeriv curSim.i0 curSim.iNeed)
          prodArrivals := nextProdArr
          activeProdItems := Function.update tape.activeProdItems t prodActive
          kVal := Function.update tape.kVal t k_t
          dM_dr := Function.update tape.dM_dr t dM_dr_t }) := by
  rfl

/-- Algorithm 3 (`alg:bp-part1`) with sign-repaired $\partial r_t / \partial I_t^{\mathrm{need}}$
over periods $1, \dots, t$. -/
noncomputable def bpPart1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) : ℕ → BPRecordedTape n
  | 0 => initBPRecordedTape n
  | t + 1 =>
      bpPart1StepAux diagFillDerivINeed A (bomLayerCount A - 1) dOut leadTime s (t + 1)
        (tensorizedSimRun A iInit dOut leadTime h p s t)
        (tensorizedSimRun A iInit dOut leadTime h p s (t + 1))
        (bpPart1 A iInit dOut leadTime h p s t)

@[simp]
theorem bpPart1_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    bpPart1 A iInit dOut leadTime h p s 0 = initBPRecordedTape n := by
  rfl

@[simp]
theorem bpPart1_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    bpPart1 A iInit dOut leadTime h p s (t + 1) =
      bpPart1StepAux diagFillDerivINeed A (bomLayerCount A - 1) dOut leadTime s (t + 1)
        (tensorizedSimRun A iInit dOut leadTime h p s t)
        (tensorizedSimRun A iInit dOut leadTime h p s (t + 1))
        (bpPart1 A iInit dOut leadTime h p s t) := by
  rfl

/-- Literal unsigned Algorithm 3 (`main.tex:548`) omitting the minus sign on
$\partial r_t / \partial I_t^{\mathrm{need}}$. -/
noncomputable def bpPart1Literal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) : ℕ → BPRecordedTape n
  | 0 => initBPRecordedTape n
  | t + 1 =>
      bpPart1StepAux diagFillDerivINeedLiteral A (bomLayerCount A - 1) dOut leadTime s (t + 1)
        (tensorizedSimRun A iInit dOut leadTime h p s t)
        (tensorizedSimRun A iInit dOut leadTime h p s (t + 1))
        (bpPart1Literal A iInit dOut leadTime h p s t)

@[simp]
theorem bpPart1Literal_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    bpPart1Literal A iInit dOut leadTime h p s 0 = initBPRecordedTape n := by
  rfl

@[simp]
theorem bpPart1Literal_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    bpPart1Literal A iInit dOut leadTime h p s (t + 1) =
      bpPart1StepAux diagFillDerivINeedLiteral A (bomLayerCount A - 1) dOut leadTime s (t + 1)
        (tensorizedSimRun A iInit dOut leadTime h p s t)
        (tensorizedSimRun A iInit dOut leadTime h p s (t + 1))
        (bpPart1Literal A iInit dOut leadTime h p s t) := by
  rfl

/-- Adjoint variables maintained across the backward pass of Algorithm 4 (`alg:bp-part2`). -/
@[ext]
structure BPAdjointVariables (n : ℕ) where
  /-- Remaining LIFO stack `Stack1`. -/
  stack1 : List (Matrix (Fin n) (Fin n) ℝ)
  /-- Adjoint $\partial C_T^{\mathrm{sum}} / \partial I_{t+1}^{\mathrm{temp}}$. -/
  gITempNext : Fin n → ℝ
  /-- Adjoint denoted $\partial C_T^{\mathrm{sum}} / \partial IP_t$ in `alg:bp-part2`. -/
  gIP : Fin n → ℝ
  /-- Accumulated total cost gradient $\partial C_T^{\mathrm{sum}} / \partial S$. -/
  gS : Fin n → ℝ
  /-- Adjoint $\partial C_T^{\mathrm{sum}} / \partial O_t^b$. -/
  gOB : Fin n → ℝ
  /-- Adjoints $\partial C_T^{\mathrm{sum}} / \partial O_u$ indexed by period $u$. -/
  gO : ℕ → Fin n → ℝ
  /-- Adjoints $\partial C_T^{\mathrm{sum}} / \partial M_u$ indexed by period $u$. -/
  gM : ℕ → Fin n → ℝ

/-- Initialization of Algorithm 4 (`alg:bp-part2`) prior to backward iteration $t = T$. -/
def initBPAdjointVariables {n : ℕ} (stack1 : List (Matrix (Fin n) (Fin n) ℝ)) :
    BPAdjointVariables n where
  stack1 := stack1
  gITempNext := 0
  gIP := 0
  gS := 0
  gOB := 0
  gO := 0
  gM := 0

@[simp] theorem initBPAdjointVariables_stack1 {n : ℕ} (stk : List (Matrix (Fin n) (Fin n) ℝ)) :
    (initBPAdjointVariables stk).stack1 = stk := by rfl
@[simp] theorem initBPAdjointVariables_gITempNext {n : ℕ} (stk : List (Matrix (Fin n) (Fin n) ℝ)) :
    (initBPAdjointVariables stk).gITempNext = 0 := by rfl
@[simp] theorem initBPAdjointVariables_gIP {n : ℕ} (stk : List (Matrix (Fin n) (Fin n) ℝ)) :
    (initBPAdjointVariables stk).gIP = 0 := by rfl
@[simp] theorem initBPAdjointVariables_gS {n : ℕ} (stk : List (Matrix (Fin n) (Fin n) ℝ)) :
    (initBPAdjointVariables stk).gS = 0 := by rfl
@[simp] theorem initBPAdjointVariables_gOB {n : ℕ} (stk : List (Matrix (Fin n) (Fin n) ℝ)) :
    (initBPAdjointVariables stk).gOB = 0 := by rfl
@[simp] theorem initBPAdjointVariables_gO {n : ℕ} (stk : List (Matrix (Fin n) (Fin n) ℝ)) :
    (initBPAdjointVariables stk).gO = 0 := by rfl
@[simp] theorem initBPAdjointVariables_gM {n : ℕ} (stk : List (Matrix (Fin n) (Fin n) ℝ)) :
    (initBPAdjointVariables stk).gM = 0 := by rfl

/-- Inner-loop LIFO stack pop and adjoint update (`alg:bp-part2` lines 19–24) for `k = 1` to
`numInner`, returning `(remainingStack, gS, gIP, gO_t)`. -/
noncomputable def bpInnerOrderLoop {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → List (Matrix (Fin n) (Fin n) ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →
      List (Matrix (Fin n) (Fin n) ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)
  | 0, stk, gS, gIP, gOt => (stk, gS, gIP, gOt)
  | k + 1, stk, gS, gIP, gOt =>
      let dOt_dIPtemp := stk.headD 0
      let stk' := stk.tail
      let gIPtemp := gOt ᵥ* dOt_dIPtemp
      let gS' := gS - gIPtemp
      let gIP' := gIP + gIPtemp
      let gOt' := -(gIPtemp ᵥ* A)
      bpInnerOrderLoop A k stk' gS' gIP' gOt'

@[simp]
theorem bpInnerOrderLoop_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (stk : List (Matrix (Fin n) (Fin n) ℝ)) (gS gIP gOt : Fin n → ℝ) :
    bpInnerOrderLoop A 0 stk gS gIP gOt = (stk, gS, gIP, gOt) := by
  rfl

@[simp]
theorem bpInnerOrderLoop_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (stk : List (Matrix (Fin n) (Fin n) ℝ)) (gS gIP gOt : Fin n → ℝ) :
    bpInnerOrderLoop A (k + 1) stk gS gIP gOt =
      let gIPtemp := gOt ᵥ* stk.headD 0
      bpInnerOrderLoop A k stk.tail (gS - gIPtemp) (gIP + gIPtemp) (-(gIPtemp ᵥ* A)) := by
  rfl

/-- Single backward period step $t$ of Algorithm 4 (`alg:bp-part2`). -/
noncomputable def bpPart2Step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (numInner : ℕ)
    (h p : Fin n → ℝ) (tape : BPRecordedTape n) (t : ℕ)
    (adj : BPAdjointVariables n) : BPAdjointVariables n :=
  let gI_t := h + adj.gITempNext
  let gBOut_t := p - adj.gITempNext
  let gM_t := adj.gM t - (gI_t ᵥ* A) - adj.gOB
  let gOPrime1 := adj.gOB + (gM_t ᵥ* Matrix.diagonal (tape.kVal t))
  let gR_t := (tape.activeProdItems t).foldl
    (fun acc i ↦ acc + gM_t i • tape.dM_dr t i) (0 : Fin n → ℝ)
  let gI0_t := gI_t + (gR_t ᵥ* tape.dr_dI0 t)
  let gINeed_t := gR_t ᵥ* tape.dr_dINeed t
  let gOPrime_t := gOPrime1 + (gINeed_t ᵥ* A)
  let gITemp_t := (gI0_t ᵥ* tape.dI0_dITemp t) + (gBOut_t ᵥ* tape.dBOut_dITemp t)
  let gOt_init := adj.gO t + gOPrime_t + (adj.gIP ᵥ* (1 - A))
  let (stkAfterInner, gS1, gIP1, gOt_after) :=
    bpInnerOrderLoop A numInner adj.stack1 adj.gS adj.gIP gOt_init
  let dOt_dIPt := stkAfterInner.headD 0
  let stkNext := stkAfterInner.tail
  let gS_next := gS1 - (gOt_after ᵥ* dOt_dIPt)
  let gIP_next := gIP1 + (gOt_after ᵥ* dOt_dIPt)
  let gP_t := gITemp_t
  let gO_next := (tape.procArrivals t).foldl
    (fun g pair ↦
      Function.update g (t - pair.2) (Function.update (g (t - pair.2)) pair.1 (gP_t pair.1)))
    adj.gO
  let gM_next := (tape.prodArrivals t).foldl
    (fun g pair ↦
      Function.update g (t - pair.2) (Function.update (g (t - pair.2)) pair.1 (gP_t pair.1)))
    (Function.update adj.gM t gM_t)
  { stack1 := stkNext, gITempNext := gITemp_t, gIP := gIP_next, gS := gS_next,
    gOB := gOPrime_t, gO := gO_next, gM := gM_next }

theorem bpPart2Step_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (numInner : ℕ)
    (h p : Fin n → ℝ) (tape : BPRecordedTape n) (t : ℕ)
    (adj : BPAdjointVariables n) :
    bpPart2Step A numInner h p tape t adj =
      let gI_t := h + adj.gITempNext
      let gBOut_t := p - adj.gITempNext
      let gM_t := adj.gM t - (gI_t ᵥ* A) - adj.gOB
      let gOPrime1 := adj.gOB + (gM_t ᵥ* Matrix.diagonal (tape.kVal t))
      let gR_t := (tape.activeProdItems t).foldl
        (fun acc i ↦ acc + gM_t i • tape.dM_dr t i) (0 : Fin n → ℝ)
      let gI0_t := gI_t + (gR_t ᵥ* tape.dr_dI0 t)
      let gINeed_t := gR_t ᵥ* tape.dr_dINeed t
      let gOPrime_t := gOPrime1 + (gINeed_t ᵥ* A)
      let gITemp_t := (gI0_t ᵥ* tape.dI0_dITemp t) + (gBOut_t ᵥ* tape.dBOut_dITemp t)
      let gOt_init := adj.gO t + gOPrime_t + (adj.gIP ᵥ* (1 - A))
      let (stkAfterInner, gS1, gIP1, gOt_after) :=
        bpInnerOrderLoop A numInner adj.stack1 adj.gS adj.gIP gOt_init
      let dOt_dIPt := stkAfterInner.headD 0
      let stkNext := stkAfterInner.tail
      let gS_next := gS1 - (gOt_after ᵥ* dOt_dIPt)
      let gIP_next := gIP1 + (gOt_after ᵥ* dOt_dIPt)
      let gP_t := gITemp_t
      let gO_next := (tape.procArrivals t).foldl
        (fun g pair ↦
          Function.update g (t - pair.2) (Function.update (g (t - pair.2)) pair.1 (gP_t pair.1)))
        adj.gO
      let gM_next := (tape.prodArrivals t).foldl
        (fun g pair ↦
          Function.update g (t - pair.2) (Function.update (g (t - pair.2)) pair.1 (gP_t pair.1)))
        (Function.update adj.gM t gM_t)
      { stack1 := stkNext, gITempNext := gITemp_t, gIP := gIP_next, gS := gS_next,
        gOB := gOPrime_t, gO := gO_next, gM := gM_next } := by
  rfl

/-- Backward sweep of Algorithm 4 (`alg:bp-part2`) from period `t` down to `1`. -/
noncomputable def bpPart2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (numInner : ℕ)
    (h p : Fin n → ℝ) (tape : BPRecordedTape n) :
    ℕ → BPAdjointVariables n → BPAdjointVariables n
  | 0, adj => adj
  | t + 1, adj => bpPart2 A numInner h p tape t (bpPart2Step A numInner h p tape (t + 1) adj)

@[simp]
theorem bpPart2_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (numInner : ℕ)
    (h p : Fin n → ℝ) (tape : BPRecordedTape n) (adj : BPAdjointVariables n) :
    bpPart2 A numInner h p tape 0 adj = adj := by
  rfl

@[simp]
theorem bpPart2_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (numInner : ℕ)
    (h p : Fin n → ℝ) (tape : BPRecordedTape n) (t : ℕ) (adj : BPAdjointVariables n) :
    bpPart2 A numInner h p tape (t + 1) adj =
      bpPart2 A numInner h p tape t (bpPart2Step A numInner h p tape (t + 1) adj) := by
  rfl

/-- Sign-repaired Back-Propagation sample-path gradient $\partial C_T^{\mathrm{sum}} / \partial S$
computed by Algorithms 3 and 4 (`alg:bp-part1`, `alg:bp-part2`). -/
noncomputable def bpGradient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) (s : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  let tape := bpPart1 A iInit dOut leadTime h p s T
  (bpPart2 A (bomLayerCount A - 1) h p tape T (initBPAdjointVariables tape.stack1)).gS

theorem bpGradient_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) (s : EuclideanSpace ℝ (Fin n)) :
    bpGradient A iInit dOut leadTime h p T s =
      let tape := bpPart1 A iInit dOut leadTime h p s T
      (bpPart2 A (bomLayerCount A - 1) h p tape T (initBPAdjointVariables tape.stack1)).gS := by
  rfl

/-- Literal unsigned Back-Propagation output from Algorithms 3 and 4 using the un-negated
$\partial r_t / \partial I_t^{\mathrm{need}}$ formula of `main.tex:548`. -/
noncomputable def bpGradientLiteral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) (s : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  let tape := bpPart1Literal A iInit dOut leadTime h p s T
  (bpPart2 A (bomLayerCount A - 1) h p tape T (initBPAdjointVariables tape.stack1)).gS

theorem bpGradientLiteral_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) (s : EuclideanSpace ℝ (Fin n)) :
    bpGradientLiteral A iInit dOut leadTime h p T s =
      let tape := bpPart1Literal A iInit dOut leadTime h p s T
      (bpPart2 A (bomLayerCount A - 1) h p tape T (initBPAdjointVariables tape.stack1)).gS := by
  rfl

end Papers.arxiv_2201_05868
