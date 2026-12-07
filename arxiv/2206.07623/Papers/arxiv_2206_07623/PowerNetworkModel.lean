module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Nadeem, Sebastian A. Nugroho,
   Ahmad F. Taha, "Dynamic State Estimation of Nonlinear Differential Algebraic Equation Models
   of Power Networks", arXiv:2206.07623 (v1), https://arxiv.org/abs/2206.07623. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07623.DescriptorLMI
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Fourth-Order Synchronous Generator Power-Network NDAE Model

Formalization of the nonlinear differential-algebraic equation (NDAE) power-network model in
Section II-A (`arxiv_final.tex:188-260`) and Appendix B (`arxiv_final.tex:778-818`) of
`arXiv:2206.07623v1`:

1. Two-axis 4th-order synchronous generator ODEs Eqs. `(3a)–(3d)` (`arxiv_final.tex:196-202`),
   stator power equations Eqs. `(4a)–(4b)` (`arxiv_final.tex:208-217`), and network power balance
   equations Eqs. `(5a)–(5b)` (`arxiv_final.tex:223-230`).
2. Block matrices `stateMatrixAd`, `nonlinGainFd`, `controlInputBd`, `syncSpeedVec`,
   `stateMatrixAa`, `nonlinGainFa`, `loadInputBa`, nonlinearities `nonlinFd`/`nonlinFa`, and
   compact descriptor matrices `compactZ`, `compactA`, `compactF`, `compactBu`, `compactBq`,
   `compactH`, together with the exact algebraic equivalence theorem
   `powerNetwork_equations_iff_compact_ndae` and trajectory derivative bridge
   `hasDerivAt_compactZ_of_dyn`.

## Main declarations

- `PowerNetwork`, `Bus`, `DynamicIdx`, `AlgebraicIdx`, `AlgRowIdx`, `StateIdx`, `ControlIdx`,
  `LoadRenIdx`, `NonlinDynIdx`, `NonlinAlgIdx`, `NonlinIdx`: canonical power-network carrier and
  index types.
- `IsGeneratorODE`, `IsStatorPowerEq`, `IsPowerBalanceEq`: component equations Eqs. `(3a)–(5b)`.
- `compactZ`, `compactA`, `compactF`, `compactBu`, `compactBq`, `compactH`, `compactNonlin`,
  `powerNetwork_equations_iff_compact_ndae`, `hasDerivAt_compactZ_of_dyn`: compact NDAE matrix
  formulation and exact equivalence theorem.

## Source correspondence

Corresponds to Section II-A (`arxiv_final.tex:188-260`) and Appendix B
(`arxiv_final.tex:778-818`) of `arXiv:2206.07623v1`. Lipschitz operating-box bounds Eq. `(9)`
(`arxiv_final.tex:273`) and Appendix A PMU/disturbance matrices live in `PowerNetworkBounds.lean`.

## Formalization notes

1. In Appendix B (`arxiv_final.tex:817`), `B_d` places `1 ⊘ M` in column 2 and
   `1 ⊘ T'_{d0}` in column 1, swapping the columns relative to `u = [T_Mᵀ, E_fdᵀ]ᵀ`
   (`arxiv_final.tex:235`) and Eqs. `(3b)–(3c)` (`arxiv_final.tex:198-200`). `controlInputBd`
   restores the aligned column placement.
2. In Appendix B (`arxiv_final.tex:795`), `F_{d(4,3)}` divides by `x'_q ⊙ T'_{q0}` rather than
   `x_q ⊙ T'_{q0}` as required by Eq. `(3d)` (`arxiv_final.tex:201`). `nonlinGainFd` uses
   `x_q * T'_{q0}`.
3. In Appendix B (`arxiv_final.tex:813-815`), `B_p` is described as a binary `{0, 1}` selection
   matrix, whereas Eqs. `(5a)–(5b)` (`P_G + P_R - P_L = Σ_P`, `arxiv_final.tex:225-229`) combined
   with `A_p = [-I, O]ᵀ` and `F_a = Blkdiag(F̃_a, I)` requires negative signs `-1` on renewable
   injections `(P_R, Q_R)` and `+1` on load demands `(P_L, Q_L)`.
-/

public section

namespace Papers.arxiv_2206_07623

open Matrix

section IndexAndCarrier

/-- Bus index type for a multi-machine power network partitioned into generator buses `Gen`
and non-generator load buses `Load`. -/
abbrev Bus (Gen Load : Type*) := Gen ⊕ Load

/-- Dynamic state coordinates `x_d = [δᵀ, ωᵀ, E'_qᵀ, E'_dᵀ]ᵀ`. -/
abbrev DynamicIdx (Gen : Type*) := (Gen ⊕ Gen) ⊕ (Gen ⊕ Gen)

/-- Algebraic state coordinates `x_a = [P_Gᵀ, Q_Gᵀ, vᵀ, θᵀ]ᵀ`. -/
abbrev AlgebraicIdx (Gen Load : Type*) := (Gen ⊕ Gen) ⊕ (Bus Gen Load ⊕ Bus Gen Load)

/-- Algebraic equation row ordering grouping stator power rows `(P_G_stator, Q_G_stator)` before
bus power-balance rows `(P_bal_Gen, Q_bal_Gen, P_bal_Load, Q_bal_Load)`. -/
abbrev AlgRowIdx (Gen Load : Type*) := (Gen ⊕ Gen) ⊕ ((Gen ⊕ Gen) ⊕ (Load ⊕ Load))

/-- Compact NDAE state vector index `x = [x_dᵀ, x_aᵀ]ᵀ`. -/
abbrev StateIdx (Gen Load : Type*) := DynamicIdx Gen ⊕ AlgebraicIdx Gen Load

/-- Generator control input coordinates `u = [T_Mᵀ, E_fdᵀ]ᵀ`. -/
abbrev ControlIdx (Gen : Type*) := Gen ⊕ Gen

/-- Renewable and load demand coordinates `q = [P_Rᵀ, Q_Rᵀ, P_Lᵀ, Q_Lᵀ]ᵀ`. -/
abbrev LoadRenIdx (Gen Load : Type*) :=
  (Bus Gen Load ⊕ Bus Gen Load) ⊕ (Bus Gen Load ⊕ Bus Gen Load)

/-- Nonlinearities `f_d(x)` in the generator differential equations. -/
abbrev NonlinDynIdx (Gen : Type*) := Gen ⊕ (Gen ⊕ Gen)

/-- Nonlinearities `f_a(x)` in the algebraic stator and power-flow equations. -/
abbrev NonlinAlgIdx (Gen Load : Type*) :=
  (((Gen ⊕ Gen) ⊕ (Gen ⊕ Gen)) ⊕ Gen) ⊕ ((Gen ⊕ Gen) ⊕ (Load ⊕ Load))

/-- Stacked nonlinearity index `f(x) = [f_d(x)ᵀ, f_a(x)ᵀ]ᵀ`. -/
abbrev NonlinIdx (Gen Load : Type*) := NonlinDynIdx Gen ⊕ NonlinAlgIdx Gen Load

/-- Direct `DecidableEq` shortcut on `DynamicIdx Gen`. -/
scoped instance instDecidableEqDynamicIdx {Gen : Type*} [DecidableEq Gen] :
    DecidableEq (DynamicIdx Gen) := inferInstance

/-- Direct `DecidableEq` shortcut on `AlgebraicIdx Gen Load`. -/
scoped instance instDecidableEqAlgebraicIdx {Gen Load : Type*} [DecidableEq Gen]
    [DecidableEq Load] : DecidableEq (AlgebraicIdx Gen Load) := inferInstance

/-- Direct `DecidableEq` shortcut on `StateIdx Gen Load`. -/
scoped instance instDecidableEqStateIdx {Gen Load : Type*} [DecidableEq Gen] [DecidableEq Load] :
    DecidableEq (StateIdx Gen Load) := inferInstance

/-- Direct `DecidableEq` shortcut on `LoadRenIdx Gen Load`. -/
scoped instance instDecidableEqLoadRenIdx {Gen Load : Type*} [DecidableEq Gen] [DecidableEq Load] :
    DecidableEq (LoadRenIdx Gen Load) := inferInstance

/-- Direct `DecidableEq` shortcut on `NonlinAlgIdx Gen Load`. -/
scoped instance instDecidableEqNonlinAlgIdx {Gen Load : Type*} [DecidableEq Gen]
    [DecidableEq Load] : DecidableEq (NonlinAlgIdx Gen Load) :=
  @instDecidableEqSum _ _
    (@instDecidableEqSum _ _
      (@instDecidableEqSum _ _ inferInstance inferInstance) inferInstance)
    (@instDecidableEqSum _ _ inferInstance inferInstance)

/-- Direct `DecidableEq` shortcut on `NonlinIdx Gen Load`. -/
scoped instance instDecidableEqNonlinIdx {Gen Load : Type*} [DecidableEq Gen] [DecidableEq Load] :
    DecidableEq (NonlinIdx Gen Load) :=
  @instDecidableEqSum _ _ inferInstance (instDecidableEqNonlinAlgIdx (Gen := Gen) (Load := Load))

/-- Canonical permutation identifying `Bus Gen Load ⊕ Bus Gen Load` with the partitioned
power-balance row blocks `(Gen ⊕ Gen) ⊕ (Load ⊕ Load)`. -/
def busToPowerEqEquiv (Gen Load : Type*) :
    Bus Gen Load ⊕ Bus Gen Load ≃ (Gen ⊕ Gen) ⊕ (Load ⊕ Load) where
  toFun
    | Sum.inl (Sum.inl g) => Sum.inl (Sum.inl g)
    | Sum.inl (Sum.inr l) => Sum.inr (Sum.inl l)
    | Sum.inr (Sum.inl g) => Sum.inl (Sum.inr g)
    | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr l)
  invFun
    | Sum.inl (Sum.inl g) => Sum.inl (Sum.inl g)
    | Sum.inl (Sum.inr g) => Sum.inr (Sum.inl g)
    | Sum.inr (Sum.inl l) => Sum.inl (Sum.inr l)
    | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr l)
  left_inv x := by rcases x with (g | l) | (g | l) <;> rfl
  right_inv x := by rcases x with (g | g) | (l | l) <;> rfl

/-- Algebraic row reindexing equivalence between `AlgebraicIdx` and `AlgRowIdx`. -/
def algRowEquiv (Gen Load : Type*) : AlgebraicIdx Gen Load ≃ AlgRowIdx Gen Load :=
  (Equiv.refl (Gen ⊕ Gen)).sumCongr (busToPowerEqEquiv Gen Load)

/-- Physical machine parameters and network admittance matrices of a multi-machine power grid
with two-axis 4th-order synchronous generators. -/
structure PowerNetwork (Gen Load : Type*) where
  /-- Generator rotor inertia constant `M_i > 0`. -/
  inertia : Gen → ℝ
  /-- Generator damping coefficient `D_i`. -/
  damping : Gen → ℝ
  /-- Open-circuit `d`-axis transient time constant `T'_{d0i} > 0`. -/
  td0 : Gen → ℝ
  /-- Open-circuit `q`-axis transient time constant `T'_{q0i} > 0`. -/
  tq0 : Gen → ℝ
  /-- Synchronous `d`-axis reactance `x_{di}`. -/
  xd : Gen → ℝ
  /-- Transient `d`-axis reactance `x'_{di} > 0`. -/
  xd' : Gen → ℝ
  /-- Synchronous `q`-axis reactance `x_{qi} > 0`. -/
  xq : Gen → ℝ
  /-- Transient `q`-axis reactance `x'_{qi}`. -/
  xq' : Gen → ℝ
  /-- Network bus conductance matrix `G_{ij}`. -/
  conductance : Matrix (Bus Gen Load) (Bus Gen Load) ℝ
  /-- Network bus susceptance matrix `B_{ij}`. -/
  susceptance : Matrix (Bus Gen Load) (Bus Gen Load) ℝ
  /-- Positivity of rotor inertia constants. -/
  hInertia : ∀ i, 0 < inertia i
  /-- Positivity of `d`-axis open-circuit time constants. -/
  hTd0 : ∀ i, 0 < td0 i
  /-- Positivity of `q`-axis open-circuit time constants. -/
  hTq0 : ∀ i, 0 < tq0 i
  /-- Positivity of `d`-axis transient reactances. -/
  hXd' : ∀ i, 0 < xd' i
  /-- Positivity of `q`-axis synchronous reactances. -/
  hXq : ∀ i, 0 < xq i

section VectorAccessors

variable {Gen Load : Type*}

/-- Rotor angle `δ` from a dynamic state vector `x_d`. -/
def dynDelta (xd : DynamicIdx Gen → ℝ) (i : Gen) : ℝ := xd (Sum.inl (Sum.inl i))

/-- Rotor frequency `ω` from a dynamic state vector `x_d`. -/
def dynOmega (xd : DynamicIdx Gen → ℝ) (i : Gen) : ℝ := xd (Sum.inl (Sum.inr i))

/-- Quadrature-axis transient voltage `E'_q` from a dynamic state vector `x_d`. -/
def dynEq' (xd : DynamicIdx Gen → ℝ) (i : Gen) : ℝ := xd (Sum.inr (Sum.inl i))

/-- Direct-axis transient voltage `E'_d` from a dynamic state vector `x_d`. -/
def dynEd' (xd : DynamicIdx Gen → ℝ) (i : Gen) : ℝ := xd (Sum.inr (Sum.inr i))

/-- Assemble a dynamic state vector `x_d = [δᵀ, ωᵀ, E'_qᵀ, E'_dᵀ]ᵀ`. -/
def mkDynVec (δ ω eq' ed' : Gen → ℝ) : DynamicIdx Gen → ℝ :=
  Sum.elim (Sum.elim δ ω) (Sum.elim eq' ed')

/-- Definitional unfolding of `dynDelta`. -/
theorem dynDelta_def (xd : DynamicIdx Gen → ℝ) (i : Gen) :
    dynDelta xd i = xd (Sum.inl (Sum.inl i)) := by rfl

/-- Definitional unfolding of `dynOmega`. -/
theorem dynOmega_def (xd : DynamicIdx Gen → ℝ) (i : Gen) :
    dynOmega xd i = xd (Sum.inl (Sum.inr i)) := by rfl

/-- Definitional unfolding of `dynEq'`. -/
theorem dynEq'_def (xd : DynamicIdx Gen → ℝ) (i : Gen) :
    dynEq' xd i = xd (Sum.inr (Sum.inl i)) := by rfl

/-- Definitional unfolding of `dynEd'`. -/
theorem dynEd'_def (xd : DynamicIdx Gen → ℝ) (i : Gen) :
    dynEd' xd i = xd (Sum.inr (Sum.inr i)) := by rfl

@[simp] theorem dynDelta_mkDynVec (δ ω eq' ed' : Gen → ℝ) (i : Gen) :
    dynDelta (mkDynVec δ ω eq' ed') i = δ i := by rfl

@[simp] theorem dynOmega_mkDynVec (δ ω eq' ed' : Gen → ℝ) (i : Gen) :
    dynOmega (mkDynVec δ ω eq' ed') i = ω i := by rfl

@[simp] theorem dynEq'_mkDynVec (δ ω eq' ed' : Gen → ℝ) (i : Gen) :
    dynEq' (mkDynVec δ ω eq' ed') i = eq' i := by rfl

@[simp] theorem dynEd'_mkDynVec (δ ω eq' ed' : Gen → ℝ) (i : Gen) :
    dynEd' (mkDynVec δ ω eq' ed') i = ed' i := by rfl

/-- Generator active power `P_G` from an algebraic state vector `x_a`. -/
def algPG (xa : AlgebraicIdx Gen Load → ℝ) (i : Gen) : ℝ := xa (Sum.inl (Sum.inl i))

/-- Generator reactive power `Q_G` from an algebraic state vector `x_a`. -/
def algQG (xa : AlgebraicIdx Gen Load → ℝ) (i : Gen) : ℝ := xa (Sum.inl (Sum.inr i))

/-- Bus voltage magnitude `v` from an algebraic state vector `x_a`. -/
def algV (xa : AlgebraicIdx Gen Load → ℝ) (b : Bus Gen Load) : ℝ := xa (Sum.inr (Sum.inl b))

/-- Bus voltage phase angle `θ` from an algebraic state vector `x_a`. -/
def algTheta (xa : AlgebraicIdx Gen Load → ℝ) (b : Bus Gen Load) : ℝ := xa (Sum.inr (Sum.inr b))

/-- Assemble an algebraic state vector `x_a = [P_Gᵀ, Q_Gᵀ, vᵀ, θᵀ]ᵀ`. -/
def mkAlgVec (pG qG : Gen → ℝ) (v θ : Bus Gen Load → ℝ) : AlgebraicIdx Gen Load → ℝ :=
  Sum.elim (Sum.elim pG qG) (Sum.elim v θ)

/-- Definitional unfolding of `algPG`. -/
theorem algPG_def (xa : AlgebraicIdx Gen Load → ℝ) (i : Gen) :
    algPG xa i = xa (Sum.inl (Sum.inl i)) := by rfl

/-- Definitional unfolding of `algQG`. -/
theorem algQG_def (xa : AlgebraicIdx Gen Load → ℝ) (i : Gen) :
    algQG xa i = xa (Sum.inl (Sum.inr i)) := by rfl

/-- Definitional unfolding of `algV`. -/
theorem algV_def (xa : AlgebraicIdx Gen Load → ℝ) (b : Bus Gen Load) :
    algV xa b = xa (Sum.inr (Sum.inl b)) := by rfl

/-- Definitional unfolding of `algTheta`. -/
theorem algTheta_def (xa : AlgebraicIdx Gen Load → ℝ) (b : Bus Gen Load) :
    algTheta xa b = xa (Sum.inr (Sum.inr b)) := by rfl

@[simp] theorem algPG_mkAlgVec (pG qG : Gen → ℝ) (v θ : Bus Gen Load → ℝ) (i : Gen) :
    algPG (mkAlgVec pG qG v θ) i = pG i := by rfl

@[simp] theorem algQG_mkAlgVec (pG qG : Gen → ℝ) (v θ : Bus Gen Load → ℝ) (i : Gen) :
    algQG (mkAlgVec pG qG v θ) i = qG i := by rfl

@[simp] theorem algV_mkAlgVec (pG qG : Gen → ℝ) (v θ : Bus Gen Load → ℝ) (b : Bus Gen Load) :
    algV (mkAlgVec pG qG v θ) b = v b := by rfl

@[simp] theorem algTheta_mkAlgVec (pG qG : Gen → ℝ) (v θ : Bus Gen Load → ℝ) (b : Bus Gen Load) :
    algTheta (mkAlgVec pG qG v θ) b = θ b := by rfl

/-- Mechanical torque `T_M` from control input `u`. -/
def ctrlTM (u : ControlIdx Gen → ℝ) (i : Gen) : ℝ := u (Sum.inl i)

/-- Field voltage `E_fd` from control input `u`. -/
def ctrlEfd (u : ControlIdx Gen → ℝ) (i : Gen) : ℝ := u (Sum.inr i)

/-- Assemble a control input vector `u = [T_Mᵀ, E_fdᵀ]ᵀ`. -/
def mkControlVec (tM eFd : Gen → ℝ) : ControlIdx Gen → ℝ := Sum.elim tM eFd

/-- Definitional unfolding of `mkControlVec`. -/
theorem mkControlVec_def (tM eFd : Gen → ℝ) :
    mkControlVec tM eFd = Sum.elim tM eFd := by rfl

@[simp] theorem ctrlTM_mkControlVec (tM eFd : Gen → ℝ) (i : Gen) :
    ctrlTM (mkControlVec tM eFd) i = tM i := by rfl

@[simp] theorem ctrlEfd_mkControlVec (tM eFd : Gen → ℝ) (i : Gen) :
    ctrlEfd (mkControlVec tM eFd) i = eFd i := by rfl

/-- Renewable active power `P_R` from load/renewable vector `q`. -/
def loadRenPR (q : LoadRenIdx Gen Load → ℝ) (b : Bus Gen Load) : ℝ := q (Sum.inl (Sum.inl b))

/-- Renewable reactive power `Q_R` from load/renewable vector `q`. -/
def loadRenQR (q : LoadRenIdx Gen Load → ℝ) (b : Bus Gen Load) : ℝ := q (Sum.inl (Sum.inr b))

/-- Active load demand `P_L` from load/renewable vector `q`. -/
def loadRenPL (q : LoadRenIdx Gen Load → ℝ) (b : Bus Gen Load) : ℝ := q (Sum.inr (Sum.inl b))

/-- Reactive load demand `Q_L` from load/renewable vector `q`. -/
def loadRenQL (q : LoadRenIdx Gen Load → ℝ) (b : Bus Gen Load) : ℝ := q (Sum.inr (Sum.inr b))

/-- Assemble a load/renewable vector `q = [P_Rᵀ, Q_Rᵀ, P_Lᵀ, Q_Lᵀ]ᵀ`. -/
def mkLoadRenVec (pR qR pL qL : Bus Gen Load → ℝ) : LoadRenIdx Gen Load → ℝ :=
  Sum.elim (Sum.elim pR qR) (Sum.elim pL qL)

/-- Definitional unfolding of `mkLoadRenVec`. -/
theorem mkLoadRenVec_def (pR qR pL qL : Bus Gen Load → ℝ) :
    mkLoadRenVec pR qR pL qL = Sum.elim (Sum.elim pR qR) (Sum.elim pL qL) := by rfl

@[simp] theorem loadRenPR_mkLoadRenVec (pR qR pL qL : Bus Gen Load → ℝ) (b : Bus Gen Load) :
    loadRenPR (mkLoadRenVec pR qR pL qL) b = pR b := by rfl

@[simp] theorem loadRenQR_mkLoadRenVec (pR qR pL qL : Bus Gen Load → ℝ) (b : Bus Gen Load) :
    loadRenQR (mkLoadRenVec pR qR pL qL) b = qR b := by rfl

@[simp] theorem loadRenPL_mkLoadRenVec (pR qR pL qL : Bus Gen Load → ℝ) (b : Bus Gen Load) :
    loadRenPL (mkLoadRenVec pR qR pL qL) b = pL b := by rfl

@[simp] theorem loadRenQL_mkLoadRenVec (pR qR pL qL : Bus Gen Load → ℝ) (b : Bus Gen Load) :
    loadRenQL (mkLoadRenVec pR qR pL qL) b = qL b := by rfl

end VectorAccessors

end IndexAndCarrier

section ScalarEquations

variable {Gen Load : Type*} [Fintype Gen] [Fintype Load]

/-- Fourth-order synchronous generator differential equations at a single instant, with `xd'`
representing `d(x_d)/dt`. -/
def IsGeneratorODE (net : PowerNetwork Gen Load) (ω₀ : ℝ)
    (xd xd' : DynamicIdx Gen → ℝ) (xa : AlgebraicIdx Gen Load → ℝ)
    (u : ControlIdx Gen → ℝ) : Prop :=
  ∀ i : Gen,
    dynDelta xd' i = dynOmega xd i - ω₀ ∧
    net.inertia i * dynOmega xd' i =
      ctrlTM u i - algPG xa i - net.damping i * (dynOmega xd i - ω₀) ∧
    net.td0 i * dynEq' xd' i =
      -(net.xd i / net.xd' i) * dynEq' xd i +
        ((net.xd i - net.xd' i) / net.xd' i) * algV xa (Sum.inl i) *
          Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)) +
        ctrlEfd u i ∧
    net.tq0 i * dynEd' xd' i =
      -dynEd' xd i +
        ((net.xq i - net.xq' i) / net.xq i) * algV xa (Sum.inl i) *
          Real.sin (dynDelta xd i - algTheta xa (Sum.inl i))

/-- Synchronous generator stator active and reactive power algebraic equations. -/
def IsStatorPowerEq (net : PowerNetwork Gen Load)
    (xd : DynamicIdx Gen → ℝ) (xa : AlgebraicIdx Gen Load → ℝ) : Prop :=
  ∀ i : Gen,
    algPG xa i =
      (1 / net.xd' i) * dynEq' xd i * algV xa (Sum.inl i) *
          Real.sin (dynDelta xd i - algTheta xa (Sum.inl i)) -
        ((net.xq i - net.xd' i) / (2 * net.xd' i * net.xq i)) * algV xa (Sum.inl i) ^ 2 *
          Real.sin (2 * (dynDelta xd i - algTheta xa (Sum.inl i))) ∧
    algQG xa i =
      (1 / net.xd' i) * dynEq' xd i * algV xa (Sum.inl i) *
          Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)) -
        ((net.xd' i + net.xq i) / (2 * net.xd' i * net.xq i)) * algV xa (Sum.inl i) ^ 2 -
        ((net.xq i - net.xd' i) / (2 * net.xd' i * net.xq i)) * algV xa (Sum.inl i) ^ 2 *
          Real.cos (2 * (dynDelta xd i - algTheta xa (Sum.inl i)))

/-- Active power flow injection sum at bus `i`:
`∑ j, v_i v_j (G_{ij} cos(θ_i - θ_j) + B_{ij} sin(θ_i - θ_j))`. -/
noncomputable def activePowerFlow (net : PowerNetwork Gen Load) (v θ : Bus Gen Load → ℝ)
    (i : Bus Gen Load) : ℝ :=
  ∑ j : Bus Gen Load,
    v i * v j * (net.conductance i j * Real.cos (θ i - θ j) +
      net.susceptance i j * Real.sin (θ i - θ j))

/-- Definitional unfolding of `activePowerFlow`. -/
theorem activePowerFlow_def (net : PowerNetwork Gen Load) (v θ : Bus Gen Load → ℝ)
    (i : Bus Gen Load) :
    activePowerFlow net v θ i =
      ∑ j : Bus Gen Load,
        v i * v j * (net.conductance i j * Real.cos (θ i - θ j) +
          net.susceptance i j * Real.sin (θ i - θ j)) := by rfl

/-- Reactive power flow injection sum at bus `i`:
`∑ j, v_i v_j (G_{ij} sin(θ_i - θ_j) - B_{ij} cos(θ_i - θ_j))`. -/
noncomputable def reactivePowerFlow (net : PowerNetwork Gen Load) (v θ : Bus Gen Load → ℝ)
    (i : Bus Gen Load) : ℝ :=
  ∑ j : Bus Gen Load,
    v i * v j * (net.conductance i j * Real.sin (θ i - θ j) -
      net.susceptance i j * Real.cos (θ i - θ j))

/-- Definitional unfolding of `reactivePowerFlow`. -/
theorem reactivePowerFlow_def (net : PowerNetwork Gen Load) (v θ : Bus Gen Load → ℝ)
    (i : Bus Gen Load) :
    reactivePowerFlow net v θ i =
      ∑ j : Bus Gen Load,
        v i * v j * (net.conductance i j * Real.sin (θ i - θ j) -
          net.susceptance i j * Real.cos (θ i - θ j)) := by rfl

/-- Network active and reactive power balance equations at generator buses `i : Gen` and load
buses `j : Load` (where `P_G = Q_G = P_R = Q_R = 0`). -/
def IsPowerBalanceEq (net : PowerNetwork Gen Load)
    (xa : AlgebraicIdx Gen Load → ℝ) (q : LoadRenIdx Gen Load → ℝ) : Prop :=
  (∀ i : Gen,
    algPG xa i + loadRenPR q (Sum.inl i) - loadRenPL q (Sum.inl i) =
      activePowerFlow net (algV xa) (algTheta xa) (Sum.inl i) ∧
    algQG xa i + loadRenQR q (Sum.inl i) - loadRenQL q (Sum.inl i) =
      reactivePowerFlow net (algV xa) (algTheta xa) (Sum.inl i)) ∧
  (∀ j : Load,
    -loadRenPL q (Sum.inr j) = activePowerFlow net (algV xa) (algTheta xa) (Sum.inr j) ∧
    -loadRenQL q (Sum.inr j) = reactivePowerFlow net (algV xa) (algTheta xa) (Sum.inr j))

omit [Fintype Gen] [Fintype Load] in
/-- Definitional unfolding of `IsGeneratorODE`. -/
theorem isGeneratorODE_def (net : PowerNetwork Gen Load) (ω₀ : ℝ)
    (xd xd' : DynamicIdx Gen → ℝ) (xa : AlgebraicIdx Gen Load → ℝ)
    (u : ControlIdx Gen → ℝ) :
    IsGeneratorODE net ω₀ xd xd' xa u ↔
      ∀ i : Gen,
        dynDelta xd' i = dynOmega xd i - ω₀ ∧
        net.inertia i * dynOmega xd' i =
          ctrlTM u i - algPG xa i - net.damping i * (dynOmega xd i - ω₀) ∧
        net.td0 i * dynEq' xd' i =
          -(net.xd i / net.xd' i) * dynEq' xd i +
            ((net.xd i - net.xd' i) / net.xd' i) * algV xa (Sum.inl i) *
              Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)) +
            ctrlEfd u i ∧
        net.tq0 i * dynEd' xd' i =
          -dynEd' xd i +
            ((net.xq i - net.xq' i) / net.xq i) * algV xa (Sum.inl i) *
              Real.sin (dynDelta xd i - algTheta xa (Sum.inl i)) := by rfl

omit [Fintype Gen] [Fintype Load] in
/-- Definitional unfolding of `IsStatorPowerEq`. -/
theorem isStatorPowerEq_def (net : PowerNetwork Gen Load)
    (xd : DynamicIdx Gen → ℝ) (xa : AlgebraicIdx Gen Load → ℝ) :
    IsStatorPowerEq net xd xa ↔
      ∀ i : Gen,
        algPG xa i =
          (1 / net.xd' i) * dynEq' xd i * algV xa (Sum.inl i) *
              Real.sin (dynDelta xd i - algTheta xa (Sum.inl i)) -
            ((net.xq i - net.xd' i) / (2 * net.xd' i * net.xq i)) * algV xa (Sum.inl i) ^ 2 *
              Real.sin (2 * (dynDelta xd i - algTheta xa (Sum.inl i))) ∧
        algQG xa i =
          (1 / net.xd' i) * dynEq' xd i * algV xa (Sum.inl i) *
              Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)) -
            ((net.xd' i + net.xq i) / (2 * net.xd' i * net.xq i)) * algV xa (Sum.inl i) ^ 2 -
            ((net.xq i - net.xd' i) / (2 * net.xd' i * net.xq i)) * algV xa (Sum.inl i) ^ 2 *
              Real.cos (2 * (dynDelta xd i - algTheta xa (Sum.inl i))) := by rfl

/-- Definitional unfolding of `IsPowerBalanceEq`. -/
theorem isPowerBalanceEq_def (net : PowerNetwork Gen Load)
    (xa : AlgebraicIdx Gen Load → ℝ) (q : LoadRenIdx Gen Load → ℝ) :
    IsPowerBalanceEq net xa q ↔
      (∀ i : Gen,
        algPG xa i + loadRenPR q (Sum.inl i) - loadRenPL q (Sum.inl i) =
          activePowerFlow net (algV xa) (algTheta xa) (Sum.inl i) ∧
        algQG xa i + loadRenQR q (Sum.inl i) - loadRenQL q (Sum.inl i) =
          reactivePowerFlow net (algV xa) (algTheta xa) (Sum.inl i)) ∧
      (∀ j : Load,
        -loadRenPL q (Sum.inr j) = activePowerFlow net (algV xa) (algTheta xa) (Sum.inr j) ∧
        -loadRenQL q (Sum.inr j) =
          reactivePowerFlow net (algV xa) (algTheta xa) (Sum.inr j)) := by rfl

end ScalarEquations

section MatrixRepresentation

variable {Gen Load : Type*} [Fintype Gen] [Fintype Load] [DecidableEq Gen] [DecidableEq Load]

/-- Dynamic state linear matrix `A_d` for the 4th-order synchronous generator block. -/
noncomputable def stateMatrixAd (net : PowerNetwork Gen Load) :
    Matrix (DynamicIdx Gen) (DynamicIdx Gen) ℝ :=
  fromBlocks
    (fromBlocks (0 : Matrix Gen Gen ℝ) (1 : Matrix Gen Gen ℝ)
      (0 : Matrix Gen Gen ℝ) (-diagonal (fun i ↦ net.damping i / net.inertia i)))
    (0 : Matrix (Gen ⊕ Gen) (Gen ⊕ Gen) ℝ)
    (0 : Matrix (Gen ⊕ Gen) (Gen ⊕ Gen) ℝ)
    (fromBlocks (-diagonal (fun i ↦ net.xd i / (net.xd' i * net.td0 i))) (0 : Matrix Gen Gen ℝ)
      (0 : Matrix Gen Gen ℝ) (-diagonal (fun i ↦ 1 / net.tq0 i)))

/-- Dynamic nonlinearity coupling matrix `F_d` with denominator `x_q * T'_{q0}` on the `d`-axis
transient voltage block. -/
noncomputable def nonlinGainFd (net : PowerNetwork Gen Load) :
    Matrix (DynamicIdx Gen) (NonlinDynIdx Gen) ℝ :=
  fromRows
    (fromRows
      (0 : Matrix Gen (NonlinDynIdx Gen) ℝ)
      (fromCols (-diagonal (fun i ↦ 1 / net.inertia i))
        (0 : Matrix Gen (Gen ⊕ Gen) ℝ)))
    (fromRows
      (fromCols (0 : Matrix Gen Gen ℝ)
        (fromCols (diagonal (fun i ↦ (net.xd i - net.xd' i) / (net.xd' i * net.td0 i)))
          (0 : Matrix Gen Gen ℝ)))
      (fromCols (0 : Matrix Gen Gen ℝ)
        (fromCols (0 : Matrix Gen Gen ℝ)
          (diagonal (fun i ↦ (net.xq i - net.xq' i) / (net.xq i * net.tq0 i))))))

omit [Fintype Gen] [Fintype Load] [DecidableEq Load] in
/-- Definitional unfolding of `nonlinGainFd`. -/
theorem nonlinGainFd_def (net : PowerNetwork Gen Load) :
    nonlinGainFd net =
      fromRows
        (fromRows
          (0 : Matrix Gen (NonlinDynIdx Gen) ℝ)
          (fromCols (-diagonal (fun i ↦ 1 / net.inertia i))
            (0 : Matrix Gen (Gen ⊕ Gen) ℝ)))
        (fromRows
          (fromCols (0 : Matrix Gen Gen ℝ)
            (fromCols (diagonal (fun i ↦ (net.xd i - net.xd' i) / (net.xd' i * net.td0 i)))
              (0 : Matrix Gen Gen ℝ)))
          (fromCols (0 : Matrix Gen Gen ℝ)
            (fromCols (0 : Matrix Gen Gen ℝ)
              (diagonal (fun i ↦ (net.xq i - net.xq' i) / (net.xq i * net.tq0 i)))))) := by rfl

/-- Generator control input matrix `B_d` mapping `u = [T_Mᵀ, E_fdᵀ]ᵀ` into `ω̇` and `Ė'_q`. -/
noncomputable def controlInputBd (net : PowerNetwork Gen Load) :
    Matrix (DynamicIdx Gen) (ControlIdx Gen) ℝ :=
  fromRows
    (fromRows (0 : Matrix Gen (ControlIdx Gen) ℝ)
      (fromCols (diagonal (fun i ↦ 1 / net.inertia i)) (0 : Matrix Gen Gen ℝ)))
    (fromRows
      (fromCols (0 : Matrix Gen Gen ℝ) (diagonal (fun i ↦ 1 / net.td0 i)))
      (0 : Matrix Gen (ControlIdx Gen) ℝ))

omit [Fintype Gen] [Fintype Load] [DecidableEq Load] in
/-- Definitional unfolding of `controlInputBd`. -/
theorem controlInputBd_def (net : PowerNetwork Gen Load) :
    controlInputBd net =
      fromRows
        (fromRows (0 : Matrix Gen (ControlIdx Gen) ℝ)
          (fromCols (diagonal (fun i ↦ 1 / net.inertia i)) (0 : Matrix Gen Gen ℝ)))
        (fromRows
          (fromCols (0 : Matrix Gen Gen ℝ) (diagonal (fun i ↦ 1 / net.td0 i)))
          (0 : Matrix Gen (ControlIdx Gen) ℝ)) := by rfl

/-- Synchronous-speed affine coefficient vector `h = [-1ᵀ, (D ⊘ M)ᵀ, 0, 0]ᵀ`. -/
noncomputable def syncSpeedVec (net : PowerNetwork Gen Load) : DynamicIdx Gen → ℝ :=
  mkDynVec (fun _ ↦ -1) (fun i ↦ net.damping i / net.inertia i) (fun _ ↦ 0) (fun _ ↦ 0)

/-- Nonlinear dynamic state vector `f_d(x_d, x_a) = [P_G; v cos(δ - θ); v sin(δ - θ)]`. -/
noncomputable def nonlinFd (xd : DynamicIdx Gen → ℝ) (xa : AlgebraicIdx Gen Load → ℝ) :
    NonlinDynIdx Gen → ℝ :=
  Sum.elim (algPG xa)
    (Sum.elim
      (fun i ↦ algV xa (Sum.inl i) * Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)))
      (fun i ↦ algV xa (Sum.inl i) * Real.sin (dynDelta xd i - algTheta xa (Sum.inl i))))

/-- Definitional unfolding of `nonlinFd`. -/
theorem nonlinFd_def {Gen Load : Type*} (xd : DynamicIdx Gen → ℝ)
    (xa : AlgebraicIdx Gen Load → ℝ) :
    nonlinFd xd xa =
      Sum.elim (algPG xa)
        (Sum.elim
          (fun i ↦ algV xa (Sum.inl i) * Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)))
          (fun i ↦ algV xa (Sum.inl i) * Real.sin (dynDelta xd i - algTheta xa (Sum.inl i)))) := by
  rfl

/-- Generator stator nonlinearity gain block `F̃_a`. -/
noncomputable def nonlinGainFaTilde (net : PowerNetwork Gen Load) :
    Matrix (Gen ⊕ Gen) (((Gen ⊕ Gen) ⊕ (Gen ⊕ Gen)) ⊕ Gen) ℝ :=
  let row1 : Matrix Gen (((Gen ⊕ Gen) ⊕ (Gen ⊕ Gen)) ⊕ Gen) ℝ :=
    fromCols
      (fromCols
        (fromCols (diagonal (fun i ↦ 1 / net.xd' i))
          (diagonal (fun i ↦ (net.xd' i - net.xq i) / (2 * net.xd' i * net.xq i))))
        (0 : Matrix Gen (Gen ⊕ Gen) ℝ))
      (0 : Matrix Gen Gen ℝ)
  let row2 : Matrix Gen (((Gen ⊕ Gen) ⊕ (Gen ⊕ Gen)) ⊕ Gen) ℝ :=
    fromCols
      (fromCols (0 : Matrix Gen (Gen ⊕ Gen) ℝ)
        (fromCols (diagonal (fun i ↦ 1 / net.xd' i))
          (-diagonal (fun i ↦ (net.xd' i + net.xq i) / (2 * net.xd' i * net.xq i)))))
      (diagonal (fun i ↦ (net.xd' i - net.xq i) / (2 * net.xd' i * net.xq i)))
  fromRows row1 row2

/-- Raw algebraic linear matrix in partitioned stator/power-balance row order `AlgRowIdx`. -/
def rawStateMatrixAa :
    Matrix (AlgRowIdx Gen Load) (AlgebraicIdx Gen Load) ℝ :=
  fromBlocks
    (-1 : Matrix (Gen ⊕ Gen) (Gen ⊕ Gen) ℝ)
    (0 : Matrix (Gen ⊕ Gen) (Bus Gen Load ⊕ Bus Gen Load) ℝ)
    (fromRows (-1 : Matrix (Gen ⊕ Gen) (Gen ⊕ Gen) ℝ)
      (0 : Matrix (Load ⊕ Load) (Gen ⊕ Gen) ℝ))
    (0 : Matrix ((Gen ⊕ Gen) ⊕ (Load ⊕ Load)) (Bus Gen Load ⊕ Bus Gen Load) ℝ)

/-- Raw algebraic nonlinearity gain matrix `F_a = Blkdiag(F̃_a, I)` in `AlgRowIdx` row order. -/
noncomputable def rawNonlinGainFa (net : PowerNetwork Gen Load) :
    Matrix (AlgRowIdx Gen Load) (NonlinAlgIdx Gen Load) ℝ :=
  fromBlocks (nonlinGainFaTilde net) 0 0 (1 : Matrix ((Gen ⊕ Gen) ⊕ (Load ⊕ Load)) _ ℝ)

/-- Signed selection matrix `B_p` in `AlgRowIdx` row order (`-1` on `(P_R, Q_R)` at generator
buses, `+1` on `(P_L, Q_L)` at all buses). -/
def rawLoadSelectionBp :
    Matrix ((Gen ⊕ Gen) ⊕ (Load ⊕ Load)) (LoadRenIdx Gen Load) ℝ :=
  let genInL : Matrix Gen (Bus Gen Load) ℝ := fromCols (-1 : Matrix Gen Gen ℝ) 0
  let genLoadL : Matrix Gen (Bus Gen Load) ℝ := fromCols (1 : Matrix Gen Gen ℝ) 0
  let loadLoadR : Matrix Load (Bus Gen Load) ℝ := fromCols 0 (1 : Matrix Load Load ℝ)
  fromRows
    (fromCols (fromBlocks genInL 0 0 genInL) (fromBlocks genLoadL 0 0 genLoadL))
    (fromCols (0 : Matrix (Load ⊕ Load) (Bus Gen Load ⊕ Bus Gen Load) ℝ)
      (fromBlocks loadLoadR 0 0 loadLoadR))

omit [Fintype Gen] [Fintype Load] in
/-- Definitional unfolding of `rawLoadSelectionBp`. -/
theorem rawLoadSelectionBp_def :
    (rawLoadSelectionBp : Matrix ((Gen ⊕ Gen) ⊕ (Load ⊕ Load)) (LoadRenIdx Gen Load) ℝ) =
      let genInL : Matrix Gen (Bus Gen Load) ℝ := fromCols (-1 : Matrix Gen Gen ℝ) 0
      let genLoadL : Matrix Gen (Bus Gen Load) ℝ := fromCols (1 : Matrix Gen Gen ℝ) 0
      let loadLoadR : Matrix Load (Bus Gen Load) ℝ := fromCols 0 (1 : Matrix Load Load ℝ)
      fromRows
        (fromCols (fromBlocks genInL 0 0 genInL) (fromBlocks genLoadL 0 0 genLoadL))
        (fromCols (0 : Matrix (Load ⊕ Load) (Bus Gen Load ⊕ Bus Gen Load) ℝ)
          (fromBlocks loadLoadR 0 0 loadLoadR)) := by
  rfl

/-- Raw algebraic load/renewable input matrix `B_a = [0; B_p]` in `AlgRowIdx` row order. -/
def rawLoadInputBa : Matrix (AlgRowIdx Gen Load) (LoadRenIdx Gen Load) ℝ :=
  fromRows (0 : Matrix (Gen ⊕ Gen) (LoadRenIdx Gen Load) ℝ) rawLoadSelectionBp

omit [Fintype Gen] [Fintype Load] in
/-- Definitional unfolding of `rawLoadInputBa`. -/
theorem rawLoadInputBa_def :
    (rawLoadInputBa : Matrix (AlgRowIdx Gen Load) (LoadRenIdx Gen Load) ℝ) =
      fromRows (0 : Matrix (Gen ⊕ Gen) (LoadRenIdx Gen Load) ℝ) rawLoadSelectionBp := by
  rfl

omit [Fintype Gen] [Fintype Load] [DecidableEq Gen] [DecidableEq Load] in
@[simp]
theorem algRowEquiv_inr_inl_inl (i : Gen) :
    algRowEquiv Gen Load (Sum.inr (Sum.inl (Sum.inl i))) =
      Sum.inr (Sum.inl (Sum.inl i)) := by rfl

section ExplicitBusArgs

variable (Gen Load)

/-- Algebraic linear state matrix `A_a` reindexed to square `AlgebraicIdx × AlgebraicIdx`. -/
def stateMatrixAa :
    Matrix (AlgebraicIdx Gen Load) (AlgebraicIdx Gen Load) ℝ :=
  rawStateMatrixAa.submatrix (algRowEquiv Gen Load) (Equiv.refl _)

/-- Algebraic load/renewable input matrix `B_a` indexed by `AlgebraicIdx`. -/
def loadInputBa :
    Matrix (AlgebraicIdx Gen Load) (LoadRenIdx Gen Load) ℝ :=
  rawLoadInputBa.submatrix (algRowEquiv Gen Load) (Equiv.refl _)

omit [Fintype Gen] [Fintype Load] in
/-- Definitional unfolding of `loadInputBa`. -/
theorem loadInputBa_def :
    loadInputBa Gen Load =
      rawLoadInputBa.submatrix (algRowEquiv Gen Load) (Equiv.refl _) := by
  rfl

omit [Fintype Gen] [Fintype Load] [DecidableEq Load] in
/-- Compact descriptor matrix `Z = fromBlocks 1 0 0 0`. -/
def compactZ :
    Matrix (StateIdx Gen Load) (StateIdx Gen Load) ℝ :=
  fromBlocks (1 : Matrix (DynamicIdx Gen) (DynamicIdx Gen) ℝ) 0 0
    (0 : Matrix (AlgebraicIdx Gen Load) (AlgebraicIdx Gen Load) ℝ)

omit [Fintype Gen] [Fintype Load] [DecidableEq Load] in
/-- Definitional unfolding of `compactZ`. -/
theorem compactZ_def :
    compactZ Gen Load =
      fromBlocks (1 : Matrix (DynamicIdx Gen) (DynamicIdx Gen) ℝ) 0 0
        (0 : Matrix (AlgebraicIdx Gen Load) (AlgebraicIdx Gen Load) ℝ) := by
  rfl

/-- Compact load/renewable matrix `B_q = fromRows 0 B_a`. -/
def compactBq :
    Matrix (StateIdx Gen Load) (LoadRenIdx Gen Load) ℝ :=
  fromRows 0 (loadInputBa Gen Load)

/-- Canonical `DescriptorDecomposition` of `compactZ`. -/
noncomputable def powerNetworkDescriptorDecomposition :
    DescriptorDecomposition (DynamicIdx Gen) (AlgebraicIdx Gen Load) :=
  canonicalDescriptorDecomposition (DynamicIdx Gen) (AlgebraicIdx Gen Load)

@[simp]
theorem powerNetworkDescriptorDecomposition_Z :
    (powerNetworkDescriptorDecomposition Gen Load).Z = compactZ Gen Load := by
  rw [powerNetworkDescriptorDecomposition, canonicalDescriptorDecomposition_Z]
  rfl

@[simp]
theorem powerNetworkDescriptorDecomposition_M :
    (powerNetworkDescriptorDecomposition Gen Load).M = 1 := by
  rw [powerNetworkDescriptorDecomposition, canonicalDescriptorDecomposition_M]

end ExplicitBusArgs

/-- Algebraic nonlinearity gain matrix `F_a` indexed by `AlgebraicIdx`. -/
noncomputable def nonlinGainFa (net : PowerNetwork Gen Load) :
    Matrix (AlgebraicIdx Gen Load) (NonlinAlgIdx Gen Load) ℝ :=
  (rawNonlinGainFa net).submatrix (algRowEquiv Gen Load) (Equiv.refl _)

/-- Algebraic nonlinearity vector `f_a(x_d, x_a)` gathering stator power and bus power-flow
terms. -/
noncomputable def nonlinFa (net : PowerNetwork Gen Load) (xd : DynamicIdx Gen → ℝ)
    (xa : AlgebraicIdx Gen Load → ℝ) : NonlinAlgIdx Gen Load → ℝ :=
  let v := algV xa
  let θ := algTheta xa
  let b1 : Gen → ℝ := fun i ↦
    dynEq' xd i * v (Sum.inl i) * Real.sin (dynDelta xd i - θ (Sum.inl i))
  let b2 : Gen → ℝ := fun i ↦
    v (Sum.inl i) ^ 2 * Real.sin (2 * (dynDelta xd i - θ (Sum.inl i)))
  let b3 : Gen → ℝ := fun i ↦
    dynEq' xd i * v (Sum.inl i) * Real.cos (dynDelta xd i - θ (Sum.inl i))
  let b4 : Gen → ℝ := fun i ↦ v (Sum.inl i) ^ 2
  let b5 : Gen → ℝ := fun i ↦
    v (Sum.inl i) ^ 2 * Real.cos (2 * (dynDelta xd i - θ (Sum.inl i)))
  let b6 : Gen → ℝ := fun i ↦ activePowerFlow net v θ (Sum.inl i)
  let b7 : Gen → ℝ := fun i ↦ reactivePowerFlow net v θ (Sum.inl i)
  let b8 : Load → ℝ := fun j ↦ activePowerFlow net v θ (Sum.inr j)
  let b9 : Load → ℝ := fun j ↦ reactivePowerFlow net v θ (Sum.inr j)
  Sum.elim (Sum.elim (Sum.elim (Sum.elim b1 b2) (Sum.elim b3 b4)) b5)
    (Sum.elim (Sum.elim b6 b7) (Sum.elim b8 b9))

omit [DecidableEq Gen] [DecidableEq Load] in
/-- Definitional unfolding of `nonlinFa`. -/
theorem nonlinFa_def (net : PowerNetwork Gen Load) (xd : DynamicIdx Gen → ℝ)
    (xa : AlgebraicIdx Gen Load → ℝ) :
    nonlinFa net xd xa =
      Sum.elim
        (Sum.elim
          (Sum.elim
            (Sum.elim
              (fun i ↦ dynEq' xd i * algV xa (Sum.inl i) *
                Real.sin (dynDelta xd i - algTheta xa (Sum.inl i)))
              (fun i ↦ algV xa (Sum.inl i) ^ 2 *
                Real.sin (2 * (dynDelta xd i - algTheta xa (Sum.inl i)))))
            (Sum.elim
              (fun i ↦ dynEq' xd i * algV xa (Sum.inl i) *
                Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)))
              (fun i ↦ algV xa (Sum.inl i) ^ 2)))
          (fun i ↦ algV xa (Sum.inl i) ^ 2 *
            Real.cos (2 * (dynDelta xd i - algTheta xa (Sum.inl i)))))
        (Sum.elim
          (Sum.elim
            (fun i ↦ activePowerFlow net (algV xa) (algTheta xa) (Sum.inl i))
            (fun i ↦ reactivePowerFlow net (algV xa) (algTheta xa) (Sum.inl i)))
          (Sum.elim
            (fun j ↦ activePowerFlow net (algV xa) (algTheta xa) (Sum.inr j))
            (fun j ↦ reactivePowerFlow net (algV xa) (algTheta xa) (Sum.inr j)))) := by rfl

/-- Compact linear matrix `A = fromBlocks A_d 0 0 A_a`. -/
noncomputable def compactA (net : PowerNetwork Gen Load) :
    Matrix (StateIdx Gen Load) (StateIdx Gen Load) ℝ :=
  fromBlocks (stateMatrixAd net) 0 0 (stateMatrixAa Gen Load)

/-- Compact nonlinearity matrix `F = fromBlocks F_d 0 0 F_a`. -/
noncomputable def compactF (net : PowerNetwork Gen Load) :
    Matrix (StateIdx Gen Load) (NonlinIdx Gen Load) ℝ :=
  fromBlocks (nonlinGainFd net) 0 0 (nonlinGainFa net)

/-- Compact control matrix `B_u = fromRows B_d 0`. -/
noncomputable def compactBu (net : PowerNetwork Gen Load) :
    Matrix (StateIdx Gen Load) (ControlIdx Gen) ℝ :=
  fromRows (controlInputBd net) 0

/-- Compact synchronous-speed affine vector `H = Sum.elim h 0`. -/
noncomputable def compactH (net : PowerNetwork Gen Load) : StateIdx Gen Load → ℝ :=
  Sum.elim (syncSpeedVec net) 0

/-- Stacked nonlinearity `f(x) = [f_d(x)ᵀ, f_a(x)ᵀ]ᵀ`. -/
noncomputable def compactNonlin (net : PowerNetwork Gen Load) (x : StateIdx Gen Load → ℝ) :
    NonlinIdx Gen Load → ℝ :=
  Sum.elim (nonlinFd (x ∘ Sum.inl) (x ∘ Sum.inr)) (nonlinFa net (x ∘ Sum.inl) (x ∘ Sum.inr))

omit [DecidableEq Gen] [DecidableEq Load] in
/-- Definitional unfolding of `compactNonlin`. -/
theorem compactNonlin_def (net : PowerNetwork Gen Load) (x : StateIdx Gen Load → ℝ) :
    compactNonlin net x =
      Sum.elim (nonlinFd (x ∘ Sum.inl) (x ∘ Sum.inr))
        (nonlinFa net (x ∘ Sum.inl) (x ∘ Sum.inr)) := by rfl

end MatrixRepresentation

section NDAEEquivalence

variable {Gen Load : Type*} [Fintype Gen] [Fintype Load] [DecidableEq Gen] [DecidableEq Load]

private lemma fromCols_mulVec_elim {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) (u : n₁ → ℝ) (v : n₂ → ℝ) :
    fromCols A B *ᵥ Sum.elim u v = A *ᵥ u + B *ᵥ v := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

omit [Fintype Load] [DecidableEq Load] in
/-- Equivalence between `IsGeneratorODE` and the dynamic block matrix equation
`xd' = stateMatrixAd net *ᵥ xd + nonlinGainFd net *ᵥ nonlinFd xd xa + controlInputBd net *ᵥ u +
  ω₀ • syncSpeedVec net`. -/
theorem generatorODE_iff_dyn_matrix (net : PowerNetwork Gen Load) (ω₀ : ℝ)
    (xd xd' : DynamicIdx Gen → ℝ) (xa : AlgebraicIdx Gen Load → ℝ) (u : ControlIdx Gen → ℝ) :
    IsGeneratorODE net ω₀ xd xd' xa u ↔
      xd' = stateMatrixAd net *ᵥ xd + nonlinGainFd net *ᵥ nonlinFd xd xa +
        controlInputBd net *ᵥ u + ω₀ • syncSpeedVec net := by
  have hM : ∀ i, net.inertia i ≠ 0 := fun i ↦ (net.hInertia i).ne'
  have hTd0 : ∀ i, net.td0 i ≠ 0 := fun i ↦ (net.hTd0 i).ne'
  have hTq0 : ∀ i, net.tq0 i ≠ 0 := fun i ↦ (net.hTq0 i).ne'
  have hXd' : ∀ i, net.xd' i ≠ 0 := fun i ↦ (net.hXd' i).ne'
  have hXq : ∀ i, net.xq i ≠ 0 := fun i ↦ (net.hXq i).ne'
  have hxd_elim : xd = Sum.elim (Sum.elim (dynDelta xd) (dynOmega xd))
      (Sum.elim (dynEq' xd) (dynEd' xd)) := by
    ext ((i | i) | (i | i)) <;> rfl
  have hfd_elim : nonlinFd xd xa = Sum.elim (algPG xa)
      (Sum.elim (fun i ↦ algV xa (Sum.inl i) * Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)))
        (fun i ↦ algV xa (Sum.inl i) * Real.sin (dynDelta xd i - algTheta xa (Sum.inl i)))) := rfl
  have hu_elim : u = Sum.elim (ctrlTM u) (ctrlEfd u) := by
    ext (i | i) <;> rfl
  have hrhs :
      stateMatrixAd net *ᵥ xd + nonlinGainFd net *ᵥ nonlinFd xd xa +
          controlInputBd net *ᵥ u + ω₀ • syncSpeedVec net =
        mkDynVec
          (fun i ↦ dynOmega xd i - ω₀)
          (fun i ↦ -(net.damping i / net.inertia i) * dynOmega xd i -
            (1 / net.inertia i) * algPG xa i + (1 / net.inertia i) * ctrlTM u i +
            ω₀ * (net.damping i / net.inertia i))
          (fun i ↦ -(net.xd i / (net.xd' i * net.td0 i)) * dynEq' xd i +
            ((net.xd i - net.xd' i) / (net.xd' i * net.td0 i)) *
              (algV xa (Sum.inl i) * Real.cos (dynDelta xd i - algTheta xa (Sum.inl i))) +
            (1 / net.td0 i) * ctrlEfd u i)
          (fun i ↦ -(1 / net.tq0 i) * dynEd' xd i +
            ((net.xq i - net.xq' i) / (net.xq i * net.tq0 i)) *
              (algV xa (Sum.inl i) * Real.sin (dynDelta xd i - algTheta xa (Sum.inl i)))) := by
    conv_lhs => rw [hfd_elim, hxd_elim, hu_elim]
    simp only [stateMatrixAd, nonlinGainFd, controlInputBd, syncSpeedVec, mkDynVec,
      fromBlocks_mulVec, fromRows_mulVec, fromCols_mulVec_elim,
      Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]
    ext ((i | i) | (i | i)) <;> simp [Matrix.mulVec_diagonal, dynDelta] <;> ring
  rw [hrhs]
  constructor
  · intro h
    ext ((i | i) | (i | i))
    · obtain ⟨h1, _, _, _⟩ := h i
      dsimp only [mkDynVec, Sum.elim_inl]
      exact h1
    · obtain ⟨_, h2, _, _⟩ := h i
      have hMi := hM i
      dsimp only [mkDynVec, Sum.elim_inl, Sum.elim_inr]
      change dynOmega xd' i = _
      field_simp [hMi]
      linarith
    · obtain ⟨_, _, h3, _⟩ := h i
      have hTi := hTd0 i
      have hXi := hXd' i
      dsimp only [mkDynVec, Sum.elim_inr, Sum.elim_inl]
      change dynEq' xd' i = _
      have h3' := congrArg (· * net.xd' i) h3
      have h3'' : net.td0 i * dynEq' xd' i * net.xd' i =
          -net.xd i * dynEq' xd i +
            (net.xd i - net.xd' i) * algV xa (Sum.inl i) *
              Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)) +
            ctrlEfd u i * net.xd' i := by
        calc net.td0 i * dynEq' xd' i * net.xd' i
            = (-(net.xd i / net.xd' i) * dynEq' xd i +
                ((net.xd i - net.xd' i) / net.xd' i) * algV xa (Sum.inl i) *
                  Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)) +
                ctrlEfd u i) * net.xd' i := h3'
          _ = (-(net.xd i / net.xd' i) * net.xd' i) * dynEq' xd i +
                (((net.xd i - net.xd' i) / net.xd' i) * net.xd' i) * algV xa (Sum.inl i) *
                  Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)) +
                ctrlEfd u i * net.xd' i := by ring
          _ = -net.xd i * dynEq' xd i +
                (net.xd i - net.xd' i) * algV xa (Sum.inl i) *
                  Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)) +
                ctrlEfd u i * net.xd' i := by
              rw [neg_mul, div_mul_cancel₀ _ hXi, div_mul_cancel₀ _ hXi]
      field_simp [hXi, hTi]
      linarith
    · obtain ⟨_, _, _, h4⟩ := h i
      have hTi := hTq0 i
      have hXi := hXq i
      dsimp only [mkDynVec, Sum.elim_inr]
      change dynEd' xd' i = _
      have h4' := congrArg (· * net.xq i) h4
      have h4'' : net.tq0 i * dynEd' xd' i * net.xq i =
          -dynEd' xd i * net.xq i +
            (net.xq i - net.xq' i) * algV xa (Sum.inl i) *
              Real.sin (dynDelta xd i - algTheta xa (Sum.inl i)) := by
        calc net.tq0 i * dynEd' xd' i * net.xq i
            = (-dynEd' xd i + ((net.xq i - net.xq' i) / net.xq i) * algV xa (Sum.inl i) *
                Real.sin (dynDelta xd i - algTheta xa (Sum.inl i))) * net.xq i := h4'
          _ = -dynEd' xd i * net.xq i +
                (((net.xq i - net.xq' i) / net.xq i) * net.xq i) * algV xa (Sum.inl i) *
                  Real.sin (dynDelta xd i - algTheta xa (Sum.inl i)) := by ring
          _ = -dynEd' xd i * net.xq i +
                (net.xq i - net.xq' i) * algV xa (Sum.inl i) *
                  Real.sin (dynDelta xd i - algTheta xa (Sum.inl i)) := by
              rw [div_mul_cancel₀ _ hXi]
      field_simp [hXi, hTi]
      linarith
  · intro heq i
    have h1 := congrFun heq (Sum.inl (Sum.inl i))
    have h2 := congrFun heq (Sum.inl (Sum.inr i))
    have h3 := congrFun heq (Sum.inr (Sum.inl i))
    have h4 := congrFun heq (Sum.inr (Sum.inr i))
    simp only [mkDynVec, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact h1
    · have hMi := hM i
      change net.inertia i * dynOmega xd' i =
        ctrlTM u i - algPG xa i - net.damping i * (dynOmega xd i - ω₀)
      change dynOmega xd' i = _ at h2
      have h2' := congrArg (· * net.inertia i) h2
      field_simp [hMi] at h2'
      linarith
    · have hTi := hTd0 i
      have hXi := hXd' i
      change net.td0 i * dynEq' xd' i =
        -(net.xd i / net.xd' i) * dynEq' xd i +
          ((net.xd i - net.xd' i) / net.xd' i) * algV xa (Sum.inl i) *
            Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)) +
          ctrlEfd u i
      change dynEq' xd' i = _ at h3
      have h3' := congrArg (· * (net.xd' i * net.td0 i)) h3
      field_simp [hTi, hXi] at h3'
      field_simp [hXi]
      linarith
    · have hTi := hTq0 i
      have hXi := hXq i
      change net.tq0 i * dynEd' xd' i =
        -dynEd' xd i +
          ((net.xq i - net.xq' i) / net.xq i) * algV xa (Sum.inl i) *
            Real.sin (dynDelta xd i - algTheta xa (Sum.inl i))
      change dynEd' xd' i = _ at h4
      have h4' := congrArg (· * (net.xq i * net.tq0 i)) h4
      field_simp [hTi, hXi] at h4'
      field_simp [hXi]
      linarith

private lemma statorAndPowerBalance_iff_raw_matrix (net : PowerNetwork Gen Load)
    (xd : DynamicIdx Gen → ℝ) (xa : AlgebraicIdx Gen Load → ℝ) (q : LoadRenIdx Gen Load → ℝ) :
    (IsStatorPowerEq net xd xa ∧ IsPowerBalanceEq net xa q) ↔
      0 = rawStateMatrixAa *ᵥ xa + rawNonlinGainFa net *ᵥ nonlinFa net xd xa +
        rawLoadInputBa *ᵥ q := by
  have hxa_elim : xa = Sum.elim (Sum.elim (algPG xa) (algQG xa))
      (Sum.elim (algV xa) (algTheta xa)) := by
    ext ((i | i) | (b | b)) <;> rfl
  have hq_elim : q = Sum.elim (Sum.elim (loadRenPR q) (loadRenQR q))
      (Sum.elim (loadRenPL q) (loadRenQL q)) := by
    ext ((b | b) | (b | b)) <;> rfl
  have hrhs :
      rawStateMatrixAa *ᵥ xa + rawNonlinGainFa net *ᵥ nonlinFa net xd xa + rawLoadInputBa *ᵥ q =
        Sum.elim
          (Sum.elim
            (fun i ↦ -algPG xa i +
              (1 / net.xd' i * (dynEq' xd i * algV xa (Sum.inl i) *
                Real.sin (dynDelta xd i - algTheta xa (Sum.inl i))) +
              (net.xd' i - net.xq i) / (2 * net.xd' i * net.xq i) * (algV xa (Sum.inl i) ^ 2 *
                Real.sin (2 * (dynDelta xd i - algTheta xa (Sum.inl i))))))
            (fun i ↦ -algQG xa i +
              (1 / net.xd' i * (dynEq' xd i * algV xa (Sum.inl i) *
                Real.cos (dynDelta xd i - algTheta xa (Sum.inl i))) -
              (net.xd' i + net.xq i) / (2 * net.xd' i * net.xq i) * (algV xa (Sum.inl i) ^ 2) +
              (net.xd' i - net.xq i) / (2 * net.xd' i * net.xq i) * (algV xa (Sum.inl i) ^ 2 *
                Real.cos (2 * (dynDelta xd i - algTheta xa (Sum.inl i)))))))
          (Sum.elim
            (Sum.elim
              (fun i ↦ -algPG xa i + activePowerFlow net (algV xa) (algTheta xa) (Sum.inl i) -
                loadRenPR q (Sum.inl i) + loadRenPL q (Sum.inl i))
              (fun i ↦ -algQG xa i + reactivePowerFlow net (algV xa) (algTheta xa) (Sum.inl i) -
                loadRenQR q (Sum.inl i) + loadRenQL q (Sum.inl i)))
            (Sum.elim
              (fun j ↦ activePowerFlow net (algV xa) (algTheta xa) (Sum.inr j) +
                loadRenPL q (Sum.inr j))
              (fun j ↦ reactivePowerFlow net (algV xa) (algTheta xa) (Sum.inr j) +
                loadRenQL q (Sum.inr j)))) := by
    conv_lhs => rw [hxa_elim, hq_elim]
    simp only [rawStateMatrixAa, rawNonlinGainFa, rawLoadInputBa, rawLoadSelectionBp,
      nonlinGainFaTilde, nonlinFa, fromBlocks_mulVec, fromRows_mulVec, fromCols_mulVec_elim,
      Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]
    ext ((i | i) | ((i | i) | (j | j)))
    · simp [Matrix.mulVec_diagonal, algPG, algQG, algV, algTheta]
    · simp [Matrix.mulVec_diagonal, algPG, algQG, algV, algTheta]; ring
    · simp [← hxa_elim, algPG, algQG, algV, algTheta, loadRenPR, loadRenQR, loadRenPL, loadRenQL,
        Matrix.neg_mulVec, Matrix.one_mulVec]; ring
    · simp [← hxa_elim, algPG, algQG, algV, algTheta, loadRenPR, loadRenQR, loadRenPL, loadRenQL,
        Matrix.neg_mulVec, Matrix.one_mulVec]; ring
    · simp [algPG, algQG, algV, algTheta, loadRenPR, loadRenQR, loadRenPL, loadRenQL]; rfl
    · simp [algPG, algQG, algV, algTheta, loadRenPR, loadRenQR, loadRenPL, loadRenQL]; rfl
  rw [hrhs]
  have halg_p : ∀ i : Gen,
      (1 / net.xd' i) * dynEq' xd i * algV xa (Sum.inl i) *
          Real.sin (dynDelta xd i - algTheta xa (Sum.inl i)) -
        ((net.xq i - net.xd' i) / (2 * net.xd' i * net.xq i)) * algV xa (Sum.inl i) ^ 2 *
          Real.sin (2 * (dynDelta xd i - algTheta xa (Sum.inl i))) =
      1 / net.xd' i * (dynEq' xd i * algV xa (Sum.inl i) *
          Real.sin (dynDelta xd i - algTheta xa (Sum.inl i))) +
        (net.xd' i - net.xq i) / (2 * net.xd' i * net.xq i) * (algV xa (Sum.inl i) ^ 2 *
          Real.sin (2 * (dynDelta xd i - algTheta xa (Sum.inl i)))) := by
    intro i; ring
  have halg_q : ∀ i : Gen,
      (1 / net.xd' i) * dynEq' xd i * algV xa (Sum.inl i) *
          Real.cos (dynDelta xd i - algTheta xa (Sum.inl i)) -
        ((net.xd' i + net.xq i) / (2 * net.xd' i * net.xq i)) * algV xa (Sum.inl i) ^ 2 -
        ((net.xq i - net.xd' i) / (2 * net.xd' i * net.xq i)) * algV xa (Sum.inl i) ^ 2 *
          Real.cos (2 * (dynDelta xd i - algTheta xa (Sum.inl i))) =
      1 / net.xd' i * (dynEq' xd i * algV xa (Sum.inl i) *
          Real.cos (dynDelta xd i - algTheta xa (Sum.inl i))) -
        (net.xd' i + net.xq i) / (2 * net.xd' i * net.xq i) * (algV xa (Sum.inl i) ^ 2) +
        (net.xd' i - net.xq i) / (2 * net.xd' i * net.xq i) * (algV xa (Sum.inl i) ^ 2 *
          Real.cos (2 * (dynDelta xd i - algTheta xa (Sum.inl i)))) := by
    intro i; ring
  constructor
  · rintro ⟨hst, hpb⟩
    ext ((i | i) | ((i | i) | (j | j)))
    · obtain ⟨hP, _⟩ := hst i; simp only [Pi.zero_apply, Sum.elim_inl]; linarith [halg_p i]
    · obtain ⟨_, hQ⟩ := hst i
      simp only [Pi.zero_apply, Sum.elim_inl, Sum.elim_inr]
      linarith [halg_q i]
    · obtain ⟨hP, _⟩ := hpb.1 i; simp only [Pi.zero_apply, Sum.elim_inr, Sum.elim_inl]; linarith
    · obtain ⟨_, hQ⟩ := hpb.1 i; simp only [Pi.zero_apply, Sum.elim_inr, Sum.elim_inl]; linarith
    · obtain ⟨hP, _⟩ := hpb.2 j; simp only [Pi.zero_apply, Sum.elim_inr, Sum.elim_inl]; linarith
    · obtain ⟨_, hQ⟩ := hpb.2 j; simp only [Pi.zero_apply, Sum.elim_inr]; linarith
  · intro heq
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hP := congrFun heq (Sum.inl (Sum.inl i))
      have hQ := congrFun heq (Sum.inl (Sum.inr i))
      simp only [Pi.zero_apply, Sum.elim_inl, Sum.elim_inr] at hP hQ
      constructor <;> linarith [halg_p i, halg_q i]
    · have hP := congrFun heq (Sum.inr (Sum.inl (Sum.inl i)))
      have hQ := congrFun heq (Sum.inr (Sum.inl (Sum.inr i)))
      simp only [Pi.zero_apply, Sum.elim_inr, Sum.elim_inl] at hP hQ
      constructor <;> linarith
    · have hP := congrFun heq (Sum.inr (Sum.inr (Sum.inl j)))
      have hQ := congrFun heq (Sum.inr (Sum.inr (Sum.inr j)))
      simp only [Pi.zero_apply, Sum.elim_inr, Sum.elim_inl] at hP hQ
      constructor <;> linarith

/-- Equivalence between `(IsStatorPowerEq ∧ IsPowerBalanceEq)` and the algebraic block matrix
equation `0 = stateMatrixAa *ᵥ xa + nonlinGainFa *ᵥ nonlinFa + loadInputBa *ᵥ q`. -/
theorem statorAndPowerBalance_iff_alg_matrix (net : PowerNetwork Gen Load)
    (xd : DynamicIdx Gen → ℝ) (xa : AlgebraicIdx Gen Load → ℝ) (q : LoadRenIdx Gen Load → ℝ) :
    (IsStatorPowerEq net xd xa ∧ IsPowerBalanceEq net xa q) ↔
      (0 : AlgebraicIdx Gen Load → ℝ) =
        stateMatrixAa Gen Load *ᵥ xa + nonlinGainFa net *ᵥ nonlinFa net xd xa +
          loadInputBa Gen Load *ᵥ q := by
  have hcomp :
      stateMatrixAa Gen Load *ᵥ xa + nonlinGainFa net *ᵥ nonlinFa net xd xa +
          loadInputBa Gen Load *ᵥ q =
        (rawStateMatrixAa *ᵥ xa + rawNonlinGainFa net *ᵥ nonlinFa net xd xa +
          rawLoadInputBa *ᵥ q) ∘ algRowEquiv Gen Load := by
    ext r
    simp [stateMatrixAa, nonlinGainFa, loadInputBa, Matrix.mulVec, dotProduct]
  rw [statorAndPowerBalance_iff_raw_matrix, hcomp]
  constructor
  · intro h
    ext r
    simpa using congrFun h (algRowEquiv Gen Load r)
  · intro h
    ext s
    simpa using congrFun h ((algRowEquiv Gen Load).symm s)

/-- Equivalence between the component-level power-network differential-algebraic equations and the
compact matrix descriptor equation. -/
theorem powerNetwork_equations_iff_compact_ndae (net : PowerNetwork Gen Load) (ω₀ : ℝ)
    (xd xd' : DynamicIdx Gen → ℝ) (xa : AlgebraicIdx Gen Load → ℝ)
    (u : ControlIdx Gen → ℝ) (q : LoadRenIdx Gen Load → ℝ) :
    (IsGeneratorODE net ω₀ xd xd' xa u ∧
      IsStatorPowerEq net xd xa ∧ IsPowerBalanceEq net xa q) ↔
      Sum.elim xd' (0 : AlgebraicIdx Gen Load → ℝ) =
        compactA net *ᵥ Sum.elim xd xa +
          compactF net *ᵥ compactNonlin net (Sum.elim xd xa) +
          compactBu net *ᵥ u + compactBq Gen Load *ᵥ q + ω₀ • compactH net := by
  have hBlock :
      Sum.elim xd' (0 : AlgebraicIdx Gen Load → ℝ) =
          compactA net *ᵥ Sum.elim xd xa +
            compactF net *ᵥ compactNonlin net (Sum.elim xd xa) +
            compactBu net *ᵥ u + compactBq Gen Load *ᵥ q + ω₀ • compactH net ↔
        (xd' = stateMatrixAd net *ᵥ xd + nonlinGainFd net *ᵥ nonlinFd xd xa +
            controlInputBd net *ᵥ u + ω₀ • syncSpeedVec net ∧
          (0 : AlgebraicIdx Gen Load → ℝ) =
            stateMatrixAa Gen Load *ᵥ xa + nonlinGainFa net *ᵥ nonlinFa net xd xa +
              loadInputBa Gen Load *ᵥ q) := by
    have hcomp :
        compactA net *ᵥ Sum.elim xd xa +
            compactF net *ᵥ compactNonlin net (Sum.elim xd xa) +
            compactBu net *ᵥ u + compactBq Gen Load *ᵥ q + ω₀ • compactH net =
          Sum.elim
            (stateMatrixAd net *ᵥ xd + nonlinGainFd net *ᵥ nonlinFd xd xa +
              controlInputBd net *ᵥ u + ω₀ • syncSpeedVec net)
            (stateMatrixAa Gen Load *ᵥ xa + nonlinGainFa net *ᵥ nonlinFa net xd xa +
              loadInputBa Gen Load *ᵥ q) := by
      ext (i | j)
      · simp [compactA, compactF, compactBu, compactBq, compactH, compactNonlin,
          fromBlocks_mulVec, fromRows_mulVec]
      · simp [compactA, compactF, compactBu, compactBq, compactH, compactNonlin,
          fromBlocks_mulVec, fromRows_mulVec]
    rw [hcomp]
    constructor
    · intro h
      constructor
      · ext i; exact congrFun h (Sum.inl i)
      · ext j; exact congrFun h (Sum.inr j)
    · rintro ⟨h1, h2⟩
      ext (i | j)
      · exact congrFun h1 i
      · exact congrFun h2 j
  rw [hBlock, generatorODE_iff_dyn_matrix, statorAndPowerBalance_iff_alg_matrix]

omit [DecidableEq Load] in
/-- Differentiating `t ↦ compactZ *ᵥ Sum.elim (xd t) (xa t)` requires differentiability only of the
dynamic state trajectory `xd` (`xa` need not be differentiable). -/
theorem hasDerivAt_compactZ_of_dyn {xd : ℝ → DynamicIdx Gen → ℝ}
    {xa : ℝ → AlgebraicIdx Gen Load → ℝ} {xd' : DynamicIdx Gen → ℝ} {t : ℝ}
    (hxd : HasDerivAt xd xd' t) :
    HasDerivAt (fun s ↦ compactZ Gen Load *ᵥ Sum.elim (xd s) (xa s))
      (Sum.elim xd' (0 : AlgebraicIdx Gen Load → ℝ)) t := by
  let L : (DynamicIdx Gen → ℝ) →ₗ[ℝ] (StateIdx Gen Load → ℝ) :=
    { toFun := fun v ↦ Sum.elim v (0 : AlgebraicIdx Gen Load → ℝ)
      map_add' := fun u v ↦ by ext (i | j) <;> simp
      map_smul' := fun c v ↦ by ext (i | j) <;> simp }
  have hrew : (fun s ↦ compactZ Gen Load *ᵥ Sum.elim (xd s) (xa s)) =
      fun s ↦ L.toContinuousLinearMap (xd s) := by
    funext s
    simp [L, compactZ, fromBlocks_mulVec]
  rw [hrew]
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hxd

end NDAEEquivalence

end Papers.arxiv_2206_07623
