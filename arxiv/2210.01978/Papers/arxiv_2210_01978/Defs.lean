module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinzhuang Yi, Shumon Koga, Bogdan Gavrea,
   Nikolay Atanasov, "Control Synthesis for Stability and Safety by Differential Complementarity
   Problem", arXiv:2210.01978 (v3), https://arxiv.org/abs/2210.01978, DOI:
   https://doi.org/10.1109/LCSYS.2022.3228726. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.NonautonomousStability
public import PaperLib.Analysis.ODE.OptimalDecayBarrier
public import PaperLib.Analysis.ODE.ZeroingControlBarrier
public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.Control.ControlBarrier
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Definitions for CLF-CBF-DCP Control Synthesis

Core definitions and API lemmas for *Control Synthesis for Stability and Safety by Differential
Complementarity Problem* (`arXiv:2210.01978v3`), built directly on canonical `EuclideanSpace`,
`Dynamics.lieDeriv`, `ODE.lieDerivMap`, `ODE.IsClassK`, `ODE.IsExtendedClassK`,
`ODE.IsPositiveDefiniteOn`, `Dynamics.safeSet`, and `Complementarity.IsLCPSolution` carriers.

## Main declarations

* `Papers.arxiv_2210_01978.lieDerivGVec`, `lieDeriv_eq_inner_gradient`, `inner_gradient_affine`:
  Riesz dual vector $\mathcal{L}_{\mathbf{G}}\varphi(\mathbf{x})^\top$ of the canonical
  control-input Lie derivative covector `ODE.lieDerivMap`, together with gradient inner-product
  identities for `Dynamics.lieDeriv` and affine vector fields.
* `Papers.arxiv_2210_01978.IsCLF`, `Papers.arxiv_2210_01978.clfInputSet`:
  control Lyapunov function (Definition 1) and stabilizing input set $K_{\mathrm{clf}}(\mathbf{x})$.
* `Papers.arxiv_2210_01978.isExtendedClassK_dynamics_of_ode`,
  `Papers.arxiv_2210_01978.IsCBF`, `Papers.arxiv_2210_01978.cbfInputSet`,
  `Papers.arxiv_2210_01978.IsRegularCBFOn`: control barrier function (Definition 2), safe input
  set $K_{\mathrm{cbf}}(\mathbf{x})$, and relative-degree-one safety assumption (Assumption 1),
  together with interior and boundary characterizations of `Dynamics.safeSet h`.
* `Papers.arxiv_2210_01978.nominalClosedLoop`, `Papers.arxiv_2210_01978.cbfQpActiveInput`,
  `Papers.arxiv_2210_01978.cbfQpControl`: closed-form CBF-QP feedback law.
* `Papers.arxiv_2210_01978.clfMargin`, `Papers.arxiv_2210_01978.cbfMargin`,
  `Papers.arxiv_2210_01978.lowerTriangularMatrix`,
  `Papers.arxiv_2210_01978.dcpLcpMatrix`, `Papers.arxiv_2210_01978.dcpLcpOffset`,
  `Papers.arxiv_2210_01978.dcpInput`, `Papers.arxiv_2210_01978.dcpClosedFormUl`,
  `Papers.arxiv_2210_01978.dcpAltUl`, `Papers.arxiv_2210_01978.dcpClosedFormUh`,
  `Papers.arxiv_2210_01978.clfNullMarginSet`, `Papers.arxiv_2210_01978.naiveWl`,
  `Papers.arxiv_2210_01978.modifiedWh`, `Papers.arxiv_2210_01978.dcpNaiveUl`,
  `Papers.arxiv_2210_01978.dcpNaiveUh`, `Papers.arxiv_2210_01978.dcpUnforcedField`,
  `Papers.arxiv_2210_01978.dcpModifiedClosedLoop`, `Papers.arxiv_2210_01978.SameDirection`,
  `Papers.arxiv_2210_01978.dcpCollinearBoundarySet`,
  `Papers.arxiv_2210_01978.dcpActiveBoundarySet`,
  `Papers.arxiv_2210_01978.dcpResidualEquilibriaSet`,
  `Papers.arxiv_2210_01978.dcpLimitBoundarySet`: CLF-CBF-DCP parameterization, LCP data,
  closed-form control laws, modified directions, and boundary equilibrium sets.

## Source correspondence

* `tex/Background.tex` (`arXiv:2210.01978v3`):
  - `\label{dynamics: Sys_dynamics}`: control-affine system on `EuclideanSpace ℝ (Fin n)`.
  - `\label{CLF}`, `\label{criteria: CLF}`: `IsCLF`, `clfInputSet`.
  - `\label{CBF}`, `\label{criteria: CBF}`: `IsCBF`, `cbfInputSet`.
* `tex/Problem.tex` (`arXiv:2210.01978v3`):
  - `\label{assumption:cbf}`: `IsRegularCBFOn`.
  - `\label{sol: CBF-QP}`: `nominalClosedLoop`, `cbfQpActiveInput`, `cbfQpControl`.
* `tex/DCP_control.tex` (`arXiv:2210.01978v3`):
  - `\label{bfu: struct}`, `\label{DCP: BQ-form}`, `\label{sol: DCP-BQ}`, `\label{alt: DCP-BQ}`,
    `\label{sel: bfw}`, `\label{sys: cl}`, `\label{local_equilibria}`: DCP definitions and sets.

## Formalization notes

None for the definitions in this file. See `Papers/arxiv-2210.01978/README.md`
(`## Formalization Notes`) for theorem-level notes on `arXiv:2210.01978v3`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2210_01978

/-! ### Control-Affine Lie Derivatives -/

section LieDerivatives

variable {n m : ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
variable (G : EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)))
variable (φ : EuclideanSpace ℝ (Fin n) → ℝ)
variable (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))

/-- The Riesz-dual vector $\mathcal{L}_{\mathbf{G}} \varphi(\mathbf{x})^\top
= \mathbf{G}(\mathbf{x})^\top \nabla \varphi(\mathbf{x}) \in \mathbb{R}^m$. -/
noncomputable def lieDerivGVec : EuclideanSpace ℝ (Fin m) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (ODE.lieDerivMap G φ x)

/-- Definitional unfolding of `lieDerivGVec`. -/
theorem lieDerivGVec_def :
    lieDerivGVec G φ x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (ODE.lieDerivMap G φ x) := by
  rw [lieDerivGVec]

/-- Inner product with `lieDerivGVec G φ x` evaluates `ODE.lieDerivMap G φ x`. -/
@[simp]
theorem inner_lieDerivGVec : inner ℝ (lieDerivGVec G φ x) u = ODE.lieDerivMap G φ x u := by
  rw [lieDerivGVec_def, InnerProductSpace.toDual_symm_apply]

/-- `ODE.lieDerivMap G φ x` evaluates as the inner product of `gradient φ x` with `G x u`. -/
theorem lieDerivMap_eq_inner_gradient :
    ODE.lieDerivMap G φ x u = inner ℝ (gradient φ x) (G x u) := by
  rw [ODE.lieDerivMap_apply, ContinuousLinearMap.comp_apply, gradient,
    InnerProductSpace.toDual_symm_apply]

/-- `Dynamics.lieDeriv v φ x` equals `inner ℝ (gradient φ x) (v x)`. -/
theorem lieDeriv_eq_inner_gradient (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Dynamics.lieDeriv v φ x = inner ℝ (gradient φ x) (v x) := by
  rw [Dynamics.lieDeriv_def, gradient, InnerProductSpace.toDual_symm_apply]

/-- `lieDerivGVec G φ x` equals `(G x).adjoint (gradient φ x)`. -/
theorem lieDerivGVec_eq_adjoint_gradient :
    lieDerivGVec G φ x = (G x).adjoint (gradient φ x) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_lieDerivGVec, lieDerivMap_eq_inner_gradient, ContinuousLinearMap.adjoint_inner_left]

/-- `lieDerivGVec G φ x` vanishes if and only if the covector `ODE.lieDerivMap G φ x`
vanishes. -/
@[simp]
theorem lieDerivGVec_eq_zero_iff : lieDerivGVec G φ x = 0 ↔ ODE.lieDerivMap G φ x = 0 := by
  rw [lieDerivGVec_def, LinearIsometryEquiv.map_eq_zero_iff]

/-- Self-evaluation `ODE.lieDerivMap G φ x (lieDerivGVec G φ x)` equals
`‖lieDerivGVec G φ x‖ ^ 2`. -/
theorem lieDerivMap_lieDerivGVec :
    ODE.lieDerivMap G φ x (lieDerivGVec G φ x) = ‖lieDerivGVec G φ x‖ ^ 2 := by
  rw [← inner_lieDerivGVec, real_inner_self_eq_norm_sq]

/-- Linearity of `ODE.lieDerivMap` along the affine velocity `f x + G x u`. -/
theorem inner_gradient_affine :
    inner ℝ (gradient φ x) (f x + G x u) = Dynamics.lieDeriv f φ x + ODE.lieDerivMap G φ x u := by
  rw [inner_add_right, lieDeriv_eq_inner_gradient, lieDerivMap_eq_inner_gradient]

end LieDerivatives

/-! ### Control Lyapunov Functions, Control Barrier Functions, and Assumption 1 -/

section ClfCbf

variable {n m : ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
variable (G : EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)))
variable (D : Set (EuclideanSpace ℝ (Fin n)))
variable (V h : EuclideanSpace ℝ (Fin n) → ℝ)
variable (α_l α_h : ℝ → ℝ)

/-- Control Lyapunov function (CLF) on an open connected neighborhood `D` of `0` for the
control-affine system $\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}) + \mathbf{G}(\mathbf{x})\mathbf{u}$
with class-$\mathcal{K}$ decay rate `α_l`. The infimum is taken in `EReal` to avoid totalized real
defaults when unbounded below. -/
def IsCLF : Prop :=
  IsOpen D ∧ IsConnected D ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ D ∧
    ContDiff ℝ 1 V ∧ ODE.IsPositiveDefiniteOn V D ∧ ODE.IsClassK α_l ∧
    ∀ x ∈ D \ {0},
      (⨅ u : EuclideanSpace ℝ (Fin m),
        ((Dynamics.lieDeriv f V x + ODE.lieDerivMap G V x u : ℝ) : EReal)) ≤
          ((-α_l (V x) : ℝ) : EReal)

/-- Definitional unfolding of `IsCLF`. -/
theorem isCLF_def :
    IsCLF f G D V α_l =
      (IsOpen D ∧ IsConnected D ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ D ∧
        ContDiff ℝ 1 V ∧ ODE.IsPositiveDefiniteOn V D ∧ ODE.IsClassK α_l ∧
        ∀ x ∈ D \ {0},
          (⨅ u : EuclideanSpace ℝ (Fin m),
            ((Dynamics.lieDeriv f V x + ODE.lieDerivMap G V x u : ℝ) : EReal)) ≤
              ((-α_l (V x) : ℝ) : EReal)) := by
  rw [IsCLF]

/-- Characterization of `IsCLF`. -/
@[simp]
theorem isCLF_iff {f G D V α_l} :
    IsCLF (n := n) (m := m) f G D V α_l ↔
      IsOpen D ∧ IsConnected D ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ D ∧
        ContDiff ℝ 1 V ∧ ODE.IsPositiveDefiniteOn V D ∧ ODE.IsClassK α_l ∧
        ∀ x ∈ D \ {0},
          (⨅ u : EuclideanSpace ℝ (Fin m),
            ((Dynamics.lieDeriv f V x + ODE.lieDerivMap G V x u : ℝ) : EReal)) ≤
              ((-α_l (V x) : ℝ) : EReal) :=
  Iff.rfl

/-- The set $K_{\mathrm{clf}}(\mathbf{x})$ of stabilizing control inputs at state `x`. -/
def clfInputSet (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | Dynamics.lieDeriv f V x + ODE.lieDerivMap G V x u ≤ -α_l (V x)}

/-- Definitional unfolding of `clfInputSet`. -/
theorem clfInputSet_def (x : EuclideanSpace ℝ (Fin n)) :
    clfInputSet f G V α_l x =
      {u | Dynamics.lieDeriv f V x + ODE.lieDerivMap G V x u ≤ -α_l (V x)} := by
  rw [clfInputSet]

/-- Membership characterization for `clfInputSet`. -/
@[simp]
theorem mem_clfInputSet_iff {f G V α_l}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ clfInputSet (n := n) (m := m) f G V α_l x ↔
      Dynamics.lieDeriv f V x + ODE.lieDerivMap G V x u ≤ -α_l (V x) :=
  Iff.rfl

/-- Extended-real infimum characterization for an affine functional on `EuclideanSpace ℝ (Fin m)`.
The infimum is `≤ c` iff `b = 0 → a ≤ c` iff some `u` achieves `a + ⟪b, u⟫ ≤ c`. -/
theorem iInf_affine_le_iff {a c : ℝ} {b : EuclideanSpace ℝ (Fin m)} :
    (⨅ u : EuclideanSpace ℝ (Fin m), ((a + inner ℝ b u : ℝ) : EReal)) ≤ (c : EReal) ↔
      ∃ u : EuclideanSpace ℝ (Fin m), a + inner ℝ b u ≤ c := by
  constructor
  · intro hinf
    by_cases hb : b = 0
    · refine ⟨0, ?_⟩
      have hconst :
          (⨅ u : EuclideanSpace ℝ (Fin m), ((a + inner ℝ b u : ℝ) : EReal)) = (a : EReal) := by
        simp [hb]
      rw [hconst] at hinf
      simpa [hb] using EReal.coe_le_coe_iff.mp hinf
    · have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
      refine ⟨((c - a) / ‖b‖ ^ 2) • b, ?_⟩
      rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hb2]
      linarith
  · rintro ⟨u, hu⟩
    exact (iInf_le (fun v : EuclideanSpace ℝ (Fin m) ↦ ((a + inner ℝ b v : ℝ) : EReal)) u).trans
      (EReal.coe_le_coe_iff.mpr hu)

/-- Extended-real supremum characterization for an affine functional on `EuclideanSpace ℝ (Fin m)`.
The supremum is `≥ c` iff `b = 0 → c ≤ a` iff some `u` achieves `c ≤ a + ⟪b, u⟫`. -/
theorem le_iSup_affine_iff {a c : ℝ} {b : EuclideanSpace ℝ (Fin m)} :
    (c : EReal) ≤ (⨆ u : EuclideanSpace ℝ (Fin m), ((a + inner ℝ b u : ℝ) : EReal)) ↔
      ∃ u : EuclideanSpace ℝ (Fin m), c ≤ a + inner ℝ b u := by
  constructor
  · intro hsup
    by_cases hb : b = 0
    · refine ⟨0, ?_⟩
      have hconst :
          (⨆ u : EuclideanSpace ℝ (Fin m), ((a + inner ℝ b u : ℝ) : EReal)) = (a : EReal) := by
        simp [hb]
      rw [hconst] at hsup
      simpa [hb] using EReal.coe_le_coe_iff.mp hsup
    · have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
      refine ⟨((c - a) / ‖b‖ ^ 2) • b, ?_⟩
      rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hb2]
      linarith
  · rintro ⟨u, hu⟩
    exact (EReal.coe_le_coe_iff.mpr hu).trans
      (le_iSup (fun v : EuclideanSpace ℝ (Fin m) ↦ ((a + inner ℝ b v : ℝ) : EReal)) u)

/-- A valid CLF admits at least one stabilizing input at every `x ∈ D \ {0}`. -/
theorem IsCLF.clfInputSet_nonempty {f G D V α_l}
    (hCLF : IsCLF (n := n) (m := m) f G D V α_l)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D \ {0}) :
    (clfInputSet f G V α_l x).Nonempty := by
  have hinf := hCLF.2.2.2.2.2.2 x hx
  simp_rw [← inner_lieDerivGVec] at hinf ⊢
  obtain ⟨u, hu⟩ := iInf_affine_le_iff.mp hinf
  exact ⟨u, by simpa only [mem_clfInputSet_iff, ← inner_lieDerivGVec] using hu⟩

/-- At any `x ∈ D \ {0}` where `ODE.lieDerivMap G V x = 0`, a CLF satisfies
`Dynamics.lieDeriv f V x ≤ -α_l (V x)`. -/
theorem IsCLF.lieDeriv_le_of_lieDerivMap_eq_zero {f G D V α_l}
    (hCLF : IsCLF (n := n) (m := m) f G D V α_l)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D \ {0}) (hG0 : ODE.lieDerivMap G V x = 0) :
    Dynamics.lieDeriv f V x ≤ -α_l (V x) := by
  obtain ⟨u, hu⟩ := hCLF.clfInputSet_nonempty hx
  rw [mem_clfInputSet_iff, hG0, zero_apply, add_zero] at hu
  exact hu

/-- Every continuous extended class-$\mathcal{K}$ function in `ODE.IsExtendedClassK` satisfies
`Dynamics.IsExtendedClassK`. -/
theorem isExtendedClassK_dynamics_of_ode {α : ℝ → ℝ} (hα : ODE.IsExtendedClassK α) :
    Dynamics.IsExtendedClassK α :=
  Dynamics.isExtendedClassK_iff.mpr ⟨hα.map_zero, hα.strictMono⟩

/-- Control barrier function (CBF) on `D` for the control-affine system
$\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}) + \mathbf{G}(\mathbf{x})\mathbf{u}$ with continuous
extended class-$\mathcal{K}$ function `α_h`. The supremum is taken in `EReal` to avoid totalized
real defaults. -/
def IsCBF : Prop :=
  ContDiff ℝ 1 h ∧ ODE.IsExtendedClassK α_h ∧
    ∀ x ∈ D,
      ((-α_h (h x) : ℝ) : EReal) ≤
        (⨆ u : EuclideanSpace ℝ (Fin m),
          ((Dynamics.lieDeriv f h x + ODE.lieDerivMap G h x u : ℝ) : EReal))

/-- Definitional unfolding of `IsCBF`. -/
theorem isCBF_def :
    IsCBF f G D h α_h =
      (ContDiff ℝ 1 h ∧ ODE.IsExtendedClassK α_h ∧
        ∀ x ∈ D,
          ((-α_h (h x) : ℝ) : EReal) ≤
            (⨆ u : EuclideanSpace ℝ (Fin m),
              ((Dynamics.lieDeriv f h x + ODE.lieDerivMap G h x u : ℝ) : EReal))) := by
  rw [IsCBF]

/-- Characterization of `IsCBF`. -/
@[simp]
theorem isCBF_iff {f G D h α_h} :
    IsCBF (n := n) (m := m) f G D h α_h ↔
      ContDiff ℝ 1 h ∧ ODE.IsExtendedClassK α_h ∧
        ∀ x ∈ D,
          ((-α_h (h x) : ℝ) : EReal) ≤
            (⨆ u : EuclideanSpace ℝ (Fin m),
              ((Dynamics.lieDeriv f h x + ODE.lieDerivMap G h x u : ℝ) : EReal)) :=
  Iff.rfl

/-- The set $K_{\mathrm{cbf}}(\mathbf{x})$ of safe control inputs at state `x`. -/
def cbfInputSet (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | -α_h (h x) ≤ Dynamics.lieDeriv f h x + ODE.lieDerivMap G h x u}

/-- Definitional unfolding of `cbfInputSet`. -/
theorem cbfInputSet_def (x : EuclideanSpace ℝ (Fin n)) :
    cbfInputSet f G h α_h x =
      {u | -α_h (h x) ≤ Dynamics.lieDeriv f h x + ODE.lieDerivMap G h x u} := by
  rw [cbfInputSet]

/-- Membership characterization for `cbfInputSet`. -/
@[simp]
theorem mem_cbfInputSet_iff {f G h α_h}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ cbfInputSet (n := n) (m := m) f G h α_h x ↔
      -α_h (h x) ≤ Dynamics.lieDeriv f h x + ODE.lieDerivMap G h x u :=
  Iff.rfl

/-- A valid CBF admits at least one safe input at every `x ∈ D`. -/
theorem IsCBF.cbfInputSet_nonempty {f G D h α_h}
    (hCBF : IsCBF (n := n) (m := m) f G D h α_h)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    (cbfInputSet f G h α_h x).Nonempty := by
  have hsup := hCBF.2.2 x hx
  simp_rw [← inner_lieDerivGVec] at hsup ⊢
  obtain ⟨u, hu⟩ := le_iSup_affine_iff.mp hsup
  exact ⟨u, by simpa only [mem_cbfInputSet_iff, ← inner_lieDerivGVec] using hu⟩

/-- Standing safety assumption (Assumption 1): the safe set `Dynamics.safeSet h` is contained in
`D`, `h` is a CBF on `D`, `0 < h 0` (so `0` lies strictly inside the safe set), and `h` has
relative degree one everywhere on `D` (`ODE.lieDerivMap G h x ≠ 0`). -/
def IsRegularCBFOn : Prop :=
  Dynamics.safeSet h ⊆ D ∧ IsCBF f G D h α_h ∧ 0 < h 0 ∧
    ∀ x ∈ D, ODE.lieDerivMap G h x ≠ 0

/-- Definitional unfolding of `IsRegularCBFOn`. -/
theorem isRegularCBFOn_def :
    IsRegularCBFOn f G D h α_h =
      (Dynamics.safeSet h ⊆ D ∧ IsCBF f G D h α_h ∧ 0 < h 0 ∧
        ∀ x ∈ D, ODE.lieDerivMap G h x ≠ 0) := by
  rw [IsRegularCBFOn]

/-- Characterization of `IsRegularCBFOn`. -/
@[simp]
theorem isRegularCBFOn_iff {f G D h α_h} :
    IsRegularCBFOn (n := n) (m := m) f G D h α_h ↔
      Dynamics.safeSet h ⊆ D ∧ IsCBF f G D h α_h ∧ 0 < h 0 ∧
        ∀ x ∈ D, ODE.lieDerivMap G h x ≠ 0 :=
  Iff.rfl

/-- Under `IsRegularCBFOn`, `fderiv ℝ h x ≠ 0` at every `x ∈ D`. -/
theorem IsRegularCBFOn.fderiv_ne_zero {f G D h α_h}
    (hReg : IsRegularCBFOn (n := n) (m := m) f G D h α_h)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    fderiv ℝ h x ≠ 0 := by
  intro hf0
  apply hReg.2.2.2 x hx
  rw [ODE.lieDerivMap_def, hf0, ContinuousLinearMap.zero_comp]

/-- Under `IsRegularCBFOn`, `lieDerivGVec G h x ≠ 0` at every `x ∈ D`. -/
theorem IsRegularCBFOn.lieDerivGVec_ne_zero {f G D h α_h}
    (hReg : IsRegularCBFOn (n := n) (m := m) f G D h α_h)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    lieDerivGVec G h x ≠ 0 := by
  rw [ne_eq, lieDerivGVec_eq_zero_iff]
  exact hReg.2.2.2 x hx

/-- Under `IsRegularCBFOn`, a point `x ∈ D` lies in `interior (Dynamics.safeSet h)` if and only if
`0 < h x`. -/
theorem IsRegularCBFOn.mem_interior_safeSet_iff {f G D h α_h}
    (hReg : IsRegularCBFOn (n := n) (m := m) f G D h α_h)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    x ∈ interior (Dynamics.safeSet h) ↔ 0 < h x := by
  have hhCont : Continuous h := hReg.2.1.1.continuous
  constructor
  · intro hxInt
    have hge : 0 ≤ h x := (Dynamics.mem_safeSet_iff h x).mp (interior_subset hxInt)
    rcases hge.eq_or_lt with h0 | hpos
    · exfalso
      have hfd_ne : fderiv ℝ h x ≠ 0 := hReg.fderiv_ne_zero hx
      obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin n), fderiv ℝ h x v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hfd_ne (ContinuousLinearMap.ext hall)
      let w : EuclideanSpace ℝ (Fin n) := if fderiv ℝ h x v < 0 then v else -v
      have hw_neg : fderiv ℝ h x w < 0 := by
        dsimp only [w]
        split_ifs with hlt
        · exact hlt
        · rw [map_neg]
          linarith [(lt_or_gt_of_ne hv).resolve_left hlt]
      have hdiff : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • w) := by
        simpa using (hReg.2.1.1.differentiable one_ne_zero x).hasFDerivAt
      have hcurve : HasDerivAt (fun t : ℝ ↦ h (x + t • w)) (fderiv ℝ h x w) 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
        simpa [Function.comp_def] using hdiff.comp_hasDerivAt 0 hline
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (h (x + t • w) - h x)) (𝓝[>] 0)
          (𝓝 (fderiv ℝ h x w)) := by
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hcurve
        have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
          nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht
        simpa [slope_def_field, zero_smul, add_zero] using h1.mono_left hmono
      have hneg_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (h (x + t • w) - h x) < 0 :=
        hslope.eventually (Iio_mem_nhds hw_neg)
      have hmem_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • w ∈ interior (Dynamics.safeSet h) := by
        have hcont_line : ContinuousAt (fun t : ℝ ↦ x + t • w) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hnhds : interior (Dynamics.safeSet h) ∈ 𝓝 (x + (0 : ℝ) • w) := by
          simpa using isOpen_interior.mem_nhds hxInt
        exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (hcont_line.preimage_mem_nhds hnhds)
      have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht_pos, ht_neg, ht_mem⟩ := (hpos_ev.and (hneg_ev.and hmem_ev)).exists
      have hht_nonneg : 0 ≤ h (x + t • w) :=
        (Dynamics.mem_safeSet_iff h _).mp (interior_subset ht_mem)
      have hdiv_nonneg : 0 ≤ t⁻¹ * (h (x + t • w) - h x) := by
        rw [← h0, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr ht_pos.le) hht_nonneg
      linarith
    · exact hpos
  · intro hpos
    exact Dynamics.interior_safeSet_supset hhCont hpos

/-- Under `IsRegularCBFOn`, a point `x ∈ D` lies on `frontier (Dynamics.safeSet h)` if and only if
`h x = 0`. -/
theorem IsRegularCBFOn.mem_frontier_safeSet_iff {f G D h α_h}
    (hReg : IsRegularCBFOn (n := n) (m := m) f G D h α_h)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    x ∈ frontier (Dynamics.safeSet h) ↔ h x = 0 := by
  have hhCont : Continuous h := hReg.2.1.1.continuous
  constructor
  · intro hfr
    exact Dynamics.frontier_safeSet_subset hhCont hfr
  · intro hx0
    change x ∈ closure (Dynamics.safeSet h) \ interior (Dynamics.safeSet h)
    rw [(Dynamics.isClosed_safeSet hhCont).closure_eq]
    refine ⟨(Dynamics.mem_safeSet_iff h x).mpr (le_of_eq hx0.symm), ?_⟩
    rw [hReg.mem_interior_safeSet_iff hx]
    linarith

/-- Under `IsRegularCBFOn`, `frontier (Dynamics.safeSet h)` is contained in `D \ {0}`. -/
theorem IsRegularCBFOn.frontier_safeSet_subset_diff_zero {f G D h α_h}
    (hReg : IsRegularCBFOn (n := n) (m := m) f G D h α_h) :
    frontier (Dynamics.safeSet h) ⊆ D \ {0} := by
  have hhCont : Continuous h := hReg.2.1.1.continuous
  intro x hx
  have hxSafe : x ∈ Dynamics.safeSet h := by
    have hcl : x ∈ closure (Dynamics.safeSet h) := hx.1
    rwa [(Dynamics.isClosed_safeSet hhCont).closure_eq] at hcl
  have hx0 : h x = 0 := Dynamics.frontier_safeSet_subset hhCont hx
  refine ⟨hReg.1 hxSafe, fun hxeq ↦ ?_⟩
  rw [hxeq] at hx0
  linarith [hReg.2.2.1]

end ClfCbf

/-! ### Closed-Form CBF-QP Controller -/

section CbfQpDefs

variable {n m : ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
variable (G : EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)))
variable (h : EuclideanSpace ℝ (Fin n) → ℝ) (α_h : ℝ → ℝ)
variable (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
variable (x : EuclideanSpace ℝ (Fin n))

/-- Nominal closed-loop vector field $\mathbf{e}(\mathbf{x}) := \mathbf{f}(\mathbf{x}) +
\mathbf{G}(\mathbf{x}) \mathbf{r}(\mathbf{x})$. -/
def nominalClosedLoop : EuclideanSpace ℝ (Fin n) :=
  f x + G x (r x)

/-- Definitional unfolding of `nominalClosedLoop`. -/
theorem nominalClosedLoop_def : nominalClosedLoop f G r x = f x + G x (r x) := by
  rw [nominalClosedLoop]

/-- Pointwise evaluation of `nominalClosedLoop`. -/
@[simp]
theorem nominalClosedLoop_apply : nominalClosedLoop f G r x = f x + G x (r x) := by
  rw [nominalClosedLoop]

/-- Active-constraint CBF-QP control input
$\bar{\mathbf{u}}(\mathbf{x}) = \mathbf{r}(\mathbf{x}) -
\frac{\nabla h(\mathbf{x})^\top \mathbf{e}(\mathbf{x}) + \alpha_h(h(\mathbf{x}))}
{\|\mathcal{L}_{\mathbf{G}} h(\mathbf{x})\|_2^2} \mathcal{L}_{\mathbf{G}} h(\mathbf{x})^\top$. -/
noncomputable def cbfQpActiveInput : EuclideanSpace ℝ (Fin m) :=
  r x -
    ((inner ℝ (gradient h x) (nominalClosedLoop f G r x) + α_h (h x)) /
      ‖lieDerivGVec G h x‖ ^ 2) • lieDerivGVec G h x

/-- Definitional unfolding of `cbfQpActiveInput`. -/
theorem cbfQpActiveInput_def :
    cbfQpActiveInput f G h α_h r x =
      r x -
        ((inner ℝ (gradient h x) (nominalClosedLoop f G r x) + α_h (h x)) /
          ‖lieDerivGVec G h x‖ ^ 2) • lieDerivGVec G h x := by
  rw [cbfQpActiveInput]

/-- Closed-form CBF-QP feedback control law $\mathbf{u}^*(\mathbf{x})$. -/
noncomputable def cbfQpControl : EuclideanSpace ℝ (Fin m) :=
  if 0 ≤ inner ℝ (gradient h x) (nominalClosedLoop f G r x) + α_h (h x) then
    r x
  else
    cbfQpActiveInput f G h α_h r x

/-- Definitional unfolding of `cbfQpControl`. -/
theorem cbfQpControl_def :
    cbfQpControl f G h α_h r x =
      if 0 ≤ inner ℝ (gradient h x) (nominalClosedLoop f G r x) + α_h (h x) then
        r x
      else
        cbfQpActiveInput f G h α_h r x := by
  rw [cbfQpControl]

/-- When the CBF constraint is inactive at the nominal input, `cbfQpControl` returns `r x`. -/
theorem cbfQpControl_of_nonneg {f G h α_h r x}
    (hge : 0 ≤ inner ℝ (gradient h x) (nominalClosedLoop (n := n) (m := m) f G r x) + α_h (h x)) :
    cbfQpControl f G h α_h r x = r x := by
  rw [cbfQpControl_def, ite_eq_left hge]

/-- When the CBF constraint is violated at the nominal input, `cbfQpControl` returns
`cbfQpActiveInput`. -/
theorem cbfQpControl_of_neg {f G h α_h r x}
    (hlt : inner ℝ (gradient h x) (nominalClosedLoop (n := n) (m := m) f G r x) + α_h (h x) < 0) :
    cbfQpControl f G h α_h r x = cbfQpActiveInput f G h α_h r x := by
  rw [cbfQpControl_def, ite_eq_right (not_le.mpr hlt)]

end CbfQpDefs

/-! ### CLF-CBF-DCP Parameterization, LCP Data, and Boundary Sets -/

section DcpDefs

variable {n m : ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
variable (G : EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)))
variable (V h : EuclideanSpace ℝ (Fin n) → ℝ)
variable (α_l α_h : ℝ → ℝ)
variable (w_l w_h w_p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
variable (x : EuclideanSpace ℝ (Fin n))

/-- Unforced CLF decay margin $F_l(\mathbf{x}) := \mathcal{L}_{\mathbf{f}} V(\mathbf{x}) +
\alpha_l(V(\mathbf{x}))$. -/
noncomputable def clfMargin : ℝ :=
  Dynamics.lieDeriv f V x + α_l (V x)

/-- Definitional unfolding of `clfMargin`. -/
theorem clfMargin_def : clfMargin f V α_l x = Dynamics.lieDeriv f V x + α_l (V x) := by
  rw [clfMargin]

/-- Pointwise evaluation of `clfMargin`. -/
@[simp]
theorem clfMargin_apply : clfMargin f V α_l x = Dynamics.lieDeriv f V x + α_l (V x) := by
  rw [clfMargin]

/-- Unforced CBF safety margin $F_h(\mathbf{x}) := \mathcal{L}_{\mathbf{f}} h(\mathbf{x}) +
\alpha_h(h(\mathbf{x}))$. -/
noncomputable def cbfMargin : ℝ :=
  Dynamics.lieDeriv f h x + α_h (h x)

/-- Definitional unfolding of `cbfMargin`. -/
theorem cbfMargin_def : cbfMargin f h α_h x = Dynamics.lieDeriv f h x + α_h (h x) := by
  rw [cbfMargin]

/-- Pointwise evaluation of `cbfMargin`. -/
@[simp]
theorem cbfMargin_apply : cbfMargin f h α_h x = Dynamics.lieDeriv f h x + α_h (h x) := by
  rw [cbfMargin]

/-- Lower-triangular $2 \times 2$ matrix with entries `[[a, 0], [c, d]]`. -/
def lowerTriangularMatrix (a c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => 0
    | 1, 0 => c
    | 1, 1 => d

/-- Definitional unfolding of `lowerTriangularMatrix`. -/
theorem lowerTriangularMatrix_def (a c d : ℝ) :
    lowerTriangularMatrix a c d =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => a
        | 0, 1 => 0
        | 1, 0 => c
        | 1, 1 => d := by
  unfold lowerTriangularMatrix
  rfl

/-- Entry `(0, 0)` of `lowerTriangularMatrix a c d`. -/
@[simp]
theorem lowerTriangularMatrix_00 (a c d : ℝ) : lowerTriangularMatrix a c d 0 0 = a := by
  rw [lowerTriangularMatrix_def]; rfl

/-- Entry `(0, 1)` of `lowerTriangularMatrix a c d`. -/
@[simp]
theorem lowerTriangularMatrix_01 (a c d : ℝ) : lowerTriangularMatrix a c d 0 1 = 0 := by
  rw [lowerTriangularMatrix_def]; rfl

/-- Entry `(1, 0)` of `lowerTriangularMatrix a c d`. -/
@[simp]
theorem lowerTriangularMatrix_10 (a c d : ℝ) : lowerTriangularMatrix a c d 1 0 = c := by
  rw [lowerTriangularMatrix_def]; rfl

/-- Entry `(1, 1)` of `lowerTriangularMatrix a c d`. -/
@[simp]
theorem lowerTriangularMatrix_11 (a c d : ℝ) : lowerTriangularMatrix a c d 1 1 = d := by
  rw [lowerTriangularMatrix_def]; rfl

/-- The $2 \times 2$ lower-triangular LCP matrix associated with the CLF-CBF-DCP constraints. -/
noncomputable def dcpLcpMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  lowerTriangularMatrix
    (-ODE.lieDerivMap G V x (w_l x))
    (ODE.lieDerivMap G h x (w_l x))
    (ODE.lieDerivMap G h x (w_h x))

/-- Definitional unfolding of `dcpLcpMatrix`. -/
theorem dcpLcpMatrix_def :
    dcpLcpMatrix G V h w_l w_h x =
      lowerTriangularMatrix
        (-ODE.lieDerivMap G V x (w_l x))
        (ODE.lieDerivMap G h x (w_l x))
        (ODE.lieDerivMap G h x (w_h x)) := by
  rw [dcpLcpMatrix]

/-- The LCP offset vector `q(x) = [-F_l(x), F_h(x)]` of the CLF-CBF-DCP constraints. -/
noncomputable def dcpLcpOffset : Fin 2 → ℝ :=
  ![-clfMargin f V α_l x, cbfMargin f h α_h x]

/-- Definitional unfolding of `dcpLcpOffset`. -/
theorem dcpLcpOffset_def :
    dcpLcpOffset f V h α_l α_h x = ![-clfMargin f V α_l x, cbfMargin f h α_h x] := by
  rw [dcpLcpOffset]

/-- First component of `dcpLcpOffset`. -/
@[simp]
theorem dcpLcpOffset_zero : dcpLcpOffset f V h α_l α_h x 0 = -clfMargin f V α_l x := by
  rw [dcpLcpOffset_def]; rfl

/-- Second component of `dcpLcpOffset`. -/
@[simp]
theorem dcpLcpOffset_one : dcpLcpOffset f V h α_l α_h x 1 = cbfMargin f h α_h x := by
  rw [dcpLcpOffset_def]; rfl

/-- Parameterized CLF-CBF-DCP control input $\mathbf{u} = \mathbf{w}_l \bar{u}_l +
\mathbf{w}_h \bar{u}_h$. -/
def dcpInput (uBar_l uBar_h : ℝ) : EuclideanSpace ℝ (Fin m) :=
  uBar_l • w_l x + uBar_h • w_h x

/-- Definitional unfolding of `dcpInput`. -/
theorem dcpInput_def (uBar_l uBar_h : ℝ) :
    dcpInput w_l w_h x uBar_l uBar_h = uBar_l • w_l x + uBar_h • w_h x := by
  rw [dcpInput]

/-- Pointwise evaluation of `dcpInput`. -/
@[simp]
theorem dcpInput_apply (uBar_l uBar_h : ℝ) :
    dcpInput w_l w_h x uBar_l uBar_h = uBar_l • w_l x + uBar_h • w_h x := by
  rw [dcpInput]

/-- Closed-form CLF control magnitude $\bar{u}_l$ (nonnegative-branch convention). -/
noncomputable def dcpClosedFormUl : ℝ :=
  if 0 ≤ clfMargin f V α_l x then
    -(clfMargin f V α_l x / ODE.lieDerivMap G V x (w_l x))
  else
    0

/-- Definitional unfolding of `dcpClosedFormUl`. -/
theorem dcpClosedFormUl_def :
    dcpClosedFormUl f G V α_l w_l x =
      if 0 ≤ clfMargin f V α_l x then
        -(clfMargin f V α_l x / ODE.lieDerivMap G V x (w_l x))
      else
        0 := by
  rw [dcpClosedFormUl]

/-- Alternative CLF control magnitude $\bar{u}_l$ (strictly-positive branch convention), avoiding
the zero-margin non-degeneracy assumption. -/
noncomputable def dcpAltUl : ℝ :=
  if 0 < clfMargin f V α_l x then
    -(clfMargin f V α_l x / ODE.lieDerivMap G V x (w_l x))
  else
    0

/-- Definitional unfolding of `dcpAltUl`. -/
theorem dcpAltUl_def :
    dcpAltUl f G V α_l w_l x =
      if 0 < clfMargin f V α_l x then
        -(clfMargin f V α_l x / ODE.lieDerivMap G V x (w_l x))
      else
        0 := by
  rw [dcpAltUl]

/-- `dcpClosedFormUl` and `dcpAltUl` agree at every state `x`. -/
theorem dcpClosedFormUl_eq_dcpAltUl :
    dcpClosedFormUl f G V α_l w_l x = dcpAltUl f G V α_l w_l x := by
  rw [dcpClosedFormUl_def, dcpAltUl_def]
  rcases lt_trichotomy (0 : ℝ) (clfMargin f V α_l x) with hpos | hzero | hneg
  · rw [ite_eq_left hpos.le, ite_eq_left hpos]
  · rw [← hzero, ite_eq_left le_rfl, ite_eq_right (lt_irrefl 0), zero_div, neg_zero]
  · rw [ite_eq_right (not_le.mpr hneg), ite_eq_right (not_lt.mpr hneg.le)]

/-- Closed-form CBF control magnitude $\bar{u}_h$ given CLF magnitude `uBar_l`. -/
noncomputable def dcpClosedFormUh (uBar_l : ℝ) : ℝ :=
  max (-((cbfMargin f h α_h x + ODE.lieDerivMap G h x (w_l x) * uBar_l) /
    ODE.lieDerivMap G h x (w_h x))) 0

/-- Definitional unfolding of `dcpClosedFormUh`. -/
theorem dcpClosedFormUh_def (uBar_l : ℝ) :
    dcpClosedFormUh f G h α_h w_l w_h x uBar_l =
      max (-((cbfMargin f h α_h x + ODE.lieDerivMap G h x (w_l x) * uBar_l) /
        ODE.lieDerivMap G h x (w_h x))) 0 := by
  rw [dcpClosedFormUh]

/-- `dcpClosedFormUh` is always nonnegative. -/
theorem dcpClosedFormUh_nonneg (uBar_l : ℝ) :
    0 ≤ dcpClosedFormUh f G h α_h w_l w_h x uBar_l := by
  rw [dcpClosedFormUh_def]
  exact le_max_right _ 0

/-- The zero-CLF-margin set $\mathcal{E} := \{\mathbf{x} \in \mathcal{D} \setminus \{\mathbf{0}\}
\mid F_l(\mathbf{x}) = 0\}$. -/
def clfNullMarginSet (D : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ D \ {0} | clfMargin f V α_l y = 0}

/-- Definitional unfolding of `clfNullMarginSet`. -/
theorem clfNullMarginSet_def (D : Set (EuclideanSpace ℝ (Fin n))) :
    clfNullMarginSet f V α_l D = {y ∈ D \ {0} | clfMargin f V α_l y = 0} := by
  rw [clfNullMarginSet]

/-- Membership characterization for `clfNullMarginSet`. -/
@[simp]
theorem mem_clfNullMarginSet_iff {f V α_l}
    {D : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ clfNullMarginSet (n := n) f V α_l D ↔ y ∈ D \ {0} ∧ clfMargin f V α_l y = 0 :=
  Iff.rfl

/-- Naive stabilizing direction $\mathbf{w}_l(\mathbf{x}) = -\mathcal{L}_{\mathbf{G}}
V(\mathbf{x})^\top$. -/
noncomputable def naiveWl : EuclideanSpace ℝ (Fin m) :=
  -lieDerivGVec G V x

/-- Definitional unfolding of `naiveWl`. -/
theorem naiveWl_def : naiveWl G V x = -lieDerivGVec G V x := by
  rw [naiveWl]

/-- Pointwise evaluation of `naiveWl`. -/
@[simp]
theorem naiveWl_apply : naiveWl G V x = -lieDerivGVec G V x := by
  rw [naiveWl]

/-- Modified safety direction $\mathbf{w}_h(\mathbf{x}) = \mathcal{L}_{\mathbf{G}}
h(\mathbf{x})^\top + k \mathbf{w}_p(\mathbf{x})$. -/
noncomputable def modifiedWh (k : ℝ) : EuclideanSpace ℝ (Fin m) :=
  lieDerivGVec G h x + k • w_p x

/-- Definitional unfolding of `modifiedWh`. -/
theorem modifiedWh_def (k : ℝ) :
    modifiedWh G h w_p x k = lieDerivGVec G h x + k • w_p x := by
  rw [modifiedWh]

/-- Pointwise evaluation of `modifiedWh`. -/
@[simp]
theorem modifiedWh_apply (k : ℝ) :
    modifiedWh G h w_p x k = lieDerivGVec G h x + k • w_p x := by
  rw [modifiedWh]

/-- The naive CLF magnitude $\bar{u}_l(\mathbf{x})$ evaluated with `naiveWl G V`. -/
noncomputable def dcpNaiveUl : ℝ :=
  dcpAltUl f G V α_l (naiveWl G V) x

/-- Definitional unfolding of `dcpNaiveUl`. -/
theorem dcpNaiveUl_def : dcpNaiveUl f G V α_l x = dcpAltUl f G V α_l (naiveWl G V) x := by
  rw [dcpNaiveUl]

/-- The naive CBF magnitude $\bar{u}_h(\mathbf{x})$ evaluated with `naiveWl G V` and
`lieDerivGVec G h`. -/
noncomputable def dcpNaiveUh : ℝ :=
  dcpClosedFormUh f G h α_h (naiveWl G V) (lieDerivGVec G h) x (dcpNaiveUl f G V α_l x)

/-- Definitional unfolding of `dcpNaiveUh`. -/
theorem dcpNaiveUh_def :
    dcpNaiveUh f G V h α_l α_h x =
      dcpClosedFormUh f G h α_h (naiveWl G V) (lieDerivGVec G h) x (dcpNaiveUl f G V α_l x) := by
  rw [dcpNaiveUh]

/-- The unperturbed CLF-CBF-DCP vector field
$\mathbf{F}_u(\mathbf{x}) := \mathbf{f}(\mathbf{x}) + \mathbf{G}(\mathbf{x})
[-\mathcal{L}_{\mathbf{G}} V(\mathbf{x})^\top \bar{u}_l(\mathbf{x}) +
\mathcal{L}_{\mathbf{G}} h(\mathbf{x})^\top \bar{u}_h(\mathbf{x})]$. -/
noncomputable def dcpUnforcedField : EuclideanSpace ℝ (Fin n) :=
  f x + G x (dcpNaiveUl f G V α_l x • (-lieDerivGVec G V x) +
    dcpNaiveUh f G V h α_l α_h x • lieDerivGVec G h x)

/-- Definitional unfolding of `dcpUnforcedField`. -/
theorem dcpUnforcedField_def :
    dcpUnforcedField f G V h α_l α_h x =
      f x + G x (dcpNaiveUl f G V α_l x • (-lieDerivGVec G V x) +
        dcpNaiveUh f G V h α_l α_h x • lieDerivGVec G h x) := by
  rw [dcpUnforcedField]

/-- The modified CLF-CBF-DCP closed-loop vector field with direction
$\mathbf{w}_h(\mathbf{x}) = \mathcal{L}_{\mathbf{G}} h(\mathbf{x})^\top +
k \mathbf{w}_p(\mathbf{x})$ and control magnitudes from the alternative CLF-CBF-DCP law. -/
noncomputable def dcpModifiedClosedLoop (k : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let u_l := dcpAltUl f G V α_l (naiveWl G V) x
  let wh := fun y ↦ modifiedWh G h w_p y k
  let u_h := dcpClosedFormUh f G h α_h (naiveWl G V) wh x u_l
  f x + G x (dcpInput (naiveWl G V) wh x u_l u_h)

/-- Definitional unfolding of `dcpModifiedClosedLoop`. -/
theorem dcpModifiedClosedLoop_def (k : ℝ) :
    dcpModifiedClosedLoop f G V h α_l α_h w_p x k =
      f x + G x (dcpInput (naiveWl G V) (fun y ↦ modifiedWh G h w_p y k) x
        (dcpAltUl f G V α_l (naiveWl G V) x)
        (dcpClosedFormUh f G h α_h (naiveWl G V) (fun y ↦ modifiedWh G h w_p y k) x
          (dcpAltUl f G V α_l (naiveWl G V) x))) := by
  rw [dcpModifiedClosedLoop]

/-- Two vectors `a, b` are linearly dependent and point in the same direction ($\mathbf{a} \parallel
\mathbf{b}$) if `a = c • b` for some strictly positive scalar `c > 0`. -/
def SameDirection (a b : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ a = c • b

/-- Definitional unfolding of `SameDirection`. -/
theorem sameDirection_def (a b : EuclideanSpace ℝ (Fin n)) :
    SameDirection a b = (∃ c : ℝ, 0 < c ∧ a = c • b) := by
  rw [SameDirection]

/-- Characterization of `SameDirection`. -/
@[simp]
theorem sameDirection_iff {a b : EuclideanSpace ℝ (Fin n)} :
    SameDirection a b ↔ ∃ c : ℝ, 0 < c ∧ a = c • b :=
  Iff.rfl

/-- On nonzero vectors, `SameDirection a b` agrees with Mathlib's `SameRay ℝ a b`. -/
theorem sameDirection_iff_sameRay {a b : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (hb : b ≠ 0) :
    SameDirection a b ↔ SameRay ℝ a b := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact SameRay.sameRay_pos_smul_left b hc
  · intro hray
    obtain ⟨r₁, r₂, hr₁, hr₂, heq⟩ := hray.exists_pos ha hb
    refine ⟨r₂ / r₁, div_pos hr₂ hr₁, ?_⟩
    rw [div_eq_inv_mul, mul_smul, ← heq, inv_smul_smul₀ hr₁.ne']

/-- Boundary collinearity set $\Omega := \{\mathbf{x} \in \partial \mathcal{C} \mid
-\mathbf{F}_u(\mathbf{x}) \parallel \mathbf{G}(\mathbf{x}) \mathbf{w}_p(\mathbf{x}),\;
\mathbf{F}_u(\mathbf{x}) \neq \mathbf{0}\}$. -/
def dcpCollinearBoundarySet : Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ frontier (Dynamics.safeSet h) |
    SameDirection (-dcpUnforcedField f G V h α_l α_h y) (G y (w_p y)) ∧
      dcpUnforcedField f G V h α_l α_h y ≠ 0}

/-- Definitional unfolding of `dcpCollinearBoundarySet`. -/
theorem dcpCollinearBoundarySet_def :
    dcpCollinearBoundarySet f G V h α_l α_h w_p =
      {y ∈ frontier (Dynamics.safeSet h) |
        SameDirection (-dcpUnforcedField f G V h α_l α_h y) (G y (w_p y)) ∧
          dcpUnforcedField f G V h α_l α_h y ≠ 0} := by
  rw [dcpCollinearBoundarySet]

/-- Membership characterization for `dcpCollinearBoundarySet`. -/
@[simp]
theorem mem_dcpCollinearBoundarySet_iff {f G V h α_l α_h w_p} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ dcpCollinearBoundarySet (n := n) (m := m) f G V h α_l α_h w_p ↔
      y ∈ frontier (Dynamics.safeSet h) ∧
        SameDirection (-dcpUnforcedField f G V h α_l α_h y) (G y (w_p y)) ∧
        dcpUnforcedField f G V h α_l α_h y ≠ 0 :=
  Iff.rfl

/-- Active collinear boundary set $\mathcal{X} := \{\mathbf{x} \in \Omega \mid
\bar{u}_h(\mathbf{x}) > 0\}$. -/
def dcpActiveBoundarySet : Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ dcpCollinearBoundarySet f G V h α_l α_h w_p | 0 < dcpNaiveUh f G V h α_l α_h y}

/-- Definitional unfolding of `dcpActiveBoundarySet`. -/
theorem dcpActiveBoundarySet_def :
    dcpActiveBoundarySet f G V h α_l α_h w_p =
      {y ∈ dcpCollinearBoundarySet f G V h α_l α_h w_p | 0 < dcpNaiveUh f G V h α_l α_h y} := by
  rw [dcpActiveBoundarySet]

/-- Membership characterization for `dcpActiveBoundarySet`. -/
@[simp]
theorem mem_dcpActiveBoundarySet_iff {f G V h α_l α_h w_p} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ dcpActiveBoundarySet (n := n) (m := m) f G V h α_l α_h w_p ↔
      y ∈ dcpCollinearBoundarySet f G V h α_l α_h w_p ∧ 0 < dcpNaiveUh f G V h α_l α_h y :=
  Iff.rfl

/-- Residual potential-equilibria boundary set
$\mathcal{Q} := \{\mathbf{x} \in \Omega \mid 0 < \bar{u}_h(\mathbf{x}) < \nu\}$. -/
def dcpResidualEquilibriaSet (ν : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ dcpCollinearBoundarySet f G V h α_l α_h w_p |
    0 < dcpNaiveUh f G V h α_l α_h y ∧ dcpNaiveUh f G V h α_l α_h y < ν}

/-- Definitional unfolding of `dcpResidualEquilibriaSet`. -/
theorem dcpResidualEquilibriaSet_def (ν : ℝ) :
    dcpResidualEquilibriaSet f G V h α_l α_h w_p ν =
      {y ∈ dcpCollinearBoundarySet f G V h α_l α_h w_p |
        0 < dcpNaiveUh f G V h α_l α_h y ∧ dcpNaiveUh f G V h α_l α_h y < ν} := by
  rw [dcpResidualEquilibriaSet]

/-- Membership characterization for `dcpResidualEquilibriaSet`. -/
@[simp]
theorem mem_dcpResidualEquilibriaSet_iff {f G V h α_l α_h w_p} {ν : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ dcpResidualEquilibriaSet (n := n) (m := m) f G V h α_l α_h w_p ν ↔
      y ∈ dcpCollinearBoundarySet f G V h α_l α_h w_p ∧
        0 < dcpNaiveUh f G V h α_l α_h y ∧ dcpNaiveUh f G V h α_l α_h y < ν :=
  Iff.rfl

/-- Boundary limit set
$\mathcal{S} := \{\mathbf{x} \in \Omega \mid \bar{u}_h(\mathbf{x}) = 0,\;
\forall \varepsilon > 0,\; \mathcal{B}_\varepsilon(\mathbf{x}) \cap \mathcal{X} \neq
\emptyset\}$. -/
def dcpLimitBoundarySet : Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ dcpCollinearBoundarySet f G V h α_l α_h w_p |
    dcpNaiveUh f G V h α_l α_h y = 0 ∧
      ∀ ε > 0, (Metric.ball y ε ∩ dcpActiveBoundarySet f G V h α_l α_h w_p).Nonempty}

/-- Definitional unfolding of `dcpLimitBoundarySet`. -/
theorem dcpLimitBoundarySet_def :
    dcpLimitBoundarySet f G V h α_l α_h w_p =
      {y ∈ dcpCollinearBoundarySet f G V h α_l α_h w_p |
        dcpNaiveUh f G V h α_l α_h y = 0 ∧
          ∀ ε > 0, (Metric.ball y ε ∩ dcpActiveBoundarySet f G V h α_l α_h w_p).Nonempty} := by
  rw [dcpLimitBoundarySet]

/-- Membership characterization for `dcpLimitBoundarySet`. -/
@[simp]
theorem mem_dcpLimitBoundarySet_iff {f G V h α_l α_h w_p} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ dcpLimitBoundarySet (n := n) (m := m) f G V h α_l α_h w_p ↔
      y ∈ dcpCollinearBoundarySet f G V h α_l α_h w_p ∧
        dcpNaiveUh f G V h α_l α_h y = 0 ∧
        ∀ ε > 0, (Metric.ball y ε ∩ dcpActiveBoundarySet f G V h α_l α_h w_p).Nonempty :=
  Iff.rfl

end DcpDefs

end Papers.arxiv_2210_01978
