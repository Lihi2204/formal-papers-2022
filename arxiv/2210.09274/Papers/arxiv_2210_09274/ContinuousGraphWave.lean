module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei A. Avdonin, Aleksander S. Mikhaylov,
   Victor S. Mikhaylov, Abdon E. Choque-Rivero, "Discretization of the wave equation on a metric
   graph", arXiv:2210.09274, https://arxiv.org/abs/2210.09274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.Defs
public import PaperLib.Analysis.MetricGraph.Walk
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous Metric Graph Wave Problem, Energies, and Action Functional

Formalization of the continuous wave equations, nodal conditions, energy functionals, and
action functional from Section 2 ("Conditions at nodes on a metric graph") of Avdonin, Mikhaylov,
Mikhaylov, and Choque-Rivero (*Discretization of the wave equation on a metric graph*,
arXiv:2210.09274):

1. **Compact metric graph and boundary nodes**: `boundaryVertices` identifying the degree-`1`
   outer vertices $\Gamma = \{v \in V : \deg(v) = 1\}$ of a finite compact rayless metric graph
   `G : MetricGraph V BEdge Empty`, together with its internal-vertex characterization
   `not_mem_boundaryVertices_iff_two_le_vertexDegree` on connected graphs.
2. **Continuous wave fields, vertex continuity, and outgoing derivatives**:
   `ContinuousGraphWaveField`, `ContinuousGraphWaveField.toPointFun`, `IsVertexContinuousAt`,
   `IsVertexContinuous`, and `outgoingSpatialDeriv` along oriented incident half-edges
   `G.IncidHalfEdge v`.
3. **Continuous direct wave problem and point-mass generalization**: `IsContinuousWaveSolution`
   encoding the 1D edge wave equations, vertex continuity, Kirchhoff-Neumann flux balance,
   Dirichlet boundary data on $\Gamma$, and zero initial displacement and velocity, alongside
   `IsContinuousWaveSolutionWithMass` incorporating vertex point masses (Remark 2.1).
4. **Energies, action functional, and first variation**: `continuousKineticEnergy`,
   `continuousVertexKineticEnergy`, `continuousTotalKineticEnergy`, `continuousPotentialEnergy`,
   `continuousLagrangian`, `continuousAction`, and `continuousFirstVariation`.

## Main declarations

- `Papers.arxiv_2210_09274.boundaryVertices`,
  `Papers.arxiv_2210_09274.not_mem_boundaryVertices_iff_two_le_vertexDegree`
- `Papers.arxiv_2210_09274.ContinuousGraphWaveField`,
  `Papers.arxiv_2210_09274.ContinuousGraphWaveField.toPointFun`,
  `Papers.arxiv_2210_09274.IsVertexContinuousAt`, `Papers.arxiv_2210_09274.IsVertexContinuous`,
  `Papers.arxiv_2210_09274.outgoingSpatialDeriv`
- `Papers.arxiv_2210_09274.IsContinuousWaveSolution`,
  `Papers.arxiv_2210_09274.IsContinuousWaveSolutionWithMass`,
  `Papers.arxiv_2210_09274.isContinuousWaveSolutionWithMass_zero_iff`
- `Papers.arxiv_2210_09274.continuousKineticEnergy`,
  `Papers.arxiv_2210_09274.continuousVertexKineticEnergy`,
  `Papers.arxiv_2210_09274.continuousTotalKineticEnergy`,
  `Papers.arxiv_2210_09274.continuousPotentialEnergy`,
  `Papers.arxiv_2210_09274.continuousLagrangian`, `Papers.arxiv_2210_09274.continuousAction`,
  `Papers.arxiv_2210_09274.continuousFirstVariation`

## Source correspondence

- `wileyNJD-AMA.tex` (Section 2, `arXiv:2210.09274`):
  -  (boundary nodes $\Gamma$): `boundaryVertices`,
    `not_mem_boundaryVertices_iff_two_le_vertexDegree`.
  - -- (system $\mathbf{C}$): `ContinuousGraphWaveField`,
    `IsVertexContinuous`, `outgoingSpatialDeriv`, `IsContinuousWaveSolution`.
  - -- and action functional: `continuousKineticEnergy`,
    `continuousPotentialEnergy`, `continuousLagrangian`, `continuousAction`,
    `continuousFirstVariation`.
  - Remark 2.1 (point masses at internal nodes): `continuousVertexKineticEnergy`,
    `continuousTotalKineticEnergy`, `IsContinuousWaveSolutionWithMass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09274

open MeasureTheory Set
open scoped Interval

/-- Canonical `Fintype` instance on oriented incident half-edges `G.IncidHalfEdge v` when `BEdge`
is finite and `V` has decidable equality. -/
@[instance_reducible]
noncomputable def instFintypeIncidHalfEdge {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) [Fintype BEdge] [DecidableEq V] (v : V) :
    Fintype (G.IncidHalfEdge v) :=
  Fintype.ofEquiv _ (G.incidHalfEdgeEquivSum v).symm

/-! ### 1. Compact Metric Graphs and Boundary Vertices -/

section BoundaryVertices

variable {V BEdge : Type*}

/-- The boundary $\Gamma = \{v \in V : \deg(v) = 1\}$ of outer degree-`1` nodes of a compact
rayless metric graph `G`. -/
def boundaryVertices (G : MetricGraph V BEdge Empty) : Set V :=
  {v : V | G.vertexDegree v = 1}

lemma boundaryVertices_def (G : MetricGraph V BEdge Empty) :
    boundaryVertices G = {v : V | G.vertexDegree v = 1} := rfl

@[simp, grind =] lemma mem_boundaryVertices_iff (G : MetricGraph V BEdge Empty) (v : V) :
    v ∈ boundaryVertices G ↔ G.vertexDegree v = 1 := Iff.rfl

/-- Every finite-edge rayless metric multigraph is combinatorially compact (`IsCompactGraph`). -/
lemma isCompactGraph_of_finite (G : MetricGraph V BEdge Empty) [Finite BEdge] :
    G.IsCompactGraph := by
  rw [MetricGraph.isCompactGraph_iff]; exact ⟨inferInstance, inferInstance⟩

/-- On a connected finite-edge rayless metric graph with at least one edge, a vertex lies outside
the degree-`1` boundary `boundaryVertices G` if and only if its degree is at least `2`. -/
theorem not_mem_boundaryVertices_iff_two_le_vertexDegree (G : MetricGraph V BEdge Empty)
    [Finite BEdge] (hconn : G.IsConnected) (hne : Nonempty BEdge) (v : V) :
    v ∉ boundaryVertices G ↔ 2 ≤ G.vertexDegree v := by
  have h1 : 1 ≤ G.vertexDegree v :=
    hconn.2.one_le_vertexDegree (hne.map Sum.inl) (fun w ↦ inferInstance) v
  rw [mem_boundaryVertices_iff]; omega

end BoundaryVertices

/-! ### 2. Continuous Wave Fields, Vertex Continuity, and Outgoing Derivatives -/

section WaveFields

variable {V BEdge : Type*}

/-- Time-dependent scalar displacement field on a compact rayless metric graph `G`, consisting of
edgewise displacements `uEdge e x t` for $x \in [0, \ell_e]$, $t \in \mathbb{R}$, and vertex
displacements `uVert v t`. -/
@[ext]
structure ContinuousGraphWaveField (G : MetricGraph V BEdge Empty) where
  /-- Edgewise displacement $u^e(x, t)$ along bounded edge `e` at coordinate `x` and time `t`. -/
  uEdge : BEdge → ℝ → ℝ → ℝ
  /-- Vertex displacement $u(v, t)$ at vertex `v` and time `t`. -/
  uVert : V → ℝ → ℝ

namespace ContinuousGraphWaveField

variable {G : MetricGraph V BEdge Empty}

instance : Zero (ContinuousGraphWaveField G) := ⟨⟨fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩⟩
instance : Add (ContinuousGraphWaveField G) :=
  ⟨fun u w ↦ ⟨fun e x t ↦ u.uEdge e x t + w.uEdge e x t, fun v t ↦ u.uVert v t + w.uVert v t⟩⟩
instance : SMul ℝ (ContinuousGraphWaveField G) :=
  ⟨fun c u ↦ ⟨fun e x t ↦ c * u.uEdge e x t, fun v t ↦ c * u.uVert v t⟩⟩

@[simp, grind =] lemma zero_uEdge (e : BEdge) (x t : ℝ) :
    (0 : ContinuousGraphWaveField G).uEdge e x t = 0 := rfl
@[simp, grind =] lemma zero_uVert (v : V) (t : ℝ) :
    (0 : ContinuousGraphWaveField G).uVert v t = 0 := rfl
@[simp, grind =] lemma add_uEdge (u w : ContinuousGraphWaveField G) (e : BEdge) (x t : ℝ) :
    (u + w).uEdge e x t = u.uEdge e x t + w.uEdge e x t := rfl
@[simp, grind =] lemma add_uVert (u w : ContinuousGraphWaveField G) (v : V) (t : ℝ) :
    (u + w).uVert v t = u.uVert v t + w.uVert v t := rfl
@[simp, grind =] lemma smul_uEdge (c : ℝ) (u : ContinuousGraphWaveField G) (e : BEdge) (x t : ℝ) :
    (c • u).uEdge e x t = c * u.uEdge e x t := rfl
@[simp, grind =] lemma smul_uVert (c : ℝ) (u : ContinuousGraphWaveField G) (v : V) (t : ℝ) :
    (c • u).uVert v t = c * u.uVert v t := rfl

/-- Assemble `u` at time `t` as a global scalar function `G.Point → ℝ` via `G.mkFun`. -/
noncomputable def toPointFun (u : ContinuousGraphWaveField G) (t : ℝ) : G.Point → ℝ :=
  G.mkFun (fun v ↦ u.uVert v t) (fun e x ↦ u.uEdge e x t) Empty.elim

lemma toPointFun_def (u : ContinuousGraphWaveField G) (t : ℝ) :
    u.toPointFun t = G.mkFun (fun v ↦ u.uVert v t) (fun e x ↦ u.uEdge e x t) Empty.elim := rfl

@[simp, grind =] lemma toPointFun_vertex (u : ContinuousGraphWaveField G) (t : ℝ) (v : V) :
    u.toPointFun t (.vertex v) = u.uVert v t := rfl

@[simp, grind =] lemma toPointFun_edge (u : ContinuousGraphWaveField G) (t : ℝ) (e : BEdge)
    (x : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    u.toPointFun t (.edge e x) = u.uEdge e x.1 t := rfl

end ContinuousGraphWaveField

/-- Vertex continuity of `u` at time `t`: every oriented half-edge incident to `v` has endpoint
displacement matching `u.uVert v t`. -/
def IsVertexContinuousAt (G : MetricGraph V BEdge Empty)
    (u : ContinuousGraphWaveField G) (t : ℝ) : Prop :=
  ∀ (v : V) (h : G.IncidHalfEdge v), match h with
    | .outEdge e _ => u.uEdge e 0 t = u.uVert v t
    | .inEdge e _ => u.uEdge e (G.edgeLen e) t = u.uVert v t
    | .ray r _ => r.elim

lemma isVertexContinuousAt_def (G : MetricGraph V BEdge Empty)
    (u : ContinuousGraphWaveField G) (t : ℝ) :
    IsVertexContinuousAt G u t =
      ∀ (v : V) (h : G.IncidHalfEdge v), match h with
        | .outEdge e _ => u.uEdge e 0 t = u.uVert v t
        | .inEdge e _ => u.uEdge e (G.edgeLen e) t = u.uVert v t
        | .ray r _ => r.elim := rfl

/-- Global vertex continuity of `u` for all times `t : ℝ`. -/
def IsVertexContinuous (G : MetricGraph V BEdge Empty)
    (u : ContinuousGraphWaveField G) : Prop :=
  ∀ t : ℝ, IsVertexContinuousAt G u t

lemma isVertexContinuous_def (G : MetricGraph V BEdge Empty)
    (u : ContinuousGraphWaveField G) :
    IsVertexContinuous G u = ∀ t : ℝ, IsVertexContinuousAt G u t := rfl

@[grind =] lemma isVertexContinuous_iff (G : MetricGraph V BEdge Empty)
    (u : ContinuousGraphWaveField G) :
    IsVertexContinuous G u ↔ ∀ t : ℝ, IsVertexContinuousAt G u t := Iff.rfl

lemma IsVertexContinuousAt.outEdge {G : MetricGraph V BEdge Empty}
    {u : ContinuousGraphWaveField G} {t : ℝ} (hu : IsVertexContinuousAt G u t)
    (e : BEdge) : u.uEdge e 0 t = u.uVert (G.src e) t := hu (G.src e) (.outEdge e rfl)

lemma IsVertexContinuousAt.inEdge {G : MetricGraph V BEdge Empty}
    {u : ContinuousGraphWaveField G} {t : ℝ} (hu : IsVertexContinuousAt G u t)
    (e : BEdge) : u.uEdge e (G.edgeLen e) t = u.uVert (G.tgt e) t := hu (G.tgt e) (.inEdge e rfl)

/-- Under `IsVertexContinuousAt G u t`, `u.toPointFun t` agrees with `u.uEdge e · t` along the
clamped closed-edge parameterization `G.edgeMap e`. -/
theorem IsVertexContinuousAt.toPointFun_edgeMap {G : MetricGraph V BEdge Empty}
    {u : ContinuousGraphWaveField G} {t : ℝ} (hu : IsVertexContinuousAt G u t)
    (e : BEdge) {x : ℝ} (hx : x ∈ Set.Icc 0 (G.edgeLen e)) :
    u.toPointFun t (G.edgeMap e x) = u.uEdge e x t :=
  G.mkFun_edgeMap _ _ _ e (hu.outEdge e) (hu.inEdge e) hx

/-- Outgoing spatial derivative $\partial u^e(v, t)$ along an oriented incident half-edge
`h : G.IncidHalfEdge v` in the direction away from `v`. -/
noncomputable def outgoingSpatialDeriv (G : MetricGraph V BEdge Empty)
    (u : ContinuousGraphWaveField G) {v : V} (h : G.IncidHalfEdge v) (t : ℝ) : ℝ :=
  match h with
  | .outEdge e _ => deriv (fun x ↦ u.uEdge e x t) 0
  | .inEdge e _ => -deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e)
  | .ray r _ => r.elim

lemma outgoingSpatialDeriv_def (G : MetricGraph V BEdge Empty)
    (u : ContinuousGraphWaveField G) {v : V} (h : G.IncidHalfEdge v) (t : ℝ) :
    outgoingSpatialDeriv G u h t = match h with
      | .outEdge e _ => deriv (fun x ↦ u.uEdge e x t) 0
      | .inEdge e _ => -deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e)
      | .ray r _ => r.elim := by cases h <;> rfl

@[simp, grind =] lemma outgoingSpatialDeriv_outEdge (G : MetricGraph V BEdge Empty)
    (u : ContinuousGraphWaveField G) {v : V} (e : BEdge) (he : G.src e = v) (t : ℝ) :
    outgoingSpatialDeriv G u (.outEdge e he) t = deriv (fun x ↦ u.uEdge e x t) 0 := rfl

@[simp, grind =] lemma outgoingSpatialDeriv_inEdge (G : MetricGraph V BEdge Empty)
    (u : ContinuousGraphWaveField G) {v : V} (e : BEdge) (he : G.tgt e = v) (t : ℝ) :
    outgoingSpatialDeriv G u (.inEdge e he) t =
      -deriv (fun x ↦ u.uEdge e x t) (G.edgeLen e) := rfl

end WaveFields

/-! ### 3. Continuous Direct Wave Problem -/

section DirectProblem

attribute [local instance] instFintypeIncidHalfEdge

variable {V BEdge : Type*}

/-- Continuous direct wave problem $\mathbf{C}$ on a compact rayless metric graph `G` with
boundary set `Γ` and boundary data `f` (equations `(Wave_eqn)`--`(Init)`). -/
def IsContinuousWaveSolution (G : MetricGraph V BEdge Empty) [Fintype BEdge] [DecidableEq V]
    (Γ : Set V) (f : V → ℝ → ℝ) (u : ContinuousGraphWaveField G) : Prop :=
  (∀ (e : BEdge) (x : ℝ), x ∈ Set.Ioo 0 (G.edgeLen e) → ∀ t : ℝ, 0 < t →
    deriv (fun s ↦ deriv (u.uEdge e x) s) t -
      deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x = 0) ∧
  IsVertexContinuous G u ∧
  (∀ (v : V), v ∉ Γ → ∀ t : ℝ, 0 < t →
    ∑ h : G.IncidHalfEdge v, outgoingSpatialDeriv G u h t = 0) ∧
  (∀ (v : V), v ∈ Γ → ∀ t : ℝ, 0 < t → u.uVert v t = f v t) ∧
  (∀ (e : BEdge) (x : ℝ), x ∈ Set.Icc 0 (G.edgeLen e) →
    u.uEdge e x 0 = 0 ∧ deriv (u.uEdge e x) 0 = 0)

lemma isContinuousWaveSolution_def (G : MetricGraph V BEdge Empty) [Fintype BEdge] [DecidableEq V]
    (Γ : Set V) (f : V → ℝ → ℝ) (u : ContinuousGraphWaveField G) :
    IsContinuousWaveSolution G Γ f u =
      ((∀ (e : BEdge) (x : ℝ), x ∈ Set.Ioo 0 (G.edgeLen e) → ∀ t : ℝ, 0 < t →
          deriv (fun s ↦ deriv (u.uEdge e x) s) t -
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x = 0) ∧
        IsVertexContinuous G u ∧
        (∀ (v : V), v ∉ Γ → ∀ t : ℝ, 0 < t →
          ∑ h : G.IncidHalfEdge v, outgoingSpatialDeriv G u h t = 0) ∧
        (∀ (v : V), v ∈ Γ → ∀ t : ℝ, 0 < t → u.uVert v t = f v t) ∧
        (∀ (e : BEdge) (x : ℝ), x ∈ Set.Icc 0 (G.edgeLen e) →
          u.uEdge e x 0 = 0 ∧ deriv (u.uEdge e x) 0 = 0)) := rfl

@[grind =] lemma isContinuousWaveSolution_iff (G : MetricGraph V BEdge Empty)
    [Fintype BEdge] [DecidableEq V] (Γ : Set V) (f : V → ℝ → ℝ)
    (u : ContinuousGraphWaveField G) :
    IsContinuousWaveSolution G Γ f u ↔
      (∀ (e : BEdge) (x : ℝ), x ∈ Set.Ioo 0 (G.edgeLen e) → ∀ t : ℝ, 0 < t →
        deriv (fun s ↦ deriv (u.uEdge e x) s) t -
          deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x = 0) ∧
      IsVertexContinuous G u ∧
      (∀ (v : V), v ∉ Γ → ∀ t : ℝ, 0 < t →
        ∑ h : G.IncidHalfEdge v, outgoingSpatialDeriv G u h t = 0) ∧
      (∀ (v : V), v ∈ Γ → ∀ t : ℝ, 0 < t → u.uVert v t = f v t) ∧
      (∀ (e : BEdge) (x : ℝ), x ∈ Set.Icc 0 (G.edgeLen e) →
        u.uEdge e x 0 = 0 ∧ deriv (u.uEdge e x) 0 = 0) := Iff.rfl

/-- Continuous direct wave problem with point masses `mass : V → ℝ` at internal vertices,
replacing Kirchhoff's law by Newton's nodal law
$m_v u_{tt}(v, t) = \sum_{h \in \mathcal{H}(v)} \partial u(h, t)$ (Remark 2.1). -/
def IsContinuousWaveSolutionWithMass (G : MetricGraph V BEdge Empty)
    [Fintype BEdge] [DecidableEq V] (Γ : Set V) (mass : V → ℝ) (f : V → ℝ → ℝ)
    (u : ContinuousGraphWaveField G) : Prop :=
  (∀ (e : BEdge) (x : ℝ), x ∈ Set.Ioo 0 (G.edgeLen e) → ∀ t : ℝ, 0 < t →
    deriv (fun s ↦ deriv (u.uEdge e x) s) t -
      deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x = 0) ∧
  IsVertexContinuous G u ∧
  (∀ (v : V), v ∉ Γ → ∀ t : ℝ, 0 < t →
    mass v * deriv (fun s ↦ deriv (u.uVert v) s) t =
      ∑ h : G.IncidHalfEdge v, outgoingSpatialDeriv G u h t) ∧
  (∀ (v : V), v ∈ Γ → ∀ t : ℝ, 0 < t → u.uVert v t = f v t) ∧
  (∀ (e : BEdge) (x : ℝ), x ∈ Set.Icc 0 (G.edgeLen e) →
    u.uEdge e x 0 = 0 ∧ deriv (u.uEdge e x) 0 = 0)

lemma isContinuousWaveSolutionWithMass_def (G : MetricGraph V BEdge Empty)
    [Fintype BEdge] [DecidableEq V] (Γ : Set V) (mass : V → ℝ) (f : V → ℝ → ℝ)
    (u : ContinuousGraphWaveField G) :
    IsContinuousWaveSolutionWithMass G Γ mass f u =
      ((∀ (e : BEdge) (x : ℝ), x ∈ Set.Ioo 0 (G.edgeLen e) → ∀ t : ℝ, 0 < t →
          deriv (fun s ↦ deriv (u.uEdge e x) s) t -
            deriv (fun y ↦ deriv (fun z ↦ u.uEdge e z t) y) x = 0) ∧
        IsVertexContinuous G u ∧
        (∀ (v : V), v ∉ Γ → ∀ t : ℝ, 0 < t →
          mass v * deriv (fun s ↦ deriv (u.uVert v) s) t =
            ∑ h : G.IncidHalfEdge v, outgoingSpatialDeriv G u h t) ∧
        (∀ (v : V), v ∈ Γ → ∀ t : ℝ, 0 < t → u.uVert v t = f v t) ∧
        (∀ (e : BEdge) (x : ℝ), x ∈ Set.Icc 0 (G.edgeLen e) →
          u.uEdge e x 0 = 0 ∧ deriv (u.uEdge e x) 0 = 0)) := rfl

@[simp] theorem isContinuousWaveSolutionWithMass_zero_iff (G : MetricGraph V BEdge Empty)
    [Fintype BEdge] [DecidableEq V] (Γ : Set V) (f : V → ℝ → ℝ)
    (u : ContinuousGraphWaveField G) :
    IsContinuousWaveSolutionWithMass G Γ 0 f u ↔ IsContinuousWaveSolution G Γ f u := by
  simp [IsContinuousWaveSolutionWithMass, IsContinuousWaveSolution, eq_comm]

end DirectProblem

/-! ### 4. Energies, Action Functional, and First Variation -/

section EnergiesAndAction

variable {V BEdge : Type*}

/-- Edgewise kinetic energy $T(t) = \frac{1}{2} \sum_{e \in E} \int_0^{\ell_e} (u^e_t(x, t))^2\,dx$
(equation `(Kin_en)`). -/
noncomputable def continuousKineticEnergy (G : MetricGraph V BEdge Empty) [Fintype BEdge]
    (u : ContinuousGraphWaveField G) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e, (deriv (u.uEdge e x) t) ^ 2

lemma continuousKineticEnergy_def (G : MetricGraph V BEdge Empty) [Fintype BEdge]
    (u : ContinuousGraphWaveField G) (t : ℝ) :
    continuousKineticEnergy G u t =
      (1 / 2 : ℝ) * ∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e, (deriv (u.uEdge e x) t) ^ 2 := rfl

/-- Nodal point-mass kinetic energy $\frac{1}{2} \sum_{v \in V} m_v (u_t(v, t))^2$
(Remark 2.1). -/
noncomputable def continuousVertexKineticEnergy (G : MetricGraph V BEdge Empty) [Fintype V]
    (mass : V → ℝ) (u : ContinuousGraphWaveField G) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : V, mass v * (deriv (u.uVert v) t) ^ 2

lemma continuousVertexKineticEnergy_def (G : MetricGraph V BEdge Empty) [Fintype V]
    (mass : V → ℝ) (u : ContinuousGraphWaveField G) (t : ℝ) :
    continuousVertexKineticEnergy G mass u t =
      (1 / 2 : ℝ) * ∑ v : V, mass v * (deriv (u.uVert v) t) ^ 2 := rfl

@[simp] lemma continuousVertexKineticEnergy_zero_mass (G : MetricGraph V BEdge Empty) [Fintype V]
    (u : ContinuousGraphWaveField G) (t : ℝ) :
    continuousVertexKineticEnergy G 0 u t = 0 := by simp [continuousVertexKineticEnergy]

/-- Total kinetic energy including optional vertex point masses `mass : V → ℝ`. -/
noncomputable def continuousTotalKineticEnergy (G : MetricGraph V BEdge Empty)
    [Fintype V] [Fintype BEdge] (mass : V → ℝ)
    (u : ContinuousGraphWaveField G) (t : ℝ) : ℝ :=
  continuousKineticEnergy G u t + continuousVertexKineticEnergy G mass u t

lemma continuousTotalKineticEnergy_def (G : MetricGraph V BEdge Empty)
    [Fintype V] [Fintype BEdge] (mass : V → ℝ)
    (u : ContinuousGraphWaveField G) (t : ℝ) :
    continuousTotalKineticEnergy G mass u t =
      continuousKineticEnergy G u t + continuousVertexKineticEnergy G mass u t := rfl

@[simp] lemma continuousTotalKineticEnergy_zero_mass (G : MetricGraph V BEdge Empty)
    [Fintype V] [Fintype BEdge] (u : ContinuousGraphWaveField G) (t : ℝ) :
    continuousTotalKineticEnergy G 0 u t = continuousKineticEnergy G u t := by
  simp [continuousTotalKineticEnergy]

/-- Potential energy $U(t) = \frac{1}{2} \sum_{e \in E} \int_0^{\ell_e} (u^e_x(x, t))^2\,dx$
(equation `(Pot_en)`). -/
noncomputable def continuousPotentialEnergy (G : MetricGraph V BEdge Empty) [Fintype BEdge]
    (u : ContinuousGraphWaveField G) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
    (deriv (fun y ↦ u.uEdge e y t) x) ^ 2

lemma continuousPotentialEnergy_def (G : MetricGraph V BEdge Empty) [Fintype BEdge]
    (u : ContinuousGraphWaveField G) (t : ℝ) :
    continuousPotentialEnergy G u t =
      (1 / 2 : ℝ) * ∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
        (deriv (fun y ↦ u.uEdge e y t) x) ^ 2 := rfl

/-- Lagrangian $L(t) = T(t) - U(t)$ with nodal point masses `mass : V → ℝ`. -/
noncomputable def continuousLagrangian (G : MetricGraph V BEdge Empty)
    [Fintype V] [Fintype BEdge] (mass : V → ℝ)
    (u : ContinuousGraphWaveField G) (t : ℝ) : ℝ :=
  continuousTotalKineticEnergy G mass u t - continuousPotentialEnergy G u t

lemma continuousLagrangian_def (G : MetricGraph V BEdge Empty)
    [Fintype V] [Fintype BEdge] (mass : V → ℝ)
    (u : ContinuousGraphWaveField G) (t : ℝ) :
    continuousLagrangian G mass u t =
      continuousTotalKineticEnergy G mass u t - continuousPotentialEnergy G u t := rfl

/-- Hamilton's action functional $S[u] = \int_{t_1}^{t_2} L(t)\,dt$ on `[t₁, t₂]`. -/
noncomputable def continuousAction (G : MetricGraph V BEdge Empty)
    [Fintype V] [Fintype BEdge] (mass : V → ℝ)
    (u : ContinuousGraphWaveField G) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, continuousLagrangian G mass u t

lemma continuousAction_def (G : MetricGraph V BEdge Empty)
    [Fintype V] [Fintype BEdge] (mass : V → ℝ)
    (u : ContinuousGraphWaveField G) (t₁ t₂ : ℝ) :
    continuousAction G mass u t₁ t₂ = ∫ t in t₁..t₂, continuousLagrangian G mass u t := rfl

/-- First variation $\delta S[u, h]$ of the action functional in direction `h` on `[t₁, t₂]`. -/
noncomputable def continuousFirstVariation (G : MetricGraph V BEdge Empty)
    [Fintype V] [Fintype BEdge] (mass : V → ℝ)
    (u h : ContinuousGraphWaveField G) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂,
    ((∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
        (deriv (u.uEdge e x) t * deriv (h.uEdge e x) t -
          deriv (fun y ↦ u.uEdge e y t) x * deriv (fun y ↦ h.uEdge e y t) x)) +
      ∑ v : V, mass v * deriv (u.uVert v) t * deriv (h.uVert v) t)

lemma continuousFirstVariation_def (G : MetricGraph V BEdge Empty)
    [Fintype V] [Fintype BEdge] (mass : V → ℝ)
    (u h : ContinuousGraphWaveField G) (t₁ t₂ : ℝ) :
    continuousFirstVariation G mass u h t₁ t₂ =
      ∫ t in t₁..t₂,
        ((∑ e : BEdge, ∫ x in (0 : ℝ)..G.edgeLen e,
            (deriv (u.uEdge e x) t * deriv (h.uEdge e x) t -
              deriv (fun y ↦ u.uEdge e y t) x * deriv (fun y ↦ h.uEdge e y t) x)) +
          ∑ v : V, mass v * deriv (u.uVert v) t * deriv (h.uVert v) t) := rfl

end EnergiesAndAction

end Papers.arxiv_2210_09274
