module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.DifferenceRing.PseudoOperator
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Core Definitions for Systems of Difference Equations on Elementary Quadrilaterals

This module defines the fundamental lattice shift operators, elementary quadrilateral jets,
eliminable and dynamical variables, class $\mathcal{Q}$ of quad systems, finite-stencil jet
functions, prolongation vector fields, commutators, symmetries, extended symmetries, and
conservation laws from Section 2 and Remark 3 of Louis Brady and Pavlos Xenitidis,
*"Systems of difference equations, symmetries and integrability conditions"* (`arXiv:2209.00524v1`).

## Main declarations

- `gridShiftS`, `gridShiftT`, `matShiftS`, `matShiftT`, `vecShift`
- `QuadJet`, `quadSlice`, `IsQuadSolution`, `quadJacobian`
- `QuadVertex`, `quadVertexCoord`, `QuadEdge`, `quadEdgeEndpoints`
- `AppearsInQuad`, `appearingVars`, `IsOnEdge`, `IsEliminableOnEdge`, `dynamicalVars`,
  `InClassQ`, `eliminableFamily`
- `JetFn`, `JetFn.jetOf`, `JetFn.eval`, `JetFn.shift`, `JetFn.comp`, `JetFn.partialDeriv`,
  `JetFn.prolongVecField`, `JetFn.symmBracket`, `CommuteSymm`
- `IsSymmetry`, `IsExtendedSymmetry`, `IsFirstOrderInN`, `fwdSymmJac`, `bwdSymmJac`
- `IsConservationLaw`, `IsTrivialConservationLaw`
- `transposeGrid`, `transposeQuad`, `transposeJet`

## Source correspondence

- `main.tex` (`arXiv:2209.00524v1`):
  - Section 2.1 (Notation)
  - Section 2.2 (Class $\mathcal{Q}$ of quad systems: Definition `def:class`, Figure `fig:quad`,
    eliminable and dynamical variables)
  - Section 2.3 (Symmetries, extended symmetries, prolongation vector fields, commutator,
    conservation laws, trivial conservation laws)
  - Section 3, Remark 3 (Lattice-direction transpose $(n, m) \leftrightarrow (m, n)$)

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2209_00524

section LatticeShifts

/-- Forward shift automorphism $\mathcal{S} : (n, m) \mapsto (n + 1, m)$ on `ℤ × ℤ → A`. -/
def gridShiftS {A : Type*} [Ring A] : (ℤ × ℤ → A) ≃+* (ℤ × ℤ → A) where
  toFun f p := f (p.1 + 1, p.2)
  invFun f p := f (p.1 - 1, p.2)
  left_inv f := by ext p; simp
  right_inv f := by ext p; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Forward shift automorphism $\mathcal{T} : (n, m) \mapsto (n, m + 1)$ on `ℤ × ℤ → A`. -/
def gridShiftT {A : Type*} [Ring A] : (ℤ × ℤ → A) ≃+* (ℤ × ℤ → A) where
  toFun f p := f (p.1, p.2 + 1)
  invFun f p := f (p.1, p.2 - 1)
  left_inv f := by ext p; simp
  right_inv f := by ext p; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem gridShiftS_apply {A : Type*} [Ring A] (f : ℤ × ℤ → A) (n m : ℤ) :
    gridShiftS f (n, m) = f (n + 1, m) := rfl

@[simp, grind =]
theorem gridShiftS_symm_apply {A : Type*} [Ring A] (f : ℤ × ℤ → A) (n m : ℤ) :
    gridShiftS.symm f (n, m) = f (n - 1, m) := rfl

@[simp, grind =]
theorem gridShiftT_apply {A : Type*} [Ring A] (f : ℤ × ℤ → A) (n m : ℤ) :
    gridShiftT f (n, m) = f (n, m + 1) := rfl

@[simp, grind =]
theorem gridShiftT_symm_apply {A : Type*} [Ring A] (f : ℤ × ℤ → A) (n m : ℤ) :
    gridShiftT.symm f (n, m) = f (n, m - 1) := rfl

/-- Horizontal shift automorphism $\mathcal{S}$ on `k × k` matrix-valued lattice functions. -/
noncomputable def matShiftS (k : ℕ) :
    Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ) ≃+* Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ) :=
  (gridShiftS (A := ℝ)).mapMatrix

/-- Vertical shift automorphism $\mathcal{T}$ on `k × k` matrix-valued lattice functions. -/
noncomputable def matShiftT (k : ℕ) :
    Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ) ≃+* Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ) :=
  (gridShiftT (A := ℝ)).mapMatrix

@[simp, grind =]
theorem matShiftS_apply (k : ℕ) (M : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (a b : Fin k) (n m : ℤ) :
    matShiftS k M a b (n, m) = M a b (n + 1, m) := rfl

@[simp, grind =]
theorem matShiftS_symm_apply (k : ℕ) (M : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (a b : Fin k) (n m : ℤ) :
    (matShiftS k).symm M a b (n, m) = M a b (n - 1, m) := rfl

@[simp, grind =]
theorem matShiftT_apply (k : ℕ) (M : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (a b : Fin k) (n m : ℤ) :
    matShiftT k M a b (n, m) = M a b (n, m + 1) := rfl

@[simp, grind =]
theorem matShiftT_symm_apply (k : ℕ) (M : Matrix (Fin k) (Fin k) (ℤ × ℤ → ℝ))
    (a b : Fin k) (n m : ℤ) :
    (matShiftT k).symm M a b (n, m) = M a b (n, m - 1) := rfl

/-- Shifting a `k`-component lattice vector field $\boldsymbol{u} : \mathbb{Z}^2 \to \mathbb{R}^k$
by `(p, q)`. -/
def vecShift {k : ℕ} (p q : ℤ) (u : ℤ × ℤ → Fin k → ℝ) : ℤ × ℤ → Fin k → ℝ :=
  fun nm ↦ u (nm.1 + p, nm.2 + q)

@[simp, grind =]
theorem vecShift_apply {k : ℕ} (p q : ℤ) (u : ℤ × ℤ → Fin k → ℝ) (n m : ℤ) :
    vecShift p q u (n, m) = u (n + p, m + q) := rfl

end LatticeShifts

section QuadClass

/-- Configuration of a `k`-component field on the four corners `(0,0), (1,0), (0,1), (1,1)` of an
elementary quadrilateral of $\mathbb{Z}^2$. -/
abbrev QuadJet (k : ℕ) := (Fin 2 × Fin 2) → Fin k → ℝ

/-- Restriction of a lattice field $\boldsymbol{u} : \mathbb{Z}^2 \to \mathbb{R}^k$ to the
elementary quadrilateral anchored at `(n, m)`. -/
def quadSlice {k : ℕ} (u : ℤ × ℤ → Fin k → ℝ) (n m : ℤ) : QuadJet k :=
  fun p ↦ u (n + p.1.1, m + p.2.1)

@[simp, grind =]
theorem quadSlice_apply {k : ℕ} (u : ℤ × ℤ → Fin k → ℝ) (n m : ℤ) (p : Fin 2 × Fin 2) :
    quadSlice u n m p = u (n + p.1.1, m + p.2.1) := rfl

/-- A lattice field $\boldsymbol{u} : \mathbb{Z}^2 \to \mathbb{R}^k$ is a solution of the quad
system $\boldsymbol{Q}(\boldsymbol{u}_{0,0}, \boldsymbol{u}_{1,0}, \boldsymbol{u}_{0,1},
\boldsymbol{u}_{1,1}) = \boldsymbol{0}$ if $\boldsymbol{Q}$ vanishes on `quadSlice u n m` for
every `(n, m) ∈ ℤ × ℤ`. -/
def IsQuadSolution {k : ℕ} (Q : QuadJet k → Fin k → ℝ) (u : ℤ × ℤ → Fin k → ℝ) : Prop :=
  ∀ n m : ℤ, Q (quadSlice u n m) = 0

/-- The `(p, q)`-Jacobian matrix $\mathrm{Q}_{(p,q)}(U)$ with `(a, b)`-entry
$\partial Q^{(a)} / \partial u^{(b)}_{p,q}(U)$, defined via the Fréchet derivative of `Q`. -/
noncomputable def quadJacobian {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (U : QuadJet k) (p q : Fin 2) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b ↦ fderiv ℝ Q U (Pi.single (p, q) (Pi.single b 1)) a

@[simp, grind =]
theorem quadJacobian_apply {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (U : QuadJet k) (p q : Fin 2) (a b : Fin k) :
    quadJacobian Q U p q a b = fderiv ℝ Q U (Pi.single (p, q) (Pi.single b 1)) a := rfl

/-- The four vertices $V_1, V_2, V_3, V_4$ of the elementary quadrilateral (Figure 1). -/
abbrev QuadVertex := Fin 4

/-- Lattice corner coordinates `(p, q) ∈ Fin 2 × Fin 2` of vertices $V_1, V_2, V_3, V_4$:
$V_1 \mapsto (0, 0)$, $V_2 \mapsto (1, 0)$, $V_3 \mapsto (1, 1)$, $V_4 \mapsto (0, 1)$. -/
def quadVertexCoord : QuadVertex → Fin 2 × Fin 2
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)

@[simp, grind =]
theorem quadVertexCoord_zero : quadVertexCoord 0 = (0, 0) := rfl

@[simp, grind =]
theorem quadVertexCoord_one : quadVertexCoord 1 = (1, 0) := rfl

@[simp, grind =]
theorem quadVertexCoord_two : quadVertexCoord 2 = (1, 1) := rfl

@[simp, grind =]
theorem quadVertexCoord_three : quadVertexCoord 3 = (0, 1) := rfl

/-- The four undirected edges $E_{12}, E_{23}, E_{34}, E_{41}$ of the elementary quadrilateral. -/
abbrev QuadEdge := Fin 4

/-- Endpoints `(V_i, V_j)` of the four boundary edges $E_{12}, E_{23}, E_{34}, E_{41}$. -/
def quadEdgeEndpoints : QuadEdge → QuadVertex × QuadVertex
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 3)
  | 3 => (3, 0)

@[simp, grind =]
theorem quadEdgeEndpoints_zero : quadEdgeEndpoints 0 = (0, 1) := rfl

@[simp, grind =]
theorem quadEdgeEndpoints_one : quadEdgeEndpoints 1 = (1, 2) := rfl

@[simp, grind =]
theorem quadEdgeEndpoints_two : quadEdgeEndpoints 2 = (2, 3) := rfl

@[simp, grind =]
theorem quadEdgeEndpoints_three : quadEdgeEndpoints 3 = (3, 0) := rfl

/-- Predicate asserting that variable `v = ((p, q), b)` appears non-trivially in `Q`, forming the
set $\mathcal{U}$ of appearing variables. -/
def AppearsInQuad {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (v : (Fin 2 × Fin 2) × Fin k) : Prop :=
  ∃ U : QuadJet k, ∃ t : ℝ,
    Q (Function.update U v.1 (Function.update (U v.1) v.2 t)) ≠ Q U

/-- Finite set $\mathcal{U}$ of all variables appearing in `Q`. -/
noncomputable def appearingVars {k : ℕ} (Q : QuadJet k → Fin k → ℝ) :
    Finset ((Fin 2 × Fin 2) × Fin k) := by
  classical
  exact Finset.univ.filter (fun v ↦ AppearsInQuad Q v)

@[simp]
theorem mem_appearingVars {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (v : (Fin 2 × Fin 2) × Fin k) :
    v ∈ appearingVars Q ↔ AppearsInQuad Q v := by
  classical
  simp [appearingVars]

/-- A set of variables `E` lies on the two endpoints of edge `e = E_{ij}`. -/
def IsOnEdge (k : ℕ) (e : QuadEdge) (E : Finset ((Fin 2 × Fin 2) × Fin k)) : Prop :=
  ∀ v ∈ E,
    v.1 = quadVertexCoord (quadEdgeEndpoints e).1 ∨
      v.1 = quadVertexCoord (quadEdgeEndpoints e).2

/-- A `k`-element subset `E` on edge `e` is a set of *eliminable variables* for `Q` on domain `D`
(Definition 1(ii) and Definition 2) if `E` has `k` variables on the endpoints of `e`, `Q U = 0`
uniquely determines `E` on `D`, and on a nonempty open domain `Ω` of dynamical configurations
`Q = 0` admits a solution map `sol` into `D` whose `E`-components depend non-trivially on every
variable in $\mathcal{U} \setminus E$. -/
def IsEliminableOnEdge {k : ℕ} (Q : QuadJet k → Fin k → ℝ) (D : Set (QuadJet k))
    (e : QuadEdge) (E : Finset ((Fin 2 × Fin 2) × Fin k)) : Prop :=
  IsOnEdge k e E ∧
    E.card = k ∧
    (∀ U₁ ∈ D, ∀ U₂ ∈ D, Q U₁ = 0 → Q U₂ = 0 →
      (∀ v, v ∉ E → U₁ v.1 v.2 = U₂ v.1 v.2) → U₁ = U₂) ∧
    ∃ Ω : Set (QuadJet k), IsOpen Ω ∧ Ω.Nonempty ∧
      ∃ sol : QuadJet k → QuadJet k,
        (∀ X Y : QuadJet k, (∀ v, v ∉ E → X v.1 v.2 = Y v.1 v.2) → sol X = sol Y) ∧
        (∀ X ∈ Ω, sol X ∈ D ∧ Q (sol X) = 0 ∧ ∀ v, v ∉ E → (sol X) v.1 v.2 = X v.1 v.2) ∧
        (∀ w ∈ appearingVars Q, w ∉ E →
          ∃ X ∈ Ω, ∃ t : ℝ,
            Function.update X w.1 (Function.update (X w.1) w.2 t) ∈ Ω ∧
            ∃ eVar ∈ E,
              sol (Function.update X w.1 (Function.update (X w.1) w.2 t)) eVar.1 eVar.2 ≠
                sol X eVar.1 eVar.2)

/-- Dynamical variables $\mathcal{U} \setminus E$ associated with an eliminable set `E`
(Definition 2). -/
noncomputable def dynamicalVars {k : ℕ} (Q : QuadJet k → Fin k → ℝ)
    (E : Finset ((Fin 2 × Fin 2) × Fin k)) : Finset ((Fin 2 × Fin 2) × Fin k) := by
  classical
  exact appearingVars Q \ E

/-- Membership of a quad system `Q` (with regular domain `D`) in class $\mathcal{Q}$
(Definition `def:class`). -/
def InClassQ {k : ℕ} (Q : QuadJet k → Fin k → ℝ) (D : Set (QuadJet k)) : Prop :=
  DifferentiableOn ℝ Q D ∧
    (∀ p q : Fin 2, ∃ U ∈ D, quadJacobian Q U p q ≠ 0) ∧
    (∀ e : QuadEdge, ∃ E : Finset ((Fin 2 × Fin 2) × Fin k), IsEliminableOnEdge Q D e E)

/-- The set $\mathcal{E}$ of all eliminable variable sets across all four edges of `Q`. -/
def eliminableFamily {k : ℕ} (Q : QuadJet k → Fin k → ℝ) (D : Set (QuadJet k)) :
    Set (Finset ((Fin 2 × Fin 2) × Fin k)) :=
  {E | ∃ e : QuadEdge, IsEliminableOnEdge Q D e E}

end QuadClass

section JetCalculusAndSymmetries

/-- A function $f(n, m, [\boldsymbol{u}])$ on $\mathbb{Z}^2$ depending on $(n, m)$ and finitely
many shifted values of $\boldsymbol{u} : \mathbb{Z}^2 \to \mathbb{R}^k$ supported on `stencil`. -/
@[ext]
structure JetFn (k : ℕ) (β : Type*) where
  /-- Finite stencil of lattice offsets `(i, j)` on which the jet function depends. -/
  stencil : Finset (ℤ × ℤ)
  /-- Underlying evaluation map taking `(n, m)` and local jet `(i, j) ↦ u_{n+i, m+j}`. -/
  toFun : ℤ × ℤ → (ℤ × ℤ → Fin k → ℝ) → β
  /-- Locality on `stencil`. -/
  local_eq : ∀ nm J₁ J₂, (∀ p ∈ stencil, J₁ p = J₂ p) → toFun nm J₁ = toFun nm J₂

namespace JetFn

/-- Local jet frame of $\boldsymbol{u} : \mathbb{Z}^2 \to \mathbb{R}^k$ centered at `(n, m)`:
`jetOf u (n, m) (i, j) = u (n + i, m + j)`. -/
def jetOf {k : ℕ} (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) : ℤ × ℤ → Fin k → ℝ :=
  fun p ↦ u (nm.1 + p.1, nm.2 + p.2)

@[simp, grind =]
theorem jetOf_apply {k : ℕ} (u : ℤ × ℤ → Fin k → ℝ) (n m i j : ℤ) :
    jetOf u (n, m) (i, j) = u (n + i, m + j) := rfl

/-- Evaluate a jet function `F` along a lattice field `u` at `(n, m)`. -/
def eval {k : ℕ} {β : Type*} (F : JetFn k β) (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) : β :=
  F.toFun nm (jetOf u nm)

theorem eval_def {k : ℕ} {β : Type*} (F : JetFn k β) (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) :
    F.eval u nm = F.toFun nm (jetOf u nm) := rfl

/-- Shift operator $\mathcal{S}^p \mathcal{T}^q$ acting on a jet function `F`: shifts both `(n, m)`
by `(p, q)` and jet indices by `(p, q)`. -/
def shift {k : ℕ} {β : Type*} (p q : ℤ) (F : JetFn k β) : JetFn k β where
  stencil := F.stencil.image (fun r ↦ (r.1 + p, r.2 + q))
  toFun nm J := F.toFun (nm.1 + p, nm.2 + q) (fun r ↦ J (r.1 + p, r.2 + q))
  local_eq nm J₁ J₂ h := by
    apply F.local_eq
    intro r hr
    exact h (r.1 + p, r.2 + q) (Finset.mem_image_of_mem _ hr)

@[simp, grind =]
theorem shift_stencil {k : ℕ} {β : Type*} (p q : ℤ) (F : JetFn k β) :
    (F.shift p q).stencil = F.stencil.image (fun r ↦ (r.1 + p, r.2 + q)) := rfl

@[simp, grind =]
theorem shift_toFun {k : ℕ} {β : Type*} (p q : ℤ) (F : JetFn k β)
    (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin k → ℝ) :
    (F.shift p q).toFun nm J = F.toFun (nm.1 + p, nm.2 + q) (fun r ↦ J (r.1 + p, r.2 + q)) := rfl

@[simp, grind =]
theorem eval_shift {k : ℕ} {β : Type*} (p q : ℤ) (F : JetFn k β)
    (u : ℤ × ℤ → Fin k → ℝ) (n m : ℤ) :
    (F.shift p q).eval u (n, m) = F.eval u (n + p, m + q) := by
  simp only [eval, shift]
  congr 1
  ext ⟨i, j⟩ a
  dsimp
  ring_nf

@[simp, grind =]
theorem shift_zero {k : ℕ} {β : Type*} (F : JetFn k β) :
    F.shift 0 0 = F := by
  ext nm J <;> simp

/-- Extract the `i`-th scalar component of a vector jet function `F : JetFn k (Fin k → ℝ)`. -/
def comp {k : ℕ} (F : JetFn k (Fin k → ℝ)) (i : Fin k) : JetFn k ℝ where
  stencil := F.stencil
  toFun nm J := F.toFun nm J i
  local_eq nm J₁ J₂ h := congrArg (fun v ↦ v i) (F.local_eq nm J₁ J₂ h)

@[simp, grind =]
theorem eval_comp {k : ℕ} (F : JetFn k (Fin k → ℝ)) (i : Fin k)
    (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) :
    (F.comp i).eval u nm = F.eval u nm i := rfl

@[simp, grind =]
theorem shift_comp {k : ℕ} (F : JetFn k (Fin k → ℝ)) (p q : ℤ) (i : Fin k) :
    (F.shift p q).comp i = (F.comp i).shift p q := rfl

instance {k : ℕ} {β : Type*} [Zero β] : Zero (JetFn k β) where
  zero := ⟨∅, fun _ _ ↦ 0, fun _ _ _ _ ↦ rfl⟩

instance {k : ℕ} {β : Type*} [Add β] : Add (JetFn k β) where
  add F G :=
    ⟨F.stencil ∪ G.stencil, fun nm J ↦ F.toFun nm J + G.toFun nm J, fun nm J₁ J₂ h ↦ by
      rw [F.local_eq nm J₁ J₂ fun p hp ↦ h p (Finset.mem_union_left _ hp),
        G.local_eq nm J₁ J₂ fun p hp ↦ h p (Finset.mem_union_right _ hp)]⟩

instance {k : ℕ} {β : Type*} [Neg β] : Neg (JetFn k β) where
  neg F := ⟨F.stencil, fun nm J ↦ -F.toFun nm J, fun nm J₁ J₂ h ↦ by
    rw [F.local_eq nm J₁ J₂ h]⟩

instance {k : ℕ} {β : Type*} [Sub β] : Sub (JetFn k β) where
  sub F G :=
    ⟨F.stencil ∪ G.stencil, fun nm J ↦ F.toFun nm J - G.toFun nm J, fun nm J₁ J₂ h ↦ by
      rw [F.local_eq nm J₁ J₂ fun p hp ↦ h p (Finset.mem_union_left _ hp),
        G.local_eq nm J₁ J₂ fun p hp ↦ h p (Finset.mem_union_right _ hp)]⟩

instance {k : ℕ} {β : Type*} [Mul β] : Mul (JetFn k β) where
  mul F G :=
    ⟨F.stencil ∪ G.stencil, fun nm J ↦ F.toFun nm J * G.toFun nm J, fun nm J₁ J₂ h ↦ by
      rw [F.local_eq nm J₁ J₂ fun p hp ↦ h p (Finset.mem_union_left _ hp),
        G.local_eq nm J₁ J₂ fun p hp ↦ h p (Finset.mem_union_right _ hp)]⟩

instance {k : ℕ} {β : Type*} [SMul ℝ β] : SMul ℝ (JetFn k β) where
  smul c F := ⟨F.stencil, fun nm J ↦ c • F.toFun nm J, fun nm J₁ J₂ h ↦ by
    rw [F.local_eq nm J₁ J₂ h]⟩

@[simp, grind =]
theorem eval_zero {k : ℕ} {β : Type*} [Zero β] (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) :
    (0 : JetFn k β).eval u nm = 0 := rfl

@[simp, grind =]
theorem eval_add {k : ℕ} {β : Type*} [Add β] (F G : JetFn k β)
    (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) :
    (F + G).eval u nm = F.eval u nm + G.eval u nm := rfl

@[simp, grind =]
theorem eval_neg {k : ℕ} {β : Type*} [Neg β] (F : JetFn k β)
    (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) :
    (-F).eval u nm = -F.eval u nm := rfl

@[simp, grind =]
theorem eval_sub {k : ℕ} {β : Type*} [Sub β] (F G : JetFn k β)
    (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) :
    (F - G).eval u nm = F.eval u nm - G.eval u nm := rfl

@[simp, grind =]
theorem eval_mul {k : ℕ} {β : Type*} [Mul β] (F G : JetFn k β)
    (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) :
    (F * G).eval u nm = F.eval u nm * G.eval u nm := rfl

@[simp, grind =]
theorem eval_smul {k : ℕ} {β : Type*} [SMul ℝ β] (c : ℝ) (F : JetFn k β)
    (u : ℤ × ℤ → Fin k → ℝ) (nm : ℤ × ℤ) :
    (c • F).eval u nm = c • F.eval u nm := rfl

/-- Partial derivative $\partial \varphi / \partial u^{(j)}_p$ of a scalar jet function `φ` with
respect to the `j`-th component at lattice offset `p = (ℓ₁, ℓ₂)`. -/
noncomputable def partialDeriv {k : ℕ} (φ : JetFn k ℝ) (p : ℤ × ℤ) (j : Fin k) : JetFn k ℝ where
  stencil := φ.stencil
  toFun nm J :=
    deriv (fun t : ℝ ↦ φ.toFun nm (fun r a ↦ J r a + if r = p ∧ a = j then t else 0)) 0
  local_eq nm J₁ J₂ h := by
    congr 1
    ext t
    apply φ.local_eq
    intro r hr
    ext a
    simp [h r hr]

@[simp, grind =]
theorem partialDeriv_toFun {k : ℕ} (φ : JetFn k ℝ) (p : ℤ × ℤ) (j : Fin k)
    (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin k → ℝ) :
    (φ.partialDeriv p j).toFun nm J =
      deriv (fun t : ℝ ↦ φ.toFun nm (fun r a ↦ J r a + if r = p ∧ a = j then t else 0)) 0 := rfl

/-- Prolongation vector field
$X_{\boldsymbol{F}}(\varphi) = \sum_{\ell_1, \ell_2} \sum_{j=1}^k
\mathcal{S}^{\ell_1}\mathcal{T}^{\ell_2}(F^{(j)})
\frac{\partial \varphi}{\partial u^{(j)}_{\ell_1, \ell_2}}$
acting on a scalar jet function `φ`. -/
noncomputable def prolongVecField {k : ℕ} (F : JetFn k (Fin k → ℝ)) (φ : JetFn k ℝ) :
    JetFn k ℝ where
  stencil := φ.stencil ∪ φ.stencil.biUnion (fun p ↦ (F.shift p.1 p.2).stencil)
  toFun nm J :=
    ∑ p ∈ φ.stencil, ∑ j : Fin k,
      (F.shift p.1 p.2).toFun nm J j * (φ.partialDeriv p j).toFun nm J
  local_eq nm J₁ J₂ h := by
    refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hF : (F.shift p.1 p.2).toFun nm J₁ = (F.shift p.1 p.2).toFun nm J₂ :=
      (F.shift p.1 p.2).local_eq nm J₁ J₂ fun q hq ↦
        h q (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩))
    have hφ : (φ.partialDeriv p j).toFun nm J₁ = (φ.partialDeriv p j).toFun nm J₂ :=
      (φ.partialDeriv p j).local_eq nm J₁ J₂ fun q hq ↦ h q (Finset.mem_union_left _ hq)
    rw [hF, hφ]

/-- Commutator $[\boldsymbol{F}, \boldsymbol{G}] = X_{\boldsymbol{F}}(\boldsymbol{G}) -
X_{\boldsymbol{G}}(\boldsymbol{F})$ of two symmetry generators `F` and `G` (eqs. (8a)–(8b)). -/
noncomputable def symmBracket {k : ℕ} (F G : JetFn k (Fin k → ℝ)) :
    JetFn k (Fin k → ℝ) where
  stencil := Finset.univ.biUnion fun i ↦
    (prolongVecField F (G.comp i)).stencil ∪ (prolongVecField G (F.comp i)).stencil
  toFun nm J i :=
    (prolongVecField F (G.comp i)).toFun nm J - (prolongVecField G (F.comp i)).toFun nm J
  local_eq nm J₁ J₂ h := by
    ext i
    have h1 : (prolongVecField F (G.comp i)).toFun nm J₁ =
        (prolongVecField F (G.comp i)).toFun nm J₂ :=
      (prolongVecField F (G.comp i)).local_eq nm J₁ J₂ fun q hq ↦
        h q (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hq⟩)
    have h2 : (prolongVecField G (F.comp i)).toFun nm J₁ =
        (prolongVecField G (F.comp i)).toFun nm J₂ :=
      (prolongVecField G (F.comp i)).local_eq nm J₁ J₂ fun q hq ↦
        h q (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hq⟩)
    rw [h1, h2]

end JetFn

/-- Two symmetry generators commute if $[\boldsymbol{F}, \boldsymbol{G}] = \boldsymbol{0}$
on all jet configurations. -/
def CommuteSymm {k : ℕ} (F G : JetFn k (Fin k → ℝ)) : Prop :=
  ∀ nm J, (F.symmBracket G).toFun nm J = 0

/-- Linearized determining equation (eq. (5) and eq. (11)): a vector jet function `F` is a
*symmetry generator* of quad system `Q` on regular domain `D` if
$\sum_{p, q} \mathrm{Q}_{(p,q)} \mathcal{S}^p \mathcal{T}^q(\boldsymbol{F}) = \boldsymbol{0}$
holds on all solutions `u` of `Q u = 0` taking values in `D`. -/
def IsSymmetry {k : ℕ} (Q : QuadJet k → Fin k → ℝ) (D : Set (QuadJet k))
    (F : JetFn k (Fin k → ℝ)) : Prop :=
  ∀ u : ℤ × ℤ → Fin k → ℝ, (∀ n m : ℤ, quadSlice u n m ∈ D) → IsQuadSolution Q u →
    ∀ n m : ℤ,
      (∑ p : Fin 2, ∑ q : Fin 2,
        (quadJacobian Q (quadSlice u n m) p q).mulVec
          ((F.shift p.1 q.1).eval u (n, m))) = 0

theorem isSymmetry_iff {k : ℕ} (Q : QuadJet k → Fin k → ℝ) (D : Set (QuadJet k))
    (F : JetFn k (Fin k → ℝ)) :
    IsSymmetry Q D F ↔
      ∀ u : ℤ × ℤ → Fin k → ℝ, (∀ n m : ℤ, quadSlice u n m ∈ D) → IsQuadSolution Q u →
        ∀ n m : ℤ,
          (∑ p : Fin 2, ∑ q : Fin 2,
            (quadJacobian Q (quadSlice u n m) p q).mulVec
              ((F.shift p.1 q.1).eval u (n, m))) = 0 := Iff.rfl

/-- Extended symmetry generator $(\boldsymbol{M}(n, m, [\boldsymbol{u}]), \xi)$ (eq. (7), (12))
for a parameter-dependent quad system $\boldsymbol{Q}([\boldsymbol{u}]; \alpha) = \boldsymbol{0}$:
$\sum_{p,q} \mathrm{Q}_{(p,q)} \mathcal{S}^p \mathcal{T}^q(\boldsymbol{M}) +
\xi \partial_\alpha \boldsymbol{Q} = \boldsymbol{0}$ on solutions. -/
def IsExtendedSymmetry {k : ℕ} (Q : ℝ → QuadJet k → Fin k → ℝ)
    (D : ℝ → Set (QuadJet k)) (M : ℝ → JetFn k (Fin k → ℝ)) (ξ : ℝ) : Prop :=
  ∀ α : ℝ, ∀ u : ℤ × ℤ → Fin k → ℝ,
    (∀ n m : ℤ, quadSlice u n m ∈ D α) → IsQuadSolution (Q α) u →
    ∀ n m : ℤ,
      (∑ p : Fin 2, ∑ q : Fin 2,
        (quadJacobian (Q α) (quadSlice u n m) p q).mulVec
          (((M α).shift p.1 q.1).eval u (n, m))) +
        ξ • (fun i ↦ deriv (fun a ↦ Q a (quadSlice u n m) i) α) = 0

theorem isExtendedSymmetry_iff {k : ℕ} (Q : ℝ → QuadJet k → Fin k → ℝ)
    (D : ℝ → Set (QuadJet k)) (M : ℝ → JetFn k (Fin k → ℝ)) (ξ : ℝ) :
    IsExtendedSymmetry Q D M ξ ↔
      ∀ α : ℝ, ∀ u : ℤ × ℤ → Fin k → ℝ,
        (∀ n m : ℤ, quadSlice u n m ∈ D α) → IsQuadSolution (Q α) u →
        ∀ n m : ℤ,
          (∑ p : Fin 2, ∑ q : Fin 2,
            (quadJacobian (Q α) (quadSlice u n m) p q).mulVec
              (((M α).shift p.1 q.1).eval u (n, m))) +
            ξ • (fun i ↦ deriv (fun a ↦ Q a (quadSlice u n m) i) α) = 0 := Iff.rfl

/-- A vector jet function `F` is a *first-order symmetry in the $n$-direction* if its stencil is
supported on $\{(-1, 0), (0, 0), (1, 0)\}$ (i.e. $\boldsymbol{F}(n, m, \boldsymbol{u}_{-1,0},
\boldsymbol{u}_{0,0}, \boldsymbol{u}_{1,0})$). -/
def IsFirstOrderInN {k : ℕ} (F : JetFn k (Fin k → ℝ)) : Prop :=
  F.stencil ⊆ {(-1, 0), (0, 0), (1, 0)}

/-- Leading forward Jacobian matrix $\tilde{\mathrm{R}}_1 = \partial \boldsymbol{F} / \partial
\boldsymbol{u}_{1,0}$ of a first-order symmetry `F` in the Laurent series
$\mathfrak{R}_L = \tilde{\mathrm{R}}_1 \mathcal{S} + \tilde{\mathrm{R}}_0 + \cdots$ (eq. (29)). -/
noncomputable def fwdSymmJac {k : ℕ} (F : JetFn k (Fin k → ℝ)) :
    JetFn k (Matrix (Fin k) (Fin k) ℝ) where
  stencil := F.stencil
  toFun nm J := Matrix.of fun i j ↦ ((F.comp i).partialDeriv (1, 0) j).toFun nm J
  local_eq nm J₁ J₂ h := by
    ext i j
    exact ((F.comp i).partialDeriv (1, 0) j).local_eq nm J₁ J₂ h

@[simp, grind =]
theorem fwdSymmJac_stencil {k : ℕ} (F : JetFn k (Fin k → ℝ)) :
    (fwdSymmJac F).stencil = F.stencil := rfl

@[simp, grind =]
theorem fwdSymmJac_toFun {k : ℕ} (F : JetFn k (Fin k → ℝ))
    (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin k → ℝ) :
    (fwdSymmJac F).toFun nm J =
      Matrix.of fun i j ↦ ((F.comp i).partialDeriv (1, 0) j).toFun nm J := rfl

/-- Leading backward Jacobian matrix $\hat{\mathrm{R}}_{-1} = \partial \boldsymbol{F} / \partial
\boldsymbol{u}_{-1,0}$ of a first-order symmetry `F` in the Taylor series
$\mathfrak{R}_T = \hat{\mathrm{R}}_{-1} \mathcal{S}^{-1} + \hat{\mathrm{R}}_0 + \cdots$
(eq. (30)). -/
noncomputable def bwdSymmJac {k : ℕ} (F : JetFn k (Fin k → ℝ)) :
    JetFn k (Matrix (Fin k) (Fin k) ℝ) where
  stencil := F.stencil
  toFun nm J := Matrix.of fun i j ↦ ((F.comp i).partialDeriv (-1, 0) j).toFun nm J
  local_eq nm J₁ J₂ h := by
    ext i j
    exact ((F.comp i).partialDeriv (-1, 0) j).local_eq nm J₁ J₂ h

@[simp, grind =]
theorem bwdSymmJac_stencil {k : ℕ} (F : JetFn k (Fin k → ℝ)) :
    (bwdSymmJac F).stencil = F.stencil := rfl

@[simp, grind =]
theorem bwdSymmJac_toFun {k : ℕ} (F : JetFn k (Fin k → ℝ))
    (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin k → ℝ) :
    (bwdSymmJac F).toFun nm J =
      Matrix.of fun i j ↦ ((F.comp i).partialDeriv (-1, 0) j).toFun nm J := rfl

/-- A pair of scalar jet functions $(\rho, \sigma)$ is a *conservation law* of quad system `Q` on
domain `D` if $(\mathcal{T} - 1)(\rho) = (\mathcal{S} - 1)(\sigma)$ holds on solutions of `Q`. -/
def IsConservationLaw {k : ℕ} (Q : QuadJet k → Fin k → ℝ) (D : Set (QuadJet k))
    (ρ σ : JetFn k ℝ) : Prop :=
  ∀ u : ℤ × ℤ → Fin k → ℝ, (∀ n m : ℤ, quadSlice u n m ∈ D) → IsQuadSolution Q u →
    ∀ n m : ℤ,
      (ρ.shift 0 1).eval u (n, m) - ρ.eval u (n, m) =
        (σ.shift 1 0).eval u (n, m) - σ.eval u (n, m)

/-- A conservation law $(\rho, \sigma)$ is *trivial* if $\rho = (\mathcal{S} - 1)(H)$ and
$\sigma = (\mathcal{T} - 1)(H)$ for some scalar jet function $H(n, m, [\boldsymbol{u}])$. -/
def IsTrivialConservationLaw {k : ℕ} (ρ σ : JetFn k ℝ) : Prop :=
  ∃ H : JetFn k ℝ,
    (∀ u n m, ρ.eval u (n, m) = (H.shift 1 0).eval u (n, m) - H.eval u (n, m)) ∧
      (∀ u n m, σ.eval u (n, m) = (H.shift 0 1).eval u (n, m) - H.eval u (n, m))

end JetCalculusAndSymmetries

section LatticeTranspose

/-- Lattice-direction transpose of a field $\boldsymbol{u} : \mathbb{Z}^2 \to \mathbb{R}^k$
interchanging $(n, m) \leftrightarrow (m, n)$ (Section 3, Remark 3). -/
def transposeGrid {k : ℕ} (u : ℤ × ℤ → Fin k → ℝ) : ℤ × ℤ → Fin k → ℝ :=
  fun nm ↦ u (nm.2, nm.1)

@[simp, grind =]
theorem transposeGrid_apply {k : ℕ} (u : ℤ × ℤ → Fin k → ℝ) (n m : ℤ) :
    transposeGrid u (n, m) = u (m, n) := rfl

/-- Lattice-direction transpose of a quad map $\boldsymbol{Q}(\boldsymbol{u}_{0,0},
\boldsymbol{u}_{1,0}, \boldsymbol{u}_{0,1}, \boldsymbol{u}_{1,1})$ interchanging $(1, 0)
\leftrightarrow (0, 1)$. -/
def transposeQuad {k : ℕ} (Q : QuadJet k → Fin k → ℝ) : QuadJet k → Fin k → ℝ :=
  fun U ↦ Q (fun p ↦ U (p.2, p.1))

@[simp, grind =]
theorem transposeQuad_apply {k : ℕ} (Q : QuadJet k → Fin k → ℝ) (U : QuadJet k) (i : Fin k) :
    transposeQuad Q U i = Q (fun p ↦ U (p.2, p.1)) i := rfl

/-- Lattice transpose of a jet function `F(n, m, [u])`, interchanging `(n, m) ↔ (m, n)` and jet
offsets `(i, j) ↔ (j, i)`. -/
def transposeJet {k : ℕ} {β : Type*} (F : JetFn k β) : JetFn k β where
  stencil := F.stencil.image (fun p ↦ (p.2, p.1))
  toFun nm J := F.toFun (nm.2, nm.1) (fun p ↦ J (p.2, p.1))
  local_eq nm J₁ J₂ h := by
    apply F.local_eq
    intro p hp
    exact h (p.2, p.1) (Finset.mem_image_of_mem _ hp)

@[simp, grind =]
theorem transposeJet_stencil {k : ℕ} {β : Type*} (F : JetFn k β) :
    (transposeJet F).stencil = F.stencil.image (fun p ↦ (p.2, p.1)) := rfl

@[simp, grind =]
theorem transposeJet_toFun {k : ℕ} {β : Type*} (F : JetFn k β)
    (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin k → ℝ) :
    (transposeJet F).toFun nm J = F.toFun (nm.2, nm.1) (fun p ↦ J (p.2, p.1)) := rfl

end LatticeTranspose

end Papers.arxiv_2209_00524
