module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A mass
   conservative Eulerian-Lagrangian Runge-Kutta discontinuous Galerkin method for wave equations
   with large time stepping", arXiv:2207.13736 (v1), https://arxiv.org/abs/2207.13736. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13736.MassConservation1D
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.CarryoverStrang

import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# 2D Strang-Splitting Wave ELDG Scheme and Global Mass Conservation

Formalizes Section 3.2 of Hong–Qiu (`arXiv:2207.13736v1`, `algorithm_Q.tex:1558–1697`): the 2D
wave PDE `\eqref{eqn: 2d linear wave equation}`, its $3 \times 3$ first-order hyperbolic system
`\eqref{eqn: 2d linear equation}` via `generalWaveEq_implies_system`, rectangular cells and tensor
$Q^k$ polynomial spaces via `FiniteElement.coordPolySubmodule`, $(k+1)^2$ tensor-product
Gauss–Legendre quadrature nodes via `Quadrature.gaussLegendreUnitNodes`, exact Gauss–Legendre
quadrature conservation for `glNodalToDG`, and dimensional Strang operator splitting via
`strangSplitStep` preserving total 2D mass across all three solution components.

## Main declarations

* `Papers.arxiv_2207_13736.IsWaveEq2D`, `Papers.arxiv_2207_13736.waveMatrix2DX`,
  `Papers.arxiv_2207_13736.waveMatrix2DY`, `Papers.arxiv_2207_13736.IsWaveSystem2D`,
  `Papers.arxiv_2207_13736.waveState2D`,
  `Papers.arxiv_2207_13736.waveEq2D_implies_waveSystem2D`: 2D wave PDE, matrix system, and
  reduction via `generalWaveEq_implies_system`.
* `Papers.arxiv_2207_13736.rectCell`, `Papers.arxiv_2207_13736.qkPolySubmodule`,
  `Papers.arxiv_2207_13736.cellGLNode`, `Papers.arxiv_2207_13736.rectCellGLNode`,
  `Papers.arxiv_2207_13736.rectCellGLNode_mem_cell`,
  `Papers.arxiv_2207_13736.rectCellGLNode_injective`: rectangular 2D cells, tensor $Q^k$
  polynomial space, and $(k+1)^2$ tensor Gauss–Legendre quadrature nodes.
* `Papers.arxiv_2207_13736.glNodalToDG`,
  `Papers.arxiv_2207_13736.dgTotalMass_eq_glQuadrature`,
  `Papers.arxiv_2207_13736.dgTotalMass_glNodalToDG`,
  `Papers.arxiv_2207_13736.gridTotalMass2D`,
  `Papers.arxiv_2207_13736.xSliceStep2D`, `Papers.arxiv_2207_13736.ySliceStep2D`,
  `Papers.arxiv_2207_13736.strangSplitELDG2DStep`,
  `Papers.arxiv_2207_13736.strangSplitELDG2D_mass_conserving`,
  `Papers.arxiv_2207_13736.strangSplitELDG2D_euler_mass_conserving`: 1D Gauss–Legendre nodal
  DG reconstruction, exact quadrature mass identity, 2D Strang dimensional splitting, and exact
  global mass conservation across all three components.

## Source correspondence

* `algorithm_Q.tex`: Sec 3.2 (lines 1558–1697),
  `\eqref{eqn: 2d linear wave equation}`, `\eqref{eqn: 2d linear equation}`, Figure
  `\ref{splittingk3}`, `\eqref{eqn: split the 2d linear equation 1}`–
  `\eqref{eqn: split the 2d linear equation 2}`.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2207_13736

open MeasureTheory Set
open scoped Topology Polynomial

/-! ### 2D Wave Equation, Hyperbolic System, and Rectangular $Q^k$ Nodes -/

section TwoDimStrangELDG

/-- Second-order 2D linear wave equation `\eqref{eqn: 2d linear wave equation}`:
$u_{tt} = (a(x,y,t) u_x)_x + (b(x,y,t) u_y)_y$. -/
noncomputable def IsWaveEq2D (a b u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ,
    deriv (fun τ ↦ deriv (fun s ↦ u x y s) τ) t =
      deriv (fun s ↦ a s y t * deriv (fun r ↦ u r y t) s) x +
        deriv (fun s ↦ b x s t * deriv (fun r ↦ u x r t) s) y

@[simp, grind =]
theorem isWaveEq2D_iff (a b u : ℝ → ℝ → ℝ → ℝ) :
    IsWaveEq2D a b u ↔
      ∀ x y t : ℝ,
        deriv (fun τ ↦ deriv (fun s ↦ u x y s) τ) t =
          deriv (fun s ↦ a s y t * deriv (fun r ↦ u r y t) s) x +
            deriv (fun s ↦ b x s t * deriv (fun r ↦ u x r t) s) y :=
  Iff.rfl

/-- Flux matrix $A(x,y,t)$ in `\eqref{eqn: 2d linear equation}`. -/
def waveMatrix2DX (a : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -a x y t, 0; -1, 0, 0; 0, 0, 0]

/-- Flux matrix $B(x,y,t)$ in `\eqref{eqn: 2d linear equation}`. -/
def waveMatrix2DY (b : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, -b x y t; 0, 0, 0; -1, 0, 0]

/-- First-order 2D linear hyperbolic system `\eqref{eqn: 2d linear equation}`:
$U_t + (A U)_x + (B U)_y = 0$ on $U : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}^3$. -/
noncomputable def IsWaveSystem2D (A B : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (U : ℝ → ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  ∀ (x y t : ℝ) (i : Fin 3),
    deriv (fun τ ↦ U x y τ i) t +
      deriv (fun s ↦ (A s y t).mulVec (U s y t) i) x +
      deriv (fun s ↦ (B x s t).mulVec (U x s t) i) y = 0

@[simp, grind =]
theorem isWaveSystem2D_iff (A B : ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (U : ℝ → ℝ → ℝ → Fin 3 → ℝ) :
    IsWaveSystem2D A B U ↔
      ∀ (x y t : ℝ) (i : Fin 3),
        deriv (fun τ ↦ U x y τ i) t +
          deriv (fun s ↦ (A s y t).mulVec (U s y t) i) x +
          deriv (fun s ↦ (B x s t).mulVec (U x s t) i) y = 0 :=
  Iff.rfl

/-- 2D state vector $U(x, y, t) = (u_t, u_x, u_y)^T$. -/
noncomputable def waveState2D (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Fin 3 → ℝ :=
  ![deriv (fun τ ↦ u x y τ) t, deriv (fun s ↦ u s y t) x, deriv (fun s ↦ u x s t) y]

private lemma contDiff_uncurry2D {u : ℝ → ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ u p.1.1 p.1.2 p.2)) :
    ContDiff ℝ 2 (Function.uncurry fun (p : Fin 2 → ℝ) (t : ℝ) ↦ u (p 0) (p 1) t) := by
  have h0 : ContDiff ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ q.1 0) :=
    (contDiff_pi.mp contDiff_id 0).comp contDiff_fst
  have h1 : ContDiff ℝ 2 (fun q : (Fin 2 → ℝ) × ℝ ↦ q.1 1) :=
    (contDiff_pi.mp contDiff_id 1).comp contDiff_fst
  exact hu.comp ((h0.prodMk h1).prodMk contDiff_snd)

/-- Every $C^2$ solution of `\eqref{eqn: 2d linear wave equation}` solves the first-order 2D
system `\eqref{eqn: 2d linear equation}` via the $d = 2$ specialization of
`generalWaveEq_implies_system`. -/
theorem waveEq2D_implies_waveSystem2D (a b u : ℝ → ℝ → ℝ → ℝ)
    (hu : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ u p.1.1 p.1.2 p.2))
    (hwave : IsWaveEq2D a b u) :
    IsWaveSystem2D (waveMatrix2DX a) (waveMatrix2DY b) (waveState2D u) := by
  let q : Fin 2 → (Fin 2 → ℝ) → ℝ → ℝ := fun j p t ↦
    if j = 0 then a (p 0) (p 1) t else b (p 0) (p 1) t
  let uFin : (Fin 2 → ℝ) → ℝ → ℝ := fun p t ↦ u (p 0) (p 1) t
  have hgen_w : IsGeneralWaveEq q uFin := by
    intro p t
    rw [Fin.sum_univ_two]
    have hupd0 : ∀ s : ℝ, Function.update p 0 s = ![s, p 1] := fun s ↦ by
      ext i; fin_cases i <;> simp
    have hupd1 : ∀ s : ℝ, Function.update p 1 s = ![p 0, s] := fun s ↦ by
      ext i; fin_cases i <;> simp
    have h0 : deriv (fun s ↦ q 0 (Function.update p 0 s) t *
          deriv (fun r ↦ uFin (Function.update p 0 r) t) s) (p 0) =
        deriv (fun s ↦ a s (p 1) t * deriv (fun r ↦ u r (p 1) t) s) (p 0) := by
      simp [q, uFin, hupd0]
    have h1 : deriv (fun s ↦ q 1 (Function.update p 1 s) t *
          deriv (fun r ↦ uFin (Function.update p 1 r) t) s) (p 1) =
        deriv (fun s ↦ b (p 0) s t * deriv (fun r ↦ u (p 0) r t) s) (p 1) := by
      simp [q, uFin, hupd1]
    rw [h0, h1]
    exact sub_eq_zero.mpr (hwave (p 0) (p 1) t)
  have hsys := generalWaveEq_implies_system q uFin (contDiff_uncurry2D hu) hgen_w
  intro x y t i
  have hS := hsys ![x, y] t i
  have hst : ∀ x' y' t' : ℝ, generalWaveState uFin ![x', y'] t' = waveState2D u x' y' t' := by
    intro x' y' t'
    ext k
    fin_cases k
    · rfl
    · change deriv (fun r ↦ u (Function.update ![x', y'] 0 r 0)
          (Function.update ![x', y'] 0 r 1) t') x' = deriv (fun s ↦ u s y' t') x'
      congr 1
    · change deriv (fun r ↦ u (Function.update ![x', y'] 1 r 0)
          (Function.update ![x', y'] 1 r 1) t') y' = deriv (fun s ↦ u x' s t') y'
      congr 1
  have hmx : ∀ s : ℝ, generalWaveMatrix q 0 (Function.update ![x, y] 0 s) t =
      waveMatrix2DX a s y t := fun s ↦ by
    ext r c
    change (if r = 0 ∧ c = (0 : Fin 2).succ then -q 0 (Function.update ![x, y] 0 s) t
      else if r = (0 : Fin 2).succ ∧ c = 0 then -1 else 0) = waveMatrix2DX a s y t r c
    have hupd : Function.update (![x, y] : Fin 2 → ℝ) 0 s = ![s, y] := by
      ext k; fin_cases k <;> rfl
    rw [hupd]
    fin_cases r <;> fin_cases c <;> simp [waveMatrix2DX, q]
  have hmy : ∀ s : ℝ, generalWaveMatrix q 1 (Function.update ![x, y] 1 s) t =
      waveMatrix2DY b x s t := fun s ↦ by
    ext r c
    change (if r = 0 ∧ c = (1 : Fin 2).succ then -q 1 (Function.update ![x, y] 1 s) t
      else if r = (1 : Fin 2).succ ∧ c = 0 then -1 else 0) = waveMatrix2DY b x s t r c
    have hupd : Function.update (![x, y] : Fin 2 → ℝ) 1 s = ![x, s] := by
      ext k; fin_cases k <;> rfl
    rw [hupd]
    fin_cases r <;> fin_cases c <;> simp [waveMatrix2DY, q]
  have hx' : (fun s ↦ (generalWaveMatrix q 0 (Function.update ![x, y] 0 s) t).mulVec
        (generalWaveState uFin (Function.update ![x, y] 0 s) t) i) =
      fun s ↦ (waveMatrix2DX a s y t).mulVec (waveState2D u s y t) i := by
    ext s
    have hu_eq : Function.update (![x, y] : Fin 2 → ℝ) 0 s = ![s, y] := by
      ext k; fin_cases k <;> rfl
    rw [hmx s, hu_eq, hst s y t]
  have hy' : (fun s ↦ (generalWaveMatrix q 1 (Function.update ![x, y] 1 s) t).mulVec
        (generalWaveState uFin (Function.update ![x, y] 1 s) t) i) =
      fun s ↦ (waveMatrix2DY b x s t).mulVec (waveState2D u x s t) i := by
    ext s
    have hu_eq : Function.update (![x, y] : Fin 2 → ℝ) 1 s = ![x, s] := by
      ext k; fin_cases k <;> rfl
    rw [hmy s, hu_eq, hst x s t]
  have ht' : (fun τ ↦ generalWaveState uFin ![x, y] τ i) = fun τ ↦ waveState2D u x y τ i := by
    ext τ; rw [hst]
  rw [Fin.sum_univ_two, ht', hx', hy'] at hS
  simpa only [add_assoc, Matrix.cons_val_zero, Matrix.cons_val_one] using hS

/-- Rectangular cell $\Omega_{ij} = I_i \times J_j \subset \mathbb{R}^2$ (`algorithm_Q.tex:1586`).
-/
def rectCell {M N : ℕ} (mX : Mesh1D M) (mY : Mesh1D N) (i : Fin M) (j : Fin N) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ mX.cell i ∧ p 1 ∈ mY.cell j}

/-- Tensor-product polynomial space $Q^k(\mathbb{R}^2)$ of coordinate degree $\le k$, defined via
`FiniteElement.coordPolySubmodule`. -/
noncomputable abbrev qkPolySubmodule (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ k)

/-- One-dimensional $(k+1)$-point Gauss–Legendre quadrature node inside cell `I_j` of `mesh`. -/
noncomputable def cellGLNode {N : ℕ} (mesh : Mesh1D N) (k : ℕ) (j : Fin N)
    (p : Fin (k + 1)) : ℝ :=
  mesh.leftEdge j + mesh.width j * Quadrature.gaussLegendreUnitNodes k p

theorem cellGLNode_mem_Ioo {N : ℕ} (mesh : Mesh1D N) (k : ℕ) (j : Fin N) (p : Fin (k + 1)) :
    cellGLNode mesh k j p ∈ Set.Ioo (mesh.leftEdge j) (mesh.rightEdge j) := by
  obtain ⟨h0, h1⟩ := Quadrature.gaussLegendreUnitNodes_mem_Ioo k p
  have hw : 0 < mesh.width j := mesh.width_pos j
  constructor
  · dsimp only [cellGLNode]; nlinarith
  · dsimp only [cellGLNode]
    rw [mesh.width_def] at hw ⊢
    nlinarith

theorem cellGLNode_injective {N : ℕ} (mesh : Mesh1D N) (k : ℕ) :
    Function.Injective fun idx : Fin N × Fin (k + 1) ↦ cellGLNode mesh k idx.1 idx.2 := by
  intro ⟨j₁, p₁⟩ ⟨j₂, p₂⟩ h
  have h1 := cellGLNode_mem_Ioo mesh k j₁ p₁
  have h2 := cellGLNode_mem_Ioo mesh k j₂ p₂
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hjlt | hjgt
    · have hle : mesh.rightEdge j₁ ≤ mesh.leftEdge j₂ := by
        change mesh.nodes j₁.succ ≤ mesh.nodes j₂.castSucc
        exact mesh.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hjlt)
      linarith [h1.2, h2.1]
    · have hle : mesh.rightEdge j₂ ≤ mesh.leftEdge j₁ := by
        change mesh.nodes j₂.succ ≤ mesh.nodes j₁.castSucc
        exact mesh.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hjgt)
      linarith [h1.1, h2.2]
  subst hj
  have hp_eq : Quadrature.gaussLegendreUnitNodes k p₁ = Quadrature.gaussLegendreUnitNodes k p₂ := by
    dsimp only [cellGLNode] at h
    have hw : mesh.width j₁ ≠ 0 := (mesh.width_pos j₁).ne'
    exact mul_left_cancel₀ hw (add_left_cancel h)
  exact Prod.ext rfl (Quadrature.injective_gaussLegendreUnitNodes k hp_eq)

/-- Tensor-product $(k+1)^2$ Gauss–Legendre nodes `(x_{i,p}, y_{j,q})` on cell
$\Omega_{ij} = I_i \times J_j$ (`algorithm_Q.tex:1678`, Figure `\ref{splittingk3}`). -/
noncomputable def rectCellGLNode {M N : ℕ} (mX : Mesh1D M) (mY : Mesh1D N) (k : ℕ)
    (i : Fin M) (j : Fin N) (p q : Fin (k + 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![cellGLNode mX k i p, cellGLNode mY k j q]

theorem rectCellGLNode_mem_cell {M N : ℕ} (mX : Mesh1D M) (mY : Mesh1D N) (k : ℕ)
    (i : Fin M) (j : Fin N) (p q : Fin (k + 1)) :
    rectCellGLNode mX mY k i j p q ∈ rectCell mX mY i j := by
  have hx := Set.Ioo_subset_Icc_self (cellGLNode_mem_Ioo mX k i p)
  have hy := Set.Ioo_subset_Icc_self (cellGLNode_mem_Ioo mY k j q)
  exact ⟨hx, hy⟩

theorem rectCellGLNode_injective {M N : ℕ} (mX : Mesh1D M) (mY : Mesh1D N) (k : ℕ) :
    Function.Injective fun idx : (Fin M × Fin N) × (Fin (k + 1) × Fin (k + 1)) ↦
      rectCellGLNode mX mY k idx.1.1 idx.1.2 idx.2.1 idx.2.2 := by
  intro ⟨⟨i₁, j₁⟩, ⟨p₁, q₁⟩⟩ ⟨⟨i₂, j₂⟩, ⟨p₂, q₂⟩⟩ h
  have hx : cellGLNode mX k i₁ p₁ = cellGLNode mX k i₂ p₂ :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  have hy : cellGLNode mY k j₁ q₁ = cellGLNode mY k j₂ q₂ :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
  have hx' : (fun idx : Fin M × Fin (k + 1) ↦ cellGLNode mX k idx.1 idx.2) (i₁, p₁) =
      (fun idx : Fin M × Fin (k + 1) ↦ cellGLNode mX k idx.1 idx.2) (i₂, p₂) := hx
  have hy' : (fun idx : Fin N × Fin (k + 1) ↦ cellGLNode mY k idx.1 idx.2) (j₁, q₁) =
      (fun idx : Fin N × Fin (k + 1) ↦ cellGLNode mY k idx.1 idx.2) (j₂, q₂) := hy
  have hpx := Prod.ext_iff.mp (cellGLNode_injective mX k hx')
  have hpy := Prod.ext_iff.mp (cellGLNode_injective mY k hy')
  exact Prod.ext (Prod.ext hpx.1 hpy.1) (Prod.ext hpx.2 hpy.2)

/-- Affine-pulled-back Lagrange nodal reconstruction over `k + 1` distinct nodes lies in
`Module.polyFunSubmodule ℝ k`. -/
lemma nodalReconstruct_mem_polyFunSubmodule {k : ℕ} (ξ : Fin (k + 1) → ℝ)
    (hξ : Function.Injective ξ) (v : Fin (k + 1) → ℝ) (x₀ dx : ℝ) (hdx : dx ≠ 0) :
    (fun x : ℝ ↦ Lagrange.nodalReconstruct ξ v ((x - x₀) / dx)) ∈
      Module.polyFunSubmodule ℝ k := by
  let p : ℝ[X] := Lagrange.interpolate Finset.univ ξ v
  have hp_deg : p.natDegree ≤ k := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hlt := Lagrange.degree_interpolate_lt (s := Finset.univ) v hξ.injOn
      rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_eq_natDegree hp0] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  let q : ℝ[X] := p.comp (Polynomial.C (-x₀ / dx) + Polynomial.C dx⁻¹ * Polynomial.X)
  have hq_deg : q.natDegree ≤ k := by
    calc q.natDegree ≤ p.natDegree *
          (Polynomial.C (-x₀ / dx) + Polynomial.C dx⁻¹ * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ p.natDegree * 1 := by
          gcongr
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · simp
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      _ = p.natDegree := mul_one _
      _ ≤ k := hp_deg
  refine Polynomial.mem_polyFunSubmodule_real_iff.mpr ⟨q, Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hq_deg)), fun x ↦ ?_⟩
  have hsub : (-x₀ / dx + dx⁻¹ * x) = (x - x₀) / dx := by
    field_simp [hdx]
    ring
  simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, hsub]
  simp only [p, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Lagrange.nodalReconstruct_apply, Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul, mul_comm]

/-- Maps `(k + 1)` Gauss–Legendre nodal values per cell `vals : Fin N → Fin (k + 1) → ℝ`
to a 1D broken DG polynomial in `dgSpace k mesh` (`algorithm_Q.tex:1689`). -/
noncomputable def glNodalToDG {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    (vals : Fin N → Fin (k + 1) → ℝ) : dgSpace k mesh :=
  FiniteElement.assembleBrokenPoly volume k mesh.cell mesh.measurableSet_cell
    mesh.pairwise_aeDisjoint_cell fun j ↦
      ⟨fun x ↦ Lagrange.nodalReconstruct (Quadrature.gaussLegendreUnitNodes k) (vals j)
          ((x - mesh.leftEdge j) / mesh.width j),
        nodalReconstruct_mem_polyFunSubmodule (Quadrature.gaussLegendreUnitNodes k)
          (Quadrature.injective_gaussLegendreUnitNodes k) (vals j)
          (mesh.leftEdge j) (mesh.width j) (mesh.width_pos j).ne'⟩

theorem glNodalToDG_eval_node {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    (vals : Fin N → Fin (k + 1) → ℝ) (j : Fin N) (p : Fin (k + 1)) :
    (cellPoly mesh k j (glNodalToDG mesh k vals)).1 (cellGLNode mesh k j p) = vals j p := by
  have hcell : cellPoly mesh k j (glNodalToDG mesh k vals) =
      ⟨fun x ↦ Lagrange.nodalReconstruct (Quadrature.gaussLegendreUnitNodes k) (vals j)
          ((x - mesh.leftEdge j) / mesh.width j),
        nodalReconstruct_mem_polyFunSubmodule (Quadrature.gaussLegendreUnitNodes k)
          (Quadrature.injective_gaussLegendreUnitNodes k) (vals j)
          (mesh.leftEdge j) (mesh.width j) (mesh.width_pos j).ne'⟩ := by
    rw [cellPoly_def]
    exact FiniteElement.cellPolyRep_assembleBrokenPoly volume k mesh.cell mesh.measurableSet_cell
      mesh.pairwise_aeDisjoint_cell _ j (mesh.interior_cell_nonempty j)
  rw [hcell]
  have hcoord : (cellGLNode mesh k j p - mesh.leftEdge j) / mesh.width j =
      Quadrature.gaussLegendreUnitNodes k p := by
    dsimp only [cellGLNode]
    have hw : mesh.width j ≠ 0 := (mesh.width_pos j).ne'
    field_simp [hw]
    ring
  change Lagrange.nodalReconstruct (Quadrature.gaussLegendreUnitNodes k) (vals j)
    ((cellGLNode mesh k j p - mesh.leftEdge j) / mesh.width j) = vals j p
  rw [hcoord]
  exact Lagrange.nodalReconstruct_node (Quadrature.injective_gaussLegendreUnitNodes k) (vals j) p

/-- Exact Gauss–Legendre quadrature representation of `dgTotalMass` on `dgSpace k mesh`:
$$\sum_{j=0}^{N-1} \int_{I_j} u(x)\,dx =
\sum_{j=0}^{N-1} \Delta x_j \sum_{p=0}^k w_p\, u(x_{j,p}).$$ -/
theorem dgTotalMass_eq_glQuadrature {N : ℕ} (mesh : Mesh1D N) (k : ℕ) (u : dgSpace k mesh) :
    dgTotalMass mesh k u =
      ∑ j : Fin N, mesh.width j * ∑ p : Fin (k + 1),
        (Quadrature.gaussLegendreUnitRule k).weights p *
          (cellPoly mesh k j u).1 (cellGLNode mesh k j p) := by
  rw [dgTotalMass_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨p, hp, hpeval⟩ := Polynomial.mem_polyFunSubmodule_real_iff.mp (cellPoly mesh k j u).2
  have hp_deg : p.natDegree ≤ k := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hle := Polynomial.mem_degreeLE.mp hp
      rw [Polynomial.degree_eq_natDegree hp0] at hle
      exact WithBot.coe_le_coe.mp hle
  have hint_eq : (∫ x in mesh.leftEdge j..mesh.rightEdge j, u.1 x) =
      ∫ x in mesh.leftEdge j..mesh.rightEdge j, (cellPoly mesh k j u).1 x :=
    intervalIntegral_cell_eq_cellPoly mesh k j u (fun _ y ↦ y)
  rw [hint_eq]
  have hcov : (∫ x in mesh.leftEdge j..mesh.rightEdge j, (cellPoly mesh k j u).1 x) =
      mesh.width j * ∫ t in (0 : ℝ)..1, p.eval (mesh.leftEdge j + mesh.width j * t) := by
    have h0 : mesh.leftEdge j + mesh.width j * 0 = mesh.leftEdge j := by ring
    have h1 : mesh.leftEdge j + mesh.width j * 1 = mesh.rightEdge j := by
      rw [mesh.width_def]; ring
    have heq : (fun x ↦ (cellPoly mesh k j u).1 x) = fun x ↦ p.eval x := funext hpeval
    rw [heq, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_add_mul (fun x ↦ p.eval x) (mesh.width j)
        (mesh.leftEdge j), h0, h1]
  rw [hcov]
  let q : ℝ[X] :=
    p.comp (Polynomial.C (mesh.leftEdge j) + Polynomial.C (mesh.width j) * Polynomial.X)
  have hq_deg : q.natDegree ≤ 2 * k + 1 := by
    calc q.natDegree ≤ p.natDegree *
          (Polynomial.C (mesh.leftEdge j) + Polynomial.C (mesh.width j) * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ p.natDegree * 1 := by
          gcongr
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · simp
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      _ = p.natDegree := mul_one _
      _ ≤ 2 * k + 1 := by omega
  have hexact := (Quadrature.isExactOfDegree_gaussLegendreUnitRule k) q hq_deg
  have hq_eval : ∀ t : ℝ, q.eval t = p.eval (mesh.leftEdge j + mesh.width j * t) := fun t ↦ by
    simp [q]
  simp_rw [hq_eval, Quadrature.UnitRule.eval_apply, smul_eq_mul,
    Quadrature.gaussLegendreUnitRule_nodes] at hexact
  rw [← hexact]
  refine congrArg (mesh.width j * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [hpeval (cellGLNode mesh k j r)]; rfl

theorem dgTotalMass_glNodalToDG {N : ℕ} (mesh : Mesh1D N) (k : ℕ)
    (vals : Fin N → Fin (k + 1) → ℝ) :
    dgTotalMass mesh k (glNodalToDG mesh k vals) =
      ∑ j : Fin N, mesh.width j * ∑ p : Fin (k + 1),
        (Quadrature.gaussLegendreUnitRule k).weights p * vals j p := by
  rw [dgTotalMass_eq_glQuadrature]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (mesh.width j * ·)
    (Finset.sum_congr rfl fun p _ ↦ ?_)
  rw [glNodalToDG_eval_node]

/-- Discrete 2D field of 3-component vector values `Fin 3 → ℝ` on the $(M(k+1)) \times (N(k+1))$
tensor-product Gauss–Legendre nodes `(i, p, j, q)` (`algorithm_Q.tex:1678`). -/
abbrev GridValues2D (M N k : ℕ) : Type :=
  Fin 3 → Fin M → Fin (k + 1) → Fin N → Fin (k + 1) → ℝ

/-- Total 2D tensor-product Gauss–Legendre mass of component `c : Fin 3` over the rectangular
mesh `mX × mY`. -/
noncomputable def gridTotalMass2D {M N : ℕ} (mX : Mesh1D M) (mY : Mesh1D N) (k : ℕ)
    (c : Fin 3) (U : GridValues2D M N k) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin N, mX.width i * mY.width j *
    ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
      (Quadrature.gaussLegendreUnitRule k).weights p *
        (Quadrature.gaussLegendreUnitRule k).weights q * U c i p j q

/-- Evolves the $x$-direction split system `\eqref{eqn: split the 2d linear equation 1}` over time
`dt` along each $y$-Gauss–Legendre node line `(j, q)` (`algorithm_Q.tex:1689–1691`): maps nodal
values on `I_i` to `dgSpace k mX`, applies `stepX j q dt`, and evaluates back at Gauss–Legendre
nodes `(i, p)`. Component `2` ($u_y$) is fixed along $x$-sweeps. -/
noncomputable def xSliceStep2D {M N : ℕ} (mX : Mesh1D M) (k : ℕ)
    (stepX : Fin N → Fin (k + 1) → ℝ → (Fin 2 → dgSpace k mX) → (Fin 2 → dgSpace k mX))
    (dt : ℝ) (U : GridValues2D M N k) : GridValues2D M N k :=
  fun c i p j q ↦
    let Uline : Fin 2 → dgSpace k mX := fun comp ↦
      glNodalToDG mX k fun ii pp ↦ U (if comp = 0 then 0 else 1) ii pp j q
    let Unew := stepX j q dt Uline
    if _ : c = 0 then (cellPoly mX k i (Unew 0)).1 (cellGLNode mX k i p)
    else if _ : c = 1 then (cellPoly mX k i (Unew 1)).1 (cellGLNode mX k i p)
    else U 2 i p j q

/-- Evolves the $y$-direction split system `\eqref{eqn: split the 2d linear equation 2}` over time
`dt` along each $x$-Gauss–Legendre node line `(i, p)` (`algorithm_Q.tex:1690`): maps nodal values
on `J_j` to `dgSpace k mY`, applies `stepY i p dt`, and evaluates back at Gauss–Legendre nodes
`(j, q)`. Component `1` ($u_x$) is fixed along $y$-sweeps. -/
noncomputable def ySliceStep2D {M N : ℕ} (mY : Mesh1D N) (k : ℕ)
    (stepY : Fin M → Fin (k + 1) → ℝ → (Fin 2 → dgSpace k mY) → (Fin 2 → dgSpace k mY))
    (dt : ℝ) (U : GridValues2D M N k) : GridValues2D M N k :=
  fun c i p j q ↦
    let Uline : Fin 2 → dgSpace k mY := fun comp ↦
      glNodalToDG mY k fun jj qq ↦ U (if comp = 0 then 0 else 2) i p jj qq
    let Unew := stepY i p dt Uline
    if _ : c = 0 then (cellPoly mY k j (Unew 0)).1 (cellGLNode mY k j q)
    else if _ : c = 2 then (cellPoly mY k j (Unew 1)).1 (cellGLNode mY k j q)
    else U 1 i p j q

/-- Strang dimensional splitting step (`algorithm_Q.tex:1686–1692`) composed via
`strangSplitStep`: half-step `dt/2` along $x$-lines, full-step `dt` along $y$-lines, and
half-step `dt/2` along $x$-lines. -/
noncomputable def strangSplitELDG2DStep {M N : ℕ} (mX : Mesh1D M) (mY : Mesh1D N) (k : ℕ)
    (stepX : Fin N → Fin (k + 1) → ℝ → (Fin 2 → dgSpace k mX) → (Fin 2 → dgSpace k mX))
    (stepY : Fin M → Fin (k + 1) → ℝ → (Fin 2 → dgSpace k mY) → (Fin 2 → dgSpace k mY))
    (dt : ℝ) (U : GridValues2D M N k) : GridValues2D M N k :=
  strangSplitStep (xSliceStep2D mX k stepX) (ySliceStep2D mY k stepY) dt U

private lemma xSliceStep2D_conserves_mass {M N : ℕ} (mX : Mesh1D M) (mY : Mesh1D N) (k : ℕ)
    (stepX : Fin N → Fin (k + 1) → ℝ → (Fin 2 → dgSpace k mX) → (Fin 2 → dgSpace k mX))
    (dt : ℝ)
    (hconsX : ∀ j q (V : Fin 2 → dgSpace k mX) (comp : Fin 2),
      dgTotalMass mX k (stepX j q dt V comp) = dgTotalMass mX k (V comp))
    (c : Fin 3) (U : GridValues2D M N k) :
    gridTotalMass2D mX mY k c (xSliceStep2D mX k stepX dt U) = gridTotalMass2D mX mY k c U := by
  let w := (Quadrature.gaussLegendreUnitRule k).weights
  have hline : ∀ j q (comp : Fin 2),
      (∑ i : Fin M, mX.width i * ∑ p : Fin (k + 1),
        w p * (cellPoly mX k i (stepX j q dt
          (fun d ↦ glNodalToDG mX k fun ii pp ↦ U (if d = 0 then 0 else 1) ii pp j q) comp)).1
            (cellGLNode mX k i p)) =
      ∑ i : Fin M, mX.width i * ∑ p : Fin (k + 1),
        w p * U (if comp = 0 then 0 else 1) i p j q := fun j q comp ↦ by
    have h1 := dgTotalMass_eq_glQuadrature mX k (stepX j q dt
      (fun d ↦ glNodalToDG mX k fun ii pp ↦ U (if d = 0 then 0 else 1) ii pp j q) comp)
    rw [hconsX, dgTotalMass_glNodalToDG] at h1
    exact h1.symm
  have hrewrite : ∀ (V : GridValues2D M N k),
      gridTotalMass2D mX mY k c V =
        ∑ j : Fin N, mY.width j * ∑ q : Fin (k + 1), w q *
          ∑ i : Fin M, mX.width i * ∑ p : Fin (k + 1), w p * V c i p j q := fun V ↦ by
    dsimp only [gridTotalMass2D]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hswap : (∑ i : Fin M, ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
          mX.width i * mY.width j * (w p * w q * V c i p j q)) =
        ∑ q : Fin (k + 1), ∑ i : Fin M, ∑ p : Fin (k + 1),
          mY.width j * (w q * (mX.width i * (w p * V c i p j q))) := by
      have h1 : ∀ i : Fin M,
          (∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
            mX.width i * mY.width j * (w p * w q * V c i p j q)) =
          ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
            mY.width j * (w q * (mX.width i * (w p * V c i p j q))) := fun i ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
      simp_rw [h1]
      exact Finset.sum_comm
    exact hswap
  rw [hrewrite, hrewrite]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (mY.width j * ·)
    (Finset.sum_congr rfl fun q _ ↦ congrArg (w q * ·) ?_)
  fin_cases c
  · simpa [xSliceStep2D] using hline j q 0
  · simpa [xSliceStep2D] using hline j q 1
  · rfl

private lemma ySliceStep2D_conserves_mass {M N : ℕ} (mX : Mesh1D M) (mY : Mesh1D N) (k : ℕ)
    (stepY : Fin M → Fin (k + 1) → ℝ → (Fin 2 → dgSpace k mY) → (Fin 2 → dgSpace k mY))
    (dt : ℝ)
    (hconsY : ∀ i p (V : Fin 2 → dgSpace k mY) (comp : Fin 2),
      dgTotalMass mY k (stepY i p dt V comp) = dgTotalMass mY k (V comp))
    (c : Fin 3) (U : GridValues2D M N k) :
    gridTotalMass2D mX mY k c (ySliceStep2D mY k stepY dt U) = gridTotalMass2D mX mY k c U := by
  let w := (Quadrature.gaussLegendreUnitRule k).weights
  have hline : ∀ i p (comp : Fin 2),
      (∑ j : Fin N, mY.width j * ∑ q : Fin (k + 1),
        w q * (cellPoly mY k j (stepY i p dt
          (fun d ↦ glNodalToDG mY k fun jj qq ↦ U (if d = 0 then 0 else 2) i p jj qq) comp)).1
            (cellGLNode mY k j q)) =
      ∑ j : Fin N, mY.width j * ∑ q : Fin (k + 1),
        w q * U (if comp = 0 then 0 else 2) i p j q := fun i p comp ↦ by
    have h1 := dgTotalMass_eq_glQuadrature mY k (stepY i p dt
      (fun d ↦ glNodalToDG mY k fun jj qq ↦ U (if d = 0 then 0 else 2) i p jj qq) comp)
    rw [hconsY, dgTotalMass_glNodalToDG] at h1
    exact h1.symm
  have hrewrite : ∀ (V : GridValues2D M N k),
      gridTotalMass2D mX mY k c V =
        ∑ i : Fin M, mX.width i * ∑ p : Fin (k + 1), w p *
          ∑ j : Fin N, mY.width j * ∑ q : Fin (k + 1), w q * V c i p j q := fun V ↦ by
    dsimp only [gridTotalMass2D]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hrewrite, hrewrite]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (mX.width i * ·)
    (Finset.sum_congr rfl fun p _ ↦ congrArg (w p * ·) ?_)
  fin_cases c
  · simpa [ySliceStep2D] using hline i p 0
  · rfl
  · simpa [ySliceStep2D] using hline i p 1

/-- **2D Strang-splitting ELDG global mass conservation (`algorithm_Q.tex:1695–1697`)**:
combining `strangSplitStep_preserves_invariant` with exact Gauss–Legendre quadrature along both
coordinate sweep families preserves the 2D total mass of all three components `c : Fin 3`. -/
theorem strangSplitELDG2D_mass_conserving {M N : ℕ} (mX : Mesh1D M) (mY : Mesh1D N) (k : ℕ)
    (stepX : Fin N → Fin (k + 1) → ℝ → (Fin 2 → dgSpace k mX) → (Fin 2 → dgSpace k mX))
    (stepY : Fin M → Fin (k + 1) → ℝ → (Fin 2 → dgSpace k mY) → (Fin 2 → dgSpace k mY))
    (dt : ℝ)
    (hconsX : ∀ j q (V : Fin 2 → dgSpace k mX) (comp : Fin 2),
      dgTotalMass mX k (stepX j q (dt / 2) V comp) = dgTotalMass mX k (V comp))
    (hconsY : ∀ i p (V : Fin 2 → dgSpace k mY) (comp : Fin 2),
      dgTotalMass mY k (stepY i p dt V comp) = dgTotalMass mY k (V comp))
    (c : Fin 3) (U : GridValues2D M N k) :
    gridTotalMass2D mX mY k c (strangSplitELDG2DStep mX mY k stepX stepY dt U) =
      gridTotalMass2D mX mY k c U :=
  strangSplitStep_preserves_invariant (gridTotalMass2D mX mY k c)
    (xSliceStep2D mX k stepX) (ySliceStep2D mY k stepY) dt
    (xSliceStep2D_conserves_mass mX mY k stepX (dt / 2) hconsX c)
    (ySliceStep2D_conserves_mass mX mY k stepY dt hconsY c) U

/-- Concrete instantiation of `strangSplitELDG2D_mass_conserving` using `forwardEulerWaveStep`
on each $x$- and $y$-slice (likewise valid for `rk2MidpointWaveStep` and `ssprk2WaveStep`). -/
theorem strangSplitELDG2D_euler_mass_conserving {M N : ℕ} (mX : Mesh1D M) (mY : Mesh1D N) (k : ℕ)
    {dt : ℝ} (hdt : 0 ≤ dt)
    (nuX alphaX : Fin N → Fin (k + 1) → Fin 2 → Fin (M + 1) → ℝ)
    (hncX : ∀ j q d, IsNonCrossingMesh mX (nuX j q d) 0 (dt / 2))
    (RX LX AX : Fin N → Fin (k + 1) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hRX : ∀ j q r c, ContDiff ℝ 1 (fun x ↦ RX j q x r c))
    (hLX : ∀ j q r c, ContDiff ℝ 1 (fun x ↦ LX j q x r c))
    (hAX : ∀ j q r c, ContDiff ℝ 1 (fun x ↦ AX j q x r c))
    (hRX_per : ∀ j q, Function.Periodic (RX j q) mX.domainLength)
    (hLX_per : ∀ j q, Function.Periodic (LX j q) mX.domainLength)
    (hAX_per : ∀ j q, Function.Periodic (AX j q) mX.domainLength)
    (hinvX : ∀ j q x, RX j q x * LX j q x = 1)
    (hnuX_per : ∀ j q d, nuX j q d ⟨0, Nat.succ_pos M⟩ = nuX j q d ⟨M, Nat.lt_succ_self M⟩)
    (haX_per : ∀ j q d, alphaX j q d ⟨0, Nat.succ_pos M⟩ = alphaX j q d ⟨M, Nat.lt_succ_self M⟩)
    (nuY alphaY : Fin M → Fin (k + 1) → Fin 2 → Fin (N + 1) → ℝ)
    (hncY : ∀ i p d, IsNonCrossingMesh mY (nuY i p d) 0 dt)
    (RY LY AY : Fin M → Fin (k + 1) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hRY : ∀ i p r c, ContDiff ℝ 1 (fun y ↦ RY i p y r c))
    (hLY : ∀ i p r c, ContDiff ℝ 1 (fun y ↦ LY i p y r c))
    (hAY : ∀ i p r c, ContDiff ℝ 1 (fun y ↦ AY i p y r c))
    (hRY_per : ∀ i p, Function.Periodic (RY i p) mY.domainLength)
    (hLY_per : ∀ i p, Function.Periodic (LY i p) mY.domainLength)
    (hAY_per : ∀ i p, Function.Periodic (AY i p) mY.domainLength)
    (hinvY : ∀ i p y, RY i p y * LY i p y = 1)
    (hnuY_per : ∀ i p d, nuY i p d ⟨0, Nat.succ_pos N⟩ = nuY i p d ⟨N, Nat.lt_succ_self N⟩)
    (haY_per : ∀ i p d, alphaY i p d ⟨0, Nat.succ_pos N⟩ = alphaY i p d ⟨N, Nat.lt_succ_self N⟩)
    (c : Fin 3) (U : GridValues2D M N k) :
    let stepX : Fin N → Fin (k + 1) → ℝ → (Fin 2 → dgSpace k mX) → (Fin 2 → dgSpace k mX) :=
      fun j q τ V ↦
        if hτ : 0 ≤ τ ∧ τ = dt / 2 then
          forwardEulerWaveStep mX k (nuX j q) hτ.1 (hτ.2 ▸ hncX j q)
            (RX j q) (LX j q) (AX j q) (hRX j q) (hLX j q) (hAX j q)
            (fun _ _ _ ↦ 0) continuous_const (alphaX j q) V
        else V
    let stepY : Fin M → Fin (k + 1) → ℝ → (Fin 2 → dgSpace k mY) → (Fin 2 → dgSpace k mY) :=
      fun i p τ V ↦
        if hτ : 0 ≤ τ ∧ τ = dt then
          forwardEulerWaveStep mY k (nuY i p) hτ.1 (hτ.2 ▸ hncY i p)
            (RY i p) (LY i p) (AY i p) (hRY i p) (hLY i p) (hAY i p)
            (fun _ _ _ ↦ 0) continuous_const (alphaY i p) V
        else V
    gridTotalMass2D mX mY k c (strangSplitELDG2DStep mX mY k stepX stepY dt U) =
      gridTotalMass2D mX mY k c U := by
  intro stepX stepY
  refine strangSplitELDG2D_mass_conserving mX mY k stepX stepY dt ?_ ?_ c U
  · intro j q V comp
    have hτ : 0 ≤ dt / 2 ∧ dt / 2 = dt / 2 := ⟨by linarith, rfl⟩
    dsimp only [stepX]
    rw [dite_eq_left hτ]
    exact forwardEulerWaveStep_mass_conserving mX k (nuX j q) (alphaX j q) hτ.1
      (hncX j q) (RX j q) (LX j q) (AX j q) (hRX j q) (hLX j q) (hAX j q)
      (hRX_per j q) (hLX_per j q) (hAX_per j q) (hinvX j q) (hnuX_per j q) (haX_per j q) V comp
  · intro i p V comp
    have hτ : 0 ≤ dt ∧ dt = dt := ⟨hdt, rfl⟩
    dsimp only [stepY]
    rw [dite_eq_left hτ]
    exact forwardEulerWaveStep_mass_conserving mY k (nuY i p) (alphaY i p) hτ.1
      (hncY i p) (RY i p) (LY i p) (AY i p) (hRY i p) (hLY i p) (hAY i p)
      (hRY_per i p) (hLY_per i p) (hAY_per i p) (hinvY i p) (hnuY_per i p) (haY_per i p) V comp

end TwoDimStrangELDG

end Papers.arxiv_2207_13736
