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

public import PaperLib.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import PaperLib.NumericalAnalysis.FiniteElement.GaussLobatto1D.Reference
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.SemiLagrangian.Characteristic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# 1D Partitions, Broken Polynomial Spaces, $L^2$ Projections, and Dynamic Adjoint Meshes

Formalizes the foundational spatial discretizations and scalar Eulerian–Lagrangian discontinuous
Galerkin (ELDG) building blocks from Sections 2 and 3.1 of Hong–Qiu (`arXiv:2207.13736v1`).

## Main declarations

* `Papers.arxiv_2207_13736.Mesh1D`, `Papers.arxiv_2207_13736.uniformMesh1D`:
  1D background spatial partition $x_a = x_{1/2} < x_{3/2} < \dots < x_{N+1/2} = x_b$ ($N \ge 1$)
  with cell intervals $I_j$, widths $\Delta x_j$, maximal width $\Delta x$, and instantiation by
  `FiniteElement.uniformMeshNode`.
* `Papers.arxiv_2207_13736.dgSpace`, `Papers.arxiv_2207_13736.cellPoly`,
  `Papers.arxiv_2207_13736.periodicExtend`:
  broken polynomial space $V_h^k$ via `FiniteElement.brokenPolySubmodule`, cellwise polynomial
  representative via `FiniteElement.cellPolyRep`, periodic extension on $\mathbb{R}$, and
  automatic global interval integrability.
* `Papers.arxiv_2207_13736.l2Proj`, `Papers.arxiv_2207_13736.setIntegral_l2Proj_eq`,
  `Papers.arxiv_2207_13736.eq_l2Proj_of_variational`:
  variational $L^2$-projection onto $\tilde{V}_h^k$ via `FiniteElement.l2RieszRepLM`, uniqueness,
  linearity, and exact cellwise/global mass preservation.
* `Papers.arxiv_2207_13736.dynamicEdge`, `Papers.arxiv_2207_13736.IsNonCrossingMesh`,
  `Papers.arxiv_2207_13736.dynamicMesh`, `Papers.arxiv_2207_13736.adjointVelocity`,
  `Papers.arxiv_2207_13736.adjointPullback`,
  `Papers.arxiv_2207_13736.adjointPullback_solves_pde`:
  characteristic dynamic intervals $\tilde{I}_j(t)$, upstream cells $I_j^\star$, bilinear adjoint
  velocity $\alpha(x, t)$, and pullback solution of the adjoint problem.
* `Papers.arxiv_2207_13736.scalarELDGFlux`, `Papers.arxiv_2207_13736.scalarELDGRHS`,
  `Papers.arxiv_2207_13736.scalar_reynolds_weak_identity`,
  `Papers.arxiv_2207_13736.sum_fin_succ_sub_castSucc_periodic`,
  `Papers.arxiv_2207_13736.sum_scalarELDGRHS_const_one`:
  scalar ELDG semi-discrete formulation using `FiniteVolume.laxFriedrichsFlux` and periodic mass
  conservation.

## Source correspondence

* `algorithm_Q.tex`:
  * Sec 2 (, lines 5–133): 1D partition, $V_h^k$, $\tilde{I}_j(t)$,
    $I_j^\star$, `\eqref{ELDGadjoint1d}`, `\eqref{eq: a}`, `\eqref{eq: alpha_def1}`,
    `\eqref{mol_2}`.
  * Sec 3.1 Step (4) (, lines 1137–1143): Definition of $L^2$ projection
    `\eqref{eqn:L2projectiondefination}`.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2207_13736

open MeasureTheory Set
open scoped Topology

/-! ### 1D Spatial Partitions and Broken Polynomial DG Space -/

section Partition1D

/-- A 1D spatial mesh partition $x_a = x_{1/2} < x_{3/2} < \dots < x_{N+1/2} = x_b$ of $[x_a, x_b]$
with $N \ge 1$ nondegenerate cells $I_j = [x_{j-1/2}, x_{j+1/2}]$. -/
@[ext]
structure Mesh1D (N : ℕ) where
  /-- Strictly increasing interface coordinates $x_{j-1/2}$ ($0 \le j \le N$). -/
  nodes : Fin (N + 1) → ℝ
  /-- Interface coordinates are strictly increasing. -/
  strictMono : StrictMono nodes
  /-- The partition has at least one cell ($N \ge 1$). -/
  pos : 0 < N

namespace Mesh1D

variable {N : ℕ} (m : Mesh1D N)

/-- Left domain endpoint $x_a = x_{1/2}$. -/
def leftEnd : ℝ := m.nodes ⟨0, Nat.succ_pos N⟩

theorem leftEnd_def : m.leftEnd = m.nodes ⟨0, Nat.succ_pos N⟩ := rfl

/-- Right domain endpoint $x_b = x_{N+1/2}$. -/
def rightEnd : ℝ := m.nodes ⟨N, Nat.lt_succ_self N⟩

theorem rightEnd_def : m.rightEnd = m.nodes ⟨N, Nat.lt_succ_self N⟩ := rfl

/-- Total length $x_b - x_a$ of the partitioned computational domain. -/
def domainLength : ℝ := m.rightEnd - m.leftEnd

theorem domainLength_def : m.domainLength = m.rightEnd - m.leftEnd := rfl

/-- Positivity of the computational domain length $x_b - x_a > 0$. -/
theorem domainLength_pos : 0 < m.domainLength := by
  rw [domainLength_def, leftEnd_def, rightEnd_def, sub_pos]
  exact m.strictMono (by simpa [Fin.lt_def] using m.pos)

/-- Left endpoint $x_{j-1/2}$ of cell $I_j$. -/
def leftEdge (j : Fin N) : ℝ := m.nodes j.castSucc

theorem leftEdge_def (j : Fin N) : m.leftEdge j = m.nodes j.castSucc := rfl

/-- Right endpoint $x_{j+1/2}$ of cell $I_j$. -/
def rightEdge (j : Fin N) : ℝ := m.nodes j.succ

theorem rightEdge_def (j : Fin N) : m.rightEdge j = m.nodes j.succ := rfl

/-- Closed $j$-th cell $I_j = [x_{j-1/2}, x_{j+1/2}]$. -/
def cell (j : Fin N) : Set ℝ := Set.Icc (m.leftEdge j) (m.rightEdge j)

theorem cell_def (j : Fin N) : m.cell j = Set.Icc (m.leftEdge j) (m.rightEdge j) := rfl

/-- Length $\Delta x_j = x_{j+1/2} - x_{j-1/2}$ of cell $I_j$. -/
def width (j : Fin N) : ℝ := m.rightEdge j - m.leftEdge j

theorem width_def (j : Fin N) : m.width j = m.rightEdge j - m.leftEdge j := rfl

/-- Maximum cell length $\Delta x = \max_j \Delta x_j$. -/
noncomputable def maxWidth : ℝ :=
  Finset.univ.sup' ⟨⟨0, m.pos⟩, Finset.mem_univ _⟩ m.width

theorem maxWidth_def :
    m.maxWidth = Finset.univ.sup' ⟨⟨0, m.pos⟩, Finset.mem_univ _⟩ m.width := rfl

/-- Strict ordering $x_{j-1/2} < x_{j+1/2}$ on every cell $I_j$. -/
theorem leftEdge_lt_rightEdge (j : Fin N) : m.leftEdge j < m.rightEdge j :=
  m.strictMono Fin.castSucc_lt_succ

/-- Strict positivity $\Delta x_j > 0$ of every cell width. -/
theorem width_pos (j : Fin N) : 0 < m.width j :=
  sub_pos.mpr (m.leftEdge_lt_rightEdge j)

/-- Every cell width is bounded above by `m.maxWidth`. -/
theorem width_le_maxWidth (j : Fin N) : m.width j ≤ m.maxWidth :=
  Finset.le_sup' m.width (Finset.mem_univ j)

/-- Strict positivity $\Delta x > 0$ of the maximal cell width. -/
theorem maxWidth_pos : 0 < m.maxWidth :=
  (m.width_pos ⟨0, m.pos⟩).trans_le (m.width_le_maxWidth ⟨0, m.pos⟩)

/-- Cell boundary continuity: $x_{j+1/2}$ of cell $j$ equals $x_{(j+1)-1/2}$ of cell $j + 1$. -/
theorem rightEdge_eq_leftEdge_succ {j : Fin N} (hj : j.val + 1 < N) :
    m.rightEdge j = m.leftEdge ⟨j.val + 1, hj⟩ := by
  simp [rightEdge_def, leftEdge_def, Fin.succ, Fin.castSucc]

/-- First left cell edge equals `m.leftEnd`. -/
@[simp, grind =]
theorem leftEdge_zero : m.leftEdge ⟨0, m.pos⟩ = m.leftEnd := rfl

/-- Last right cell edge equals `m.rightEnd`. -/
@[simp, grind =]
theorem rightEdge_last : m.rightEdge ⟨N - 1, Nat.sub_lt m.pos Nat.one_pos⟩ = m.rightEnd := by
  simp only [rightEdge_def, rightEnd_def]
  congr 1
  ext
  exact Nat.sub_add_cancel m.pos

/-- Every cell $I_j$ is compact. -/
theorem isCompact_cell (j : Fin N) : IsCompact (m.cell j) := isCompact_Icc

/-- Every cell $I_j$ is Borel measurable. -/
theorem measurableSet_cell (j : Fin N) : MeasurableSet (m.cell j) := measurableSet_Icc

/-- Every cell $I_j$ has nonempty interior $(x_{j-1/2}, x_{j+1/2})$. -/
theorem interior_cell_nonempty (j : Fin N) : (interior (m.cell j)).Nonempty := by
  rw [cell_def, interior_Icc]
  exact ⟨(m.leftEdge j + m.rightEdge j) / 2,
    by linarith [m.leftEdge_lt_rightEdge j], by linarith [m.leftEdge_lt_rightEdge j]⟩

/-- Every cell $I_j$ is regular closed: $\overline{\mathrm{int}(I_j)} = I_j$. -/
theorem closure_interior_cell (j : Fin N) : closure (interior (m.cell j)) = m.cell j := by
  rw [cell_def, interior_Icc, closure_Ioo (m.leftEdge_lt_rightEdge j).ne]

/-- Distinct cells of `Mesh1D` intersect in at most one point, hence are Lebesgue `AEDisjoint`. -/
theorem pairwise_aeDisjoint_cell : Pairwise (Function.onFun (AEDisjoint volume) m.cell) := by
  intro i j hij
  change volume (m.cell i ∩ m.cell j) = 0
  have hinter : m.cell i ∩ m.cell j ⊆ {m.nodes i.succ} ∪ {m.nodes j.succ} := by
    intro x ⟨hxi, hxj⟩
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hij_le : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hlt
      have hle : m.rightEdge i ≤ m.leftEdge j := m.strictMono.monotone hij_le
      have hx_eq : x = m.nodes i.succ := le_antisymm hxi.2 (hle.trans hxj.1)
      exact Or.inl hx_eq
    · have hji_le : j.succ ≤ i.castSucc := Nat.succ_le_of_lt hlt
      have hle : m.rightEdge j ≤ m.leftEdge i := m.strictMono.monotone hji_le
      have hx_eq : x = m.nodes j.succ := le_antisymm hxj.2 (hle.trans hxi.1)
      exact Or.inr hx_eq
  have hnull : volume ({m.nodes i.succ} ∪ {m.nodes j.succ} : Set ℝ) = 0 := by
    rw [measure_union_null_iff]
    exact ⟨Real.volume_singleton, Real.volume_singleton⟩
  exact measure_mono_null hinter hnull

/-- Every point of $[x_a, x_b]$ lies in some cell $I_j$. -/
theorem mem_iUnion_cell_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc m.leftEnd m.rightEnd) :
    ∃ j : Fin N, x ∈ m.cell j := by
  have hcover : ∀ (k : ℕ) (hk : k ≤ N),
      ∀ y ∈ Set.Icc m.leftEnd (m.nodes ⟨k, Nat.lt_succ_of_le hk⟩),
        k = 0 ∨ ∃ j : Fin N, j.val < k ∧ y ∈ m.cell j := by
    intro k hk y hy
    induction k with
    | zero => exact Or.inl rfl
    | succ r ih =>
      rcases le_or_gt y (m.nodes ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) with hle | hgt
      · rcases ih (Nat.le_of_succ_le hk) ⟨hy.1, hle⟩ with rfl | ⟨j, hjr, hjy⟩
        · have hy0 : y = m.nodes ⟨0, Nat.succ_pos N⟩ := le_antisymm hle hy.1
          refine Or.inr ⟨⟨0, m.pos⟩, Nat.succ_pos 0, ?_⟩
          rw [hy0]
          exact ⟨le_rfl, (m.leftEdge_lt_rightEdge ⟨0, m.pos⟩).le⟩
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hjr, hjy⟩
      · refine Or.inr ⟨⟨r, hk⟩, Nat.lt_succ_self r, ?_⟩
        exact ⟨hgt.le, hy.2⟩
  rcases hcover N le_rfl x hx with h0 | ⟨j, _, hj⟩
  · exact False.elim (m.pos.ne' h0)
  · exact ⟨j, hj⟩

/-- Equivalence between `Set.Icc m.leftEnd m.rightEnd` and `⋃ j : Fin N, m.cell j`. -/
theorem iUnion_cell_eq_Icc : (⋃ j : Fin N, m.cell j) = Set.Icc m.leftEnd m.rightEnd := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ Set.mem_iUnion.mpr (m.mem_iUnion_cell_of_mem_Icc hx)⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  have h1 : m.leftEnd ≤ m.leftEdge j :=
    m.strictMono.monotone (Fin.zero_le j.castSucc)
  have h2 : m.rightEdge j ≤ m.rightEnd :=
    m.strictMono.monotone (Fin.le_last j.succ)
  exact ⟨h1.trans hj.1, hj.2.trans h2⟩

/-- Additivity of interval integrals over all cells $I_j$ equals the integral over $[x_a, x_b]$. -/
theorem sum_intervalIntegral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : ∀ j : Fin N, IntervalIntegrable f volume (m.leftEdge j) (m.rightEdge j)) :
    (∑ j : Fin N, ∫ x in m.leftEdge j..m.rightEdge j, f x) =
      ∫ x in m.leftEnd..m.rightEnd, f x := by
  have hsum : ∀ (k : ℕ) (hk : k ≤ N),
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k),
        ∫ x in m.leftEdge j..m.rightEdge j, f x) =
        ∫ x in m.leftEnd..m.nodes ⟨k, Nat.lt_succ_of_le hk⟩, f x := by
    intro k hk
    induction k with
    | zero =>
      simp [leftEnd_def]
    | succ r ih =>
      have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.val < r + 1) =
          insert ⟨r, hk⟩ (Finset.univ.filter (fun j : Fin N ↦ j.val < r)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨r, hk⟩ : Fin N) ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < r) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hk), add_comm]
      have h_int1 : IntervalIntegrable f volume m.leftEnd
          (m.nodes ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) := by
        have hs : ∀ (s : ℕ) (hs : s ≤ N), IntervalIntegrable f volume m.leftEnd
            (m.nodes ⟨s, Nat.lt_succ_of_le hs⟩) := by
          intro s hs
          induction s with
          | zero => simp [leftEnd_def]
          | succ t iht =>
            exact (iht (Nat.le_of_succ_le hs)).trans (hf ⟨t, hs⟩)
        exact hs r (Nat.le_of_succ_le hk)
      exact intervalIntegral.integral_add_adjacent_intervals h_int1 (hf ⟨r, hk⟩)
  have hall : Finset.univ.filter (fun j : Fin N ↦ j.val < N) = Finset.univ := by
    ext j; simp
  simpa [hall, rightEnd_def] using hsum N le_rfl

/-- Sum of all cell lengths $\sum_{j=0}^{N-1} \Delta x_j = x_b - x_a$. -/
theorem sum_width_eq_domainLength : ∑ j : Fin N, m.width j = m.domainLength := by
  have heq := m.sum_intervalIntegral_eq (fun _ : ℝ ↦ (1 : ℝ)) fun j ↦ intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at heq
  exact heq

/-- Every cell interval integral equals the Lebesgue set integral over `m.cell j`. -/
theorem intervalIntegral_eq_setIntegral_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (j : Fin N) :
    ∫ x in m.leftEdge j..m.rightEdge j, f x = ∫ x in m.cell j, f x := by
  rw [intervalIntegral.integral_of_le (m.leftEdge_lt_rightEdge j).le, cell_def,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

end Mesh1D

/-- Uniform $N$-element partition of $[a, b]$ ($a < b$, $N \ge 1$) constructed via
`FiniteElement.uniformMeshNode`. -/
noncomputable def uniformMesh1D (a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N) : Mesh1D N where
  nodes i := FiniteElement.uniformMeshNode a b N i.val
  strictMono i j hij := by
    simp only [FiniteElement.uniformMeshNode_def]
    have hdx : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    nlinarith
  pos := hN

theorem uniformMesh1D_leftEnd {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    (uniformMesh1D a b hab N hN).leftEnd = a := by
  simp [uniformMesh1D, Mesh1D.leftEnd_def]

theorem uniformMesh1D_rightEnd {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    (uniformMesh1D a b hab N hN).rightEnd = b := by
  simpa [uniformMesh1D, Mesh1D.rightEnd_def] using FiniteElement.uniformMeshNode_last a b hN

theorem uniformMesh1D_width {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (j : Fin N) :
    (uniformMesh1D a b hab N hN).width j = (b - a) / (N : ℝ) := by
  simp only [Mesh1D.width_def, Mesh1D.rightEdge_def, Mesh1D.leftEdge_def, uniformMesh1D,
    Fin.val_succ, Fin.val_castSucc, FiniteElement.uniformMeshNode_succ]
  ring

end Partition1D

/-! ### Broken Polynomial Space $V_h^k$, Cell Representatives, and Periodic Extension -/

section DGSpaceAndPeriodicity

/-- Broken piecewise degree-$\le k$ polynomial DG space
$V_h^k = \{v_h : v_h|_{I_j} \in P^k(I_j)\}$ on mesh `m`, instantiated via
`FiniteElement.brokenPolySubmodule`. -/
noncomputable abbrev dgSpace {N : ℕ} (k : ℕ) (m : Mesh1D N) : Submodule ℝ (ℝ → ℝ) :=
  FiniteElement.brokenPolySubmodule volume k m.cell

/-- Unique polynomial representative of `v ∈ dgSpace k m` on cell $I_j$. -/
noncomputable def cellPoly {N : ℕ} (m : Mesh1D N) (k : ℕ) (j : Fin N) :
    dgSpace k m →ₗ[ℝ] Module.polyFunSubmodule ℝ k :=
  FiniteElement.cellPolyRep volume k m.cell j (m.interior_cell_nonempty j)

theorem cellPoly_def {N : ℕ} (m : Mesh1D N) (k : ℕ) (j : Fin N) :
    cellPoly m k j = FiniteElement.cellPolyRep volume k m.cell j (m.interior_cell_nonempty j) :=
  rfl

/-- Every `v ∈ dgSpace k m` agrees almost everywhere on `m.cell j` with `(cellPoly m k j v).1`. -/
theorem ae_eq_cellPoly {N : ℕ} (m : Mesh1D N) (k : ℕ) (j : Fin N) (v : dgSpace k m) :
    v.1 =ᵐ[volume.restrict (m.cell j)] (cellPoly m k j v).1 :=
  FiniteElement.ae_eq_cellPolyRep volume k m.cell j (m.interior_cell_nonempty j) v

/-- Cellwise interval integrability of every broken DG polynomial `v ∈ dgSpace k m`. -/
theorem intervalIntegrable_cell_of_mem_dgSpace {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (v : dgSpace k m) (j : Fin N) :
    IntervalIntegrable v.1 volume (m.leftEdge j) (m.rightEdge j) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (m.leftEdge_lt_rightEdge j).le]
  let q := (cellPoly m k j v).1
  have hcont : Continuous q :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (cellPoly m k j v).2).1.continuous
  have hq_int : IntegrableOn q (m.cell j) volume :=
    hcont.continuousOn.integrableOn_compact (m.isCompact_cell j)
  have hv_int : IntegrableOn v.1 (m.cell j) volume :=
    hq_int.congr_fun_ae (ae_eq_cellPoly m k j v).symm
  exact hv_int.mono_set (by rw [Mesh1D.cell_def]; exact Set.Ioc_subset_Icc_self)

/-- Any DG polynomial `v ∈ dgSpace k m` is interval integrable on the whole domain $[x_a, x_b]$. -/
theorem intervalIntegrable_domain_of_mem_dgSpace {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (v : dgSpace k m) :
    IntervalIntegrable v.1 volume m.leftEnd m.rightEnd := by
  have hle : m.leftEnd ≤ m.rightEnd := by
    have hpos := m.domainLength_pos
    rw [Mesh1D.domainLength_def] at hpos
    linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  have hsub : Set.Ioc m.leftEnd m.rightEnd ⊆ ⋃ j : Fin N, m.cell j := by
    rw [m.iUnion_cell_eq_Icc]
    exact Set.Ioc_subset_Icc_self
  have hunion : IntegrableOn v.1 (⋃ j : Fin N, m.cell j) volume := by
    rw [MeasureTheory.integrableOn_finite_iUnion]
    intro j
    have hint := intervalIntegrable_cell_of_mem_dgSpace m k v j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (m.leftEdge_lt_rightEdge j).le] at hint
    exact Iff.mpr integrableOn_Icc_iff_integrableOn_Ioc hint
  exact hunion.mono_set hsub

/-- Cellwise interval integral of `v ∈ dgSpace k m` times any bounded continuous/integrable weight
equals the integral using `(cellPoly m k j v).1`. -/
theorem intervalIntegral_cell_eq_cellPoly {N : ℕ} (m : Mesh1D N) (k : ℕ) (j : Fin N)
    (v : dgSpace k m) (F : ℝ → ℝ → ℝ) :
    (∫ x in m.leftEdge j..m.rightEdge j, F x (v.1 x)) =
      ∫ x in m.leftEdge j..m.rightEdge j, F x ((cellPoly m k j v).1 x) := by
  rw [m.intervalIntegral_eq_setIntegral_cell, m.intervalIntegral_eq_setIntegral_cell]
  exact FiniteElement.setIntegral_eq_cellPolyRep volume k m.cell j
    (m.interior_cell_nonempty j) v F

/-- Periodic extension of `f : ℝ → E` from `[a, a + L)` to all of `ℝ`. For `L = 0` it defaults
to the constant function `f a`. -/
noncomputable def periodicExtend {E : Type*} (a L : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  f (a + L * Int.fract ((x - a) / L))

theorem periodicExtend_def {E : Type*} (a L : ℝ) (f : ℝ → E) (x : ℝ) :
    periodicExtend a L f x = f (a + L * Int.fract ((x - a) / L)) := rfl

/-- `periodicExtend a L f` is `L`-periodic on `ℝ`. -/
theorem periodicExtend_periodic {E : Type*} (a L : ℝ) (f : ℝ → E) :
    Function.Periodic (periodicExtend a L f) L := by
  intro x
  rcases eq_or_ne L 0 with rfl | hL
  · simp [periodicExtend_def]
  · have harg : (x + L - a) / L = (x - a) / L + 1 := by field_simp; ring
    simp [periodicExtend_def, harg, Int.fract_add_one]

/-- On the half-open period `[a, a + L)` ($L > 0$), `periodicExtend a L f` coincides with `f`. -/
theorem periodicExtend_eq_of_mem_Ico {E : Type*} {a L x : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ico a (a + L)) (f : ℝ → E) :
    periodicExtend a L f x = f x := by
  have hdiv0 : 0 ≤ (x - a) / L := div_nonneg (sub_nonneg.mpr hx.1) hL.le
  have hdiv1 : (x - a) / L < 1 := (div_lt_one hL).mpr (by linarith [hx.2])
  rw [periodicExtend_def, Int.fract_eq_self.mpr ⟨hdiv0, hdiv1⟩, mul_div_cancel₀ _ hL.ne',
    add_sub_cancel]

/-- Almost-everywhere agreement of `periodicExtend m.leftEnd m.domainLength v.1` with `v.1` on the
computational domain $[x_a, x_b]$. -/
theorem periodicExtend_ae_eq_on_domain {N : ℕ} (m : Mesh1D N) (k : ℕ) (v : dgSpace k m) :
    periodicExtend m.leftEnd m.domainLength v.1 =ᵐ[volume.restrict (Set.Ioc m.leftEnd m.rightEnd)]
      v.1 := by
  have hIoc : volume (Set.Ioc m.leftEnd m.rightEnd \ Set.Ico m.leftEnd m.rightEnd) = 0 := by
    have hsub : Set.Ioc m.leftEnd m.rightEnd \ Set.Ico m.leftEnd m.rightEnd ⊆ {m.rightEnd} := by
      intro x hx; exact le_antisymm hx.1.2 (not_lt.mp fun hlt ↦ hx.2 ⟨hx.1.1.le, hlt⟩)
    exact measure_mono_null hsub Real.volume_singleton
  have hlen : m.leftEnd + m.domainLength = m.rightEnd := by
    rw [Mesh1D.domainLength_def]; ring
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hIoc)] with x hx hx_not
  have hx_ico : x ∈ Set.Ico m.leftEnd (m.leftEnd + m.domainLength) := by
    rw [hlen]
    exact by_contra fun hnot ↦ hx_not ⟨hx, hnot⟩
  exact periodicExtend_eq_of_mem_Ico m.domainLength_pos hx_ico v.1

/-- The periodic extension of any `v ∈ dgSpace k m` is interval integrable on every interval
`[a₁, a₂]` in `ℝ`. -/
theorem intervalIntegrable_periodicExtend_dgSpace {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (v : dgSpace k m) (a₁ a₂ : ℝ) :
    IntervalIntegrable (periodicExtend m.leftEnd m.domainLength v.1) volume a₁ a₂ := by
  have hper := periodicExtend_periodic m.leftEnd m.domainLength v.1
  have hdom := intervalIntegrable_domain_of_mem_dgSpace m k v
  have hle : m.leftEnd ≤ m.rightEnd := by
    have hpos := m.domainLength_pos
    rw [Mesh1D.domainLength_def] at hpos
    linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hdom
  have hper_dom : IntegrableOn (periodicExtend m.leftEnd m.domainLength v.1)
      (Set.Ioc m.leftEnd m.rightEnd) volume :=
    hdom.congr_fun_ae (periodicExtend_ae_eq_on_domain m k v).symm
  have hper_int : IntervalIntegrable (periodicExtend m.leftEnd m.domainLength v.1) volume
      m.leftEnd (m.leftEnd + m.domainLength) := by
    have heq : m.leftEnd + m.domainLength = m.rightEnd := by
      rw [Mesh1D.domainLength_def]; ring
    rw [heq]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hper_dom
  exact hper.intervalIntegrable m.domainLength_pos.ne' hper_int a₁ a₂

/-- Integral of any `L`-periodic extension over any shifted period `[c, c + m.domainLength]` equals
the domain integral of `v.1` over `[x_a, x_b]`. -/
theorem intervalIntegral_periodicExtend_dgSpace_shift {N : ℕ} (m : Mesh1D N) (k : ℕ)
    (v : dgSpace k m) (c : ℝ) :
    (∫ x in c..c + m.domainLength, periodicExtend m.leftEnd m.domainLength v.1 x) =
      ∫ x in m.leftEnd..m.rightEnd, v.1 x := by
  have hper := periodicExtend_periodic m.leftEnd m.domainLength v.1
  rw [hper.intervalIntegral_add_eq c m.leftEnd]
  have heq : m.leftEnd + m.domainLength = m.rightEnd := by
    rw [Mesh1D.domainLength_def]; ring
  have hle : m.leftEnd ≤ m.rightEnd := by
    have hpos := m.domainLength_pos
    rw [Mesh1D.domainLength_def] at hpos
    linarith
  rw [heq, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  exact integral_congr_ae (periodicExtend_ae_eq_on_domain m k v)

end DGSpaceAndPeriodicity

/-! ### Variational $L^2$ Projection (`\eqref{eqn:L2projectiondefination}`) -/

section L2Projection

private lemma integrableOn_mul_poly_of_intervalIntegrable {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u volume a b)
    {p : ℝ → ℝ} (hp : p ∈ Module.polyFunSubmodule ℝ k) :
    IntegrableOn (fun x ↦ u x * p x) (Set.Icc a b) volume := by
  have hcont : Continuous p :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
  have hIoc : IntervalIntegrable (fun x ↦ u x * p x) volume a b :=
    hu.mul_continuousOn hcont.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hIoc
  exact Iff.mpr integrableOn_Icc_iff_integrableOn_Ioc hIoc

private lemma integrableOn_poly_mul {k : ℕ} {K : Set ℝ} (hK : IsCompact K)
    {p q : ℝ → ℝ} (hp : p ∈ Module.polyFunSubmodule ℝ k) (hq : q ∈ Module.polyFunSubmodule ℝ k) :
    IntegrableOn (fun x ↦ p x * q x) K volume :=
  ((FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous.mul
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hq).1.continuous).continuousOn.integrableOn_compact hK

/-- Cellwise $L^2(\tilde{I}_j)$ polynomial projection of a locally interval-integrable function `u`
onto $P^k(\tilde{I}_j)$, constructed via `FiniteElement.l2RieszRepLM`. -/
noncomputable def l2ProjCellPoly {N : ℕ} (tildeM : Mesh1D N) (k : ℕ) (u : ℝ → ℝ)
    (hu : ∀ j : Fin N, IntervalIntegrable u volume (tildeM.leftEdge j) (tildeM.rightEdge j))
    (j : Fin N) : Module.polyFunSubmodule ℝ k :=
  FiniteElement.l2RieszRepLM volume k (tildeM.isCompact_cell j) (tildeM.interior_cell_nonempty j)
    { toFun := fun v ↦ ∫ x in tildeM.cell j, u x * v.1 x
      map_add' := fun v₁ v₂ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        exact integral_add
          (integrableOn_mul_poly_of_intervalIntegrable
            (tildeM.leftEdge_lt_rightEdge j).le (hu j) v₁.2)
          (integrableOn_mul_poly_of_intervalIntegrable
            (tildeM.leftEdge_lt_rightEdge j).le (hu j) v₂.2)
      map_smul' := fun c v ↦ by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun x ↦ u x * (c * v.1 x)) = fun x ↦ c * (u x * v.1 x) := by
          ext x; ring
        rw [hmul, integral_const_mul] }

/-- Global variational $L^2$-projection $\mathrm{Proj}[u; M, \tilde{M}] \in \tilde{V}_h^k$
satisfying `\eqref{eqn:L2projectiondefination}` on every target cell $\tilde{I}_j$. -/
noncomputable def l2Proj {N : ℕ} (tildeM : Mesh1D N) (k : ℕ) (u : ℝ → ℝ)
    (hu : ∀ j : Fin N, IntervalIntegrable u volume (tildeM.leftEdge j) (tildeM.rightEdge j)) :
    dgSpace k tildeM :=
  FiniteElement.assembleBrokenPoly volume k tildeM.cell tildeM.measurableSet_cell
    tildeM.pairwise_aeDisjoint_cell (l2ProjCellPoly tildeM k u hu)

theorem l2Proj_def {N : ℕ} (tildeM : Mesh1D N) (k : ℕ) (u : ℝ → ℝ)
    (hu : ∀ j : Fin N, IntervalIntegrable u volume (tildeM.leftEdge j) (tildeM.rightEdge j)) :
    l2Proj tildeM k u hu =
      FiniteElement.assembleBrokenPoly volume k tildeM.cell tildeM.measurableSet_cell
        tildeM.pairwise_aeDisjoint_cell (l2ProjCellPoly tildeM k u hu) :=
  rfl

/-- Cell polynomial representative of `l2Proj` is `l2ProjCellPoly`. -/
@[simp, grind =]
theorem cellPoly_l2Proj {N : ℕ} (tildeM : Mesh1D N) (k : ℕ) (u : ℝ → ℝ)
    (hu : ∀ j : Fin N, IntervalIntegrable u volume (tildeM.leftEdge j) (tildeM.rightEdge j))
    (j : Fin N) :
    cellPoly tildeM k j (l2Proj tildeM k u hu) = l2ProjCellPoly tildeM k u hu j := by
  rw [cellPoly_def, l2Proj_def]
  exact FiniteElement.cellPolyRep_assembleBrokenPoly volume k tildeM.cell
    tildeM.measurableSet_cell tildeM.pairwise_aeDisjoint_cell _ j _

/-- **Variational characterization `\eqref{eqn:L2projectiondefination}`**: for every cell
$\tilde{I}_j$ and test polynomial $\varphi \in P^k(\mathbb{R})$,
$\int_{\tilde{I}_j} \tilde{u}_{\tilde{M}}(x)\varphi(x)\,dx = \int_{\tilde{I}_j} u(x)\varphi(x)\,dx$.
-/
theorem setIntegral_l2Proj_eq {N : ℕ} (tildeM : Mesh1D N) (k : ℕ) (u : ℝ → ℝ)
    (hu : ∀ j : Fin N, IntervalIntegrable u volume (tildeM.leftEdge j) (tildeM.rightEdge j))
    (j : Fin N) (φ : Module.polyFunSubmodule ℝ k) :
    (∫ x in tildeM.cell j, (l2Proj tildeM k u hu).1 x * φ.1 x) =
      ∫ x in tildeM.cell j, u x * φ.1 x := by
  rw [FiniteElement.setIntegral_eq_cellPolyRep volume k tildeM.cell j
    (tildeM.interior_cell_nonempty j) (l2Proj tildeM k u hu) (fun x y ↦ y * φ.1 x)]
  change ∫ x in tildeM.cell j, (cellPoly tildeM k j (l2Proj tildeM k u hu)).1 x * φ.1 x = _
  rw [cellPoly_l2Proj]
  exact FiniteElement.setIntegral_l2RieszRepLM_mul volume k (tildeM.isCompact_cell j)
    (tildeM.interior_cell_nonempty j) _ φ

/-- Interval-integral form of the variational $L^2$-projection equation
`\eqref{eqn:L2projectiondefination}`. -/
theorem intervalIntegral_l2Proj_eq {N : ℕ} (tildeM : Mesh1D N) (k : ℕ) (u : ℝ → ℝ)
    (hu : ∀ j : Fin N, IntervalIntegrable u volume (tildeM.leftEdge j) (tildeM.rightEdge j))
    (j : Fin N) (φ : Module.polyFunSubmodule ℝ k) :
    (∫ x in tildeM.leftEdge j..tildeM.rightEdge j, (l2Proj tildeM k u hu).1 x * φ.1 x) =
      ∫ x in tildeM.leftEdge j..tildeM.rightEdge j, u x * φ.1 x := by
  rw [tildeM.intervalIntegral_eq_setIntegral_cell, tildeM.intervalIntegral_eq_setIntegral_cell]
  exact setIntegral_l2Proj_eq tildeM k u hu j φ

/-- Uniqueness of the variational $L^2$-projection on every cell polynomial representative. -/
theorem eq_l2ProjCellPoly_of_variational {N : ℕ} (tildeM : Mesh1D N) (k : ℕ) (u : ℝ → ℝ)
    (hu : ∀ j : Fin N, IntervalIntegrable u volume (tildeM.leftEdge j) (tildeM.rightEdge j))
    {w : dgSpace k tildeM}
    (hw : ∀ j : Fin N, ∀ φ : Module.polyFunSubmodule ℝ k,
      (∫ x in tildeM.cell j, w.1 x * φ.1 x) = ∫ x in tildeM.cell j, u x * φ.1 x)
    (j : Fin N) :
    cellPoly tildeM k j w = l2ProjCellPoly tildeM k u hu j := by
  rw [cellPoly_def]
  refine FiniteElement.l2RieszRepLM_unique volume k (tildeM.isCompact_cell j)
    (tildeM.interior_cell_nonempty j) fun φ ↦ ?_
  rw [← FiniteElement.setIntegral_eq_cellPolyRep volume k tildeM.cell j
    (tildeM.interior_cell_nonempty j) w (fun x y ↦ y * φ.1 x)]
  exact hw j φ

/-- **Cellwise mass preservation of $L^2$ projection**: taking $\varphi \equiv 1$ in
`\eqref{eqn:L2projectiondefination}` gives
$\int_{\tilde{I}_j} \tilde{u}_{\tilde{M}}(x)\,dx = \int_{\tilde{I}_j} u(x)\,dx$. -/
theorem intervalIntegral_l2Proj_const_one {N : ℕ} (tildeM : Mesh1D N) (k : ℕ) (u : ℝ → ℝ)
    (hu : ∀ j : Fin N, IntervalIntegrable u volume (tildeM.leftEdge j) (tildeM.rightEdge j))
    (j : Fin N) :
    (∫ x in tildeM.leftEdge j..tildeM.rightEdge j, (l2Proj tildeM k u hu).1 x) =
      ∫ x in tildeM.leftEdge j..tildeM.rightEdge j, u x := by
  let one : Module.polyFunSubmodule ℝ k := ⟨fun _ ↦ 1, FiniteElement.const_mem_polyFunSubmodule k 1⟩
  have h := intervalIntegral_l2Proj_eq tildeM k u hu j one
  simpa [one] using h

/-- **Global mass preservation of $L^2$ projection**: summing over all target cells gives
$\sum_j \int_{\tilde{I}_j} \tilde{u}_{\tilde{M}}(x)\,dx =
\int_{\tilde{x}_{1/2}}^{\tilde{x}_{N+1/2}} u(x)\,dx$. -/
theorem sum_intervalIntegral_l2Proj {N : ℕ} (tildeM : Mesh1D N) (k : ℕ) (u : ℝ → ℝ)
    (hu : ∀ j : Fin N, IntervalIntegrable u volume (tildeM.leftEdge j) (tildeM.rightEdge j)) :
    (∑ j : Fin N, ∫ x in tildeM.leftEdge j..tildeM.rightEdge j, (l2Proj tildeM k u hu).1 x) =
      ∫ x in tildeM.leftEnd..tildeM.rightEnd, u x := by
  simp_rw [intervalIntegral_l2Proj_const_one]
  exact tildeM.sum_intervalIntegral_eq u hu

/-- Preservation of global constants under `l2Proj` on every cell representative. -/
theorem cellPoly_l2Proj_const {N : ℕ} (tildeM : Mesh1D N) (k : ℕ) (c : ℝ) (j : Fin N) :
    cellPoly tildeM k j
        (l2Proj tildeM k (fun _ ↦ c) fun _ ↦ intervalIntegrable_const) =
      ⟨fun _ ↦ c, FiniteElement.const_mem_polyFunSubmodule k c⟩ := by
  rw [cellPoly_l2Proj]
  symm
  exact FiniteElement.l2RieszRepLM_unique volume k (tildeM.isCompact_cell j)
    (tildeM.interior_cell_nonempty j) fun _ ↦ rfl

/-- Additivity of `l2Proj` at the cell-polynomial level. -/
theorem cellPoly_l2Proj_add {N : ℕ} (tildeM : Mesh1D N) (k : ℕ) (u₁ u₂ : ℝ → ℝ)
    (hu₁ : ∀ j : Fin N, IntervalIntegrable u₁ volume (tildeM.leftEdge j) (tildeM.rightEdge j))
    (hu₂ : ∀ j : Fin N, IntervalIntegrable u₂ volume (tildeM.leftEdge j) (tildeM.rightEdge j))
    (j : Fin N) :
    cellPoly tildeM k j
        (l2Proj tildeM k (fun x ↦ u₁ x + u₂ x) fun j ↦ (hu₁ j).add (hu₂ j)) =
      cellPoly tildeM k j (l2Proj tildeM k u₁ hu₁) +
        cellPoly tildeM k j (l2Proj tildeM k u₂ hu₂) := by
  rw [cellPoly_l2Proj]
  symm
  refine FiniteElement.l2RieszRepLM_unique volume k (tildeM.isCompact_cell j)
    (tildeM.interior_cell_nonempty j) fun φ ↦ ?_
  have hfun : (fun x ↦ (u₁ x + u₂ x) * φ.1 x) = fun x ↦ u₁ x * φ.1 x + u₂ x * φ.1 x := by
    ext x; ring
  let p₁ := cellPoly tildeM k j (l2Proj tildeM k u₁ hu₁)
  let p₂ := cellPoly tildeM k j (l2Proj tildeM k u₂ hu₂)
  have hadd : (fun x ↦ (p₁ + p₂).1 x * φ.1 x) = fun x ↦ p₁.1 x * φ.1 x + p₂.1 x * φ.1 x := by
    ext x; simp [add_mul]
  have h1 := setIntegral_l2Proj_eq tildeM k u₁ hu₁ j φ
  have h2 := setIntegral_l2Proj_eq tildeM k u₂ hu₂ j φ
  rw [FiniteElement.setIntegral_eq_cellPolyRep volume k tildeM.cell j
    (tildeM.interior_cell_nonempty j) _ (fun x y ↦ y * φ.1 x), ← cellPoly_def] at h1 h2
  have hle := (tildeM.leftEdge_lt_rightEdge j).le
  change ∫ x in tildeM.cell j, (p₁ + p₂).1 x * φ.1 x = ∫ x in tildeM.cell j, (u₁ x + u₂ x) * φ.1 x
  rw [hfun, hadd,
    integral_add (integrableOn_poly_mul (tildeM.isCompact_cell j) p₁.2 φ.2)
      (integrableOn_poly_mul (tildeM.isCompact_cell j) p₂.2 φ.2)]
  have hint₁ : IntegrableOn (fun x ↦ u₁ x * φ.1 x) (tildeM.cell j) volume := by
    rw [Mesh1D.cell_def]
    exact integrableOn_mul_poly_of_intervalIntegrable hle (hu₁ j) φ.2
  have hint₂ : IntegrableOn (fun x ↦ u₂ x * φ.1 x) (tildeM.cell j) volume := by
    rw [Mesh1D.cell_def]
    exact integrableOn_mul_poly_of_intervalIntegrable hle (hu₂ j) φ.2
  rw [integral_add hint₁ hint₂]
  exact congrArg₂ (· + ·) h1 h2

end L2Projection

/-! ### Dynamic Characteristic Intervals $\tilde{I}_j(t)$ and Modified Adjoint Problem -/

section DynamicAdjoint

/-- Straight characteristic edge trajectory $\tilde{x}_{j\pm 1/2}(t) = x_{j\pm 1/2} +
(t - t^{n+1})\nu_{j\pm 1/2}$ emanating backward from `xEdge` at `tNext` with slope `nu`. -/
def dynamicEdge (xEdge tNext nu t : ℝ) : ℝ :=
  xEdge + (t - tNext) * nu

theorem dynamicEdge_def (xEdge tNext nu t : ℝ) :
    dynamicEdge xEdge tNext nu t = xEdge + (t - tNext) * nu := rfl

/-- Terminal edge position at $t = t^{n+1}$: $\tilde{x}_{j\pm 1/2}(t^{n+1}) = x_{j\pm 1/2}$. -/
@[simp, grind =]
theorem dynamicEdge_at_tNext (xEdge tNext nu : ℝ) :
    dynamicEdge xEdge tNext nu tNext = xEdge := by
  simp [dynamicEdge_def]

/-- Time derivative $\frac{d}{dt} \tilde{x}_{j\pm 1/2}(t) = \nu_{j\pm 1/2}$. -/
theorem hasDerivAt_dynamicEdge (xEdge tNext nu t : ℝ) :
    HasDerivAt (dynamicEdge xEdge tNext nu) nu t := by
  have h : HasDerivAt (fun τ ↦ xEdge + (τ - tNext) * nu) (1 * nu) t :=
    (((hasDerivAt_id t).sub_const tNext).mul_const nu).const_add xEdge
  change HasDerivAt (fun τ ↦ xEdge + (τ - tNext) * nu) nu t
  simpa only [one_mul] using h

/-- Upstream boundary point $x^\star_{j\pm 1/2} = \tilde{x}_{j\pm 1/2}(t^n)$. -/
def upstreamEdge (xEdge tNext nu tCur : ℝ) : ℝ :=
  dynamicEdge xEdge tNext nu tCur

theorem upstreamEdge_def (xEdge tNext nu tCur : ℝ) :
    upstreamEdge xEdge tNext nu tCur = dynamicEdge xEdge tNext nu tCur := rfl

/-- Non-crossing condition on $[t^n, t^{n+1}]$: the dynamic interface positions
$i \mapsto \tilde{x}_{i-1/2}(t)$ remain strictly increasing at every $t \in [t^n, t^{n+1}]$. -/
def IsNonCrossingMesh {N : ℕ} (m : Mesh1D N) (nu : Fin (N + 1) → ℝ) (tCur tNext : ℝ) : Prop :=
  ∀ t ∈ Set.Icc tCur tNext, StrictMono fun i : Fin (N + 1) ↦ dynamicEdge (m.nodes i) tNext (nu i) t

@[simp, grind =]
theorem isNonCrossingMesh_iff {N : ℕ} (m : Mesh1D N) (nu : Fin (N + 1) → ℝ) (tCur tNext : ℝ) :
    IsNonCrossingMesh m nu tCur tNext ↔
      ∀ t ∈ Set.Icc tCur tNext, StrictMono fun i : Fin (N + 1) ↦
        dynamicEdge (m.nodes i) tNext (nu i) t :=
  Iff.rfl

/-- Endpoint criterion for `IsNonCrossingMesh` when $t^n \le t^{n+1}$: since `dynamicEdge` is
affine in $t$, strict monotonicity at $t = t^n$ suffices (strict monotonicity at $t^{n+1}$ holds
from `m.strictMono`). -/
theorem isNonCrossingMesh_of_upstream {N : ℕ} (m : Mesh1D N) (nu : Fin (N + 1) → ℝ)
    {tCur tNext : ℝ} (ht : tCur ≤ tNext)
    (hup : StrictMono fun i : Fin (N + 1) ↦ upstreamEdge (m.nodes i) tNext (nu i) tCur) :
    IsNonCrossingMesh m nu tCur tNext := by
  rcases ht.eq_or_lt with rfl | hlt
  · intro t ht_mem i j hij
    have hteq : t = tCur := le_antisymm ht_mem.2 ht_mem.1
    subst hteq
    exact hup hij
  · intro t ⟨ht0, ht1⟩ i j hij
    let s : ℝ := (t - tCur) / (tNext - tCur)
    have hpos : 0 < tNext - tCur := sub_pos.mpr hlt
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht0) hpos.le
    have hs1 : 0 ≤ 1 - s := by
      have hle : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
      linarith
    have haff : ∀ r : Fin (N + 1),
        dynamicEdge (m.nodes r) tNext (nu r) t =
          (1 - s) * upstreamEdge (m.nodes r) tNext (nu r) tCur + s * m.nodes r := fun r ↦ by
      simp only [s, upstreamEdge_def, dynamicEdge_def]
      field_simp [hpos.ne']
      ring
    dsimp only
    rw [haff i, haff j]
    rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
    · have h1 : s = 0 := hs_zero.symm
      rw [h1]
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using hup hij
    · have hA : (1 - s) * upstreamEdge (m.nodes i) tNext (nu i) tCur ≤
          (1 - s) * upstreamEdge (m.nodes j) tNext (nu j) tCur :=
        mul_le_mul_of_nonneg_left (hup hij).le hs1
      have hB : s * m.nodes i < s * m.nodes j :=
        mul_lt_mul_of_pos_left (m.strictMono hij) hs_pos
      linarith

/-- Dynamic mesh $\{\tilde{I}_j(t)\}_{j=1}^N$ at time $t \in [t^n, t^{n+1}]$ under the
non-crossing characteristic condition. -/
def dynamicMesh {N : ℕ} (m : Mesh1D N) (nu : Fin (N + 1) → ℝ) {tCur tNext : ℝ}
    (hnc : IsNonCrossingMesh m nu tCur tNext) (t : ℝ) (ht : t ∈ Set.Icc tCur tNext) : Mesh1D N where
  nodes i := dynamicEdge (m.nodes i) tNext (nu i) t
  strictMono := hnc t ht
  pos := m.pos

/-- Upstream mesh $M^\star = \{I_j^\star\}_{j=1}^N$ at $t = t^n$. -/
def upstreamMesh {N : ℕ} (m : Mesh1D N) (nu : Fin (N + 1) → ℝ) {tCur tNext : ℝ}
    (ht : tCur ≤ tNext) (hnc : IsNonCrossingMesh m nu tCur tNext) : Mesh1D N :=
  dynamicMesh m nu hnc tCur ⟨le_rfl, ht⟩

/-- Under periodic edge velocities $\nu_{N+1/2} = \nu_{1/2}$, the dynamic mesh preserves the total
computational domain length $x_b - x_a$. -/
theorem dynamicMesh_domainLength_eq {N : ℕ} (m : Mesh1D N) (nu : Fin (N + 1) → ℝ)
    (hper : nu ⟨0, Nat.succ_pos N⟩ = nu ⟨N, Nat.lt_succ_self N⟩)
    {tCur tNext : ℝ} (hnc : IsNonCrossingMesh m nu tCur tNext) (t : ℝ)
    (ht : t ∈ Set.Icc tCur tNext) :
    (dynamicMesh m nu hnc t ht).domainLength = m.domainLength := by
  simp only [Mesh1D.domainLength_def, Mesh1D.rightEnd_def, Mesh1D.leftEnd_def, dynamicMesh,
    dynamicEdge_def, hper]
  ring

/-- Linear coordinate mapping $x(\xi, t) \in \tilde{I}_j(t)$ from reference cell
$\xi \in [x_L, x_R]$ to dynamic interval $[\tilde{x}_L(t), \tilde{x}_R(t)]$. -/
noncomputable def refToDyn (xL xR nuL nuR tNext ξ t : ℝ) : ℝ :=
  dynamicEdge xL tNext nuL t * ((xR - ξ) / (xR - xL)) +
    dynamicEdge xR tNext nuR t * ((ξ - xL) / (xR - xL))

theorem refToDyn_def (xL xR nuL nuR tNext ξ t : ℝ) :
    refToDyn xL xR nuL nuR tNext ξ t =
      dynamicEdge xL tNext nuL t * ((xR - ξ) / (xR - xL)) +
        dynamicEdge xR tNext nuR t * ((ξ - xL) / (xR - xL)) := rfl

/-- Spatial derivative $\frac{\partial \tilde{x}}{\partial \xi} = \frac{\Delta x_j(t)}{\Delta x_j}$.
-/
theorem refToDyn_eq_linear (xL xR nuL nuR tNext ξ t : ℝ) (hdx : xR - xL ≠ 0) :
    refToDyn xL xR nuL nuR tNext ξ t =
      ξ + (t - tNext) * (nuL * ((xR - ξ) / (xR - xL)) + nuR * ((ξ - xL) / (xR - xL))) := by
  simp only [refToDyn_def, dynamicEdge_def]
  field_simp [hdx]
  ring

/-- Modified adjoint velocity field `\eqref{eq: alpha_def1}`:
$\alpha(x, t) = -\nu_{j-1/2} \frac{x - \tilde{x}_{j+1/2}(t)}{\Delta x_j(t)} +
\nu_{j+1/2} \frac{x - \tilde{x}_{j-1/2}(t)}{\Delta x_j(t)}$. -/
noncomputable def adjointVelocity (xL xR nuL nuR tNext x t : ℝ) : ℝ :=
  let xLt := dynamicEdge xL tNext nuL t
  let xRt := dynamicEdge xR tNext nuR t
  let dxt := xRt - xLt
  (-nuL) * ((x - xRt) / dxt) + nuR * ((x - xLt) / dxt)

theorem adjointVelocity_def (xL xR nuL nuR tNext x t : ℝ) :
    adjointVelocity xL xR nuL nuR tNext x t =
      (-nuL) * ((x - dynamicEdge xR tNext nuR t) /
          (dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t)) +
        nuR * ((x - dynamicEdge xL tNext nuL t) /
          (dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t)) :=
  rfl

/-- Endpoint value `\eqref{eq: a}` at left dynamic edge:
$\alpha(\tilde{x}_{j-1/2}(t), t) = \nu_{j-1/2}$ (and at $t = t^{n+1}$, $\alpha(x_{j-1/2}, t^{n+1}) =
\nu_{j-1/2}$). -/
theorem adjointVelocity_left {xL xR nuL nuR tNext t : ℝ}
    (hdxt : dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t ≠ 0) :
    adjointVelocity xL xR nuL nuR tNext (dynamicEdge xL tNext nuL t) t = nuL := by
  rw [adjointVelocity_def]
  field_simp [hdxt]
  ring

/-- Endpoint value `\eqref{eq: a}` at right dynamic edge:
$\alpha(\tilde{x}_{j+1/2}(t), t) = \nu_{j+1/2}$ (and at $t = t^{n+1}$, $\alpha(x_{j+1/2}, t^{n+1}) =
\nu_{j+1/2}$). -/
theorem adjointVelocity_right {xL xR nuL nuR tNext t : ℝ}
    (hdxt : dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t ≠ 0) :
    adjointVelocity xL xR nuL nuR tNext (dynamicEdge xR tNext nuR t) t = nuR := by
  rw [adjointVelocity_def]
  field_simp [hdxt]
  ring

/-- For fixed `t`, the modified adjoint velocity $x \mapsto \alpha(x, t)$ lies in $P^1(\mathbb{R})$.
-/
theorem adjointVelocity_mem_polyOne (xL xR nuL nuR tNext t : ℝ) :
    (fun x ↦ adjointVelocity xL xR nuL nuR tNext x t) ∈ Module.polyFunSubmodule ℝ 1 := by
  let e : ℝ ≃ᵃ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toAffineEquiv
  let xLt := dynamicEdge xL tNext nuL t
  let xRt := dynamicEdge xR tNext nuR t
  let dxt := xRt - xLt
  let slope : ℝ := (-nuL + nuR) / dxt
  let intercept : ℝ := (nuL * xRt - nuR * xLt) / dxt
  refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mpr
    ⟨MvPolynomial.C intercept + MvPolynomial.C slope * MvPolynomial.X 0, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
  · have he0 : ∀ y : ℝ, e y 0 = y := fun _ ↦ rfl
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, he0]
    rw [adjointVelocity_def]
    dsimp only [slope, intercept, xLt, xRt, dxt]
    ring

/-- Characteristic pullback coordinate $\xi(x, t) = x - \alpha(x, t)(t - t^{n+1})$ solving
$\xi_t + \alpha\xi_x = 0$ with $\xi(x, t^{n+1}) = x$. -/
noncomputable def adjointPullbackCoord (xL xR nuL nuR tNext x t : ℝ) : ℝ :=
  x - adjointVelocity xL xR nuL nuR tNext x t * (t - tNext)

theorem adjointPullbackCoord_def (xL xR nuL nuR tNext x t : ℝ) :
    adjointPullbackCoord xL xR nuL nuR tNext x t =
      x - adjointVelocity xL xR nuL nuR tNext x t * (t - tNext) := rfl

@[simp, grind =]
theorem adjointPullbackCoord_tNext (xL xR nuL nuR tNext x : ℝ) :
    adjointPullbackCoord xL xR nuL nuR tNext x tNext = x := by
  simp [adjointPullbackCoord_def]

/-- Exact inversion identity: $\xi(\tilde{x}(\xi, t), t) = \xi$ whenever $\Delta x_j \neq 0$ and
$\Delta x_j(t) \neq 0$. -/
theorem adjointPullbackCoord_refToDyn {xL xR nuL nuR tNext ξ t : ℝ} (hdx : xR - xL ≠ 0)
    (hdxt : dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t ≠ 0) :
    adjointPullbackCoord xL xR nuL nuR tNext (refToDyn xL xR nuL nuR tNext ξ t) t = ξ := by
  rw [adjointPullbackCoord_def, adjointVelocity_def, refToDyn_def]
  field_simp [hdx, hdxt]
  simp only [dynamicEdge_def]
  ring

/-- Simplified fractional formula for $\xi(x, t)$:
$\xi(x, t) = x_L \frac{\tilde{x}_R(t) - x}{\Delta x(t)} +
x_R \frac{x - \tilde{x}_L(t)}{\Delta x(t)}$. -/
theorem adjointPullbackCoord_eq_affine {xL xR nuL nuR tNext x t : ℝ}
    (hdxt : dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t ≠ 0) :
    adjointPullbackCoord xL xR nuL nuR tNext x t =
      xL + (xR - xL) * ((x - dynamicEdge xL tNext nuL t) /
        (dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t)) := by
  rw [adjointPullbackCoord_def, adjointVelocity_def]
  field_simp [hdxt]
  simp only [dynamicEdge_def]
  ring

/-- Adjoint test function `\eqref{ELDGadjoint1d}` obtained by pulling back `Ψ : ℝ → ℝ` along the
bilinear characteristic coordinate $\xi(x, t)$. -/
noncomputable def adjointPullback (xL xR nuL nuR tNext : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Ψ (adjointPullbackCoord xL xR nuL nuR tNext x t)

theorem adjointPullback_def (xL xR nuL nuR tNext : ℝ) (Ψ : ℝ → ℝ) (x t : ℝ) :
    adjointPullback xL xR nuL nuR tNext Ψ x t =
      Ψ (adjointPullbackCoord xL xR nuL nuR tNext x t) := rfl

/-- Terminal condition `\eqref{ELDGadjoint1d}`: $\psi(x, t^{n+1}) = \Psi(x)$. -/
@[simp, grind =]
theorem adjointPullback_tNext (xL xR nuL nuR tNext : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    adjointPullback xL xR nuL nuR tNext Ψ x tNext = Ψ x := by
  simp [adjointPullback_def]

/-- Constant test function preservation: when $\Psi \equiv c$, $\psi(x, t) \equiv c$ everywhere. -/
@[simp]
theorem adjointPullback_const (xL xR nuL nuR tNext c x t : ℝ) :
    adjointPullback xL xR nuL nuR tNext (fun _ ↦ c) x t = c := rfl

/-- Spatial derivative of $\psi(\cdot, t)$ vanishes identically when $\Psi$ is constant. -/
theorem deriv_adjointPullback_const (xL xR nuL nuR tNext c x t : ℝ) :
    deriv (fun y ↦ adjointPullback xL xR nuL nuR tNext (fun _ ↦ c) y t) x = 0 := by
  simp [adjointPullback_const]

/-- **Exact adjoint PDE `\eqref{ELDGadjoint1d}`**: for any differentiable $\Psi : \mathbb{R} \to
\mathbb{R}$ and any $(x, t)$ with $\Delta x_j(t) \neq 0$,
$\psi_t(x, t) + \alpha(x, t)\psi_x(x, t) = 0$. -/
theorem adjointPullback_solves_pde {xL xR nuL nuR tNext x t : ℝ} (hdx : xR - xL ≠ 0)
    (hdxt : dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t ≠ 0)
    {Ψ : ℝ → ℝ} (hΨ : Differentiable ℝ Ψ) :
    let ψ := adjointPullback xL xR nuL nuR tNext Ψ
    DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
      DifferentiableAt ℝ (ψ x) t ∧
      deriv (ψ x) t + adjointVelocity xL xR nuL nuR tNext x t * deriv (fun y ↦ ψ y t) x = 0 := by
  have hdxt' : dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t ≠ 0 := hdxt
  let d : ℝ → ℝ := fun τ ↦ dynamicEdge xR tNext nuR τ - dynamicEdge xL tNext nuL τ
  have hd_deriv : HasDerivAt d (nuR - nuL) t :=
    (hasDerivAt_dynamicEdge xR tNext nuR t).sub (hasDerivAt_dynamicEdge xL tNext nuL t)
  have hd_ne : d t ≠ 0 := hdxt'
  have hξ_x : HasDerivAt (fun y ↦ adjointPullbackCoord xL xR nuL nuR tNext y t)
      ((xR - xL) / d t) x := by
    have hfun : (fun y ↦ adjointPullbackCoord xL xR nuL nuR tNext y t) =
        fun y ↦ xL + (xR - xL) * ((y - dynamicEdge xL tNext nuL t) / d t) := by
      ext y; exact adjointPullbackCoord_eq_affine hdxt'
    rw [hfun]
    have h1 : HasDerivAt (fun y ↦ xL + (xR - xL) * ((y - dynamicEdge xL tNext nuL t) / d t))
        ((xR - xL) * (1 / d t)) x :=
      ((((hasDerivAt_id x).sub_const _).div_const (d t)).const_mul (xR - xL)).const_add xL
    simpa only [mul_one_div] using h1
  have hξ_t : HasDerivAt (fun τ ↦ adjointPullbackCoord xL xR nuL nuR tNext x τ)
      (-(xR - xL) / d t * adjointVelocity xL xR nuL nuR tNext x t) t := by
    have hnum_deriv : HasDerivAt (fun τ ↦ x - dynamicEdge xL tNext nuL τ) (-nuL) t :=
      (hasDerivAt_dynamicEdge xL tNext nuL t).const_sub x
    have hquot_deriv : HasDerivAt (fun τ ↦ (x - dynamicEdge xL tNext nuL τ) / d τ)
        ((-nuL * d t - (x - dynamicEdge xL tNext nuL t) * (nuR - nuL)) / (d t) ^ 2) t :=
      hnum_deriv.div hd_deriv hd_ne
    have hξ_eq_t : ∀ᶠ τ in 𝓝 t, adjointPullbackCoord xL xR nuL nuR tNext x τ =
        xL + (xR - xL) * ((x - dynamicEdge xL tNext nuL τ) / d τ) := by
      have hopen : ∀ᶠ τ in 𝓝 t, d τ ≠ 0 := hd_deriv.continuousAt.eventually_ne hd_ne
      filter_upwards [hopen] with τ hτ
      exact adjointPullbackCoord_eq_affine hτ
    have hmul : HasDerivAt (fun τ ↦ xL + (xR - xL) * ((x - dynamicEdge xL tNext nuL τ) / d τ))
        ((xR - xL) * ((-nuL * d t - (x - dynamicEdge xL tNext nuL t) * (nuR - nuL)) / (d t) ^ 2))
        t :=
      (hquot_deriv.const_mul (xR - xL)).const_add xL
    have hsimp : (xR - xL) * ((-nuL * d t - (x - dynamicEdge xL tNext nuL t) * (nuR - nuL)) /
        (d t) ^ 2) = -(xR - xL) / d t * adjointVelocity xL xR nuL nuR tNext x t := by
      rw [adjointVelocity_def]
      change (xR - xL) * ((-nuL * d t - (x - dynamicEdge xL tNext nuL t) * (nuR - nuL)) /
        (d t) ^ 2) = -(xR - xL) / d t * ((-nuL) * ((x - dynamicEdge xR tNext nuR t) / d t) +
          nuR * ((x - dynamicEdge xL tNext nuL t) / d t))
      have hsplit : d t = dynamicEdge xR tNext nuR t - dynamicEdge xL tNext nuL t := rfl
      field_simp [hd_ne]
      rw [hsplit]
      ring
    exact (hmul.congr_of_eventuallyEq hξ_eq_t).congr_deriv hsimp
  have hψ_x : HasDerivAt (fun y ↦ adjointPullback xL xR nuL nuR tNext Ψ y t)
      (deriv Ψ (adjointPullbackCoord xL xR nuL nuR tNext x t) * ((xR - xL) / d t)) x :=
    (hΨ (adjointPullbackCoord xL xR nuL nuR tNext x t)).hasDerivAt.comp x hξ_x
  have hψ_t : HasDerivAt (fun τ ↦ adjointPullback xL xR nuL nuR tNext Ψ x τ)
      (deriv Ψ (adjointPullbackCoord xL xR nuL nuR tNext x t) *
        (-(xR - xL) / d t * adjointVelocity xL xR nuL nuR tNext x t)) t :=
    (hΨ (adjointPullbackCoord xL xR nuL nuR tNext x t)).hasDerivAt.comp t hξ_t
  refine ⟨hψ_x.differentiableAt, hψ_t.differentiableAt, ?_⟩
  rw [hψ_t.deriv, hψ_x.deriv]
  ring

/-- Bridge to `PaperLib.NumericalAnalysis.IsLinearTransportOn` and `IsCharacteristicCurveOn`
when the local adjoint speed is constant (`nuL = nuR = c`, $t^{n+1} = 0$): backward characteristic
lines and adjoint pullback satisfy the canonical transport PDE definitions. -/
theorem isLinearTransportOn_adjointPullback_const {xL xR c : ℝ} (hdx : xR - xL ≠ 0)
    {Ψ : ℝ → ℝ} (hΨ : Differentiable ℝ Ψ) :
    NumericalAnalysis.IsLinearTransportOn (fun _ ↦ c) Set.univ
        (adjointPullback xL xR c c 0 Ψ) Ψ ∧
      NumericalAnalysis.IsCharacteristicCurveOn (fun _ ↦ c) Set.univ
        (fun x t s ↦ dynamicEdge x t c s) := by
  refine ⟨⟨fun x ↦ adjointPullback_tNext xL xR c c 0 Ψ x, fun x t _ ↦ ?_⟩,
    ⟨fun x t _ ↦ dynamicEdge_at_tNext x t c, fun x t _ s _ ↦ hasDerivAt_dynamicEdge x t c s⟩⟩
  have hdxt : dynamicEdge xR 0 c t - dynamicEdge xL 0 c t ≠ 0 := by
    simpa [dynamicEdge_def] using hdx
  have hadj := @adjointPullback_solves_pde xL xR c c 0 x t hdx hdxt Ψ hΨ
  have hvel : adjointVelocity xL xR c c 0 x t = c := by
    rw [adjointVelocity_def]
    field_simp [hdxt]
    ring
  simpa [hvel] using hadj

end DynamicAdjoint

/-! ### Scalar 1D ELDG Formulation (`\eqref{mol_2}`) and Periodic Mass Conservation -/

section ScalarELDG

/-- Physical transport flux relative to the mesh velocity: $F(u) = (a(x, t) - \alpha(x, t)) u$. -/
def scalarELDGFlux (a alpha : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (a x t - alpha x t) * u x

theorem scalarELDGFlux_def (a alpha : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x t : ℝ) :
    scalarELDGFlux a alpha u x t = (a x t - alpha x t) * u x := rfl

/-- Interface Lax–Friedrichs numerical flux $\hat{F}_{j+1/2}$ using
`NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` with local wave speed `L_face`. -/
noncomputable def scalarELDGNumFlux (aNuDiff L_face uMinus uPlus : ℝ) : ℝ :=
  NumericalAnalysis.FiniteVolume.laxFriedrichsFlux (fun w : ℝ ↦ aNuDiff * w) L_face uMinus uPlus

theorem scalarELDGNumFlux_def (aNuDiff L_face uMinus uPlus : ℝ) :
    scalarELDGNumFlux aNuDiff L_face uMinus uPlus =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux (fun w : ℝ ↦ aNuDiff * w) L_face
        uMinus uPlus :=
  rfl

/-- Semi-discrete scalar ELDG right-hand side on cell $\tilde{I}_j(t)$ (`\eqref{mol_2}`):
$-\hat{F}_{j+1/2}\psi^-_{j+1/2} + \hat{F}_{j-1/2}\psi^+_{j-1/2} +
\int_{\tilde{I}_j(t)} F(u)\psi_x\,dx$. -/
noncomputable def scalarELDGRHS {N : ℕ} (m : Mesh1D N) (nu : Fin (N + 1) → ℝ)
    {tCur tNext : ℝ} (hnc : IsNonCrossingMesh m nu tCur tNext) (t : ℝ)
    (ht : t ∈ Set.Icc tCur tNext) (a : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (fHat : Fin (N + 1) → ℝ)
    (j : Fin N) (Ψ : ℝ → ℝ) : ℝ :=
  let dynM := dynamicMesh m nu hnc t ht
  let xL := m.leftEdge j
  let xR := m.rightEdge j
  let nuL := nu j.castSucc
  let nuR := nu j.succ
  let xLt := dynM.leftEdge j
  let xRt := dynM.rightEdge j
  let ψ := adjointPullback xL xR nuL nuR tNext Ψ
  let α := adjointVelocity xL xR nuL nuR tNext
  (-fHat j.succ) * ψ xRt t + fHat j.castSucc * ψ xLt t +
    ∫ x in xLt..xRt, scalarELDGFlux a α u x t * deriv (fun y ↦ ψ y t) x

/-- Continuous Reynolds-transport weak identity deriving `\eqref{mol_2}` from
`\eqref{scalar1d}` and `\eqref{ELDGadjoint1d}` on a smooth region $[x_-(t), x_+(t)]$:
for any $t$ and smooth $u, a, \psi$, combining $(u_t + (au)_x)\psi + u(\psi_t + \alpha\psi_x) = 0$
yields the exact weak integrand divergence identity. -/
theorem scalar_reynolds_weak_identity {u_t au_x u ψ ψ_t ψ_x a α u_x a_x : ℝ}
    (hpde : u_t + au_x = 0)
    (hprod_au : au_x = a_x * u + a * u_x)
    (hadj : ψ_t + α * ψ_x = 0) :
    (u_t * ψ + u * ψ_t) + (a * u * ψ_x + (a_x * u + a * u_x) * ψ) = (a - α) * u * ψ_x := by
  linear_combination ψ * hpde - ψ * hprod_au + u * hadj

/-- Constant test function evaluation of `scalarELDGRHS`: taking $\Psi \equiv 1$ gives
$-\hat{F}_{j+1/2} + \hat{F}_{j-1/2}$. -/
theorem scalarELDGRHS_const_one {N : ℕ} (m : Mesh1D N) (nu : Fin (N + 1) → ℝ)
    {tCur tNext : ℝ} (hnc : IsNonCrossingMesh m nu tCur tNext) (t : ℝ)
    (ht : t ∈ Set.Icc tCur tNext) (a : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (fHat : Fin (N + 1) → ℝ)
    (j : Fin N) :
    scalarELDGRHS m nu hnc t ht a u fHat j (fun _ ↦ 1) =
      -(fHat j.succ - fHat j.castSucc) := by
  dsimp only [scalarELDGRHS]
  simp_rw [deriv_adjointPullback_const]
  simp only [adjointPullback_const, mul_zero, intervalIntegral.integral_zero, add_zero, mul_one]
  ring

/-- **Periodic telescoping of boundary fluxes** across $N \ge 1$ cells: if $f_N = f_0$, then
$\sum_{j=0}^{N-1} (f_{j+1} - f_j) = 0$. -/
theorem sum_fin_succ_sub_castSucc_periodic {N : ℕ} (f : Fin (N + 1) → ℝ)
    (hper : f ⟨0, Nat.succ_pos N⟩ = f ⟨N, Nat.lt_succ_self N⟩) :
    (∑ j : Fin N, (f j.succ - f j.castSucc)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hs := Fin.sum_univ_succ f
  have hc := Fin.sum_univ_castSucc f
  have h0 : (0 : Fin (N + 1)) = ⟨0, Nat.succ_pos N⟩ := rfl
  have hl : Fin.last N = ⟨N, Nat.lt_succ_self N⟩ := rfl
  rw [h0, hper, ← hl] at hs
  linarith

/-- **Scalar semi-discrete mass conservation (`\eqref{mol_2}`)**: summing `scalarELDGRHS` with
$\Psi \equiv 1$ over all periodic cells yields zero net change whenever the interface numerical flux
satisfies periodic identification $\hat{F}_{N+1/2} = \hat{F}_{1/2}$. -/
theorem sum_scalarELDGRHS_const_one {N : ℕ} (m : Mesh1D N) (nu : Fin (N + 1) → ℝ)
    {tCur tNext : ℝ} (hnc : IsNonCrossingMesh m nu tCur tNext) (t : ℝ)
    (ht : t ∈ Set.Icc tCur tNext) (a : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (fHat : Fin (N + 1) → ℝ)
    (hf_per : fHat ⟨0, Nat.succ_pos N⟩ = fHat ⟨N, Nat.lt_succ_self N⟩) :
    (∑ j : Fin N, scalarELDGRHS m nu hnc t ht a u fHat j (fun _ ↦ 1)) = 0 := by
  simp_rw [scalarELDGRHS_const_one, Finset.sum_neg_distrib, sum_fin_succ_sub_castSucc_periodic fHat
    hf_per, neg_zero]

end ScalarELDG

end Papers.arxiv_2207_13736
