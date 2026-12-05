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

public import PaperLib.Optimization.BranchFlow.Basic
public import PaperLib.Optimization.BranchFlow.TreeNetwork
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2207_04528.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Radial Distribution Network, Matrix DistFlow Form, and Branch-Flow Bridges

Tree-graph structure, matrix-vector *DistFlow* reformulation, sensitivity matrices, `(NLP)`
zero-slack characterization, and canonical `PaperLib.Optimization.BranchFlow` bridges for
`Papers.arxiv_2207_04528.RadialNetwork` (`arXiv:2207.04528v1`, `bare_conf.tex`, Sections II–III).

## Main declarations

- `Papers.arxiv_2207_04528.RadialNetwork.normSq_impedance`, `impedanceNormSq_nonneg`,
  `lt_of_mem_children`, `isAcyclic_toSimpleGraph`, `isTree_toSimpleGraph`.
- `Papers.arxiv_2207_04528.RadialNetwork.IsDistFlowSolution.l_nonneg`,
  `Papers.arxiv_2207_04528.RadialNetwork.IsDistFlowSolution.toSOCPRelaxation`,
  `Papers.arxiv_2207_04528.RadialNetwork.flat_profile_isDistFlow_and_isLinDist`.
- `Papers.arxiv_2207_04528.RadialNetwork.incidenceMatrix`, `nonRootProjection`, `adjMatrix`,
  `nonRootProjection_mul_incidenceMatrix_sub_one`, `one_sub_adjMatrix_isUpperTriangular`,
  `det_one_sub_adjMatrix`, `isUnit_one_sub_adjMatrix`, `matrixC`, `matrixR`, `matrixX`, `matrixZ2`,
  `matrixDR`, `matrixDX`, `matrixMp`, `matrixMq`, `matrixH`, `matrixC_nonneg`, `matrixDR_nonneg`,
  `matrixMp_posSemidef`, `distFlowLinear_iff_vectorForm`, `zero_slack_isNLPFeasible_iff`,
  `zero_slack_minimizes_nlp`, `isLinDistSolution_iff_vectorForm`.
- `Papers.arxiv_2207_04528.RadialNetwork.parent_acc`, `satisfiesVoltRel_iff_isDistFlowOhm`,
  `satisfiesRealPowerRel_iff_nodalNetBranchFlow`, `satisfiesReacPowerRel_iff_nodalNetBranchFlow`,
  `satisfiesCurrRel_iff_isBranchACExact`, `isSOCPRelaxationSolution_iff_branchFlow`,
  `matrixC_apply_eq_indicator`, `matrixMp_eq_linDistFlowMatrix`, `matrixMq_eq_linDistFlowMatrix`,
  `matrixMp_posDef`.

## Formalization notes

In `bare_conf.tex` line 688, $Z^2 := \mathrm{diag}\{z_{ij}^2\}$ denotes
$|z_{ij}|^2 = r_{ij}^2 + x_{ij}^2$, and $A := [0_N \;\; I_N] B - I_N$ holds directly for the
unsigned $(N+1)\times N$ incidence matrix $B$. See `Papers/arxiv_2207_04528/README.md`
(`## Formalization Notes`).
-/

namespace Papers.arxiv_2207_04528

open scoped Matrix BigOperators

public section

namespace RadialNetwork

variable {N : ℕ} (net : RadialNetwork N)

@[simp]
theorem normSq_impedance (j : Fin N) :
    Complex.normSq (net.impedance j) = net.impedanceNormSq j := by
  rw [impedance_def, impedanceNormSq_def, Complex.normSq_apply, sq, sq]

/-- Squared branch impedance magnitude `|z_{ij}|²` is nonnegative on every branch. -/
theorem impedanceNormSq_nonneg (j : Fin N) : 0 ≤ net.impedanceNormSq j := by
  rw [impedanceNormSq_def]
  positivity

/-- Every downstream child `h` of node `j` has strictly larger topological index (`j < h`). -/
theorem lt_of_mem_children {j h : Fin N} (hh : h ∈ net.children j) : j < h :=
  net.parent_lt h j (net.mem_children.mp hh)

private def rank : Option (Fin N) → ℕ
  | none => 0
  | some j => j.val + 1

private theorem rank_parent_lt (j : Fin N) : rank (net.parent j) < rank (some j) := by
  cases hp : net.parent j with
  | none => simp [rank]
  | some i =>
    have hlt := net.parent_lt j i hp
    simp only [rank]
    omega

private theorem reachable_none : ∀ u : Option (Fin N), net.toSimpleGraph.Reachable none u := by
  suffices ∀ n (u : Option (Fin N)), rank u = n → net.toSimpleGraph.Reachable none u from
    fun u ↦ this (rank u) u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro (_ | j) h
    · exact SimpleGraph.Reachable.refl none
    · exact (ih _ (h ▸ net.rank_parent_lt j) _ rfl).trans
        ((net.toSimpleGraph_adj _ _).mpr (Or.inr ⟨j, rfl, rfl⟩)).reachable

private theorem eq_parent_of_adj_rank_lt {j : Fin N} {w : Option (Fin N)}
    (hadj : net.toSimpleGraph.Adj (some j) w) (hlt : rank w < rank (some j)) :
    w = net.parent j := by
  rcases (net.toSimpleGraph_adj _ _).mp hadj with ⟨j', hj', hw⟩ | ⟨k, hk, hp⟩
  · cases hj'; exact hw
  · subst hk
    exact absurd (lt_trans hlt (hp ▸ net.rank_parent_lt k)) (lt_irrefl _)

/-- Every vertex of a nontrivial closed walk in `net.toSimpleGraph` of maximal rank cannot have
two distinct neighbors in the walk, proving acyclicity. -/
theorem isAcyclic_toSimpleGraph : net.toSimpleGraph.IsAcyclic := by
  intro v c hc
  classical
  obtain ⟨m, hm_mem, hm_max⟩ := c.support.toFinset.exists_max_image rank ⟨v, by simp⟩
  have hm_sup : m ∈ c.support := List.mem_toFinset.mp hm_mem
  set c' : net.toSimpleGraph.Walk m m := c.rotate m hm_sup
  have hc' : c'.IsCycle := hc.rotate hm_sup
  cases hc'_eq : c' with
  | nil => exact hc'.ne_nil hc'_eq
  | @cons _ w _ hadj p =>
    cases p with
    | nil => exact net.toSimpleGraph.loopless.irrefl _ hadj
    | @cons _ w₂ _ hadj₂ q =>
      set walk := SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj₂ q)
      have hc'cons : walk.IsCycle := hc'_eq ▸ hc'
      have hsup_eq : ∀ x ∈ walk.support, rank x ≤ rank m := by
        intro x hx
        have hx' : x ∈ c'.support := hc'_eq ▸ hx
        obtain ⟨n, hn⟩ := c.support_rotate m hm_sup
        have hcons : c'.support = m :: c'.support.tail := by rw [hc'_eq]; rfl
        rw [hcons, List.mem_cons] at hx'
        exact hm_max x (List.mem_toFinset.mpr (hx'.symm.elim
          (fun ht ↦ List.mem_of_mem_tail (hn ▸ List.mem_rotate.mpr ht)) fun h ↦ h ▸ hm_sup))
      cases hm_eq : m with
      | none =>
        have hw0 : rank w ≤ 0 := by simpa [hm_eq, rank] using hsup_eq w (by simp [walk])
        cases w with
        | none => exact hadj.ne hm_eq
        | some j => simp [rank] at hw0
      | some j =>
        have hnbr : ∀ x, net.toSimpleGraph.Adj (some j) x → rank x ≤ rank (some j) →
            x = net.parent j := by
          intro x hx hle
          have hlt : rank x < rank (some j) := by
            rcases lt_or_eq_of_le hle with h | h
            · exact h
            · cases x with
              | none => simp [rank] at h
              | some k =>
                have hk : k = j := Fin.ext (by simpa [rank] using h)
                exact absurd (congrArg some hk) hx.ne.symm
          exact net.eq_parent_of_adj_rank_lt hx hlt
        have hw_eq : w = net.parent j :=
          hnbr w (hm_eq ▸ hadj) (hm_eq ▸ hsup_eq w (by simp [walk]))
        set rev := walk.reverse with hrev
        have hrev_cycle : rev.IsCycle := hc'cons.reverse
        cases hrev_eq : rev with
        | nil => exact hrev_cycle.ne_nil hrev_eq
        | @cons _ u _ hadj_u r =>
          have hu_in_orig : u ∈ walk.support := List.mem_reverse.mp (by
            rw [← SimpleGraph.Walk.support_reverse walk, ← hrev, hrev_eq]; simp)
          have hu_eq : u = net.parent j :=
            hnbr u (hm_eq ▸ hadj_u) (hm_eq ▸ hsup_eq u hu_in_orig)
          have hrev_edges : rev.edges = walk.edges.reverse := SimpleGraph.Walk.edges_reverse walk
          have hhead_rev : s(m, u) ∈ (SimpleGraph.Walk.cons hadj₂ q).edges := by
            have hcons_edges : walk.edges = s(m, w) :: (SimpleGraph.Walk.cons hadj₂ q).edges := rfl
            rw [hcons_edges, List.reverse_cons, hrev_eq] at hrev_edges
            cases hrev_tail : (SimpleGraph.Walk.cons hadj₂ q).edges.reverse with
            | nil => simp [SimpleGraph.Walk.edges_cons] at hrev_tail
            | cons e es =>
              rw [hrev_tail, List.cons_append] at hrev_edges
              have he_eq : s(m, u) = e := (List.cons.inj hrev_edges).1
              exact List.mem_reverse.mp (he_eq ▸ (hrev_tail ▸ List.mem_cons_self))
          rw [show s(m, u) = s(m, w) by rw [hu_eq, hw_eq]] at hhead_rev
          exact (List.nodup_cons.mp hc'cons.edges_nodup).1 hhead_rev

/-- The undirected graph `net.toSimpleGraph` of a `RadialNetwork` is a tree. -/
theorem isTree_toSimpleGraph : net.toSimpleGraph.IsTree where
  preconnected u v := (net.reachable_none u).symm.trans (net.reachable_none v)
  isAcyclic := net.isAcyclic_toSimpleGraph

/-- Every exact *DistFlow* solution has nonnegative squared branch currents `l_j ≥ 0`. -/
theorem IsDistFlowSolution.l_nonneg {p q v P Q l : Fin N → ℝ}
    (h : net.IsDistFlowSolution p q v P Q l) (j : Fin N) : 0 ≤ l j := by
  rw [isDistFlowSolution_iff, satisfiesCurrRel_iff] at h
  obtain ⟨_, hl⟩ := h.2.2.2 j
  rw [hl]
  positivity

/-- The SOCP relaxation is an outer approximation of exact *DistFlow*: every exact *DistFlow*
solution is SOCP-feasible. -/
theorem IsDistFlowSolution.toSOCPRelaxation {p q v P Q l : Fin N → ℝ}
    (h : net.IsDistFlowSolution p q v P Q l) :
    net.IsSOCPRelaxationSolution p q v P Q l := by
  rw [isDistFlowSolution_iff, satisfiesCurrRel_iff] at h
  rw [isSOCPRelaxationSolution_iff]
  exact ⟨h.1, h.2.1, h.2.2.1, fun j ↦ ⟨(h.2.2.2 j).1, (h.2.2.2 j).2.ge⟩⟩

/-- At zero injections `p = 0, q = 0`, the flat-voltage zero-flow profile `(v₀ · 1, 0, 0, 0)`
solves both *DistFlow* and *LinDist* identically. -/
theorem flat_profile_isDistFlow_and_isLinDist :
    net.IsDistFlowSolution 0 0 (fun _ ↦ net.v0) 0 0 0 ∧
    net.IsLinDistSolution 0 0 (fun _ ↦ net.v0) 0 0 := by
  have hvolt : net.SatisfiesVoltRel (fun _ ↦ net.v0) 0 0 0 := by
    rw [satisfiesVoltRel_iff]
    intro j; cases net.parent j <;> simp
  have hreal : net.SatisfiesRealPowerRel 0 0 0 := by rw [satisfiesRealPowerRel_iff]; intro j; simp
  have hreac : net.SatisfiesReacPowerRel 0 0 0 := by rw [satisfiesReacPowerRel_iff]; intro j; simp
  rw [isDistFlowSolution_iff, satisfiesCurrRel_iff, isLinDistSolution_iff]
  exact ⟨⟨hvolt, hreal, hreac, fun _ ↦ ⟨net.v0_pos, by simp⟩⟩, ⟨hvolt, hreal, hreac⟩⟩

/-! ### Incidence Matrix and Matrix-Vector Form of DistFlow -/

/-- Unsigned `(N + 1) × N` node-branch incidence matrix `B` indexed by vertices
`Option (Fin N)` and branches `Fin N`. -/
def incidenceMatrix : Matrix (Option (Fin N)) (Fin N) ℝ :=
  Matrix.of fun u h ↦ if u = some h ∨ u = net.parent h then 1 else 0

@[simp]
theorem incidenceMatrix_apply (u : Option (Fin N)) (h : Fin N) :
    net.incidenceMatrix u h = if u = some h ∨ u = net.parent h then 1 else 0 := by rfl

/-- Entry `(u, h)` of `incidenceMatrix` equals `1` if and only if vertex `u` lies in the
undirected branch edge `s(net.parent h, some h)` of `net.toSimpleGraph`. -/
theorem incidenceMatrix_eq_one_iff_mem_edge (u : Option (Fin N)) (h : Fin N) :
    net.incidenceMatrix u h = 1 ↔ u ∈ (s(net.parent h, some h) : Sym2 (Option (Fin N))) := by
  rw [incidenceMatrix_apply, Sym2.mem_iff]
  split_ifs with hu
  · exact ⟨fun _ ↦ hu.symm, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ absurd h01 zero_ne_one, fun hmem ↦ absurd hmem.symm hu⟩

/-- The `N × (N + 1)` horizontal block matrix `[0_N  I_N]` selecting the `N` non-substation rows
`some j` and annihilating the substation row `none`. -/
def nonRootProjection (N : ℕ) : Matrix (Fin N) (Option (Fin N)) ℝ :=
  Matrix.of fun j u ↦ if u = some j then 1 else 0

@[simp]
theorem nonRootProjection_apply (j : Fin N) (u : Option (Fin N)) :
    nonRootProjection N j u = if u = some j then 1 else 0 := by rfl

/-- The `N × N` parent-child adjacency matrix `A` with `A_{j, h} = 1` iff `parent h = some j`. -/
def adjMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j h ↦ if net.parent h = some j then 1 else 0

@[simp]
theorem adjMatrix_apply (j h : Fin N) :
    net.adjMatrix j h = if net.parent h = some j then 1 else 0 := by rfl

/-- Exact block identity `[0_N  I_N] B - I_N = A` relating the `(N + 1) × N` unsigned node-branch
incidence matrix `B` to the `N × N` parent-child adjacency matrix `A`. -/
theorem nonRootProjection_mul_incidenceMatrix_sub_one :
    nonRootProjection N * net.incidenceMatrix - 1 = net.adjMatrix := by
  ext j h
  simp only [Matrix.sub_apply, Matrix.mul_apply, nonRootProjection_apply, incidenceMatrix_apply,
    Matrix.one_apply, adjMatrix_apply, Fintype.sum_option, reduceCtorEq, ↓reduceIte, zero_mul,
    zero_add]
  rw [Finset.sum_eq_single j]
  · by_cases hhj : j = h
    · subst hhj
      have hnp : net.parent j ≠ some j := fun hp ↦ absurd (net.parent_lt j j hp) (lt_irrefl j)
      simp [hnp]
    · have hne_some : (some j : Option (Fin N)) ≠ some h := fun hs ↦ hhj (Option.some.inj hs)
      by_cases hp : net.parent h = some j
      · simp [hhj, hne_some, hp]
      · have hp' : some j ≠ net.parent h := fun hs ↦ hp hs.symm
        simp [hhj, hne_some, hp, hp']
  · intro k _ hkj
    have hne : (some k : Option (Fin N)) ≠ some j := fun hs ↦ hkj (Option.some.inj hs)
    simp [hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Every entry of the parent-child adjacency matrix `A` is nonnegative. -/
theorem adjMatrix_nonneg (j h : Fin N) : 0 ≤ net.adjMatrix j h := by
  rw [adjMatrix_apply]; split_ifs <;> norm_num

/-- `I_N - A` is upper-triangular with unit diagonal entries. -/
theorem one_sub_adjMatrix_isUpperTriangular : (1 - net.adjMatrix).IsUpperTriangular := by
  intro j h hjh
  have hne : j ≠ h := ne_of_gt hjh
  have hnp : net.parent h ≠ some j := fun hp ↦
    absurd (net.parent_lt h j hp) (not_lt.mpr (le_of_lt hjh))
  simp [Matrix.sub_apply, adjMatrix_apply, hne, hnp]

private theorem one_sub_adjMatrix_diag (j : Fin N) : (1 - net.adjMatrix) j j = 1 := by
  have hnp : net.parent j ≠ some j := fun hp ↦ absurd (net.parent_lt j j hp) (lt_irrefl j)
  simp [Matrix.sub_apply, Matrix.one_apply_eq, adjMatrix_apply, hnp]

/-- `det (I_N - A) = 1`, so `I_N - A` is invertible over `ℝ`. -/
theorem det_one_sub_adjMatrix : (1 - net.adjMatrix).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular net.one_sub_adjMatrix_isUpperTriangular]
  exact Finset.prod_eq_one fun i _ ↦ net.one_sub_adjMatrix_diag i

/-- `I_N - A` is a unit in `Matrix (Fin N) (Fin N) ℝ`. -/
theorem isUnit_one_sub_adjMatrix : IsUnit (1 - net.adjMatrix) := by
  rw [Matrix.isUnit_iff_isUnit_det, net.det_one_sub_adjMatrix]
  exact isUnit_one

/-- Branch-to-node path matrix `C := (I_N - A)⁻¹`. -/
noncomputable def matrixC : Matrix (Fin N) (Fin N) ℝ := (1 - net.adjMatrix)⁻¹

theorem matrixC_def : net.matrixC = (1 - net.adjMatrix)⁻¹ := by rfl

@[simp]
theorem one_sub_adjMatrix_mul_matrixC : (1 - net.adjMatrix) * net.matrixC = 1 := by
  rw [matrixC_def]
  exact Matrix.mul_nonsing_inv _ (by rw [net.det_one_sub_adjMatrix]; exact isUnit_one)

@[simp]
theorem matrixC_mul_one_sub_adjMatrix : net.matrixC * (1 - net.adjMatrix) = 1 := by
  rw [matrixC_def]
  exact Matrix.nonsing_inv_mul _ (by rw [net.det_one_sub_adjMatrix]; exact isUnit_one)

/-- Diagonal resistance matrix `R := diag(r)`. -/
def matrixR : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal net.r

/-- Diagonal reactance matrix `X := diag(x)`. -/
def matrixX : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal net.x

/-- Diagonal squared-impedance-magnitude matrix `Z² := diag(|z|²)`. -/
def matrixZ2 : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal net.impedanceNormSq

/-- Active loss sensitivity matrix `D_R := C A R`. -/
noncomputable def matrixDR : Matrix (Fin N) (Fin N) ℝ := net.matrixC * net.adjMatrix * net.matrixR

/-- Reactive loss sensitivity matrix `D_X := C A X`. -/
noncomputable def matrixDX : Matrix (Fin N) (Fin N) ℝ := net.matrixC * net.adjMatrix * net.matrixX

/-- Active power voltage sensitivity matrix `M_p := 2 Cᵀ R C`. -/
noncomputable def matrixMp : Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ) • (net.matrixCᵀ * net.matrixR * net.matrixC)

/-- Reactive power voltage sensitivity matrix `M_q := 2 Cᵀ X C`. -/
noncomputable def matrixMq : Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ) • (net.matrixCᵀ * net.matrixX * net.matrixC)

/-- Squared-current voltage sensitivity matrix `H := Cᵀ (2 (R D_R + X D_X) + Z²)`. -/
noncomputable def matrixH : Matrix (Fin N) (Fin N) ℝ :=
  net.matrixCᵀ *
    ((2 : ℝ) • (net.matrixR * net.matrixDR + net.matrixX * net.matrixDX) + net.matrixZ2)

theorem matrixR_def : net.matrixR = Matrix.diagonal net.r := by rfl
theorem matrixX_def : net.matrixX = Matrix.diagonal net.x := by rfl
theorem matrixZ2_def : net.matrixZ2 = Matrix.diagonal net.impedanceNormSq := by rfl
theorem matrixDR_def : net.matrixDR = net.matrixC * net.adjMatrix * net.matrixR := by rfl
theorem matrixDX_def : net.matrixDX = net.matrixC * net.adjMatrix * net.matrixX := by rfl
theorem matrixMp_def : net.matrixMp = (2 : ℝ) • (net.matrixCᵀ * net.matrixR * net.matrixC) := by rfl
theorem matrixMq_def : net.matrixMq = (2 : ℝ) • (net.matrixCᵀ * net.matrixX * net.matrixC) := by rfl
theorem matrixH_def :
    net.matrixH = net.matrixCᵀ *
      ((2 : ℝ) • (net.matrixR * net.matrixDR + net.matrixX * net.matrixDX) + net.matrixZ2) := by
  rfl

private theorem adjMatrix_mulVec (u : Fin N → ℝ) (j : Fin N) :
    (net.adjMatrix *ᵥ u) j = ∑ h ∈ net.children j, u h := by
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, ← net.mem_children, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

private theorem adjMatrix_transpose_mulVec (v : Fin N → ℝ) (j : Fin N) :
    (net.adjMatrixᵀ *ᵥ v) j =
      match net.parent j with
      | none => 0
      | some i => v i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, adjMatrix_apply]
  cases hp : net.parent j with
  | none => simp
  | some i =>
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : some i ≠ some k := fun h ↦ hki (Option.some.inj h).symm
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem powerRel_iff_vectorForm (w f F l : Fin N → ℝ) :
    (∀ j : Fin N, F j = f j + ∑ h ∈ net.children j, (F h - w h * l h)) ↔
      F = net.matrixC *ᵥ f - (net.matrixC * net.adjMatrix * Matrix.diagonal w) *ᵥ l := by
  have hlin : (∀ j : Fin N, F j = f j + ∑ h ∈ net.children j, (F h - w h * l h)) ↔
      (1 - net.adjMatrix) *ᵥ F = f - (net.adjMatrix * Matrix.diagonal w) *ᵥ l := by
    have hsub : ∀ j, ((1 - net.adjMatrix) *ᵥ F) j = F j - ∑ h ∈ net.children j, F h := fun j ↦ by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, adjMatrix_mulVec]
    have hdiag : ∀ j, ((net.adjMatrix * Matrix.diagonal w) *ᵥ l) j =
        ∑ h ∈ net.children j, w h * l h := fun j ↦ by
      simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, adjMatrix_mulVec]
    constructor
    · intro h; ext j; have hj := h j
      rw [Finset.sum_sub_distrib] at hj
      rw [Pi.sub_apply, hsub, hdiag]; linarith
    · intro h j; have hj := congrFun h j
      rw [Pi.sub_apply, hsub, hdiag] at hj
      rw [Finset.sum_sub_distrib]; linarith
  rw [hlin]
  constructor
  · intro h
    have hmul := congrArg (net.matrixC *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, matrixC_mul_one_sub_adjMatrix, Matrix.one_mulVec,
      Matrix.mulVec_sub] at hmul
    rw [hmul, Matrix.mul_assoc]
  · intro h
    rw [h, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, one_sub_adjMatrix_mul_matrixC, Matrix.one_mul, Matrix.one_mulVec]

/-- Exact equivalence between branchwise active power balance and the vector form
`P = C p - D_R l`. -/
theorem satisfiesRealPowerRel_iff_vectorForm (p P l : Fin N → ℝ) :
    net.SatisfiesRealPowerRel p P l ↔ P = net.matrixC *ᵥ p - net.matrixDR *ᵥ l := by
  rw [satisfiesRealPowerRel_iff, matrixDR_def, matrixR_def]
  exact net.powerRel_iff_vectorForm net.r p P l

/-- Exact equivalence between branchwise reactive power balance and the vector form
`Q = C q - D_X l`. -/
theorem satisfiesReacPowerRel_iff_vectorForm (q Q l : Fin N → ℝ) :
    net.SatisfiesReacPowerRel q Q l ↔ Q = net.matrixC *ᵥ q - net.matrixDX *ᵥ l := by
  rw [satisfiesReacPowerRel_iff, matrixDX_def, matrixX_def]
  exact net.powerRel_iff_vectorForm net.x q Q l

/-- Exact equivalence between the branchwise voltage drop relation and the transposed linear
system `(I_N - Aᵀ)(v - v₀ 1) = 2 R P + 2 X Q - Z² l`. -/
theorem satisfiesVoltRel_iff_linear (v P Q l : Fin N → ℝ) :
    net.SatisfiesVoltRel v P Q l ↔
      (1 - net.adjMatrixᵀ) *ᵥ (v - fun _ ↦ net.v0) =
        (2 : ℝ) • (net.matrixR *ᵥ P) + (2 : ℝ) • (net.matrixX *ᵥ Q) - net.matrixZ2 *ᵥ l := by
  rw [satisfiesVoltRel_iff, matrixR_def, matrixX_def, matrixZ2_def]
  constructor
  · intro h; ext j; have hj := h j
    simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, adjMatrix_transpose_mulVec, Matrix.mulVec_diagonal]
    cases hp : net.parent j <;> simp only [hp, nodeVoltage_none,
      nodeVoltage_some] at hj <;> linarith
  · intro h j; have hj := congrFun h j
    simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, adjMatrix_transpose_mulVec, Matrix.mulVec_diagonal] at hj
    cases hp : net.parent j <;> simp only [hp] at hj <;>
      simp only [nodeVoltage_none, nodeVoltage_some] <;> linarith

/-- Full equivalence between the branchwise *DistFlow* linear equations and their matrix-vector
form `v = v₀ 1 + M_p p + M_q q - H l`, `P = C p - D_R l`, `Q = C q - D_X l`. -/
theorem distFlowLinear_iff_vectorForm (p q v P Q l : Fin N → ℝ) :
    (net.SatisfiesVoltRel v P Q l ∧
      net.SatisfiesRealPowerRel p P l ∧
      net.SatisfiesReacPowerRel q Q l) ↔
    (v = (fun _ ↦ net.v0) + net.matrixMp *ᵥ p + net.matrixMq *ᵥ q - net.matrixH *ᵥ l ∧
      P = net.matrixC *ᵥ p - net.matrixDR *ᵥ l ∧
      Q = net.matrixC *ᵥ q - net.matrixDX *ᵥ l) := by
  have hCT1 : net.matrixCᵀ * (1 - net.adjMatrixᵀ) = 1 := by
    have h := congrArg Matrix.transpose net.one_sub_adjMatrix_mul_matrixC
    rwa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one] at h
  have h1CT : (1 - net.adjMatrixᵀ) * net.matrixCᵀ = 1 := by
    have h := congrArg Matrix.transpose net.matrixC_mul_one_sub_adjMatrix
    rwa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one] at h
  rw [net.satisfiesRealPowerRel_iff_vectorForm, net.satisfiesReacPowerRel_iff_vectorForm,
    net.satisfiesVoltRel_iff_linear]
  constructor
  · rintro ⟨hv, hP, hQ⟩
    refine ⟨?_, hP, hQ⟩
    have hv' := congrArg (net.matrixCᵀ *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, hCT1, Matrix.one_mulVec, hP, hQ] at hv'
    ext j; have hj := congrFun hv' j
    simp only [Pi.sub_apply, Pi.add_apply, matrixMp_def, matrixMq_def, matrixH_def,
      Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.smul_mulVec,
      Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc] at hj ⊢
    linarith
  · rintro ⟨hv, hP, hQ⟩
    refine ⟨?_, hP, hQ⟩
    have hdiff : v - (fun _ ↦ net.v0) =
        net.matrixMp *ᵥ p + net.matrixMq *ᵥ q - net.matrixH *ᵥ l := by
      ext j; have hj := congrFun hv j; simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢; linarith
    have hMp : (1 - net.adjMatrixᵀ) * net.matrixMp = (2 : ℝ) • (net.matrixR * net.matrixC) := by
      rw [matrixMp_def, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1CT,
        Matrix.one_mul]
    have hMq : (1 - net.adjMatrixᵀ) * net.matrixMq = (2 : ℝ) • (net.matrixX * net.matrixC) := by
      rw [matrixMq_def, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1CT,
        Matrix.one_mul]
    have hH : (1 - net.adjMatrixᵀ) * net.matrixH =
        (2 : ℝ) • (net.matrixR * net.matrixDR + net.matrixX * net.matrixDX) + net.matrixZ2 := by
      rw [matrixH_def, ← Matrix.mul_assoc, h1CT, Matrix.one_mul]
    rw [hdiff, hP, hQ]
    ext j
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, hMp, hMq, hH,
      Matrix.smul_mulVec, Matrix.add_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- Entrywise nonnegativity of `C = (I_N - A)⁻¹`. -/
theorem matrixC_nonneg : ∀ j k : Fin N, 0 ≤ net.matrixC j k := by
  have hCA : net.matrixC = 1 + net.adjMatrix * net.matrixC :=
    eq_add_of_sub_eq (by simpa [Matrix.sub_mul] using net.one_sub_adjMatrix_mul_matrixC)
  suffices ∀ d (j : Fin N), N - j.val ≤ d → ∀ k : Fin N, 0 ≤ net.matrixC j k from
    fun j ↦ this (N - j.val) j le_rfl
  intro d
  induction d with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj k
    rw [show net.matrixC j k = (1 : Matrix (Fin N) (Fin N) ℝ) j k +
        ∑ h : Fin N, net.adjMatrix j h * net.matrixC h k from
      by simpa [Matrix.add_apply, Matrix.mul_apply] using congrFun (congrFun hCA j) k]
    refine add_nonneg (by rw [Matrix.one_apply]; split_ifs <;> norm_num)
      (Finset.sum_nonneg fun h _ ↦ ?_)
    by_cases hp : net.parent h = some j
    · exact mul_nonneg (net.adjMatrix_nonneg j h) (ih h (by have := net.parent_lt h j hp; omega) k)
    · simp [adjMatrix_apply, hp]

/-- Entrywise nonnegativity of `D_R = C A R` (since `C ≥ 0`, `A ≥ 0`, and `r ≥ 0`). -/
theorem matrixDR_nonneg (j k : Fin N) : 0 ≤ net.matrixDR j k := by
  rw [matrixDR_def, matrixR_def, Matrix.mul_apply]
  refine Finset.sum_nonneg fun h _ ↦ ?_
  by_cases hhk : h = k
  · subst hhk
    simp only [Matrix.diagonal_apply_eq]
    refine mul_nonneg ?_ (net.r_nonneg h)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (net.matrixC_nonneg j i) (net.adjMatrix_nonneg i h)
  · simp [Matrix.diagonal_apply_ne _ hhk]

/-- `M_p = 2 Cᵀ R C` is symmetric and positive semidefinite (since `r ≥ 0`). -/
theorem matrixMp_posSemidef : Matrix.PosSemidef net.matrixMp := by
  rw [matrixMp_def, matrixR_def]
  have hR : (Matrix.diagonal net.r).PosSemidef := Matrix.PosSemidef.diagonal net.r_nonneg
  have hCRC : (net.matrixCᵀ * Matrix.diagonal net.r * net.matrixC).PosSemidef := by
    have := hR.conjTranspose_mul_mul_same net.matrixC
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this
  exact hCRC.smul (by norm_num : (0 : ℝ) ≤ 2)

/-- Nonnegativity of `slackObjective s` whenever `s ≥ 0` entrywise. -/
theorem slackObjective_nonneg {s : Fin N → ℝ} (hs : ∀ i, 0 ≤ s i) : 0 ≤ slackObjective s := by
  rw [slackObjective_def]
  exact Finset.sum_nonneg fun i _ ↦ hs i

/-- For `s ≥ 0`, the total slack objective vanishes if and only if every nodal slack vanishes
(`s_i = 0 ∀ i`). -/
theorem slackObjective_eq_zero_iff {s : Fin N → ℝ} (hs : ∀ i, 0 ≤ s i) :
    slackObjective s = 0 ↔ s = 0 := by
  rw [slackObjective_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hs i)]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ by simp [h]⟩

/-- Zero-slack feasibility characterizes exact network admissibility of the full upper
flexibility `p_g⁺` without curtailment. -/
theorem zero_slack_isNLPFeasible_iff (lim : NetworkLimits N) (pgMax pLoad q v P Q l : Fin N → ℝ) :
    net.IsNLPFeasible lim pgMax pLoad q 0 v P Q l ↔
      net.IsDistFlowSolution (pgMax - pLoad) q v P Q l ∧
      (∀ i : Fin N, lim.vMin i ≤ v i ∧ v i ≤ lim.vMax i) ∧
      (∀ j : Fin N, lim.lMin j ≤ l j ∧ l j ≤ lim.lMax j) := by
  simp only [isNLPFeasible_iff, sub_zero, Pi.zero_apply, le_refl, implies_true, and_true]

/-- Any zero-slack feasible point achieves the global minimum value `0` of `slackObjective` over
all feasible tuples. -/
theorem zero_slack_minimizes_nlp (lim : NetworkLimits N) (pgMax pLoad q : Fin N → ℝ)
    {s v P Q l : Fin N → ℝ} (hfeas : net.IsNLPFeasible lim pgMax pLoad q s v P Q l) :
    slackObjective (0 : Fin N → ℝ) ≤ slackObjective s := by
  rw [isNLPFeasible_iff] at hfeas
  rw [show slackObjective (0 : Fin N → ℝ) = 0 by rw [slackObjective_def]; simp]
  exact slackObjective_nonneg hfeas.2.2.2

/-! ### Canonical `PaperLib.Optimization.BranchFlow` Bridges -/

/-- Well-foundedness of the child-to-parent relation on `Fin N` via topological index ordering. -/
theorem parent_acc : ∀ j : Fin N, Acc (fun i k ↦ net.parent k = some i) j := by
  suffices ∀ n (j : Fin N), j.val = n → Acc (fun i k ↦ net.parent k = some i) j from
    fun j ↦ this j.val j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih => exact fun j h ↦ Acc.intro j fun i hi ↦ ih i.val (h ▸ net.parent_lt j i hi) i rfl

/-- Bridge between `net.SatisfiesVoltRel` and `Optimization.IsDistFlowOhm` oriented from child
`some j` to parent `net.parent j`. -/
theorem satisfiesVoltRel_iff_isDistFlowOhm (v P Q l : Fin N → ℝ) :
    net.SatisfiesVoltRel v P Q l ↔
      Optimization.IsDistFlowOhm some net.parent net.r net.x P Q (net.nodeVoltage v) l := by
  rw [satisfiesVoltRel_iff, Optimization.isDistFlowOhm_iff]
  refine forall_congr' fun j ↦ ?_
  rw [nodeVoltage_some, impedanceNormSq_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma nodalNetBranchFlow_some_eq (w F l : Fin N → ℝ) (j : Fin N) :
    Optimization.nodalNetBranchFlow some net.parent w F l (some j) =
      (∑ h ∈ net.children j, (F h - w h * l h)) - F j := by
  rw [Optimization.nodalNetBranchFlow_apply, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext e; simp [mem_children, eq_comm]) fun _ _ ↦ rfl
  · simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Bridge between `net.SatisfiesRealPowerRel` and `Optimization.nodalNetBranchFlow` at non-slack
buses `some j`. -/
theorem satisfiesRealPowerRel_iff_nodalNetBranchFlow (p P l : Fin N → ℝ) :
    net.SatisfiesRealPowerRel p P l ↔
      ∀ j : Fin N, Optimization.nodalNetBranchFlow some net.parent net.r P l (some j) = -p j := by
  rw [satisfiesRealPowerRel_iff]
  refine forall_congr' fun j ↦ ?_
  rw [net.nodalNetBranchFlow_some_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Bridge between `net.SatisfiesReacPowerRel` and `Optimization.nodalNetBranchFlow` at non-slack
buses `some j`. -/
theorem satisfiesReacPowerRel_iff_nodalNetBranchFlow (q Q l : Fin N → ℝ) :
    net.SatisfiesReacPowerRel q Q l ↔
      ∀ j : Fin N, Optimization.nodalNetBranchFlow some net.parent net.x Q l (some j) = -q j := by
  rw [satisfiesReacPowerRel_iff]
  refine forall_congr' fun j ↦ ?_
  rw [net.nodalNetBranchFlow_some_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Bridge between `SatisfiesCurrRel` and `Optimization.IsBranchACExact` under the reversed
branch orientation `(fromNode := some, toNode := net.parent)` matching `IsDistFlowOhm`. -/
theorem satisfiesCurrRel_iff_isBranchACExact (v P Q l : Fin N → ℝ) :
    SatisfiesCurrRel v P Q l ↔
      (∀ j : Fin N, 0 < v j) ∧ Optimization.IsBranchACExact some P Q (net.nodeVoltage v) l := by
  rw [satisfiesCurrRel_iff, Optimization.isBranchACExact_iff]
  refine ⟨fun h ↦ ⟨fun j ↦ (h j).1, ⟨?_, fun e ↦ ?_⟩⟩, fun ⟨hv, _, hb⟩ j ↦ ?_⟩
  · rintro (_ | j)
    · rw [nodeVoltage_none]; exact net.v0_pos.le
    · rw [nodeVoltage_some]; exact (h j).1.le
  · rw [nodeVoltage_some, (h e).2]
    exact ⟨div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (h e).1.le,
      (mul_div_cancel₀ _ (h e).1.ne').symm⟩
  · have hbj := hb j; rw [nodeVoltage_some] at hbj
    exact ⟨hv j, by rw [hbj.2, mul_div_cancel_left₀ _ (hv j).ne']⟩

/-- Bridge between `net.IsSOCPRelaxationSolution` and the canonical `BranchFlow` SOCP system. -/
theorem isSOCPRelaxationSolution_iff_branchFlow (p q v P Q l : Fin N → ℝ) :
    net.IsSOCPRelaxationSolution p q v P Q l ↔
      Optimization.IsDistFlowOhm some net.parent net.r net.x P Q (net.nodeVoltage v) l ∧
      (∀ j : Fin N, Optimization.nodalNetBranchFlow some net.parent net.r P l (some j) = -p j) ∧
      (∀ j : Fin N, Optimization.nodalNetBranchFlow some net.parent net.x Q l (some j) = -q j) ∧
      (∀ j : Fin N, 0 < v j) ∧
      Optimization.IsBranchSOCPRelaxed some P Q (net.nodeVoltage v) l := by
  rw [isSOCPRelaxationSolution_iff, net.satisfiesVoltRel_iff_isDistFlowOhm,
    net.satisfiesRealPowerRel_iff_nodalNetBranchFlow,
    net.satisfiesReacPowerRel_iff_nodalNetBranchFlow, Optimization.isBranchSOCPRelaxed_iff]
  have hsoc_iff : (∀ j : Fin N, 0 < v j ∧ ((P j) ^ 2 + (Q j) ^ 2) / v j ≤ l j) ↔
      (∀ j : Fin N, 0 < v j) ∧ (∀ u : Option (Fin N), 0 ≤ net.nodeVoltage v u) ∧
        ∀ e : Fin N, 0 ≤ l e ∧ (P e) ^ 2 + (Q e) ^ 2 ≤ net.nodeVoltage v (some e) * l e := by
    refine ⟨fun h ↦ ⟨fun j ↦ (h j).1, ?_, fun e ↦ ?_⟩, fun ⟨hv, _, hb⟩ j ↦ ?_⟩
    · rintro (_ | j)
      · rw [nodeVoltage_none]; exact net.v0_pos.le
      · rw [nodeVoltage_some]; exact (h j).1.le
    · rw [nodeVoltage_some]
      exact ⟨(div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (h e).1.le).trans (h e).2,
        (div_le_iff₀' (h e).1).mp (h e).2⟩
    · have hbj := hb j; rw [nodeVoltage_some] at hbj
      exact ⟨hv j, (div_le_iff₀' (hv j)).mpr hbj.2⟩
  refine ⟨fun ⟨hv, hp, hq, hc⟩ ↦ ?_, fun ⟨hv, hp, hq, hpos, hu, hb⟩ ↦ ?_⟩
  · obtain ⟨hpos, hu, hb⟩ := hsoc_iff.mp hc; exact ⟨hv, hp, hq, hpos, hu, hb⟩
  · exact ⟨hv, hp, hq, hsoc_iff.mpr ⟨hpos, hu, hb⟩⟩

private lemma treeAncestors_comparable {B : Type*} [DecidableEq B] {parent : B → Option B}
    {hacc : ∀ j : B, Acc (fun i k ↦ parent k = some i) j} {i j u : B}
    (hiu : i ∈ Optimization.treeAncestors parent hacc u)
    (hju : j ∈ Optimization.treeAncestors parent hacc u) :
    i ∈ Optimization.treeAncestors parent hacc j ∨
      j ∈ Optimization.treeAncestors parent hacc i := by
  induction u using (⟨hacc⟩ : WellFounded _).induction with
  | h u ih =>
    by_cases hiu_eq : i = u
    · subst hiu_eq; exact Or.inr hju
    · by_cases hju_eq : j = u
      · subst hju_eq; exact Or.inl hiu
      · cases hu : parent u with
        | none =>
          rw [Optimization.treeAncestors_eq_of_parent_none hacc hu, Finset.mem_singleton] at hiu
          exact absurd hiu hiu_eq
        | some p =>
          rw [Optimization.treeAncestors_eq_of_parent_some hacc hu, Finset.mem_insert] at hiu hju
          exact ih p hu (hiu.resolve_left hiu_eq) (hju.resolve_left hju_eq)

/-- Entrywise characterization of `C = (I_N - A)⁻¹` as the downstream subtree indicator of
`Optimization.treeDescendants`. -/
theorem matrixC_apply_eq_indicator (j k : Fin N) :
    net.matrixC j k =
      if k ∈ Optimization.treeDescendants net.parent net.parent_acc j then 1 else 0 := by
  let C0 : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b ↦
    if b ∈ Optimization.treeDescendants net.parent net.parent_acc a then 1 else 0
  have hmul : (1 - net.adjMatrix) * C0 = 1 := by
    ext a b
    have hdesc := Optimization.treeDescendants_eq_insert_biUnion net.parent net.parent_acc a
    have hdisj : ∀ x y : Fin N, net.parent x = some a → net.parent y = some a →
        x ∈ Optimization.treeAncestors net.parent net.parent_acc y → x = y := by
      intro x y hx hy hxy
      by_contra hne
      rw [Optimization.treeAncestors_eq_of_parent_some net.parent_acc hy,
        Finset.mem_insert] at hxy
      have heq := Optimization.treeAncestors_antisymm (hxy.resolve_left hne)
        (Optimization.parent_mem_treeAncestors net.parent_acc hx)
      exact lt_irrefl _ (heq ▸ net.parent_lt _ _ hx)
    have hsum : (∑ x : Fin N, if net.parent x = some a then
        if b ∈ Optimization.treeDescendants net.parent net.parent_acc x then (1 : ℝ) else 0
        else 0) =
        if a = b then 0 else
          if b ∈ Optimization.treeDescendants net.parent net.parent_acc a then 1 else 0 := by
      rw [← Finset.sum_filter]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hmem ↦ ?_
        rw [Optimization.mem_treeDescendants_iff] at hmem
        have hx' := (Finset.mem_filter.mp hx).2
        have heq := Optimization.treeAncestors_antisymm hmem
          (Optimization.parent_mem_treeAncestors net.parent_acc hx')
        exact False.elim (lt_irrefl _ (heq ▸ net.parent_lt _ _ hx'))
      · by_cases hex : ∃ h ∈ Finset.univ.filter (fun x ↦ net.parent x = some a),
            b ∈ Optimization.treeDescendants net.parent net.parent_acc h
        · obtain ⟨h, hh, hbh⟩ := hex
          have hba : b ∈ Optimization.treeDescendants net.parent net.parent_acc a := by
            rw [hdesc]; exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨h, hh, hbh⟩)
          simp only [hab, ↓reduceIte, hba]
          refine (Finset.sum_eq_single h
            (fun x hx hxh ↦ ite_eq_right_iff.mpr fun hbx ↦ False.elim (hxh ?_))
            (fun hh' ↦ absurd hh hh')).trans (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hbh))
          rw [Optimization.mem_treeDescendants_iff] at hbx hbh
          rcases treeAncestors_comparable hbx hbh with h1 | h2
          · exact hdisj x h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hh).2 h1
          · exact (hdisj h x (Finset.mem_filter.mp hh).2 (Finset.mem_filter.mp hx).2 h2).symm
        · have hba : b ∉ Optimization.treeDescendants net.parent net.parent_acc a := by
            rw [hdesc, Finset.mem_insert, Finset.mem_biUnion]
            rintro (rfl | ⟨h, hh, hbh⟩) <;> [exact hab rfl; exact hex ⟨h, hh, hbh⟩]
          simp only [hab, ↓reduceIte, hba]
          exact Finset.sum_eq_zero fun x hx ↦
            ite_eq_right_iff.mpr fun hbx ↦ False.elim (hex ⟨x, hx, hbx⟩)
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, adjMatrix_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, C0, Matrix.of_apply, hsum]
    by_cases hab : a = b
    · subst hab; simp only [Optimization.self_mem_treeDescendants, ↓reduceIte, sub_zero]
    · by_cases hba : b ∈ Optimization.treeDescendants net.parent net.parent_acc a <;>
        simp [hab, hba]
  have hC : net.matrixC = C0 := by
    rw [← Matrix.mul_one net.matrixC, ← hmul, ← Matrix.mul_assoc,
      net.matrixC_mul_one_sub_adjMatrix, Matrix.one_mul]
  simpa [C0] using congrFun (congrFun hC j) k

private lemma two_smul_matrixC_transpose_mul_diagonal_mul_matrixC (w : Fin N → ℝ) :
    (2 : ℝ) • (net.matrixCᵀ * Matrix.diagonal w * net.matrixC) =
      Optimization.linDistFlowMatrix net.parent net.parent_acc w := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Optimization.linDistFlowMatrix_apply, Matrix.mul_apply]
  congr 1
  have hterm : ∀ k : Fin N,
      (net.matrixCᵀ * Matrix.diagonal w) i k * net.matrixC k j =
        if k ∈ Optimization.treeAncestors net.parent net.parent_acc i ∩
            Optimization.treeAncestors net.parent net.parent_acc j then
          w k
        else 0 := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single k
      (fun m _ hmk ↦ by simp [Matrix.diagonal_apply_ne _ hmk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [Matrix.transpose_apply, Matrix.diagonal_apply_eq,
      net.matrixC_apply_eq_indicator k i, net.matrixC_apply_eq_indicator k j,
      Optimization.mem_treeDescendants_iff, Finset.mem_inter]
    by_cases hi : k ∈ Optimization.treeAncestors net.parent net.parent_acc i <;>
      by_cases hj : k ∈ Optimization.treeAncestors net.parent net.parent_acc j <;>
      simp [hi, hj]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

/-- Bridge identifying `net.matrixMp = 2 Cᵀ R C` with `Optimization.linDistFlowMatrix` for `net.r`.
-/
theorem matrixMp_eq_linDistFlowMatrix :
    net.matrixMp = Optimization.linDistFlowMatrix net.parent net.parent_acc net.r := by
  rw [matrixMp_def, matrixR_def]
  exact net.two_smul_matrixC_transpose_mul_diagonal_mul_matrixC net.r

/-- Bridge identifying `net.matrixMq = 2 Cᵀ X C` with `Optimization.linDistFlowMatrix` for `net.x`.
-/
theorem matrixMq_eq_linDistFlowMatrix :
    net.matrixMq = Optimization.linDistFlowMatrix net.parent net.parent_acc net.x := by
  rw [matrixMq_def, matrixX_def]
  exact net.two_smul_matrixC_transpose_mul_diagonal_mul_matrixC net.x

/-- Full equivalence between the branchwise *LinDist* linear approximation (`l = 0`) and its
matrix-vector form `v = v₀ 1 + M_p p + M_q q`, `P = C p`, `Q = C q`. -/
theorem isLinDistSolution_iff_vectorForm (p q v P Q : Fin N → ℝ) :
    net.IsLinDistSolution p q v P Q ↔
      v = (fun _ ↦ net.v0) + net.matrixMp *ᵥ p + net.matrixMq *ᵥ q ∧
      P = net.matrixC *ᵥ p ∧ Q = net.matrixC *ᵥ q := by
  rw [isLinDistSolution_iff, net.distFlowLinear_iff_vectorForm p q v P Q 0]
  simp

/-- `M_p = 2 Cᵀ R C` is symmetric and positive definite whenever all branch resistances are
strictly positive (`0 < r_j`). -/
theorem matrixMp_posDef (hr : ∀ j : Fin N, 0 < net.r j) : Matrix.PosDef net.matrixMp := by
  rw [net.matrixMp_eq_linDistFlowMatrix]
  exact Optimization.posDef_linDistFlowMatrix net.parent net.parent_acc hr

end RadialNetwork

end

end Papers.arxiv_2207_04528
