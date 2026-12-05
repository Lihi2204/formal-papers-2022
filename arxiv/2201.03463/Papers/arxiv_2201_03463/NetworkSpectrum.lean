module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463, https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Conductance Networks with Reservoirs, Laplace Spectrum, and Survival Statistics

Geometric and spectral foundations of continuous-time exclusion processes with reservoirs from
Sections 1.1–1.2 and 3 of Justin Salez, *Universality of cutoff for exclusion with reservoirs*
(`arXiv:2201.03463`, `draft.tex`):

1. **Conductance networks with reservoirs**: `ReservoirNetwork`, `IsLoopless`, `Adj`,
   `IsConnected`, `HasNonemptyBoundary`, `[Nontrivial V]` witnesses, and induced networks
   (`inducedReservoirNetwork`).
2. **Laplace matrix `Δ`, positive-definiteness of `-Δ`, and Perron ground state `(λ, ψ)`**:
   `laplaceMatrix` (erasing self-loops on the diagonal so `(Δ u)_i = -κ_i u_i + ∑_j c_{ij}(u_j-u_i)`
   holds unconditionally), `rawLaplaceMatrix` (literal full sum, equal under `IsLoopless`),
   symmetry/Hermitian/Metzler/Z-matrix/PosSemidef/Taussky `PosDef`, `spectralParam` (`λ`), unit
   positive `perronVec` (`ψ`) with same-sign uniqueness, and `quasiStationaryDist` (`ψ̄`) with
   balance bounds `1 ≤ ⟨ψ, 1⟩² = ‖ψ̄‖⁻² ≤ |V|`.
3. **Single-walker survival statistics `z(t)` and `‖z(t)‖²`**: `survivalVec`, nonnegativity, linear
   ODE and uniqueness, `survivalNormSq`, Parseval expansion, monotonicity on `[0, ∞)`, two-sided
   Perron/spectral bounds, and the half-time identity `⟨z(t), 1⟩ = ‖z(t/2)‖²`.

## Main declarations

- `ReservoirNetwork`, `ReservoirNetwork.IsLoopless`, `ReservoirNetwork.Adj`,
  `ReservoirNetwork.IsConnected`, `ReservoirNetwork.HasNonemptyBoundary`,
  `inducedReservoirNetwork`.
- `ReservoirNetwork.laplaceMatrix`, `ReservoirNetwork.rawLaplaceMatrix`,
  `ReservoirNetwork.IsLoopless.laplaceMatrix_eq_rawLaplaceMatrix`,
  `ReservoirNetwork.laplaceMatrix_mulVec_apply`, `ReservoirNetwork.posDef_neg_laplaceMatrix`.
- `ReservoirNetwork.spectralParam`, `ReservoirNetwork.spectralParam_pos`,
  `ReservoirNetwork.perronVec`, `ReservoirNetwork.perronVec_pos`,
  `ReservoirNetwork.neg_laplaceMatrix_mulVec_perronVec`,
  `ReservoirNetwork.eq_spectralParam_and_exists_smul_of_neg_laplaceMatrix_mulVec`,
  `ReservoirNetwork.eq_perronVec_of_neg_laplaceMatrix_mulVec`,
  `ReservoirNetwork.quasiStationaryDist`, `ReservoirNetwork.isProbDist_quasiStationaryDist`.
- `ReservoirNetwork.survivalVec`, `ReservoirNetwork.hasDerivAt_survivalVec`,
  `ReservoirNetwork.eq_survivalVec_of_hasDerivAt`, `ReservoirNetwork.survivalNormSq`,
  `ReservoirNetwork.survivalNormSq_eq_sum_eigenvalues`,
  `ReservoirNetwork.antitoneOn_survivalNormSq`,
  `ReservoirNetwork.perron_mul_exp_le_survivalNormSq`,
  `ReservoirNetwork.survivalNormSq_le_card_mul_exp`, `ReservoirNetwork.survivalVec_dotProduct_one`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463`):
  - Section 1.1 (`lines 164–176`): `ReservoirNetwork`, `IsLoopless`, `Adj`,
    `IsConnected`, `HasNonemptyBoundary`, `inducedReservoirNetwork`.
  - Section 1.2 (`lines 223–272`, `\label{death}`, `\label{zz:key}`): `laplaceMatrix`,
    `rawLaplaceMatrix`, `posDef_neg_laplaceMatrix`, `spectralParam`, `perronVec`, `survivalVec`,
    `hasDerivAt_survivalVec`, `eq_survivalVec_of_hasDerivAt`, `survivalNormSq`,
    `survivalNormSq_eq_sum_eigenvalues`.
  - Sections 1.2 & 3.3 (`lines 313–321, 653, 732, 753, 757`, `\label{re:use}`, `\label{reuse}`):
    `laplaceMatrix_mulVec_apply`, `eq_spectralParam_and_exists_smul_of_neg_laplaceMatrix_mulVec`,
    `eq_perronVec_of_neg_laplaceMatrix_mulVec`, `quasiStationaryDist`,
    `isProbDist_quasiStationaryDist`, `one_le_sq_perronVec_dotProduct_one`,
    `sq_perronVec_dotProduct_one_le_card`, `sq_perronVec_dotProduct_one_eq_inv`,
    `perron_mul_exp_le_survivalNormSq`, `survivalNormSq_le_card_mul_exp`,
    `survivalVec_dotProduct_one`.

-/

@[expose] public section

namespace Papers.arxiv_2201_03463

open scoped BigOperators Matrix RealInnerProductSpace
open ProbabilityTheory SimpleGraph

/-! ### 1. Conductance networks with reservoirs and graph-induced networks -/

/-- A conductance network with external reservoirs on a vertex type `V`, consisting of symmetric
nonnegative conductances `c : V → V → ℝ` and nonnegative external reservoir rates `κ : V → ℝ`. -/
@[ext]
structure ReservoirNetwork (V : Type*) where
  /-- Symmetric conductance array between pairs of vertices. -/
  c : V → V → ℝ
  /-- External reservoir rate at each vertex. -/
  κ : V → ℝ
  /-- Symmetry of conductances: `c i j = c j i`. -/
  c_symm : ∀ i j, c i j = c j i
  /-- Nonnegativity of conductances: `0 ≤ c i j`. -/
  c_nonneg : ∀ i j, 0 ≤ c i j
  /-- Nonnegativity of external reservoir rates: `0 ≤ κ i`. -/
  κ_nonneg : ∀ i, 0 ≤ κ i

namespace ReservoirNetwork

section Geometry
variable {V : Type*}
/-- A reservoir network `G` is **loopless** if all diagonal conductances vanish (`G.c i i = 0`). -/
def IsLoopless (G : ReservoirNetwork V) : Prop := ∀ i, G.c i i = 0
/-- Definitional expansion of `ReservoirNetwork.IsLoopless`. -/
theorem isLoopless_def (G : ReservoirNetwork V) : G.IsLoopless ↔ ∀ i, G.c i i = 0 := Iff.rfl
/-- `G.IsLoopless` holds iff every diagonal conductance vanishes. -/
@[simp, grind =] theorem isLoopless_iff {G : ReservoirNetwork V} :
    G.IsLoopless ↔ ∀ i, G.c i i = 0 := Iff.rfl
/-- Extract `G.c i i = 0` from `G.IsLoopless`. -/
theorem IsLoopless.c_self {G : ReservoirNetwork V} (hG : G.IsLoopless) (i : V) : G.c i i = 0 := hG i
/-- Two distinct vertices `i` and `j` are **adjacent** in `G` if `0 < G.c i j`. -/
def Adj (G : ReservoirNetwork V) (i j : V) : Prop := i ≠ j ∧ 0 < G.c i j
/-- Definitional expansion of `ReservoirNetwork.Adj`. -/
theorem adj_def (G : ReservoirNetwork V) (i j : V) : G.Adj i j ↔ i ≠ j ∧ 0 < G.c i j := Iff.rfl
/-- `G.Adj i j` holds iff `i ≠ j` and `0 < G.c i j`. -/
@[simp, grind =] theorem adj_iff {G : ReservoirNetwork V} {i j : V} :
    G.Adj i j ↔ i ≠ j ∧ 0 < G.c i j := Iff.rfl
/-- Adjacent vertices in `G` are distinct. -/
theorem Adj.ne {G : ReservoirNetwork V} {i j : V} (h : G.Adj i j) : i ≠ j := h.1
/-- Adjacent vertices in `G` have strictly positive conductance. -/
theorem Adj.c_pos {G : ReservoirNetwork V} {i j : V} (h : G.Adj i j) : 0 < G.c i j := h.2
/-- Symmetry of network adjacency `G.Adj`. -/
theorem Adj.symm {G : ReservoirNetwork V} {i j : V} (h : G.Adj i j) : G.Adj j i :=
  ⟨h.1.symm, G.c_symm i j ▸ h.2⟩
/-- Commutativity equivalence for `G.Adj`. -/
theorem adj_comm (G : ReservoirNetwork V) (i j : V) : G.Adj i j ↔ G.Adj j i := ⟨Adj.symm, Adj.symm⟩
/-- Irreflexivity of network adjacency `G.Adj`. -/
theorem irrefl_adj (G : ReservoirNetwork V) (i : V) : ¬ G.Adj i i := fun h ↦ h.1 rfl
/-- A reservoir network `G` is **connected** if `V` is nonempty and every pair of vertices is
joined by a reflexive-transitive walk along `G.Adj`. -/
def IsConnected (G : ReservoirNetwork V) : Prop :=
  Nonempty V ∧ ∀ i j : V, Relation.ReflTransGen G.Adj i j
/-- Definitional expansion of `ReservoirNetwork.IsConnected`. -/
theorem isConnected_def (G : ReservoirNetwork V) :
    G.IsConnected ↔ Nonempty V ∧ ∀ i j : V, Relation.ReflTransGen G.Adj i j := Iff.rfl
/-- `G.IsConnected` holds iff `V` is nonempty and `G.Adj` is strongly connected. -/
@[simp, grind =] theorem isConnected_iff {G : ReservoirNetwork V} :
    G.IsConnected ↔ Nonempty V ∧ ∀ i j : V, Relation.ReflTransGen G.Adj i j := Iff.rfl
/-- Any connected reservoir network has a nonempty vertex type. -/
theorem IsConnected.nonempty {G : ReservoirNetwork V} (h : G.IsConnected) : Nonempty V := h.1
/-- Any two vertices of a connected reservoir network are joined by a walk in `G.Adj`. -/
theorem IsConnected.reflTransGen {G : ReservoirNetwork V} (h : G.IsConnected) (i j : V) :
    Relation.ReflTransGen G.Adj i j := h.2 i j
/-- A reservoir network `G` has **nonempty boundary** if some vertex has `0 < G.κ i`. -/
def HasNonemptyBoundary (G : ReservoirNetwork V) : Prop := ∃ i : V, 0 < G.κ i
/-- Definitional expansion of `ReservoirNetwork.HasNonemptyBoundary`. -/
theorem hasNonemptyBoundary_def (G : ReservoirNetwork V) :
    G.HasNonemptyBoundary ↔ ∃ i : V, 0 < G.κ i := Iff.rfl
/-- `G.HasNonemptyBoundary` holds iff some vertex has positive external rate. -/
@[simp, grind =] theorem hasNonemptyBoundary_iff {G : ReservoirNetwork V} :
    G.HasNonemptyBoundary ↔ ∃ i : V, 0 < G.κ i := Iff.rfl
/-- Any reservoir network with nonempty boundary has a nonempty vertex type. -/
theorem HasNonemptyBoundary.nonempty {G : ReservoirNetwork V} (h : G.HasNonemptyBoundary) :
    Nonempty V := let ⟨i, _⟩ := h; ⟨i⟩
end Geometry

section Witnesses
variable {V : Type*} [Nontrivial V]
private noncomputable def completeUnitNetwork (V : Type*) : ReservoirNetwork V where
  c i j := by classical exact if i = j then 0 else 1
  κ _ := 1
  c_symm i j := by classical simp [eq_comm]
  c_nonneg i j := by classical split_ifs <;> norm_num
  κ_nonneg _ := zero_le_one
private def zeroNetwork (V : Type*) : ReservoirNetwork V :=
  ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
private def unitLoopNetwork (V : Type*) : ReservoirNetwork V :=
  ⟨fun _ _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
/-- Positive witness on any nontrivial vertex type: a loopless connected network with boundary. -/
theorem exists_isLoopless_isConnected_hasNonemptyBoundary :
    ∃ G : ReservoirNetwork V, G.IsLoopless ∧ G.IsConnected ∧ G.HasNonemptyBoundary := by
  classical
  obtain ⟨i₀, _, _⟩ := exists_pair_ne V
  refine ⟨completeUnitNetwork V, fun _ ↦ by simp [completeUnitNetwork],
    ⟨⟨i₀⟩, fun i j ↦ ?_⟩, ⟨i₀, by simp [completeUnitNetwork]⟩⟩
  exact if hij : i = j then hij ▸ Relation.ReflTransGen.refl
    else Relation.ReflTransGen.single ⟨hij, by simp [completeUnitNetwork, hij]⟩
/-- Positive witness on any nontrivial type for `ReservoirNetwork.IsLoopless`. -/
theorem exists_isLoopless : ∃ G : ReservoirNetwork V, G.IsLoopless :=
  let ⟨G, hG, _, _⟩ := exists_isLoopless_isConnected_hasNonemptyBoundary (V := V); ⟨G, hG⟩
/-- Negative witness on any nontrivial type for `ReservoirNetwork.IsLoopless`. -/
theorem exists_not_isLoopless : ∃ G : ReservoirNetwork V, ¬ G.IsLoopless :=
  let ⟨i₀, _, _⟩ := exists_pair_ne V; ⟨unitLoopNetwork V, fun h ↦ one_ne_zero (h i₀)⟩
/-- Positive witness on any nontrivial type for `ReservoirNetwork.Adj`. -/
theorem exists_adj : ∃ (G : ReservoirNetwork V) (i j : V), G.Adj i j := by
  classical
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne V
  exact ⟨completeUnitNetwork V, i₀, j₀, hij₀, by simp [completeUnitNetwork, hij₀]⟩
/-- Negative witness on any nontrivial type for `ReservoirNetwork.Adj` between distinct vertices. -/
theorem exists_ne_not_adj : ∃ (G : ReservoirNetwork V) (i j : V), i ≠ j ∧ ¬ G.Adj i j :=
  let ⟨i₀, j₀, hij₀⟩ := exists_pair_ne V
  ⟨zeroNetwork V, i₀, j₀, hij₀, by simp [zeroNetwork]⟩
/-- Positive witness on any nontrivial type for `ReservoirNetwork.IsConnected`. -/
theorem exists_isConnected : ∃ G : ReservoirNetwork V, G.IsConnected :=
  let ⟨G, _, hG, _⟩ := exists_isLoopless_isConnected_hasNonemptyBoundary (V := V); ⟨G, hG⟩
/-- Negative witness on any nontrivial type for `ReservoirNetwork.IsConnected`. -/
theorem exists_not_isConnected : ∃ G : ReservoirNetwork V, ¬ G.IsConnected := by
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne V; refine ⟨zeroNetwork V, fun h ↦ hij₀ ?_⟩
  induction h.2 i₀ j₀ with
  | refl => rfl
  | tail _ hadj _ => exact absurd hadj.2 (by simp [zeroNetwork])
/-- Positive witness on any nontrivial type for `ReservoirNetwork.HasNonemptyBoundary`. -/
theorem exists_hasNonemptyBoundary : ∃ G : ReservoirNetwork V, G.HasNonemptyBoundary :=
  let ⟨G, _, _, hG⟩ := exists_isLoopless_isConnected_hasNonemptyBoundary (V := V); ⟨G, hG⟩
/-- Negative witness on any nontrivial type for `ReservoirNetwork.HasNonemptyBoundary`. -/
theorem exists_not_hasNonemptyBoundary : ∃ G : ReservoirNetwork V, ¬ G.HasNonemptyBoundary :=
  ⟨zeroNetwork V, by simp [zeroNetwork]⟩
end Witnesses

end ReservoirNetwork

section InducedNetwork
variable {W : Type*}
/-- The conductance network with reservoirs induced on a finite vertex subset `S : Finset W` of a
locally finite simple graph `Γ : SimpleGraph W`, with unit conductances along edges inside `S` and
external reservoir rate at `i ∈ S` equal to the number of `Γ`-neighbors of `i` outside `S`. -/
noncomputable def inducedReservoirNetwork (Γ : SimpleGraph W)
    [∀ w, Fintype (Γ.neighborSet w)] (S : Finset W) : ReservoirNetwork S where
  c i j := by classical exact if Γ.Adj i.1 j.1 then 1 else 0
  κ i := by classical exact (((Γ.neighborFinset i.1).filter fun w ↦ w ∉ S).card : ℝ)
  c_symm i j := by classical simp only [Γ.adj_comm]
  c_nonneg i j := by classical split_ifs <;> norm_num
  κ_nonneg _ := by classical exact Nat.cast_nonneg _
/-- Definitional expansion of `inducedReservoirNetwork`. -/
theorem inducedReservoirNetwork_def (Γ : SimpleGraph W)
    [∀ w, Fintype (Γ.neighborSet w)] (S : Finset W) :
    inducedReservoirNetwork Γ S =
      { c := fun i j ↦ by classical exact if Γ.Adj i.1 j.1 then 1 else 0
        κ := fun i ↦ by classical exact (((Γ.neighborFinset i.1).filter fun w ↦ w ∉ S).card : ℝ)
        c_symm := fun i j ↦ by classical simp only [Γ.adj_comm]
        c_nonneg := fun i j ↦ by classical split_ifs <;> norm_num
        κ_nonneg := fun _ ↦ by classical exact Nat.cast_nonneg _ } := rfl
/-- Conductance evaluation formula for `inducedReservoirNetwork Γ S`. -/
@[simp, grind =] theorem inducedReservoirNetwork_c (Γ : SimpleGraph W)
    [∀ w, Fintype (Γ.neighborSet w)] [DecidableRel Γ.Adj] (S : Finset W) (i j : S) :
    (inducedReservoirNetwork Γ S).c i j = if Γ.Adj i.1 j.1 then 1 else 0 := by
  rw [inducedReservoirNetwork_def]; dsimp only; congr!
/-- Conductance evaluation on adjacent vertices of `inducedReservoirNetwork Γ S`. -/
theorem inducedReservoirNetwork_c_of_adj (Γ : SimpleGraph W)
    [∀ w, Fintype (Γ.neighborSet w)] (S : Finset W) {i j : S} (h : Γ.Adj i.1 j.1) :
    (inducedReservoirNetwork Γ S).c i j = 1 := by classical simp [h]
/-- Conductance evaluation on non-adjacent vertices of `inducedReservoirNetwork Γ S`. -/
theorem inducedReservoirNetwork_c_of_not_adj (Γ : SimpleGraph W)
    [∀ w, Fintype (Γ.neighborSet w)] (S : Finset W) {i j : S} (h : ¬ Γ.Adj i.1 j.1) :
    (inducedReservoirNetwork Γ S).c i j = 0 := by classical simp [h]
/-- External reservoir rate evaluation formula for `inducedReservoirNetwork Γ S`. -/
@[simp, grind =] theorem inducedReservoirNetwork_κ [DecidableEq W]
    (Γ : SimpleGraph W) [∀ w, Fintype (Γ.neighborSet w)] (S : Finset W) (i : S) :
    (inducedReservoirNetwork Γ S).κ i =
      (((Γ.neighborFinset i.1).filter fun w ↦ w ∉ S).card : ℝ) := by
  rw [inducedReservoirNetwork_def]; dsimp only
  congr 2; exact Finset.filter_congr_decidable (Γ.neighborFinset i.1) (fun w ↦ w ∉ S) _
/-- Every graph-induced reservoir network `inducedReservoirNetwork Γ S` is loopless. -/
theorem isLoopless_inducedReservoirNetwork (Γ : SimpleGraph W)
    [∀ w, Fintype (Γ.neighborSet w)] (S : Finset W) :
    (inducedReservoirNetwork Γ S).IsLoopless := by classical simp
/-- Vertices in `S` are adjacent in `inducedReservoirNetwork Γ S` iff they are adjacent in `Γ`. -/
theorem inducedReservoirNetwork_adj_iff (Γ : SimpleGraph W)
    [∀ w, Fintype (Γ.neighborSet w)] (S : Finset W) (i j : S) :
    (inducedReservoirNetwork Γ S).Adj i j ↔ Γ.Adj i.1 j.1 := by
  classical rw [ReservoirNetwork.adj_iff, inducedReservoirNetwork_c]
  exact ⟨fun h ↦ by by_contra hna; simp [hna] at h,
    fun h ↦ ⟨fun heq ↦ Γ.ne_of_adj h (congrArg Subtype.val heq), by simp [h]⟩⟩
/-- `inducedReservoirNetwork Γ S` has nonempty boundary iff some `v ∈ S` has a neighbor outside `S`.
-/
theorem hasNonemptyBoundary_inducedReservoirNetwork_iff (Γ : SimpleGraph W)
    [∀ w, Fintype (Γ.neighborSet w)] (S : Finset W) :
    (inducedReservoirNetwork Γ S).HasNonemptyBoundary ↔ ∃ v ∈ S, ∃ w ∉ S, Γ.Adj v w := by
  classical simp only [ReservoirNetwork.hasNonemptyBoundary_iff,
    inducedReservoirNetwork_κ, Nat.cast_pos, Finset.card_pos, Finset.Nonempty,
    Finset.mem_filter, SimpleGraph.mem_neighborFinset, Subtype.exists]
  exact ⟨fun ⟨v, hv, w, hvw, hw⟩ ↦ ⟨v, hv, w, hw, hvw⟩,
    fun ⟨v, hv, w, hw, hvw⟩ ↦ ⟨v, hv, w, hvw, hw⟩⟩
/-- `inducedReservoirNetwork Γ S` is connected iff `S` is nonempty and induced-walk connected. -/
theorem isConnected_inducedReservoirNetwork_iff (Γ : SimpleGraph W)
    [∀ w, Fintype (Γ.neighborSet w)] (S : Finset W) :
    (inducedReservoirNetwork Γ S).IsConnected ↔
      S.Nonempty ∧ ∀ i j : S, Relation.ReflTransGen (fun u v : S ↦ Γ.Adj u.1 v.1) i j := by
  have hrel : (inducedReservoirNetwork Γ S).Adj = fun u v : S ↦ Γ.Adj u.1 v.1 :=
    funext₂ fun u v ↦ propext (inducedReservoirNetwork_adj_iff Γ S u v)
  rw [ReservoirNetwork.isConnected_iff, Finset.nonempty_coe_sort, hrel]
end InducedNetwork

/-! ### 2. Laplace matrix `Δ`, positive-definiteness of `-Δ`, and Perron eigenpair `(λ, ψ)` -/

namespace ReservoirNetwork

section LaplaceMatrix
variable {V : Type*} [Fintype V]
/-- The **Laplace matrix** `Δ` of a finite reservoir network `G`, with off-diagonal entries
`G.c i j` and diagonal entries `-G.κ i - ∑ k ∈ Finset.univ.erase i, G.c i k`. -/
noncomputable def laplaceMatrix (G : ReservoirNetwork V) : Matrix V V ℝ := by
  classical exact Matrix.of fun i j ↦
    if j = i then -G.κ i - ∑ k ∈ Finset.univ.erase i, G.c i k else G.c i j
/-- Definitional expansion of `ReservoirNetwork.laplaceMatrix`. -/
theorem laplaceMatrix_def (G : ReservoirNetwork V) : G.laplaceMatrix = (by
    classical exact Matrix.of fun i j ↦
      if j = i then -G.κ i - ∑ k ∈ Finset.univ.erase i, G.c i k else G.c i j) := rfl
/-- Entry formula for `G.laplaceMatrix` under `[DecidableEq V]`. -/
theorem laplaceMatrix_apply [DecidableEq V] (G : ReservoirNetwork V) (i j : V) :
    G.laplaceMatrix i j =
      if j = i then -G.κ i - ∑ k ∈ Finset.univ.erase i, G.c i k else G.c i j := by
  rw [laplaceMatrix_def]; dsimp only [Matrix.of_apply]
  have herase : @Finset.erase V (Classical.decEq V) Finset.univ i = Finset.univ.erase i := by
    ext k; simp [@Finset.mem_erase V (Classical.decEq V), Finset.mem_erase]
  rw [herase]; congr!
/-- Diagonal entry formula for `G.laplaceMatrix`. -/
@[simp, grind =] theorem laplaceMatrix_diag [DecidableEq V] (G : ReservoirNetwork V) (i : V) :
    G.laplaceMatrix i i = -G.κ i - ∑ k ∈ Finset.univ.erase i, G.c i k := by
  simp [G.laplaceMatrix_apply]
/-- Diagonal entry formula for `G.laplaceMatrix` without `[DecidableEq V]`. -/
theorem laplaceMatrix_diag_eq_sub (G : ReservoirNetwork V) (i : V) :
    G.laplaceMatrix i i = -G.κ i - (∑ k : V, G.c i k - G.c i i) := by
  classical
  rw [G.laplaceMatrix_diag,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ G.c i k) (Finset.mem_univ i)]; ring
/-- Off-diagonal entry formula for `G.laplaceMatrix`. -/
@[simp, grind =] theorem laplaceMatrix_offDiag (G : ReservoirNetwork V) {i j : V} (hij : i ≠ j) :
    G.laplaceMatrix i j = G.c i j := by classical simp [G.laplaceMatrix_apply, hij.symm]
/-- The literal **raw Laplace matrix** with `(i, j)`-entry
`if j = i then -G.κ i - ∑ k : V, G.c i k else G.c i j`. -/
noncomputable def rawLaplaceMatrix (G : ReservoirNetwork V) : Matrix V V ℝ := by
  classical exact Matrix.of fun i j ↦ if j = i then -G.κ i - ∑ k : V, G.c i k else G.c i j
/-- Definitional expansion of `ReservoirNetwork.rawLaplaceMatrix`. -/
theorem rawLaplaceMatrix_def (G : ReservoirNetwork V) : G.rawLaplaceMatrix = (by
    classical exact Matrix.of fun i j ↦
      if j = i then -G.κ i - ∑ k : V, G.c i k else G.c i j) := rfl
/-- Entry formula for `G.rawLaplaceMatrix` under `[DecidableEq V]`. -/
theorem rawLaplaceMatrix_apply [DecidableEq V] (G : ReservoirNetwork V) (i j : V) :
    G.rawLaplaceMatrix i j = if j = i then -G.κ i - ∑ k : V, G.c i k else G.c i j := by
  rw [rawLaplaceMatrix_def]; dsimp only [Matrix.of_apply]; congr!
/-- Diagonal entry formula for `G.rawLaplaceMatrix`. -/
@[simp, grind =] theorem rawLaplaceMatrix_diag (G : ReservoirNetwork V) (i : V) :
    G.rawLaplaceMatrix i i = -G.κ i - ∑ k : V, G.c i k := by
  classical simp [G.rawLaplaceMatrix_apply]
/-- Off-diagonal entry formula for `G.rawLaplaceMatrix`. -/
@[simp, grind =] theorem rawLaplaceMatrix_offDiag (G : ReservoirNetwork V) {i j : V} (hij : i ≠ j) :
    G.rawLaplaceMatrix i j = G.c i j := by classical simp [G.rawLaplaceMatrix_apply, hij.symm]
/-- On any loopless reservoir network, `G.laplaceMatrix` coincides with `G.rawLaplaceMatrix`. -/
theorem IsLoopless.laplaceMatrix_eq_rawLaplaceMatrix {G : ReservoirNetwork V} (hG : G.IsLoopless) :
    G.laplaceMatrix = G.rawLaplaceMatrix := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [G.laplaceMatrix_diag_eq_sub, G.rawLaplaceMatrix_diag, hG i, sub_zero]
  · rw [G.laplaceMatrix_offDiag hij, G.rawLaplaceMatrix_offDiag hij]
/-- The Laplace matrix `G.laplaceMatrix` is symmetric. -/
theorem isSymm_laplaceMatrix (G : ReservoirNetwork V) : G.laplaceMatrix.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    by_cases hij : i = j
    · exact hij ▸ rfl
    · rw [G.laplaceMatrix_offDiag hij, G.laplaceMatrix_offDiag (Ne.symm hij), G.c_symm]
/-- The negated Laplace matrix `-G.laplaceMatrix` is symmetric. -/
theorem isSymm_neg_laplaceMatrix (G : ReservoirNetwork V) : (-G.laplaceMatrix).IsSymm :=
  G.isSymm_laplaceMatrix.neg
/-- The Laplace matrix `G.laplaceMatrix` is Hermitian. -/
theorem isHermitian_laplaceMatrix (G : ReservoirNetwork V) : G.laplaceMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_laplaceMatrix
/-- The negated Laplace matrix `-G.laplaceMatrix` is Hermitian. -/
theorem isHermitian_neg_laplaceMatrix (G : ReservoirNetwork V) : (-G.laplaceMatrix).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_neg_laplaceMatrix
/-- The Laplace matrix `G.laplaceMatrix` is a Metzler matrix (nonnegative off-diagonal entries). -/
theorem isMetzler_laplaceMatrix (G : ReservoirNetwork V) : G.laplaceMatrix.IsMetzler :=
  Matrix.isMetzler_iff.mpr fun i j hij ↦ G.laplaceMatrix_offDiag hij ▸ G.c_nonneg i j
/-- The negated Laplace matrix `-G.laplaceMatrix` is a Z-matrix (nonpositive off-diagonal). -/
theorem isZMatrix_neg_laplaceMatrix (G : ReservoirNetwork V) : (-G.laplaceMatrix).IsZMatrix :=
  Matrix.isZMatrix_iff.mpr fun i j hij ↦ by simp [G.laplaceMatrix_offDiag hij, G.c_nonneg i j]
/-- Coordinate action `(G.laplaceMatrix *ᵥ u) i = -G.κ i * u i + ∑ j, G.c i j * (u j - u i)`. -/
theorem laplaceMatrix_mulVec_apply (G : ReservoirNetwork V) (u : V → ℝ) (i : V) :
    (G.laplaceMatrix *ᵥ u) i = -G.κ i * u i + ∑ j : V, G.c i j * (u j - u i) := by
  classical
  rw [Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ G.laplaceMatrix i j * u j) (Finset.mem_univ i),
    G.laplaceMatrix_diag]
  have hoff : ∑ j ∈ Finset.univ.erase i, G.laplaceMatrix i j * u j =
      ∑ j ∈ Finset.univ.erase i, G.c i j * u j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [G.laplaceMatrix_offDiag (Finset.ne_of_mem_erase hj).symm]
  have hrhs :
      ∑ j : V, G.c i j * (u j - u i) = ∑ j ∈ Finset.univ.erase i, G.c i j * (u j - u i) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ G.c i j * (u j - u i)) (Finset.mem_univ i),
      sub_self, mul_zero, zero_add]
  rw [hoff, hrhs]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
/-- Shifted-constant action of `G.laplaceMatrix` on `fun j ↦ x j - ρ`. -/
theorem laplaceMatrix_mulVec_sub_const_apply (G : ReservoirNetwork V) (x : V → ℝ) (ρ : ℝ) (i : V) :
    (G.laplaceMatrix *ᵥ fun j ↦ x j - ρ) i =
      -G.κ i * (x i - ρ) + ∑ j : V, G.c i j * (x j - x i) := by
  rw [G.laplaceMatrix_mulVec_apply]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma neg_laplaceMatrix_diag_nonneg (G : ReservoirNetwork V) (i : V) :
    0 ≤ (-G.laplaceMatrix) i i := by
  classical
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, G.c i k := Finset.sum_nonneg fun k _ ↦ G.c_nonneg i k
  simp only [Matrix.neg_apply, G.laplaceMatrix_diag]; linarith [G.κ_nonneg i]
private lemma offDiagRowSum_neg_laplaceMatrix [DecidableEq V] (G : ReservoirNetwork V) (i : V) :
    (-G.laplaceMatrix).offDiagRowSum i = ∑ k ∈ Finset.univ.erase i, G.c i k := by
  rw [Matrix.offDiagRowSum_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Matrix.neg_apply, G.laplaceMatrix_offDiag (Finset.ne_of_mem_erase hk).symm, norm_neg,
    Real.norm_of_nonneg (G.c_nonneg i k)]
private lemma isRowDiagDominant_neg_laplaceMatrix [DecidableEq V] (G : ReservoirNetwork V) :
    (-G.laplaceMatrix).IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]; intro i
  rw [offDiagRowSum_neg_laplaceMatrix, Real.norm_of_nonneg (neg_laplaceMatrix_diag_nonneg G i)]
  simp only [Matrix.neg_apply, G.laplaceMatrix_diag]; linarith [G.κ_nonneg i]
/-- For every finite reservoir network `G`, `-G.laplaceMatrix` is positive semidefinite. -/
theorem posSemidef_neg_laplaceMatrix (G : ReservoirNetwork V) : (-G.laplaceMatrix).PosSemidef := by
  classical
  exact G.isHermitian_neg_laplaceMatrix.posSemidef_of_isRowDiagDominant
    (fun i ↦ neg_laplaceMatrix_diag_nonneg G i) (isRowDiagDominant_neg_laplaceMatrix G)
/-- For a connected reservoir network with nonempty boundary, `-G.laplaceMatrix` is positive
definite. -/
theorem posDef_neg_laplaceMatrix {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) : (-G.laplaceMatrix).PosDef := by
  classical
  refine G.isHermitian_neg_laplaceMatrix.posDef_of_isRowDiagDominant_of_stronglyConnected
    (fun i ↦ neg_laplaceMatrix_diag_nonneg G i) (isRowDiagDominant_neg_laplaceMatrix G)
    (fun i j ↦ ?_) (Or.inr ?_)
  · induction hconn.2 i j with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      refine ih.tail ?_
      rw [Matrix.offDiagAdj_iff, Matrix.neg_apply, G.laplaceMatrix_offDiag hab.1, neg_ne_zero]
      exact ⟨hab.1, hab.2.ne'⟩
  · obtain ⟨k, hk⟩ := hbdy; refine ⟨k, ?_⟩
    rw [offDiagRowSum_neg_laplaceMatrix, Real.norm_of_nonneg (neg_laplaceMatrix_diag_nonneg G k)]
    simp only [Matrix.neg_apply, G.laplaceMatrix_diag]; linarith
end LaplaceMatrix

section PerronSpectrum
variable {V : Type*} [Fintype V]
/-- The fundamental **spectral parameter** `λ` (smallest eigenvalue of `-G.laplaceMatrix`). -/
noncomputable def spectralParam (G : ReservoirNetwork V) : ℝ :=
  G.isSymm_neg_laplaceMatrix.minEigenvalue
/-- Definitional expansion of `ReservoirNetwork.spectralParam`. -/
theorem spectralParam_def (G : ReservoirNetwork V) :
    G.spectralParam = G.isSymm_neg_laplaceMatrix.minEigenvalue := rfl
/-- Rayleigh lower bound: `G.spectralParam * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((-G.laplaceMatrix) *ᵥ u)`. -/
theorem spectralParam_mul_dotProduct_le (G : ReservoirNetwork V) (u : V → ℝ) :
    G.spectralParam * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((-G.laplaceMatrix) *ᵥ u) :=
  G.isSymm_neg_laplaceMatrix.minEigenvalue_mul_dotProduct_le u
/-- Variational lower bound criterion for `G.spectralParam` on any nonempty vertex type. -/
theorem le_spectralParam_of_forall [Nonempty V] (G : ReservoirNetwork V) {lo : ℝ}
    (hlo : ∀ u : V → ℝ, lo * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((-G.laplaceMatrix) *ᵥ u)) : lo ≤ G.spectralParam :=
  G.isSymm_neg_laplaceMatrix.le_minEigenvalue_of_forall_dotProduct_le hlo
/-- For every finite reservoir network `G`, `0 ≤ G.spectralParam`. -/
theorem spectralParam_nonneg (G : ReservoirNetwork V) : 0 ≤ G.spectralParam := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [spectralParam_def, Matrix.IsSymm.minEigenvalue_def]; simp [Set.range_eq_empty]
  · refine G.le_spectralParam_of_forall fun u ↦ ?_
    simpa [star_trivial] using G.posSemidef_neg_laplaceMatrix.dotProduct_mulVec_nonneg u
/-- On a connected reservoir network with nonempty boundary, `0 < G.spectralParam`. -/
theorem spectralParam_pos {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) : 0 < G.spectralParam := by
  have : Nonempty V := hbdy.nonempty
  obtain ⟨u, hu_norm, hu_eig⟩ := G.isSymm_neg_laplaceMatrix.exists_unit_eigenvector_minEigenvalue
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu_norm
  have hpos := (G.posDef_neg_laplaceMatrix hconn hbdy).dotProduct_mulVec_pos hu_ne
  rw [hu_eig, dotProduct_smul, smul_eq_mul, star_trivial, hu_norm, mul_one,
    ← spectralParam_def] at hpos
  exact hpos
/-- Diagonal shift `α = sup_i (-Δ_{i,i}) + 1` (and `1` when `V` is empty) making `α • 1 + Δ ≥ 0`. -/
noncomputable def laplaceShift (G : ReservoirNetwork V) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    (Finset.univ.sup' h fun i ↦ -G.laplaceMatrix i i) + 1 else 1
/-- Definitional expansion of `ReservoirNetwork.laplaceShift`. -/
theorem laplaceShift_def (G : ReservoirNetwork V) : G.laplaceShift =
    if h : (Finset.univ : Finset V).Nonempty then
      (Finset.univ.sup' h fun i ↦ -G.laplaceMatrix i i) + 1 else 1 := rfl
private lemma neg_laplaceMatrix_diag_lt_laplaceShift (G : ReservoirNetwork V) (i : V) :
    (-G.laplaceMatrix) i i < G.laplaceShift := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [laplaceShift_def, hne, ↓reduceDIte, Matrix.neg_apply]
  linarith [Finset.le_sup' (fun k ↦ -G.laplaceMatrix k k) (Finset.mem_univ i)]
/-- The diagonally shifted nonnegative matrix `G.laplaceShift • 1 + G.laplaceMatrix`. -/
noncomputable def shiftedLaplaceMatrix (G : ReservoirNetwork V) : Matrix V V ℝ := by
  classical exact G.laplaceShift • (1 : Matrix V V ℝ) + G.laplaceMatrix
/-- Definitional expansion of `ReservoirNetwork.shiftedLaplaceMatrix`. -/
theorem shiftedLaplaceMatrix_def (G : ReservoirNetwork V) : G.shiftedLaplaceMatrix =
    (by classical exact G.laplaceShift • (1 : Matrix V V ℝ) + G.laplaceMatrix) := rfl
private lemma shiftedLaplaceMatrix_eq [DecidableEq V] (G : ReservoirNetwork V) :
    G.shiftedLaplaceMatrix = G.laplaceShift • (1 : Matrix V V ℝ) - (-G.laplaceMatrix) := by
  rw [shiftedLaplaceMatrix_def]; ext i j; by_cases hij : i = j <;> simp [hij]; ring
private lemma isHermitian_shiftedLaplaceMatrix (G : ReservoirNetwork V) :
    G.shiftedLaplaceMatrix.IsHermitian := by
  classical refine Matrix.isHermitian_iff_isSymm.mpr (G.shiftedLaplaceMatrix_eq ▸
    (Matrix.isSymm_one.smul G.laplaceShift).sub G.isSymm_neg_laplaceMatrix)
private lemma isBlockIrreducible_neg_laplaceMatrix {G : ReservoirNetwork V}
    (hconn : G.IsConnected) : (-G.laplaceMatrix).IsBlockIrreducible := by
  classical
  rw [Matrix.isBlockIrreducible_iff, Matrix.isBlockReducible_iff]
  refine ⟨hconn.1, fun ⟨s, ⟨j₀, hj₀⟩, hs_univ, hzero⟩ ↦ ?_⟩
  have hex : ∃ i₀ : V, i₀ ∉ s := by
    by_contra hall; push Not at hall; exact hs_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hwalk : ∀ {b : V}, Relation.ReflTransGen G.Adj i₀ b →
      b ∈ s → ∃ u ∉ s, ∃ v ∈ s, G.Adj u v := fun hpath hb ↦ by
    induction hpath with
    | refl => exact absurd hb hi₀
    | @tail c d _ hcd ih => exact if hc : c ∈ s then ih hc else ⟨c, hc, d, hb, hcd⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hwalk (hconn.2 i₀ j₀) hj₀
  have h0 := hzero u hu v hv
  rw [Matrix.neg_apply, G.laplaceMatrix_offDiag huv.1, neg_eq_zero] at h0; exact huv.2.ne' h0
private lemma isIrreducible_shiftedLaplaceMatrix {G : ReservoirNetwork V}
    (hconn : G.IsConnected) : G.shiftedLaplaceMatrix.IsIrreducible := by
  classical
  rw [G.shiftedLaplaceMatrix_eq]
  exact (isBlockIrreducible_neg_laplaceMatrix hconn).isIrreducible_smul_one_sub
    G.isZMatrix_neg_laplaceMatrix (neg_laplaceMatrix_diag_lt_laplaceShift G)
private lemma shiftedLaplaceMatrix_mulVec (G : ReservoirNetwork V) (v : V → ℝ) :
    G.shiftedLaplaceMatrix *ᵥ v = G.laplaceShift • v - (-G.laplaceMatrix) *ᵥ v := by
  classical rw [G.shiftedLaplaceMatrix_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
/-- The L2-unit strictly positive **Perron ground-state eigenvector** `ψ` of `-G.laplaceMatrix`. -/
noncomputable def perronVec (G : ReservoirNetwork V) : V → ℝ :=
  Matrix.perronVec G.shiftedLaplaceMatrix
/-- Definitional expansion of `ReservoirNetwork.perronVec`. -/
theorem perronVec_def (G : ReservoirNetwork V) :
    G.perronVec = Matrix.perronVec G.shiftedLaplaceMatrix := rfl
/-- Every coordinate of `G.perronVec` is nonnegative. -/
theorem perronVec_nonneg (G : ReservoirNetwork V) (i : V) : 0 ≤ G.perronVec i :=
  Matrix.perronVec_nonneg G.shiftedLaplaceMatrix i
/-- On a connected reservoir network, every coordinate of `G.perronVec` is strictly positive. -/
theorem perronVec_pos {G : ReservoirNetwork V} (hconn : G.IsConnected) (i : V) :
    0 < G.perronVec i := Matrix.perronVec_pos (isIrreducible_shiftedLaplaceMatrix hconn) i
/-- On a connected reservoir network, `G.perronVec` is nonzero. -/
theorem perronVec_ne_zero {G : ReservoirNetwork V} (hconn : G.IsConnected) : G.perronVec ≠ 0 := by
  have hne : Nonempty V := hconn.nonempty
  exact Matrix.perronVec_ne_zero (isIrreducible_shiftedLaplaceMatrix hconn)
/-- On a connected reservoir network, `G.perronVec` has unit Euclidean norm (`ψ ⬝ᵥ ψ = 1`). -/
@[grind =] theorem perronVec_dotProduct_self {G : ReservoirNetwork V}
    (hconn : G.IsConnected) : G.perronVec ⬝ᵥ G.perronVec = 1 := by
  have hne : Nonempty V := hconn.nonempty
  exact Matrix.perronVec_dotProduct_self (isIrreducible_shiftedLaplaceMatrix hconn)
private lemma perronRoot_shiftedLaplaceMatrix {G : ReservoirNetwork V} (hconn : G.IsConnected) :
    Matrix.perronRoot G.shiftedLaplaceMatrix = G.laplaceShift - G.spectralParam := by
  have hne : Nonempty V := hconn.nonempty
  have hA := isIrreducible_shiftedLaplaceMatrix hconn
  have hpsi_eig : (-G.laplaceMatrix) *ᵥ G.perronVec =
      (G.laplaceShift - Matrix.perronRoot G.shiftedLaplaceMatrix) • G.perronVec := by
    have hmul := Matrix.mulVec_perronVec hA
    rw [← perronVec_def, G.shiftedLaplaceMatrix_mulVec] at hmul; ext i
    have hi := congrFun hmul i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hle₁ : G.spectralParam ≤ G.laplaceShift - Matrix.perronRoot G.shiftedLaplaceMatrix :=
    (G.isSymm_neg_laplaceMatrix.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (G.perronVec_ne_zero hconn) hpsi_eig).1
  obtain ⟨u, hu_norm, hu_eig⟩ := G.isSymm_neg_laplaceMatrix.exists_unit_eigenvector_minEigenvalue
  have hAu : G.shiftedLaplaceMatrix *ᵥ u = (G.laplaceShift - G.spectralParam) • u := by
    rw [G.shiftedLaplaceMatrix_mulVec, hu_eig, ← spectralParam_def, sub_smul]
  have hray := G.isHermitian_shiftedLaplaceMatrix.dotProduct_mulVec_le_perronRoot_mul_dotProduct u
  rw [hAu, dotProduct_smul, smul_eq_mul, hu_norm, mul_one, mul_one] at hray; linarith
/-- `-G.laplaceMatrix *ᵥ G.perronVec = G.spectralParam • G.perronVec` on a connected network. -/
theorem neg_laplaceMatrix_mulVec_perronVec {G : ReservoirNetwork V} (hconn : G.IsConnected) :
    (-G.laplaceMatrix) *ᵥ G.perronVec = G.spectralParam • G.perronVec := by
  have hmul := Matrix.mulVec_perronVec (isIrreducible_shiftedLaplaceMatrix hconn)
  rw [← perronVec_def, G.shiftedLaplaceMatrix_mulVec, perronRoot_shiftedLaplaceMatrix hconn] at hmul
  ext i; have hi := congrFun hmul i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
/-- `G.laplaceMatrix *ᵥ G.perronVec = (-G.spectralParam) • G.perronVec` on a connected network. -/
theorem laplaceMatrix_mulVec_perronVec {G : ReservoirNetwork V} (hconn : G.IsConnected) :
    G.laplaceMatrix *ᵥ G.perronVec = (-G.spectralParam) • G.perronVec := by
  have h := G.neg_laplaceMatrix_mulVec_perronVec hconn
  rwa [Matrix.neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at h

/-- **Perron ground-state same-sign characterization** for `-G.laplaceMatrix`: any nonzero
eigenvector `v` of `-G.laplaceMatrix` whose coordinates all have the same sign (`(∀ i, 0 ≤ v i) ∨
(∀ i, v i ≤ 0)`) has eigenvalue `G.spectralParam` and is a scalar multiple of `G.perronVec`. -/
theorem eq_spectralParam_and_exists_smul_of_neg_laplaceMatrix_mulVec {G : ReservoirNetwork V}
    (hconn : G.IsConnected) {v : V → ℝ} {μ : ℝ} (hv0 : v ≠ 0)
    (hsign : (∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0)) (heig : (-G.laplaceMatrix) *ᵥ v = μ • v) :
    μ = G.spectralParam ∧ ∃ c : ℝ, v = c • G.perronVec := by
  have hA := isIrreducible_shiftedLaplaceMatrix hconn
  have hroot := perronRoot_shiftedLaplaceMatrix hconn
  have hnonneg_case : ∀ {w : V → ℝ}, w ≠ 0 → (∀ i, 0 ≤ w i) →
      (-G.laplaceMatrix) *ᵥ w = μ • w → μ = G.spectralParam ∧ ∃ c : ℝ, w = c • G.perronVec := by
    intro w hw0 hwnn hweig
    have hAw : G.shiftedLaplaceMatrix *ᵥ w = (G.laplaceShift - μ) • w := by
      rw [G.shiftedLaplaceMatrix_mulVec, hweig, sub_smul]
    have hμ_shift : G.laplaceShift - μ = Matrix.perronRoot G.shiftedLaplaceMatrix :=
      Matrix.eigenvalue_eq_perronRoot_of_nonneg hA hwnn hw0 hAw
    exact ⟨by linarith, Matrix.eq_smul_perronVec_of_mulVec_eq hA (hμ_shift ▸ hAw)⟩
  rcases hsign with hnn | hnp
  · exact hnonneg_case hv0 hnn heig
  · obtain ⟨hμ, c, hc⟩ := hnonneg_case (neg_ne_zero.mpr hv0) (fun i ↦ neg_nonneg.mpr (hnp i))
      (by rw [Matrix.mulVec_neg, heig, smul_neg])
    exact ⟨hμ, -c, by rw [neg_smul, ← hc, neg_neg]⟩
/-- Any nonzero same-sign eigenvector of `-G.laplaceMatrix` has eigenvalue `G.spectralParam`. -/
theorem eq_spectralParam_of_neg_laplaceMatrix_mulVec {G : ReservoirNetwork V}
    (hconn : G.IsConnected) {v : V → ℝ} {μ : ℝ} (hv0 : v ≠ 0)
    (hsign : (∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0)) (heig : (-G.laplaceMatrix) *ᵥ v = μ • v) :
    μ = G.spectralParam :=
  (G.eq_spectralParam_and_exists_smul_of_neg_laplaceMatrix_mulVec hconn hv0 hsign heig).1
/-- Same-sign eigenvectors of `-G.laplaceMatrix` are scalar multiples of `G.perronVec`. -/
theorem exists_eq_smul_perronVec_of_neg_laplaceMatrix_mulVec {G : ReservoirNetwork V}
    (hconn : G.IsConnected) {v : V → ℝ} {μ : ℝ} (hv0 : v ≠ 0)
    (hsign : (∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0)) (heig : (-G.laplaceMatrix) *ᵥ v = μ • v) :
    ∃ c : ℝ, v = c • G.perronVec :=
  (G.eq_spectralParam_and_exists_smul_of_neg_laplaceMatrix_mulVec hconn hv0 hsign heig).2
/-- **Perron same-sign characterization** for `G.laplaceMatrix`. -/
theorem eq_spectralParam_and_exists_smul_of_laplaceMatrix_mulVec {G : ReservoirNetwork V}
    (hconn : G.IsConnected) {v : V → ℝ} {μ : ℝ} (hv0 : v ≠ 0)
    (hsign : (∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0)) (heig : G.laplaceMatrix *ᵥ v = (-μ) • v) :
    μ = G.spectralParam ∧ ∃ c : ℝ, v = c • G.perronVec :=
  G.eq_spectralParam_and_exists_smul_of_neg_laplaceMatrix_mulVec hconn hv0 hsign
    (by rw [Matrix.neg_mulVec, heig, neg_smul, neg_neg])
/-- **Uniqueness of `G.perronVec`** via `-G.laplaceMatrix`: any nonnegative L2-unit eigenvector of
`-G.laplaceMatrix` equals `G.perronVec`. -/
theorem eq_perronVec_of_neg_laplaceMatrix_mulVec {G : ReservoirNetwork V} (hconn : G.IsConnected)
    {v : V → ℝ} {μ : ℝ} (hv_nn : ∀ i, 0 ≤ v i) (hv_norm : v ⬝ᵥ v = 1)
    (heig : (-G.laplaceMatrix) *ᵥ v = μ • v) : v = G.perronVec :=
  Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm (isIrreducible_shiftedLaplaceMatrix hconn)
    hv_nn hv_norm (by rw [G.shiftedLaplaceMatrix_mulVec, heig, sub_smul])
/-- **Uniqueness of `G.perronVec`** via `G.laplaceMatrix`: any nonnegative L2-unit eigenvector of
`G.laplaceMatrix` equals `G.perronVec`. -/
theorem eq_perronVec_of_laplaceMatrix_mulVec {G : ReservoirNetwork V} (hconn : G.IsConnected)
    {v : V → ℝ} {ν : ℝ} (hv_nn : ∀ i, 0 ≤ v i) (hv_norm : v ⬝ᵥ v = 1)
    (heig : G.laplaceMatrix *ᵥ v = ν • v) : v = G.perronVec :=
  G.eq_perronVec_of_neg_laplaceMatrix_mulVec hconn hv_nn hv_norm (μ := -ν)
    (by rw [Matrix.neg_mulVec, heig, neg_smul])
end PerronSpectrum

section QuasiStationary
variable {V : Type*} [Fintype V]
private lemma sq_dotProduct_le_mul (u v : V → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := real_inner_mul_inner_self_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  simpa only [sq] using h
/-- The **quasi-stationary distribution** `ψ̄ = ⟨ψ, 1⟩⁻¹ • ψ` of a finite reservoir network `G`. -/
noncomputable def quasiStationaryDist (G : ReservoirNetwork V) : V → ℝ :=
  (G.perronVec ⬝ᵥ (1 : V → ℝ))⁻¹ • G.perronVec
/-- Definitional expansion of `ReservoirNetwork.quasiStationaryDist`. -/
theorem quasiStationaryDist_def (G : ReservoirNetwork V) :
    G.quasiStationaryDist = (G.perronVec ⬝ᵥ (1 : V → ℝ))⁻¹ • G.perronVec := rfl
/-- Coordinate formula for `G.quasiStationaryDist`. -/
@[simp, grind =] theorem quasiStationaryDist_apply (G : ReservoirNetwork V) (i : V) :
    G.quasiStationaryDist i = (G.perronVec ⬝ᵥ (1 : V → ℝ))⁻¹ * G.perronVec i := rfl
/-- On a connected reservoir network, `0 < G.perronVec ⬝ᵥ 1`. -/
theorem perronVec_dotProduct_one_pos {G : ReservoirNetwork V} (hconn : G.IsConnected) :
    0 < G.perronVec ⬝ᵥ (1 : V → ℝ) := by
  have hne : Nonempty V := hconn.nonempty
  exact Finset.sum_pos (fun i _ ↦ by simp [G.perronVec_pos hconn i]) Finset.univ_nonempty
/-- On a connected network, `G.quasiStationaryDist` is a probability distribution on `V`. -/
theorem isProbDist_quasiStationaryDist {G : ReservoirNetwork V} (hconn : G.IsConnected) :
    IsProbDist G.quasiStationaryDist := by
  have hpos := G.perronVec_dotProduct_one_pos hconn
  refine isProbDist_iff.mpr ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (G.perronVec_nonneg i), ?_⟩
  have hsum : (∑ x : V, G.perronVec x) = G.perronVec ⬝ᵥ (1 : V → ℝ) := by simp [dotProduct]
  simp only [quasiStationaryDist_apply, ← Finset.mul_sum, hsum, inv_mul_cancel₀ hpos.ne']
/-- Eigenvalue equation `G.laplaceMatrix *ᵥ G.quasiStationaryDist = -λ • G.quasiStationaryDist`. -/
theorem laplaceMatrix_mulVec_quasiStationaryDist {G : ReservoirNetwork V} (hconn : G.IsConnected) :
    G.laplaceMatrix *ᵥ G.quasiStationaryDist = (-G.spectralParam) • G.quasiStationaryDist := by
  rw [quasiStationaryDist_def, Matrix.mulVec_smul, G.laplaceMatrix_mulVec_perronVec hconn,
    smul_comm]
/-- Lower delocalization balance bound: `1 ≤ (G.perronVec ⬝ᵥ 1) ^ 2` on a connected network. -/
theorem one_le_sq_perronVec_dotProduct_one {G : ReservoirNetwork V} (hconn : G.IsConnected) :
    1 ≤ (G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2 := by
  have hsum_eq : G.perronVec ⬝ᵥ (1 : V → ℝ) = ∑ j : V, G.perronVec j := by simp [dotProduct]
  rw [← G.perronVec_dotProduct_self hconn, hsum_eq, sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ G.perronVec_nonneg j) (Finset.mem_univ i))
    (G.perronVec_nonneg i)
/-- Upper balance bound: `(G.perronVec ⬝ᵥ 1) ^ 2 ≤ Fintype.card V` on a connected network. -/
theorem sq_perronVec_dotProduct_one_le_card {G : ReservoirNetwork V} (hconn : G.IsConnected) :
    (G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2 ≤ (Fintype.card V : ℝ) := by
  have hcs := sq_dotProduct_le_mul G.perronVec (1 : V → ℝ)
  have hone : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
  rwa [G.perronVec_dotProduct_self hconn, hone, one_mul] at hcs
/-- Identity `(G.perronVec ⬝ᵥ 1) ^ 2 = (G.quasiStationaryDist ⬝ᵥ G.quasiStationaryDist)⁻¹`. -/
theorem sq_perronVec_dotProduct_one_eq_inv {G : ReservoirNetwork V} (hconn : G.IsConnected) :
    (G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2 = (G.quasiStationaryDist ⬝ᵥ G.quasiStationaryDist)⁻¹ := by
  simp only [quasiStationaryDist_def, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    G.perronVec_dotProduct_self hconn, mul_one, ← sq, inv_pow, inv_inv]

/-! ### 3. Survival statistics `z(t)` and `‖z(t)‖²` -/

/-- The single-walker **survival probability vector** `z(t) = exp(t • Δ) *ᵥ 1` at time `t`. -/
noncomputable def survivalVec (G : ReservoirNetwork V) (t : ℝ) : V → ℝ := by
  classical exact NormedSpace.exp (t • G.laplaceMatrix) *ᵥ 1
/-- Definitional expansion of `ReservoirNetwork.survivalVec`. -/
theorem survivalVec_def (G : ReservoirNetwork V) (t : ℝ) :
    G.survivalVec t = (by classical exact NormedSpace.exp (t • G.laplaceMatrix) *ᵥ 1) := rfl
/-- Matrix-exponential formula for `G.survivalVec t` under `[DecidableEq V]`. -/
theorem survivalVec_eq_exp_mulVec [DecidableEq V] (G : ReservoirNetwork V) (t : ℝ) :
    G.survivalVec t = NormedSpace.exp (t • G.laplaceMatrix) *ᵥ 1 := by rw [survivalVec_def]; congr!
/-- At `t = 0`, `G.survivalVec 0 = 1`. -/
@[simp, grind =] theorem survivalVec_zero (G : ReservoirNetwork V) : G.survivalVec 0 = 1 := by
  classical rw [G.survivalVec_eq_exp_mulVec, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
/-- For every `t ≥ 0` and vertex `i : V`, `0 ≤ G.survivalVec t i`. -/
theorem survivalVec_nonneg (G : ReservoirNetwork V) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    0 ≤ G.survivalVec t i := by
  classical
  rw [G.survivalVec_eq_exp_mulVec]
  exact (Matrix.isMetzler_iff_forall_exp_mulVec_nonneg G.laplaceMatrix).mp
    G.isMetzler_laplaceMatrix t ht 1 (fun _ ↦ zero_le_one) i
private lemma hasDerivAt_exp_mulVec [DecidableEq V] (A : Matrix V V ℝ) (v : V → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ v)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) t := by
  rw [hasDerivAt_pi]; intro i
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ j : V, NormedSpace.exp (u • A) i j * v j)
      (∑ j : V, (NormedSpace.exp (t • A) * A) i j * v j) t :=
    HasDerivAt.fun_sum fun j _ ↦ (Matrix.hasDerivAt_exp_smul_const_apply A t i j).mul_const (v j)
  have hval : (∑ j : V, (NormedSpace.exp (t • A) * A) i j * v j) =
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) i := by
    change ((NormedSpace.exp (t • A) * A) *ᵥ v) i = _
    rw [((Commute.refl A).smul_left t).exp_left.eq, ← Matrix.mulVec_mulVec]
  exact hval ▸ hsum
/-- Linear survival ODE: `d/dt G.survivalVec t = G.laplaceMatrix *ᵥ G.survivalVec t`. -/
theorem hasDerivAt_survivalVec (G : ReservoirNetwork V) (t : ℝ) :
    HasDerivAt G.survivalVec (G.laplaceMatrix *ᵥ G.survivalVec t) t := by
  classical exact funext G.survivalVec_eq_exp_mulVec ▸ hasDerivAt_exp_mulVec G.laplaceMatrix 1 t
/-- Continuity of `t ↦ G.survivalVec t`. -/
theorem continuous_survivalVec (G : ReservoirNetwork V) : Continuous G.survivalVec :=
  continuous_iff_continuousAt.mpr fun t ↦ (G.hasDerivAt_survivalVec t).continuousAt
/-- Uniqueness of solutions to `z'(t) = G.laplaceMatrix *ᵥ z(t)` with general initial data `z 0`. -/
theorem eq_exp_laplaceMatrix_mulVec_of_hasDerivAt [DecidableEq V] (G : ReservoirNetwork V)
    {z : ℝ → V → ℝ} (hz : ∀ t : ℝ, HasDerivAt z (G.laplaceMatrix *ᵥ z t) t) (t : ℝ) :
    z t = NormedSpace.exp (t • G.laplaceMatrix) *ᵥ z 0 := by
  let A := G.laplaceMatrix; let w : ℝ → V → ℝ := fun u ↦ NormedSpace.exp (u • (-A)) *ᵥ z u
  have hw_deriv : ∀ u : ℝ, ∀ i : V, HasDerivAt (fun s ↦ w s i) 0 u := fun u i ↦ by
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : V, NormedSpace.exp (s • (-A)) i j * z s j)
        (∑ j : V, ((NormedSpace.exp (u • (-A)) * (-A)) i j * z u j +
          NormedSpace.exp (u • (-A)) i j * (A *ᵥ z u) j)) u :=
      HasDerivAt.fun_sum fun j _ ↦
        (Matrix.hasDerivAt_exp_smul_const_apply (-A) u i j).fun_mul ((hasDerivAt_pi.mp (hz u)) j)
    have hzero : (∑ j : V, ((NormedSpace.exp (u • (-A)) * (-A)) i j * z u j +
        NormedSpace.exp (u • (-A)) i j * (A *ᵥ z u) j)) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ j : V, (NormedSpace.exp (u • (-A)) * (-A)) i j * z u j) =
          -((NormedSpace.exp (u • (-A)) * A) *ᵥ z u) i := by simp [Matrix.mulVec, dotProduct]
      have h2 : (∑ j : V, NormedSpace.exp (u • (-A)) i j * (A *ᵥ z u) j) =
          ((NormedSpace.exp (u • (-A)) * A) *ᵥ z u) i := by rw [← Matrix.mulVec_mulVec]; rfl
      rw [h1, h2, neg_add_cancel]
    exact hzero ▸ hsum
  have hw_const : w t = z 0 := funext fun i ↦ by
    simpa [w, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using
      is_const_of_deriv_eq_zero (fun u ↦ (hw_deriv u i).differentiableAt)
        (fun u ↦ (hw_deriv u i).deriv) t 0
  calc z t = (NormedSpace.exp (t • A) * NormedSpace.exp (-(t • A))) *ᵥ z t := by
          rw [Matrix.exp_mul_exp_neg, Matrix.one_mulVec]
    _ = NormedSpace.exp (t • A) *ᵥ w t := by rw [← smul_neg, Matrix.mulVec_mulVec]
    _ = NormedSpace.exp (t • A) *ᵥ z 0 := by rw [hw_const]
/-- **Uniqueness of the survival ODE solution**: if `z 0 = 1` and `z' = G.laplaceMatrix *ᵥ z`, then
`z t = G.survivalVec t` for all `t : ℝ`. -/
theorem eq_survivalVec_of_hasDerivAt (G : ReservoirNetwork V) {z : ℝ → V → ℝ}
    (hz0 : z 0 = 1) (hz : ∀ t : ℝ, HasDerivAt z (G.laplaceMatrix *ᵥ z t) t) (t : ℝ) :
    z t = G.survivalVec t := by
  classical rw [G.eq_exp_laplaceMatrix_mulVec_of_hasDerivAt hz t, hz0, G.survivalVec_eq_exp_mulVec]
private lemma exp_laplaceMatrix_mulVec_of_eigenvector [DecidableEq V] (G : ReservoirNetwork V)
    {v : V → ℝ} {μ : ℝ} (heig : G.laplaceMatrix *ᵥ v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • G.laplaceMatrix) *ᵥ v = Real.exp (μ * t) • v := by
  symm
  refine (G.eq_exp_laplaceMatrix_mulVec_of_hasDerivAt
    (z := fun u : ℝ ↦ Real.exp (μ * u) • v) (fun u ↦ hasDerivAt_pi.mpr fun i ↦ ?_) t).trans
    (by simp)
  have hmul : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s) * v i) (Real.exp (μ * u) * μ * v i) u :=
    (by simpa using ((hasDerivAt_id' u).const_mul μ).exp : HasDerivAt _ _ u).mul_const (v i)
  have hrhs : Real.exp (μ * u) * μ * v i = (G.laplaceMatrix *ᵥ (Real.exp (μ * u) • v)) i := by
    rw [Matrix.mulVec_smul, heig, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  exact hrhs ▸ hmul
/-- The squared Euclidean norm `‖z(t)‖² = G.survivalVec t ⬝ᵥ G.survivalVec t`. -/
noncomputable def survivalNormSq (G : ReservoirNetwork V) (t : ℝ) : ℝ :=
  G.survivalVec t ⬝ᵥ G.survivalVec t
/-- Definitional expansion of `ReservoirNetwork.survivalNormSq`. -/
theorem survivalNormSq_def (G : ReservoirNetwork V) (t : ℝ) :
    G.survivalNormSq t = G.survivalVec t ⬝ᵥ G.survivalVec t := rfl
/-- Nonnegativity of `G.survivalNormSq t` for every `t : ℝ`. -/
theorem survivalNormSq_nonneg (G : ReservoirNetwork V) (t : ℝ) : 0 ≤ G.survivalNormSq t :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (G.survivalVec t i)
/-- At `t = 0`, `G.survivalNormSq 0 = Fintype.card V`. -/
@[simp, grind =] theorem survivalNormSq_zero (G : ReservoirNetwork V) :
    G.survivalNormSq 0 = (Fintype.card V : ℝ) := by simp [survivalNormSq_def, dotProduct]
/-- Continuity of `t ↦ G.survivalNormSq t`. -/
theorem continuous_survivalNormSq (G : ReservoirNetwork V) : Continuous G.survivalNormSq :=
  G.continuous_survivalVec.dotProduct G.continuous_survivalVec
/-- **Spectral Parseval expansion** of `G.survivalNormSq t`:
`‖z(t)‖² = ∑ k, exp(-2 λ_k t) * ⟨ψ_k, 1⟩²`, where `(λ_k, ψ_k)` is the spectral eigenbasis of
`-G.laplaceMatrix`. -/
theorem survivalNormSq_eq_sum_eigenvalues [DecidableEq V] (G : ReservoirNetwork V) (t : ℝ) :
    G.survivalNormSq t =
      ∑ k : V, Real.exp (-2 * G.isHermitian_neg_laplaceMatrix.eigenvalues k * t) *
        (⇑(G.isHermitian_neg_laplaceMatrix.eigenvectorBasis k) ⬝ᵥ (1 : V → ℝ)) ^ 2 := by
  set hH := G.isHermitian_neg_laplaceMatrix; set b := hH.eigenvectorBasis
  set z : EuclideanSpace ℝ V := WithLp.toLp 2 (G.survivalVec t)
  have hparseval : G.survivalNormSq t = ∑ k : V, ⟪b k, z⟫ ^ 2 := by
    have hnorm : ‖z‖ ^ 2 = G.survivalNormSq t := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [z, survivalNormSq_def, dotProduct, sq]
    have hsum := b.sum_sq_norm_inner_right z; simp_rw [Real.norm_eq_abs, sq_abs] at hsum; linarith
  rw [hparseval]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heig_k : G.laplaceMatrix *ᵥ ⇑(b k) = (-hH.eigenvalues k) • ⇑(b k) := by
    have h := hH.mulVec_eigenvectorBasis k
    rwa [Matrix.neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at h
  have hinner : ⟪b k, z⟫ = Real.exp (-hH.eigenvalues k * t) * (⇑(b k) ⬝ᵥ (1 : V → ℝ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change ⇑(b k) ⬝ᵥ G.survivalVec t = _
    rw [G.survivalVec_eq_exp_mulVec, ← ((G.isSymm_laplaceMatrix.smul t).exp).dotProduct_mulVec_comm,
      exp_laplaceMatrix_mulVec_of_eigenvector G heig_k t, dotProduct_smul, smul_eq_mul,
      dotProduct_comm]
  rw [hinner, mul_pow, ← Real.exp_nat_mul]; ring_nf
/-- `G.survivalNormSq` is antitone (nonincreasing) on `[0, ∞)`. -/
theorem antitoneOn_survivalNormSq (G : ReservoirNetwork V) :
    AntitoneOn G.survivalNormSq (Set.Ici 0) := by
  classical
  intro s hs t ht hst; have hs0 : 0 ≤ s := hs; have ht0 : 0 ≤ t := ht
  rw [G.survivalNormSq_eq_sum_eigenvalues s, G.survivalNormSq_eq_sum_eigenvalues t]
  refine Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  nlinarith [G.posSemidef_neg_laplaceMatrix.eigenvalues_nonneg k]
/-- Exact projection `G.perronVec ⬝ᵥ G.survivalVec t = exp(-G.spectralParam * t) * ⟨ψ, 1⟩`. -/
theorem perronVec_dotProduct_survivalVec {G : ReservoirNetwork V} (hconn : G.IsConnected) (t : ℝ) :
    G.perronVec ⬝ᵥ G.survivalVec t =
      Real.exp (-G.spectralParam * t) * (G.perronVec ⬝ᵥ (1 : V → ℝ)) := by
  classical
  rw [G.survivalVec_eq_exp_mulVec, ← ((G.isSymm_laplaceMatrix.smul t).exp).dotProduct_mulVec_comm,
    exp_laplaceMatrix_mulVec_of_eigenvector G (G.laplaceMatrix_mulVec_perronVec hconn) t,
    dotProduct_smul, smul_eq_mul, dotProduct_comm]
/-- **Lower Perron survival bound**: `(G.perronVec ⬝ᵥ 1) ^ 2 * exp(-2 λ t) ≤ G.survivalNormSq t`. -/
theorem perron_mul_exp_le_survivalNormSq {G : ReservoirNetwork V} (hconn : G.IsConnected) (t : ℝ) :
    (G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2 * Real.exp (-2 * G.spectralParam * t) ≤
      G.survivalNormSq t := by
  have hcs := sq_dotProduct_le_mul G.perronVec (G.survivalVec t)
  rw [G.perronVec_dotProduct_survivalVec hconn t, G.perronVec_dotProduct_self hconn, one_mul,
    ← survivalNormSq_def, mul_pow, ← Real.exp_nat_mul] at hcs
  have heq : (G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2 * Real.exp (-2 * G.spectralParam * t) =
      Real.exp (2 * (-G.spectralParam * t)) * (G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2 := by ring_nf
  exact heq.trans_le (by simpa using hcs)
/-- **Upper spectral survival bound**: `G.survivalNormSq t ≤ |V| * exp(-2 λ t)` for `t ≥ 0`. -/
theorem survivalNormSq_le_card_mul_exp (G : ReservoirNetwork V) {t : ℝ} (ht : 0 ≤ t) :
    G.survivalNormSq t ≤ (Fintype.card V : ℝ) * Real.exp (-2 * G.spectralParam * t) := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [survivalNormSq_def, dotProduct]
  · rw [G.survivalNormSq_eq_sum_eigenvalues t]; set hH := G.isHermitian_neg_laplaceMatrix
    have h0 := G.survivalNormSq_eq_sum_eigenvalues 0
    simp only [mul_zero, Real.exp_zero, one_mul, survivalNormSq_zero] at h0
    rw [h0, mul_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have hle : G.spectralParam ≤ hH.eigenvalues k := by
      rw [spectralParam_def, Matrix.IsSymm.minEigenvalue_def]
      exact csInf_le (Set.finite_range _).bddBelow ⟨k, rfl⟩
    nlinarith
/-- **Half-time survival identity**: `G.survivalVec t ⬝ᵥ 1 = G.survivalNormSq (t / 2)`. -/
theorem survivalVec_dotProduct_one (G : ReservoirNetwork V) (t : ℝ) :
    G.survivalVec t ⬝ᵥ (1 : V → ℝ) = G.survivalNormSq (t / 2) := by
  classical
  have hhalf : (1 / 2 : ℝ) • (t • G.laplaceMatrix) = (t / 2) • G.laplaceMatrix := by
    rw [smul_smul]; ring_nf
  rw [G.survivalVec_eq_exp_mulVec, Matrix.exp_eq_mul_exp_half (t • G.laplaceMatrix), hhalf,
    ← Matrix.mulVec_mulVec, dotProduct_comm,
    ← ((G.isSymm_laplaceMatrix.smul (t / 2)).exp).dotProduct_mulVec_comm,
    ← G.survivalVec_eq_exp_mulVec (t / 2), ← survivalNormSq_def]
end QuasiStationary

end ReservoirNetwork

end Papers.arxiv_2201_03463
