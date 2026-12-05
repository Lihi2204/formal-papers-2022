module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Inherent Symmetries of
   graphs, paths, and Traveling Salesperson Problems", arXiv:2204.11987 (v1),
   https://arxiv.org/abs/2204.11987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Papers.arxiv_2204_11987.EdgeSpaces

/-!
# Weighted Walks, Cycles, and Hamiltonian Tours on Complete Graphs

This module defines the weighted walk length `walkLength` on `SimpleGraph.Walk`, proves its
linearity, rotation, reversal, and symmetric/skew decomposition laws, constructs canonical
3-cycles and 4-cycles in `(⊤ : SimpleGraph V)`, and includes a concrete `Fin 3` sanity witness.

## Main declarations

- **Weighted walk lengths**: `walkLength`, `walkLength_rotate`, `walkLength_reverse_of_isSkew`,
  `walkLength_reverse_of_isSymm`, `walkLength_symPartFun_add_skewPartFun`.
- **Canonical complete-graph cycles**: `completeThreeCycle`, `isCycle_completeThreeCycle`,
  `support_toFinset_completeThreeCycle`, `walkLength_completeThreeCycle`,
  `completeFourCycle`, `isCycle_completeFourCycle`, `support_toFinset_completeFourCycle`,
  `walkLength_completeFourCycle`.
- **Concrete witness**: `exists_nontrivial_symEdge_skewEdge_fin3`.

## Source correspondence

Foundational walk and cycle primitives corresponding to `main.tex`
(`arXiv:2204.11987v1`):
- Weighted path and closed-path lengths (Sections 2–4).
- Complete-graph 3-cycles and 4-cycles used in `def: path independent`, `thm: st`,
  `def: S cpi`, and `thm: s cyclic basis`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_11987

open WeightedGraph

/-! ### Weighted Walks and Complete-Graph Cycles -/

section WeightedWalks

variable {V : Type*}

/-- The weighted length of a graph walk `p : G.Walk u v` with respect to an edge weight
`w : V → V → ℝ`, given by summing `w d.fst d.snd` over the darts of `p`. -/
@[expose] def walkLength (w : V → V → ℝ) {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : ℝ :=
  (p.darts.map fun d ↦ w d.fst d.snd).sum

lemma walkLength_def (w : V → V → ℝ) {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkLength w p = (p.darts.map fun d ↦ w d.fst d.snd).sum := rfl

@[simp] lemma walkLength_nil (w : V → V → ℝ) {G : SimpleGraph V} (u : V) :
    walkLength w (SimpleGraph.Walk.nil : G.Walk u u) = 0 := rfl

@[simp] lemma walkLength_cons (w : V → V → ℝ) {G : SimpleGraph V} {u v x : V}
    (h : G.Adj u v) (p : G.Walk v x) :
    walkLength w (SimpleGraph.Walk.cons h p) = w u v + walkLength w p := rfl

@[simp] lemma walkLength_append (w : V → V → ℝ) {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (q : G.Walk v x) :
    walkLength w (p.append q) = walkLength w p + walkLength w q := by
  simp [walkLength_def]

@[simp] lemma walkLength_copy (w : V → V → ℝ) {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkLength w (p.copy hu hv) = walkLength w p := by
  simp [walkLength_def]

@[simp] lemma walkLength_mapLe (w : V → V → ℝ) {G G' : SimpleGraph V} (h : G ≤ G')
    {u v : V} (p : G.Walk u v) :
    walkLength w (p.mapLe h) = walkLength w p := by
  simp [walkLength_def, List.map_map, Function.comp_def]

@[simp] lemma walkLength_transfer (w : V → V → ℝ) {G H : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : ∀ e, e ∈ p.edges → e ∈ H.edgeSet) :
    walkLength w (p.transfer H hp) = walkLength w p := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    have hq := ih (fun e he ↦ hp e (List.mem_cons_of_mem _ he))
    change w a b + walkLength w (q.transfer H _) = w a b + walkLength w q
    rw [hq]

@[simp] lemma walkLength_zero {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkLength (0 : V → V → ℝ) p = 0 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp] lemma walkLength_add (w₁ w₂ : V → V → ℝ) {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    walkLength (w₁ + w₂) p = walkLength w₁ p + walkLength w₂ p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]; ring

@[simp] lemma walkLength_sub (w₁ w₂ : V → V → ℝ) {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    walkLength (w₁ - w₂) p = walkLength w₁ p - walkLength w₂ p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]; ring

@[simp] lemma walkLength_neg (w : V → V → ℝ) {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    walkLength (-w) p = -walkLength w p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]; ring

@[simp] lemma walkLength_smul (c : ℝ) (w : V → V → ℝ) {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    walkLength (c • w) p = c * walkLength w p := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]; ring

@[simp] lemma walkLength_sum {ι : Type*} (s : Finset ι) (f : ι → V → V → ℝ)
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkLength (∑ i ∈ s, f i) p = ∑ i ∈ s, walkLength (f i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Rotating a closed walk preserves its weighted walk length. -/
@[simp] theorem walkLength_rotate [DecidableEq V] (w : V → V → ℝ) {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (v : V) (hv : v ∈ p.support) :
    walkLength w (p.rotate v hv) = walkLength w p := by
  rw [walkLength_def, walkLength_def]
  exact ((p.rotate_darts v hv).perm.map (fun d ↦ w d.fst d.snd)).sum_eq

/-- Reversing a walk negates its weighted walk length for skew-symmetric edge fields. -/
theorem walkLength_reverse_of_isSkew {w : V → V → ℝ} (hw : IsSkewEdgeField w)
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkLength w p.reverse = -walkLength w p := by
  induction p with
  | nil => simp
  | @cons a b _ _ q ih =>
    simp only [SimpleGraph.Walk.reverse_cons, walkLength_append, walkLength_cons, walkLength_nil,
      add_zero, ih]
    rw [hw b a]
    ring

/-- Reversing a walk preserves its weighted walk length for symmetric edge weights. -/
theorem walkLength_reverse_of_isSymm {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i)
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkLength w p.reverse = walkLength w p := by
  induction p with
  | nil => simp
  | @cons a b _ _ q ih =>
    simp only [SimpleGraph.Walk.reverse_cons, walkLength_append, walkLength_cons, walkLength_nil,
      add_zero, ih, hw b a]
    ring

/-- Decomposition of weighted walk length into symmetric and skew-symmetric parts. -/
theorem walkLength_symPartFun_add_skewPartFun (w : V → V → ℝ)
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkLength w p = walkLength (symPartFun w) p + walkLength (skewPartFun w) p := by
  rw [← walkLength_add, symPartFun_add_skewPartFun]

/-- Explicit 3-cycle `a → b → c → a` in the complete graph `(⊤ : SimpleGraph V)`. -/
@[expose] def completeThreeCycle (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (⊤ : SimpleGraph V).Walk a a :=
  SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hca .nil))

lemma isCycle_completeThreeCycle (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (completeThreeCycle a b c hab hbc hca).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨?_⟩, by simp [completeThreeCycle], ?_⟩
  · simp [completeThreeCycle, SimpleGraph.Walk.edges, hab, hbc, hca, hab.symm, hca.symm]
  · simp [completeThreeCycle, hbc, hca, hab.symm]

@[simp] lemma support_completeThreeCycle (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (completeThreeCycle a b c hab hbc hca).support = [a, b, c, a] := rfl

lemma support_toFinset_completeThreeCycle [DecidableEq V] (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (completeThreeCycle a b c hab hbc hca).support.toFinset = {a, b, c} := by
  ext x
  simp only [support_completeThreeCycle, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

@[simp] lemma walkLength_completeThreeCycle (w : V → V → ℝ) (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    walkLength w (completeThreeCycle a b c hab hbc hca) = w a b + w b c + w c a := by
  simp [completeThreeCycle, add_assoc]

/-- Explicit 4-cycle `a → b → c → d → a` in the complete graph `(⊤ : SimpleGraph V)`. -/
@[expose] def completeFourCycle (a b c d : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    (⊤ : SimpleGraph V).Walk a a :=
  SimpleGraph.Walk.cons hab
    (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hcd
        (SimpleGraph.Walk.cons hda .nil)))

lemma isCycle_completeFourCycle (a b c d : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (hac : a ≠ c) (hbd : b ≠ d) :
    (completeFourCycle a b c d hab hbc hcd hda).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨?_⟩, by simp [completeFourCycle], ?_⟩
  · simp [completeFourCycle, SimpleGraph.Walk.edges, hab, hab.symm, hbc, hcd, hda,
      hda.symm, hac, hac.symm, hbd]
  · simp [completeFourCycle, hbc, hbd, hab.symm, hcd, hac.symm, hda]

@[simp] lemma support_completeFourCycle (a b c d : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    (completeFourCycle a b c d hab hbc hcd hda).support = [a, b, c, d, a] := rfl

lemma support_toFinset_completeFourCycle [DecidableEq V] (a b c d : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    (completeFourCycle a b c d hab hbc hcd hda).support.toFinset = {a, b, c, d} := by
  ext x
  simp only [support_completeFourCycle, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

@[simp] lemma walkLength_completeFourCycle (w : V → V → ℝ) (a b c d : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    walkLength w (completeFourCycle a b c d hab hbc hcd hda) =
      w a b + w b c + w c d + w d a := by
  simp [completeFourCycle, add_assoc]

/-- Express `walkLength w p` as the sum over `k : Fin p.length` of
`w (p.getVert k.1) (p.getVert (k.1 + 1))`. -/
theorem walkLength_eq_sum_getVert (w : V → V → ℝ) {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    walkLength w p = ∑ k : Fin p.length, w (p.getVert k.1) (p.getVert (k.1 + 1)) := by
  induction p with
  | nil => rw [walkLength_nil, SimpleGraph.Walk.length_nil]; simp
  | @cons a b c h q ih =>
    rw [walkLength_cons, ih, SimpleGraph.Walk.length_cons, Fin.sum_univ_succ]
    simp

private def cycleHom {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) :
    SimpleGraph.cycleGraph (n - 3 + 3) →g (⊤ : SimpleGraph V) where
  toFun i := σ ⟨i.1, by omega⟩
  map_rel' {a b} hab := σ.injective.ne (fun h ↦ hab.ne (Fin.ext (Fin.mk.inj h)))

private lemma bijective_cycleHom {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) :
    Function.Bijective (cycleHom hn σ) := by
  have hfn : (cycleHom hn σ : Fin (n - 3 + 3) → V) =
      ((Fin.castOrderIso (by omega : n - 3 + 3 = n)).toEquiv.trans σ) := by
    ext i; rfl
  rw [hfn]
  exact Equiv.bijective _

private lemma cycleHom_zero {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) :
    cycleHom hn σ 0 = σ ⟨0, by omega⟩ := rfl

/-- Map the reversed canonical cycle `(SimpleGraph.cycleGraph.cycle (n - 3)).reverse` along a
vertex equivalence `σ : Fin n ≃ V` (for `n ≥ 3`) to obtain the Hamiltonian cycle
`σ 0 → σ 1 → ⋯ → σ (n - 1) → σ 0` in `(⊤ : SimpleGraph V)`. -/
def cycleOfEquiv {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) :
    (⊤ : SimpleGraph V).Walk (σ ⟨0, by omega⟩) (σ ⟨0, by omega⟩) :=
  (((SimpleGraph.cycleGraph.cycle (n - 3)).reverse).map (cycleHom hn σ)).copy
    (cycleHom_zero hn σ) (cycleHom_zero hn σ)

lemma isHamiltonianCycle_cycleOfEquiv [DecidableEq V] {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) :
    (cycleOfEquiv hn σ).IsHamiltonianCycle := by
  classical
  rw [cycleOfEquiv, SimpleGraph.Walk.isHamiltonianCycle_copy]
  exact ((SimpleGraph.Walk.IsHamiltonianCycle.cycleGraph_cycle (n - 3)).reverse).map
    (bijective_cycleHom hn σ)

lemma walkLength_cycleOfEquiv (w : V → V → ℝ) {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) :
    walkLength w (cycleOfEquiv hn σ) =
      ∑ k : Fin n, w (σ k) (σ ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  let m := n - 3
  have hm : m + 3 = n := by omega
  let p := ((SimpleGraph.cycleGraph.cycle m).reverse).map (cycleHom hn σ)
  have hlen : p.length = n := by simp [p, m, hm]
  rw [cycleOfEquiv, walkLength_copy]
  change walkLength w p = _
  rw [walkLength_eq_sum_getVert]
  have hget : ∀ j : ℕ, j ≤ n →
      p.getVert j = σ ⟨j % n, Nat.mod_lt _ (by omega)⟩ := fun j hj ↦ by
    have hj' : m + 3 - j ≤ m + 3 := Nat.sub_le _ _
    rw [SimpleGraph.Walk.getVert_map, SimpleGraph.Walk.getVert_reverse,
      SimpleGraph.cycleGraph.length_cycle, SimpleGraph.cycleGraph.getVert_cycle hj']
    have hsub : m + 3 - (m + 3 - j) = j := Nat.sub_sub_self (by omega)
    change σ ⟨(m + 3 - (m + 3 - j)) % (m + 3), _⟩ = σ ⟨j % n, _⟩
    congr 1
    apply Fin.ext
    dsimp only
    rw [hsub, hm]
  refine Fintype.sum_equiv (finCongr hlen) _ (fun k : Fin n ↦
      w (σ k) (σ ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) fun k ↦ ?_
  have hklt : k.1 < n := lt_of_lt_of_eq k.2 hlen
  have hk0 : p.getVert k.1 = σ (Fin.cast hlen k) :=
    (hget k.1 hklt.le).trans (congrArg σ (Fin.ext (by simp [Nat.mod_eq_of_lt hklt])))
  have hk1 : p.getVert (k.1 + 1) = σ ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
    hget (k.1 + 1) hklt
  simp [hk0, hk1]

end WeightedWalks

/-! ### Nontrivial Sanity Witness on `Fin 3` -/

section Witness

private def fin3AsymWeight (i j : Fin 3) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 4
  else 2

/-- Nontrivial sanity witness on `Fin 3`: an asymmetric zero-diagonal weight splits into nonzero
symmetric and skew-symmetric components in `symEdgeSubmodule (Fin 3)` and
`skewEdgeSubmodule (Fin 3)` (both of dimension $3$, summing to dimension $6$), and a concrete
complete $3$-cycle exhibits the walk-length decomposition and skew-reversal negation. -/
theorem exists_nontrivial_symEdge_skewEdge_fin3 :
    ∃ (w : Fin 3 → Fin 3 → ℝ) (c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0),
      edgeVec w ∈ zeroDiagEdgeSubmodule (Fin 3) ∧
      (symPartCLM (Fin 3) (edgeVec w) : EuclideanSpace ℝ (Fin 3 × Fin 3)) ∈
        symEdgeSubmodule (Fin 3) ∧
      (skewPartCLM (Fin 3) (edgeVec w) : EuclideanSpace ℝ (Fin 3 × Fin 3)) ∈
        skewEdgeSubmodule (Fin 3) ∧
      (symPartCLM (Fin 3) (edgeVec w) : EuclideanSpace ℝ (Fin 3 × Fin 3)) ≠ 0 ∧
      (skewPartCLM (Fin 3) (edgeVec w) : EuclideanSpace ℝ (Fin 3 × Fin 3)) ≠ 0 ∧
      c.IsCycle ∧
      walkLength w c = walkLength (symPartFun w) c + walkLength (skewPartFun w) c ∧
      walkLength (skewPartFun w) c.reverse = -walkLength (skewPartFun w) c ∧
      walkLength w c = 12 ∧
      walkLength (skewPartFun w) c = 3 := by
  let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    completeThreeCycle (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  have hw_diag : ∀ i : Fin 3, fin3AsymWeight i i = 0 := fun i ↦ by simp [fin3AsymWeight]
  have hmem : edgeVec fin3AsymWeight ∈ zeroDiagEdgeSubmodule (Fin 3) :=
    edgeVec_mem_zeroDiagEdgeSubmodule_iff.mpr hw_diag
  have hsym_ne : (symPartCLM (Fin 3) (edgeVec fin3AsymWeight) :
      EuclideanSpace ℝ (Fin 3 × Fin 3)) ≠ 0 := by
    intro h0
    have h01 := congrArg (fun p : EuclideanSpace ℝ (Fin 3 × Fin 3) ↦ p (0, 1)) h0
    simp [symPartCLM_apply_of_mem_zeroDiag hmem, symPartFun_apply, fin3AsymWeight] at h01
    norm_num at h01
  have hskew_ne : (skewPartCLM (Fin 3) (edgeVec fin3AsymWeight) :
      EuclideanSpace ℝ (Fin 3 × Fin 3)) ≠ 0 := by
    intro h0
    have h01 := congrArg (fun p : EuclideanSpace ℝ (Fin 3 × Fin 3) ↦ p (0, 1)) h0
    simp [skewPartCLM_apply, skewPartFun_apply, fin3AsymWeight] at h01
    norm_num at h01
  refine ⟨fin3AsymWeight, c, hmem, (symPartCLM (Fin 3) _).2, (skewPartCLM (Fin 3) _).2,
    hsym_ne, hskew_ne, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCycle_completeThreeCycle (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  · exact walkLength_symPartFun_add_skewPartFun fin3AsymWeight c
  · exact walkLength_reverse_of_isSkew (isSkewEdgeField_skewPartFun fin3AsymWeight) c
  · simp [c, fin3AsymWeight]; norm_num
  · simp [c, skewPartFun_apply, fin3AsymWeight]; norm_num

end Witness

end Papers.arxiv_2204_11987
