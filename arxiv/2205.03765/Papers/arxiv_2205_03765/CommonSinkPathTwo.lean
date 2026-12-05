module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Properties of symbolic powers of edge ideals of weighted oriented graphs", arXiv:2205.03765,
   https://arxiv.org/abs/2205.03765v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03765.NaturallyOrientedPaths

import Mathlib.Data.Fin.VecNotation

/-!
# Two-Vertex Common-Sink Oriented Paths: Weight-Drop Obstruction and Refutations

Formalizes the weight-drop obstruction for `commonSinkPathTwo m n` together with
a standard-Lean-axioms refutation on `commonSinkPathTwo 3 2` with weights `![1, 1, 2, 1, 1, 2, 1]`
at `s = 3` disproving Theorems `\label{path7.}`, `\label{path6.}` (1)–(2), and
`\label{path6r}` (1)–(2).

## Main declarations

- **Weight-drop obstruction**:
  `assocSymbolicPow_ne_pow_of_commonSinkPathTwo_drop`.
- **Counterexample and non-vacuity witness**:
  `refutePathTwoWeight`, `refutePathTwoWeight_def`, `refutePathTwoWeight_apply`,
  `commonSinkPathTwo_three_two_satisfies_path7_dot_hypotheses`,
  `assocSymbolicPow_three_ne_pow_refutePathTwo`.
- **Refutations**:
  `not_theorem_path7_dot`, `not_theorem_path7r`,
  `not_theorem_path6_dot_part1`, `not_theorem_path6_dot_part2`,
  `not_theorem_path6r_part1`, `not_theorem_path6r_part2`.

## Source correspondence

Formalizes Lemma 5.9 and disproves Theorem 5.8,
Theorem 5.10, Theorem 5.11 parts (1)–(2), and
Theorem 5.12 parts (1)–(2) of Mousumi Mandal and Dipak Kumar Pradhan,
*Properties of symbolic powers of edge ideals of weighted oriented graphs*, `arXiv:2205.03765v1`.

## Source formalization notes

- Theorem 5.8, Theorem 5.10, Theorem 5.11
  parts (1)–(2), and Theorem 5.12 parts (1)–(2) in `arXiv:2205.03765v1` are
  false on `commonSinkPathTwo 3 2` with weights `refutePathTwoWeight = ![1, 1, 2, 1, 1, 2, 1]`
  (and via bridge-edge flip and arm-swap symmetry on `commonSinkPathOne 3 3`), where the monomial
  with exponent `(1, 0, 0, 1, 2, 2, 1)` belongs to `I(D)^{(3)} \ I(D)^3`.
-/

public section

namespace Papers.arxiv_2205_03765

/-! ### 1. Local bridge-flip and arm-swap symmetry helpers -/

section LocalSymmetry

private def commonSinkPathTwoFlipEdge (m n : ℕ) : Digraph (Fin (m + 2 + n)) where
  Adj u v := (u.val < m ∧ u.val + 1 = v.val) ∨ (m ≤ v.val ∧ v.val + 1 = u.val)

private lemma commonSinkPathTwoFlipEdge_adj (m n : ℕ) (u v : Fin (m + 2 + n)) :
    (commonSinkPathTwoFlipEdge m n).Adj u v ↔
      (u.val < m ∧ u.val + 1 = v.val) ∨ (m ≤ v.val ∧ v.val + 1 = u.val) := .rfl

private def commonSinkPathTwoFlipEdgeIso (m n : ℕ) :
    (commonSinkPathTwoFlipEdge m n).Iso (commonSinkPathTwo n m) where
  toFun u := ⟨m + 1 + n - u.val, by omega⟩
  invFun v := ⟨m + 1 + n - v.val, by omega⟩
  left_inv u := Fin.ext (by dsimp; omega)
  right_inv v := Fin.ext (by dsimp; omega)
  map_rel_iff' := by
    intro u v; simp only [commonSinkPathTwoFlipEdge_adj, commonSinkPathTwo_adj]; dsimp; omega

private lemma assocSymbolicPow_commonSinkPathTwo_swap_iff (R : Type*) [CommRing R] [IsDomain R]
    {m n : ℕ} {w : Fin (m + 2 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathTwo m n) w)
    (hwz₁ : w (zOneVertexTwo m n) = 1) (hwz₂ : w (sinkVertexTwo m n) = 1) (s : ℕ) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w) s =
        MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w ^ s ↔
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo n m)
          (fun u ↦ w ⟨m + 1 + n - u.val, by omega⟩)) s =
        MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo n m)
          (fun u ↦ w ⟨m + 1 + n - u.val, by omega⟩) ^ s := by
  have hflip := assocSymbolicPow_eq_pow_iff_of_edge_flip_trivial R
    (D₁ := commonSinkPathTwo m n) (D₂ := commonSinkPathTwoFlipEdge m n) (w := w)
    (fun u v huv ↦ by
      rw [commonSinkPathTwo_adj] at huv
      by_cases hum : u.val = m
      · right
        have hu : u = zOneVertexTwo m n := Fin.ext (by rw [val_zOneVertexTwo]; exact hum)
        have hv : v = sinkVertexTwo m n := Fin.ext (by rw [val_sinkVertexTwo]; omega)
        exact ⟨by rw [commonSinkPathTwoFlipEdge_adj]; omega, hu ▸ hwz₁, hv ▸ hwz₂⟩
      · left; rw [commonSinkPathTwoFlipEdge_adj]; omega)
    (fun u v huv ↦ by
      rw [commonSinkPathTwoFlipEdge_adj] at huv
      by_cases hvm : v.val = m ∧ u.val = m + 1
      · right
        have hu : u = sinkVertexTwo m n := Fin.ext (by rw [val_sinkVertexTwo]; exact hvm.2)
        have hv : v = zOneVertexTwo m n := Fin.ext (by rw [val_zOneVertexTwo]; exact hvm.1)
        exact ⟨by rw [commonSinkPathTwo_adj]; omega, hu ▸ hwz₂, hv ▸ hwz₁⟩
      · left; rw [commonSinkPathTwo_adj]; omega) s
  rw [hflip]
  have hD_flip : IsWeightedOrientedGraph (commonSinkPathTwoFlipEdge m n) w := by
    rw [isWeightedOrientedGraph_iff]
    refine ⟨fun u v huv hvu ↦ by rw [commonSinkPathTwoFlipEdge_adj] at huv hvu; omega,
      hD.one_le_weight, fun v hv ↦ ?_⟩
    by_cases hv2 : v = sinkVertexTwo m n
    · exact hv2 ▸ hwz₂
    · refine hD.weight_eq_one_of_isSource (Digraph.isSource_iff.mpr fun u huv ↦ ?_)
      have hv_ne : v.val ≠ m + 1 := fun h ↦ hv2 (Fin.ext (by rw [val_sinkVertexTwo]; exact h))
      rw [commonSinkPathTwo_adj] at huv
      exact hv.not_adj u (by rw [commonSinkPathTwoFlipEdge_adj]; omega)
  let φ := commonSinkPathTwoFlipEdgeIso m n
  let w' : Fin (n + 2 + m) → ℕ := fun u ↦ w ⟨m + 1 + n - u.val, by omega⟩
  have hwφ : ∀ u : Fin (m + 2 + n), w u = w' (φ u) := fun u ↦ by
    dsimp [w', φ, commonSinkPathTwoFlipEdgeIso]; congr 1; exact Fin.ext (by dsimp; omega)
  have hD' : IsWeightedOrientedGraph (commonSinkPathTwo n m) w' := by
    rw [isWeightedOrientedGraph_iff]
    exact ⟨isOriented_commonSinkPathTwo n m, fun _ ↦ hD.one_le_weight _, fun u hu ↦
      hD_flip.weight_eq_one_of_isSource ((Digraph.Iso.isSource_iff φ.symm).mpr hu)⟩
  exact assocSymbolicPow_eq_pow_iff_of_iso R φ hD_flip hD' hwφ s

private def commonSinkPathOneSwapIsoLocal (m n : ℕ) :
    (commonSinkPathOne m n).Iso (commonSinkPathOne n m) where
  toFun u := ⟨m + n - u.val, by omega⟩
  invFun v := ⟨m + n - v.val, by omega⟩
  left_inv u := Fin.ext (by dsimp; omega)
  right_inv v := Fin.ext (by dsimp; omega)
  map_rel_iff' := by
    intro u v; simp only [commonSinkPathOne_adj]; dsimp; constructor <;> intro h <;> omega

end LocalSymmetry

/-! ### 2. Weight-drop obstruction -/

section LemmaPath7

private lemma assocSymbolicPow_three_ne_pow_of_commonSinkPathTwo_left_drop (R : Type*)
    [CommRing R] [IsDomain R] {m n : ℕ} {w : Fin (m + 2 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathTwo m n) w)
    {l : Fin m} (hl₀ : 0 < l.val) (hl₁ : l.val + 1 < m)
    (hwl : 2 ≤ w (yVertexTwo m n l)) (hwl1 : w (yVertexTwo m n ⟨l.val + 1, by omega⟩) = 1) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w) 3 ≠
      MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w ^ 3 := by
  let p : ℕ := l.val + 4
  let T : Set (Fin (m + 2 + n)) := {i | i.val < p}
  let D' := (commonSinkPathTwo m n).induce T
  let w' := inducedWeight (commonSinkPathTwo m n) w T
  have hpred : ∀ {u v : T}, D'.Adj u v → u.1.val + 1 = v.1.val := by
    intro u v huv
    rw [Digraph.induce_adj, commonSinkPathTwo_adj] at huv
    have hu : u.1.val < p := u.2
    omega
  have hin : (commonSinkPathTwo m n).inNeighborSet ⟨p - 2, by omega⟩ ∩
      nontrivialWeightVertices w = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff, commonSinkPathTwo_adj,
      mem_nontrivialWeightVertices_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hu hwu
    have hu_eq : u = yVertexTwo m n ⟨l.val + 1, by omega⟩ :=
      Fin.ext (by simp [p] at hu ⊢; omega)
    rw [hu_eq, hwl1] at hwu; omega
  refine assocSymbolicPow_ne_pow_of_prefix_path R (n := p) (by omega) (by omega) hD
    (isOrientationOf_commonSinkPathTwo m n) hin ?_
  let v₀ : T := ⟨⟨l.val - 1, by omega⟩, by change l.val - 1 < p; omega⟩
  let v₁ : T := ⟨⟨l.val, by omega⟩, by change l.val < p; omega⟩
  let v₂ : T := ⟨⟨l.val + 1, by omega⟩, by change l.val + 1 < p; omega⟩
  let v₃ : T := ⟨⟨l.val + 2, by omega⟩, by change l.val + 2 < p; omega⟩
  have hv₀₁ : D'.Adj v₀ v₁ := Digraph.induce_adj.mpr
    (by rw [commonSinkPathTwo_adj]; left; dsimp [v₀, v₁]; omega)
  have hv₁₂ : D'.Adj v₁ v₂ := Digraph.induce_adj.mpr
    (by rw [commonSinkPathTwo_adj]; left; dsimp [v₁, v₂]; omega)
  have hv₂₃ : D'.Adj v₂ v₃ := Digraph.induce_adj.mpr
    (by rw [commonSinkPathTwo_adj]; left; dsimp [v₂, v₃]; omega)
  refine assocSymbolicPow_three_ne_pow_of_induced_path_three R (hD.induce T)
    (fun v x hx y hy ↦ Subtype.ext (Fin.ext (by
      have h1 := hpred (Digraph.mem_inNeighborSet_iff.mp hx)
      have h2 := hpred (Digraph.mem_inNeighborSet_iff.mp hy)
      omega)))
    (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
    (fun h ↦ by have := congrArg (fun x : T ↦ x.1.val) h; dsimp [v₀, v₂] at this; omega)
    (fun h ↦ by have := congrArg (fun x : T ↦ x.1.val) h; dsimp [v₀, v₃] at this; omega)
    (fun h ↦ by have := congrArg (fun x : T ↦ x.1.val) h; dsimp [v₁, v₃] at this; omega)
    hv₀₁ hv₁₂ hv₂₃ (fun u v hu hv huv ↦ ?_)
    (by
      have hw1 : w' v₁ = w v₁.1 :=
        inducedWeight_of_not_isSource fun hs ↦ hs.not_adj v₀ hv₀₁
      have hv1_eq : v₁.1 = yVertexTwo m n l := Fin.ext (val_yVertexTwo m n l).symm
      change 2 ≤ w' v₁; rw [hw1, hv1_eq]; exact hwl)
    (by
      have hw2 : w' v₂ = w v₂.1 :=
        inducedWeight_of_not_isSource fun hs ↦ hs.not_adj v₁ hv₁₂
      have hv2_eq : v₂.1 = yVertexTwo m n ⟨l.val + 1, hl₁⟩ :=
        Fin.ext (val_yVertexTwo m n ⟨l.val + 1, hl₁⟩).symm
      change w' v₂ = 1; rw [hw2, hv2_eq]; exact hwl1)
  have huv_val := hpred huv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    first | exact .inl ⟨rfl, rfl⟩ | exact .inr (.inl ⟨rfl, rfl⟩) | exact .inr (.inr ⟨rfl, rfl⟩)
          | exfalso; dsimp [v₀, v₁, v₂, v₃] at huv_val; omega

/-- Weight-drop obstruction: on `commonSinkPathTwo m n` with `w(z₁) = 1` and
`w(z₂) = 1`, if either arm has a non-source vertex `u` with `w(u) ≥ 2` followed by an
interior-or-end arm vertex with weight `1`, then `I(D)^{(s)} ≠ I(D)^s` at `s = 3`. -/
theorem assocSymbolicPow_ne_pow_of_commonSinkPathTwo_drop (R : Type*) [CommRing R] [IsDomain R]
    {m n : ℕ} {w : Fin (m + 2 + n) → ℕ}
    (hD : IsWeightedOrientedGraph (commonSinkPathTwo m n) w)
    (hwz₁ : w (zOneVertexTwo m n) = 1) (hwz₂ : w (sinkVertexTwo m n) = 1)
    (hdrop :
      (∃ (l : Fin m) (hl₁ : l.val + 1 < m), 0 < l.val ∧
        2 ≤ w (yVertexTwo m n l) ∧ w (yVertexTwo m n ⟨l.val + 1, hl₁⟩) = 1) ∨
      (∃ (k : Fin n) (hk₁ : k.val + 1 < n), 0 < k.val ∧
        2 ≤ w (xVertexTwo m n k) ∧ w (xVertexTwo m n ⟨k.val + 1, hk₁⟩) = 1)) :
    ∃ s : ℕ, 2 ≤ s ∧
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w) s ≠
        MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w ^ s := by
  refine ⟨3, by decide, ?_⟩
  rcases hdrop with ⟨l, hl₁, hl₀, hwl, hwl1⟩ | ⟨k, hk₁, hk₀, hwk, hwk1⟩
  · exact assocSymbolicPow_three_ne_pow_of_commonSinkPathTwo_left_drop R hD hl₀ hl₁ hwl hwl1
  · let w' : Fin (n + 2 + m) → ℕ := fun u ↦ w ⟨m + 1 + n - u.val, by omega⟩
    have hD_flip : IsWeightedOrientedGraph (commonSinkPathTwoFlipEdge m n) w := by
      rw [isWeightedOrientedGraph_iff]
      refine ⟨fun u v huv hvu ↦ by rw [commonSinkPathTwoFlipEdge_adj] at huv hvu; omega,
        hD.one_le_weight, fun v hv ↦ ?_⟩
      by_cases hv2 : v = sinkVertexTwo m n
      · exact hv2 ▸ hwz₂
      · refine hD.weight_eq_one_of_isSource (Digraph.isSource_iff.mpr fun u huv ↦ ?_)
        have hv_ne : v.val ≠ m + 1 := fun h ↦ hv2 (Fin.ext (by rw [val_sinkVertexTwo]; exact h))
        rw [commonSinkPathTwo_adj] at huv
        exact hv.not_adj u (by rw [commonSinkPathTwoFlipEdge_adj]; omega)
    let φ := commonSinkPathTwoFlipEdgeIso m n
    have hD' : IsWeightedOrientedGraph (commonSinkPathTwo n m) w' := by
      rw [isWeightedOrientedGraph_iff]
      exact ⟨isOriented_commonSinkPathTwo n m, fun _ ↦ hD.one_le_weight _, fun u hu ↦
        hD_flip.weight_eq_one_of_isSource ((Digraph.Iso.isSource_iff φ.symm).mpr hu)⟩
    have hwk' : 2 ≤ w' (yVertexTwo n m k) := by
      dsimp [w']
      rwa [show (⟨m + 1 + n - (yVertexTwo n m k).val, by omega⟩ : Fin (m + 2 + n)) =
        xVertexTwo m n k from Fin.ext (by simp)]
    have hwk1' : w' (yVertexTwo n m ⟨k.val + 1, hk₁⟩) = 1 := by
      dsimp [w']
      rw [show (⟨m + 1 + n - (yVertexTwo n m ⟨k.val + 1, hk₁⟩).val, by omega⟩ :
        Fin (m + 2 + n)) = xVertexTwo m n ⟨k.val + 1, hk₁⟩ from Fin.ext (by simp)]
      exact hwk1
    have hne' := assocSymbolicPow_three_ne_pow_of_commonSinkPathTwo_left_drop R hD'
      hk₀ hk₁ hwk' hwk1'
    exact mt (assocSymbolicPow_commonSinkPathTwo_swap_iff R hD hwz₁ hwz₂ 3).mp hne'

end LemmaPath7

/-! ### 3. Counterexample on `commonSinkPathTwo 3 2` at `s = 3` -/

section Counterexample

/-- Explicit vertex weights `![1, 1, 2, 1, 1, 2, 1]` on `commonSinkPathTwo 3 2` refuting
`\label{path7.}`, `\label{path6.}` (1)–(2), and `\label{path6r}` (1)–(2) at
symbolic power `s = 3`. -/
def refutePathTwoWeight : Fin 7 → ℕ := ![1, 1, 2, 1, 1, 2, 1]

lemma refutePathTwoWeight_def : refutePathTwoWeight = ![1, 1, 2, 1, 1, 2, 1] := Eq.refl _

@[simp] theorem refutePathTwoWeight_apply (i : Fin 7) :
    refutePathTwoWeight i = (![1, 1, 2, 1, 1, 2, 1] : Fin 7 → ℕ) i := Eq.refl _

private lemma refute2_yVertexTwo (i : Fin 3) :
    refutePathTwoWeight (yVertexTwo 3 2 i) = refutePathTwoWeight ⟨i.val, by omega⟩ :=
  congrArg refutePathTwoWeight (Fin.ext (val_yVertexTwo 3 2 i))

private lemma refute2_xVertexTwo (j : Fin 2) :
    refutePathTwoWeight (xVertexTwo 3 2 j) = refutePathTwoWeight ⟨6 - j.val, by omega⟩ :=
  congrArg refutePathTwoWeight (Fin.ext (val_xVertexTwo 3 2 j))

private lemma refute2_zOneVertexTwo : zOneVertexTwo 3 2 = (3 : Fin 7) :=
  Fin.ext (val_zOneVertexTwo 3 2)

private lemma refute2_sinkVertexTwo : sinkVertexTwo 3 2 = (4 : Fin 7) :=
  Fin.ext (val_sinkVertexTwo 3 2)

/-- Public non-vacuity witness showing that `(commonSinkPathTwo 3 2, refutePathTwoWeight)` jointly
satisfies all standing and local hypotheses of `\label{path7.}`. -/
theorem commonSinkPathTwo_three_two_satisfies_path7_dot_hypotheses :
    IsWeightedOrientedGraph (commonSinkPathTwo 3 2) refutePathTwoWeight ∧
    (commonSinkPathTwo 3 2).IsOrientationOf (SimpleGraph.pathGraph 7) ∧
    (commonSinkPathTwo 3 2).toSimpleGraphInclusive.Connected ∧
    refutePathTwoWeight (zOneVertexTwo 3 2) = 1 ∧
    refutePathTwoWeight (sinkVertexTwo 3 2) = 1 ∧
    ∃ (l : Fin 3) (k : Fin 2), 0 < l.val ∧ 0 < k.val ∧
      nontrivialWeightVertices refutePathTwoWeight =
        {v | (∃ i : Fin 3, l ≤ i ∧ v = yVertexTwo 3 2 i) ∨
          (∃ j : Fin 2, k ≤ j ∧ v = xVertexTwo 3 2 j)} := by
  have hD : IsWeightedOrientedGraph (commonSinkPathTwo 3 2) refutePathTwoWeight := by
    rw [isWeightedOrientedGraph_iff]
    refine ⟨isOriented_commonSinkPathTwo 3 2, fun v ↦ by fin_cases v <;> decide, fun v hv ↦ ?_⟩
    fin_cases v
    · rfl
    · exact (hv.not_adj 0 (by simp)).elim
    · exact (hv.not_adj 1 (by simp)).elim
    · exact (hv.not_adj 2 (by simp)).elim
    · exact (hv.not_adj 3 (by simp)).elim
    · exact (hv.not_adj 6 (by simp)).elim
    · rfl
  have hor := isOrientationOf_commonSinkPathTwo 3 2
  have hconn : (commonSinkPathTwo 3 2).toSimpleGraphInclusive.Connected := by
    rw [hor.toSimpleGraphInclusive_eq]
    have hreach0 : ∀ k : ℕ, (hk : k < 7) → (SimpleGraph.pathGraph 7).Reachable 0 ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl 0
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans
          (SimpleGraph.Adj.reachable (by rw [SimpleGraph.pathGraph_adj]; dsimp; omega))
    exact SimpleGraph.Connected.mk fun u v ↦
      (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)
  refine ⟨hD, hor, hconn, by rw [refute2_zOneVertexTwo]; rfl, by rw [refute2_sinkVertexTwo]; rfl,
    ⟨2, by omega⟩, ⟨1, by omega⟩, by decide, by decide, ?_⟩
  ext v; simp only [mem_nontrivialWeightVertices_iff, Set.mem_ofPred_eq]
  constructor
  · intro hv
    by_cases h2 : v.val = 2
    · exact .inl ⟨2, le_rfl, Fin.ext (by simp; omega)⟩
    · by_cases h5 : v.val = 5
      · exact .inr ⟨1, le_rfl, Fin.ext (by simp; omega)⟩
      · fin_cases v <;> simp_all [refutePathTwoWeight]
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · rw [refute2_yVertexTwo]; fin_cases i <;> simp_all [refutePathTwoWeight]
    · rw [refute2_xVertexTwo]; fin_cases j <;> simp_all [refutePathTwoWeight]

private def refuteTwoLinearWeight (α : Fin 7 →₀ ℕ) : ℕ :=
  3 * α 1 + 3 * α 2 + α 3 + 2 * α 4 + α 5 + α 6

private lemma refuteTwoLinearWeight_add (α₁ α₂ : Fin 7 →₀ ℕ) :
    refuteTwoLinearWeight (α₁ + α₂) =
      refuteTwoLinearWeight α₁ + refuteTwoLinearWeight α₂ := by
  simp only [refuteTwoLinearWeight, Finsupp.add_apply]; omega

private lemma refuteTwoLinearWeight_edge {u v : Fin 7}
    (huv : (commonSinkPathTwo 3 2).Adj u v) :
    3 ≤ refuteTwoLinearWeight (MvPolynomial.weightedEdgeExponent refutePathTwoWeight u v) := by
  rw [commonSinkPathTwo_adj] at huv
  fin_cases u <;> fin_cases v <;>
    simp_all [refuteTwoLinearWeight, MvPolynomial.weightedEdgeExponent_def]

private lemma refuteTwoLinearWeight_le_of_mem_pow {R : Type*} [CommRing R] (s : ℕ)
    {p : MvPolynomial (Fin 7) R}
    (hp : p ∈
      MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo 3 2) refutePathTwoWeight ^ s)
    {α : Fin 7 →₀ ℕ} (hα : α ∈ p.support) : 3 * s ≤ refuteTwoLinearWeight α := by
  have h1 : ∀ {q : MvPolynomial (Fin 7) R},
      q ∈ MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo 3 2) refutePathTwoWeight →
      ∀ γ : Fin 7 →₀ ℕ, γ ∈ q.support → 3 ≤ refuteTwoLinearWeight γ := by
    intro q hq; rw [MvPolynomial.weightedEdgeIdeal_def] at hq
    refine Submodule.span_induction
      (p := fun q _ ↦ ∀ γ : Fin 7 →₀ ℕ, γ ∈ q.support → 3 ≤ refuteTwoLinearWeight γ)
      ?_ (fun _ h ↦ by simp at h)
      (fun _ _ _ _ hx hy γ h ↦ (Finset.mem_union.mp (MvPolynomial.support_add h)).elim
        (hx γ) (hy γ))
      (fun r x _ hx γ h ↦ by
        obtain ⟨_, _, δ₂, hδ₂, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r x h)
        rw [← hadd, refuteTwoLinearWeight_add]; have := hx δ₂ hδ₂; omega) hq
    rintro _ ⟨u, v, huv, rfl⟩ γ hγ
    rw [MvPolynomial.weightedEdgeMonomial_eq_monomial] at hγ
    exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)) ▸
      refuteTwoLinearWeight_edge huv
  induction s generalizing p α with
  | zero => simp
  | succ s ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (fun a ha b hb hγ ↦ ?_)
      (fun _ _ hx hy hγ ↦ (Finset.mem_union.mp (MvPolynomial.support_add hγ)).elim hx hy) hα
    obtain ⟨_, hδ₁, δ₂, hδ₂, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hγ)
    rw [← hadd, refuteTwoLinearWeight_add]; have := ih ha hδ₁; have := h1 hb δ₂ hδ₂; omega

private lemma mem_coverSubIdeal_pow_three_refuteTwo (R : Type*) [CommRing R]
    {C : Set (Fin 7)}
    (hC : IsMaximalStrongVertexCover (commonSinkPathTwo 3 2) refutePathTwoWeight C) :
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![1, 0, 0, 1, 2, 2, 1]) (1 : R) ∈
      coverSubIdeal R (commonSinkPathTwo 3 2) refutePathTwoWeight C ^ 3 := by
  have hD := commonSinkPathTwo_three_two_satisfies_path7_dot_hypotheses.1
  let J := coverSubIdeal R (commonSinkPathTwo 3 2) refutePathTwoWeight C
  have hJ_eq : J =
      Ideal.span (MvPolynomial.X '' coverL1 (commonSinkPathTwo 3 2) C) ⊔
      Ideal.span {m | ∃ x ∈ coverL2 (commonSinkPathTwo 3 2) C,
        m = MvPolynomial.X x ^ refutePathTwoWeight x} ⊔
      Ideal.span {m | ∃ x y, (commonSinkPathTwo 3 2).Adj x y ∧
        x ∈ coverL2 (commonSinkPathTwo 3 2) C ∪ coverL3 (commonSinkPathTwo 3 2) C ∧
        y ∈ coverL3 (commonSinkPathTwo 3 2) C ∧
        m = MvPolynomial.X x * MvPolynomial.X y ^ refutePathTwoWeight y} :=
    coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hC.isVertexCover
  have hL1_mem : ∀ x : Fin 7, x ∈ coverL1 (commonSinkPathTwo 3 2) C → MvPolynomial.X x ∈ J :=
    fun x hx ↦ hJ_eq.symm ▸ Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨x, hx, rfl⟩))
  have hL2_mem : ∀ x : Fin 7, x ∈ coverL2 (commonSinkPathTwo 3 2) C →
      MvPolynomial.X x ^ refutePathTwoWeight x ∈ J := fun x hx ↦
    hJ_eq.symm ▸ Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨x, hx, rfl⟩))
  have hX34 : MvPolynomial.X (3 : Fin 7) * MvPolynomial.X (4 : Fin 7) ∈ J := by
    have hmem := weightedEdgeIdeal_le_coverSubIdeal R hD.one_le_weight C
      (MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R refutePathTwoWeight
        (by rw [commonSinkPathTwo_adj]; decide : (commonSinkPathTwo 3 2).Adj 3 4))
    rwa [MvPolynomial.weightedEdgeMonomial_def, show refutePathTwoWeight 4 = 1 from rfl,
      pow_one] at hmem
  have hX54 : MvPolynomial.X (5 : Fin 7) * MvPolynomial.X (4 : Fin 7) ∈ J := by
    have hmem := weightedEdgeIdeal_le_coverSubIdeal R hD.one_le_weight C
      (MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R refutePathTwoWeight
        (by rw [commonSinkPathTwo_adj]; decide : (commonSinkPathTwo 3 2).Adj 5 4))
    rwa [MvPolynomial.weightedEdgeMonomial_def, show refutePathTwoWeight 4 = 1 from rfl,
      pow_one] at hmem
  have hm_pow3 : ∀ a b c : MvPolynomial (Fin 7) R, a ∈ J → b ∈ J → c ∈ J →
      a * b * c ∈ J ^ 3 := fun a b c ha hb hc ↦ by
    have hab : a * b ∈ J ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul ha hb
    change a * b * c ∈ J ^ (2 + 1)
    rw [pow_add, pow_one]
    exact Ideal.mul_mem_mul hab hc
  let β : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 0, 0, 1, 2, 2, 1]
  have hβ_eq : MvPolynomial.monomial β (1 : R) =
      MvPolynomial.X (0 : Fin 7) * MvPolynomial.X (3 : Fin 7) *
      (MvPolynomial.X (4 : Fin 7) ^ 2) * (MvPolynomial.X (5 : Fin 7) ^ 2) *
      MvPolynomial.X (6 : Fin 7) := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_pow, mul_one,
      MvPolynomial.monomial_mul_monomial, one_pow]
    refine congrArg (fun e ↦ MvPolynomial.monomial e (1 : R)) ?_
    ext i; fin_cases i <;> simp [β]
  by_cases h1 : (1 : Fin 7) ∈ C
  · by_cases h5 : (5 : Fin 7) ∈ C
    · by_cases h3 : (3 : Fin 7) ∈ C
      · by_cases h4 : (4 : Fin 7) ∈ C
        · have h2 : (2 : Fin 7) ∉ C := fun h2C ↦ by
            have h2L3 : (2 : Fin 7) ∈ coverL3 (commonSinkPathTwo 3 2) C := mem_coverL3_iff.mpr
              ⟨h2C,
                fun y hy ↦ by
                  rw [commonSinkPathTwo_adj] at hy
                  exact (Fin.ext (by simp at hy ⊢; omega) : y = 3) ▸ h3,
                fun y hy ↦ by
                  rw [commonSinkPathTwo_adj] at hy
                  exact (Fin.ext (by simp at hy ⊢; omega) : y = 1) ▸ h1⟩
            obtain ⟨y, hy2, _, hwy⟩ :=
              isSVCSupported_iff.mp (hC.isStrongVertexCover.isSVCSupported h2L3)
            have hy1 : y = 1 := Fin.ext (by rw [commonSinkPathTwo_adj] at hy2; simp at hy2 ⊢; omega)
            rw [hy1] at hwy; revert hwy; decide
          have h3L2 : (3 : Fin 7) ∈ coverL2 (commonSinkPathTwo 3 2) C := mem_coverL2_iff.mpr
            ⟨h3,
              fun y hy ↦ by
                rw [commonSinkPathTwo_adj] at hy
                exact (Fin.ext (by simp at hy ⊢; omega) : y = 4) ▸ h4,
              2, by simp, h2⟩
          have hX3 : MvPolynomial.X (3 : Fin 7) ∈ J := by
            have h := hL2_mem 3 h3L2
            rwa [show refutePathTwoWeight 3 = 1 from rfl, pow_one] at h
          convert Ideal.mul_mem_left (J ^ 3)
            (MvPolynomial.X (0 : Fin 7) * MvPolynomial.X (6 : Fin 7))
            (hm_pow3 _ _ _ hX3 hX54 hX54) using 1
          rw [hβ_eq]; ring
        · have h5L1 : (5 : Fin 7) ∈ coverL1 (commonSinkPathTwo 3 2) C :=
            mem_coverL1_iff.mpr ⟨h5, 4, by simp, h4⟩
          convert Ideal.mul_mem_left (J ^ 3)
            (MvPolynomial.X (0 : Fin 7) * MvPolynomial.X (6 : Fin 7))
            (hm_pow3 _ _ _ (hL1_mem 5 h5L1) hX34 hX54) using 1
          rw [hβ_eq]; ring
      · have h4 : (4 : Fin 7) ∈ C :=
          (hC.isVertexCover.mem_or_mem (by simp : (commonSinkPathTwo 3 2).Adj 3 4)).resolve_left h3
        have h4L2 : (4 : Fin 7) ∈ coverL2 (commonSinkPathTwo 3 2) C := mem_coverL2_iff.mpr
          ⟨h4, fun y hy ↦ by rw [commonSinkPathTwo_adj] at hy; simp at hy; omega,
            3, by simp, h3⟩
        have h6 : (6 : Fin 7) ∉ C := fun h6C ↦ by
          have h6L3 : (6 : Fin 7) ∈ coverL3 (commonSinkPathTwo 3 2) C := mem_coverL3_iff.mpr
            ⟨h6C,
              fun y hy ↦ by
                rw [commonSinkPathTwo_adj] at hy
                exact (Fin.ext (by simp at hy ⊢; omega) : y = 5) ▸ h5,
              fun y hy ↦ by rw [commonSinkPathTwo_adj] at hy; simp at hy; omega⟩
          obtain ⟨y, hy6, _⟩ :=
            isSVCSupported_iff.mp (hC.isStrongVertexCover.isSVCSupported h6L3)
          rw [commonSinkPathTwo_adj] at hy6; simp at hy6; omega
        have h5L2 : (5 : Fin 7) ∈ coverL2 (commonSinkPathTwo 3 2) C := mem_coverL2_iff.mpr
          ⟨h5,
            fun y hy ↦ by
              rw [commonSinkPathTwo_adj] at hy
              exact (Fin.ext (by simp at hy ⊢; omega) : y = 4) ▸ h4,
            6, by simp, h6⟩
        have hX4 : MvPolynomial.X (4 : Fin 7) ∈ J := by
          have h := hL2_mem 4 h4L2
          rwa [show refutePathTwoWeight 4 = 1 from rfl, pow_one] at h
        have hX5_2 : MvPolynomial.X (5 : Fin 7) ^ 2 ∈ J := hL2_mem 5 h5L2
        convert Ideal.mul_mem_left (J ^ 3)
          (MvPolynomial.X (0 : Fin 7) * MvPolynomial.X (6 : Fin 7))
          (hm_pow3 _ _ _ hX4 hX5_2 hX34) using 1
        rw [hβ_eq]; ring
    · have h6 : (6 : Fin 7) ∈ C :=
        (hC.isVertexCover.mem_or_mem (by simp : (commonSinkPathTwo 3 2).Adj 6 5)).resolve_right h5
      have h6L1 : (6 : Fin 7) ∈ coverL1 (commonSinkPathTwo 3 2) C :=
        mem_coverL1_iff.mpr ⟨h6, 5, by simp, h5⟩
      convert Ideal.mul_mem_left (J ^ 3)
        (MvPolynomial.X (0 : Fin 7) * MvPolynomial.X (5 : Fin 7))
        (hm_pow3 _ _ _ (hL1_mem 6 h6L1) hX34 hX54) using 1
      rw [hβ_eq]; ring
  · have h0 : (0 : Fin 7) ∈ C :=
      (hC.isVertexCover.mem_or_mem (by simp : (commonSinkPathTwo 3 2).Adj 0 1)).resolve_right h1
    have h0L1 : (0 : Fin 7) ∈ coverL1 (commonSinkPathTwo 3 2) C :=
      mem_coverL1_iff.mpr ⟨h0, 1, by simp, h1⟩
    convert Ideal.mul_mem_left (J ^ 3)
      (MvPolynomial.X (5 : Fin 7) * MvPolynomial.X (6 : Fin 7))
      (hm_pow3 _ _ _ (hL1_mem 0 h0L1) hX34 hX54) using 1
    rw [hβ_eq]; ring

/-- Core counterexample theorem: over every integral domain `R`, the weighted two-common-sink path
`(commonSinkPathTwo 3 2, refutePathTwoWeight)` satisfies `I(D)^{(3)} ≠ I(D)^3`. -/
theorem assocSymbolicPow_three_ne_pow_refutePathTwo (R : Type*) [CommRing R] [IsDomain R] :
    assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo 3 2) refutePathTwoWeight) 3 ≠
      MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo 3 2) refutePathTwoWeight ^ 3 := by
  intro heq
  have hD := commonSinkPathTwo_three_two_satisfies_path7_dot_hypotheses.1
  let β : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 0, 0, 1, 2, 2, 1]
  have hmem_sym : MvPolynomial.monomial β (1 : R) ∈
      assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo 3 2) refutePathTwoWeight) 3 := by
    rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD 3,
      Ideal.mem_iInf]
    intro C; rw [Ideal.mem_iInf]; intro hC; exact mem_coverSubIdeal_pow_three_refuteTwo R hC
  rw [heq] at hmem_sym
  have hsupp : β ∈ (MvPolynomial.monomial β (1 : R)).support := by
    classical simp [MvPolynomial.support_monomial]
  have hle := refuteTwoLinearWeight_le_of_mem_pow 3 hmem_sym hsupp
  have hval : refuteTwoLinearWeight β = 8 := by decide
  omega

end Counterexample

/-! ### 4. Public Case-2 refutations -/

section Refutations

/-- Disproof of `\label{path7.}` over every integral domain `R`. -/
theorem not_theorem_path7_dot (R : Type*) [CommRing R] [IsDomain R] :
    ¬ ∀ (m n : ℕ) (_hm : 2 ≤ m) (_hn : 2 ≤ n) (w : Fin (m + 2 + n) → ℕ),
      IsWeightedOrientedGraph (commonSinkPathTwo m n) w →
      w (zOneVertexTwo m n) = 1 →
      w (sinkVertexTwo m n) = 1 →
      (∃ (l : Fin m) (k : Fin n), 0 < l.val ∧ 0 < k.val ∧
        nontrivialWeightVertices w =
          {v | (∃ i : Fin m, l ≤ i ∧ v = yVertexTwo m n i) ∨
            (∃ j : Fin n, k ≤ j ∧ v = xVertexTwo m n j)}) →
      ∀ s : ℕ, 2 ≤ s →
        assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w) s =
          MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w ^ s := by
  intro h
  obtain ⟨hD, _, _, hwz₁, hwz₂, hnt⟩ := commonSinkPathTwo_three_two_satisfies_path7_dot_hypotheses
  exact assocSymbolicPow_three_ne_pow_refutePathTwo R
    (h 3 2 (by omega) (by omega) refutePathTwoWeight hD hwz₁ hwz₂ hnt 3 (by omega))

/-- Disproof of `\label{path7r}` over every integral domain `R`. -/
theorem not_theorem_path7r (R : Type*) [CommRing R] [IsDomain R] :
    ¬ ∀ (m n : ℕ) (_hm : 2 ≤ m) (_hn : 2 ≤ n) (w : Fin (m + 2 + n) → ℕ),
      IsWeightedOrientedGraph (commonSinkPathTwo m n) w →
      w (zOneVertexTwo m n) = 1 →
      w (sinkVertexTwo m n) = 1 →
      (∃ i : Fin n, 2 ≤ w (xVertexTwo m n i)) →
      (∃ j : Fin m, 2 ≤ w (yVertexTwo m n j)) →
      ((∀ s : ℕ, 2 ≤ s →
          assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w) s =
            MvPolynomial.weightedEdgeIdeal R (commonSinkPathTwo m n) w ^ s) ↔
        ∃ (l : Fin m) (k : Fin n), 0 < l.val ∧ 0 < k.val ∧
          nontrivialWeightVertices w =
            {v | (∃ i : Fin m, l ≤ i ∧ v = yVertexTwo m n i) ∨
              (∃ j : Fin n, k ≤ j ∧ v = xVertexTwo m n j)}) := by
  intro h
  obtain ⟨hD, _, _, hwz₁, hwz₂, hnt⟩ := commonSinkPathTwo_three_two_satisfies_path7_dot_hypotheses
  have hiff := h 3 2 (by omega) (by omega) refutePathTwoWeight hD hwz₁ hwz₂
    ⟨⟨1, by omega⟩, by rw [refute2_xVertexTwo]; simp [refutePathTwoWeight]⟩
    ⟨⟨2, by omega⟩, by rw [refute2_yVertexTwo]; simp [refutePathTwoWeight]⟩
  exact assocSymbolicPow_three_ne_pow_refutePathTwo R (hiff.mpr hnt 3 (by omega))

private lemma isWeightedOrientedGraph_commonSinkPathOne_part1 :
    IsWeightedOrientedGraph (commonSinkPathOne 3 3) refutePathTwoWeight := by
  rw [isWeightedOrientedGraph_iff]
  refine ⟨isOriented_commonSinkPathOne 3 3, fun v ↦ by fin_cases v <;> decide, fun v hv ↦ ?_⟩
  fin_cases v
  · rfl
  · exact (hv.not_adj 0 (by simp)).elim
  · exact (hv.not_adj 1 (by simp)).elim
  · exact (hv.not_adj 2 (by simp)).elim
  · exact (hv.not_adj 5 (by simp)).elim
  · exact (hv.not_adj 6 (by simp)).elim
  · rfl

private lemma assocSymbolicPow_three_ne_pow_commonSinkPathOne_part1 (R : Type*) [CommRing R]
    [IsDomain R] :
    assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne 3 3) refutePathTwoWeight) 3 ≠
      MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne 3 3) refutePathTwoWeight ^ 3 := by
  have hflip := assocSymbolicPow_eq_pow_iff_of_edge_flip_trivial R
    (D₁ := commonSinkPathOne 3 3) (D₂ := commonSinkPathTwo 3 2) (w := refutePathTwoWeight)
    (fun u v huv ↦ by
      rw [commonSinkPathOne_adj] at huv
      by_cases h34 : u.val = 4 ∧ v.val = 3
      · right
        have hu : u = (4 : Fin 7) := Fin.ext h34.1
        have hv : v = (3 : Fin 7) := Fin.ext h34.2
        exact ⟨by rw [commonSinkPathTwo_adj]; omega, hu ▸ rfl, hv ▸ rfl⟩
      · left; rw [commonSinkPathTwo_adj]; omega)
    (fun u v huv ↦ by
      rw [commonSinkPathTwo_adj] at huv
      by_cases h34 : u.val = 3 ∧ v.val = 4
      · right
        have hu : u = (3 : Fin 7) := Fin.ext h34.1
        have hv : v = (4 : Fin 7) := Fin.ext h34.2
        exact ⟨by rw [commonSinkPathOne_adj]; omega, hu ▸ rfl, hv ▸ rfl⟩
      · left; rw [commonSinkPathOne_adj]; omega) 3
  exact mt hflip.mp (assocSymbolicPow_three_ne_pow_refutePathTwo R)

private lemma path6_dot_part1_nontrivialWeightVertices :
    ∃ (l : Fin 3) (k : Fin 3), 0 < l.val ∧ 0 < k.val ∧ k.val + 1 < 3 ∧
      nontrivialWeightVertices refutePathTwoWeight =
        {v | (∃ i : Fin 3, l ≤ i ∧ v = yVertexOne 3 3 i) ∨
          (∃ j : Fin 3, k ≤ j ∧ j.val + 1 < 3 ∧ v = xVertexOne 3 3 j)} := by
  refine ⟨⟨2, by omega⟩, ⟨1, by omega⟩, by decide, by decide, by decide, ?_⟩
  ext v; simp only [mem_nontrivialWeightVertices_iff, Set.mem_ofPred_eq]
  constructor
  · intro hv
    by_cases h2 : v.val = 2
    · exact .inl ⟨2, le_rfl, Fin.ext (by simp; omega)⟩
    · by_cases h5 : v.val = 5
      · exact .inr ⟨1, le_rfl, by decide, Fin.ext (by simp; omega)⟩
      · fin_cases v <;> simp_all [refutePathTwoWeight]
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, hj1, rfl⟩)
    · have hi' : i = 2 := Fin.ext (by change 2 ≤ i.val at hi; omega)
      subst hi'
      have hy2 : yVertexOne 3 3 2 = (2 : Fin 7) := Fin.ext (val_yVertexOne 3 3 2)
      rw [hy2]; simp [refutePathTwoWeight]
    · have hj' : j = 1 := Fin.ext (by change 1 ≤ j.val at hj; omega)
      subst hj'
      have hx5 : xVertexOne 3 3 1 = (5 : Fin 7) := Fin.ext (val_xVertexOne 3 3 1)
      rw [hx5]; simp [refutePathTwoWeight]

private def refutePathOnePart2Weight : Fin 7 → ℕ := ![1, 2, 1, 1, 2, 1, 1]

private lemma isWeightedOrientedGraph_commonSinkPathOne_part2 :
    IsWeightedOrientedGraph (commonSinkPathOne 3 3) refutePathOnePart2Weight := by
  rw [isWeightedOrientedGraph_iff]
  refine ⟨isOriented_commonSinkPathOne 3 3, fun v ↦ by fin_cases v <;> decide, fun v hv ↦ ?_⟩
  fin_cases v
  · rfl
  · exact (hv.not_adj 0 (by simp)).elim
  · exact (hv.not_adj 1 (by simp)).elim
  · exact (hv.not_adj 2 (by simp)).elim
  · exact (hv.not_adj 5 (by simp)).elim
  · exact (hv.not_adj 6 (by simp)).elim
  · rfl

private lemma assocSymbolicPow_three_ne_pow_commonSinkPathOne_part2 (R : Type*) [CommRing R]
    [IsDomain R] :
    assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne 3 3) refutePathOnePart2Weight) 3 ≠
      MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne 3 3) refutePathOnePart2Weight ^ 3 := by
  let φ := commonSinkPathOneSwapIsoLocal 3 3
  have hwφ : ∀ u : Fin 7, refutePathOnePart2Weight u = refutePathTwoWeight (φ u) := fun u ↦ by
    fin_cases u <;> rfl
  exact mt (assocSymbolicPow_eq_pow_iff_of_iso R φ isWeightedOrientedGraph_commonSinkPathOne_part2
    isWeightedOrientedGraph_commonSinkPathOne_part1 hwφ 3).mp
    (assocSymbolicPow_three_ne_pow_commonSinkPathOne_part1 R)

private lemma path6_dot_part2_nontrivialWeightVertices :
    ∃ (l : Fin 3) (k : Fin 3), 0 < l.val ∧ l.val + 1 < 3 ∧ 0 < k.val ∧
      nontrivialWeightVertices refutePathOnePart2Weight =
        {v | (∃ i : Fin 3, l ≤ i ∧ i.val + 1 < 3 ∧ v = yVertexOne 3 3 i) ∨
          (∃ j : Fin 3, k ≤ j ∧ v = xVertexOne 3 3 j)} := by
  refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by decide, by decide, by decide, ?_⟩
  ext v; simp only [mem_nontrivialWeightVertices_iff, Set.mem_ofPred_eq]
  constructor
  · intro hv
    by_cases h1 : v.val = 1
    · exact .inl ⟨1, le_rfl, by decide, Fin.ext (by simp; omega)⟩
    · by_cases h4 : v.val = 4
      · exact .inr ⟨2, le_rfl, Fin.ext (by simp; omega)⟩
      · fin_cases v <;> simp_all [refutePathOnePart2Weight]
  · rintro (⟨i, hi, hi1, rfl⟩ | ⟨j, hj, rfl⟩)
    · have hi' : i = 1 := Fin.ext (by change 1 ≤ i.val at hi; omega)
      subst hi'
      have hy1 : yVertexOne 3 3 1 = (1 : Fin 7) := Fin.ext (val_yVertexOne 3 3 1)
      rw [hy1]; simp [refutePathOnePart2Weight]
    · have hj' : j = 2 := Fin.ext (by change 2 ≤ j.val at hj; omega)
      subst hj'
      have hx4 : xVertexOne 3 3 2 = (4 : Fin 7) := Fin.ext (val_xVertexOne 3 3 2)
      rw [hx4]; simp [refutePathOnePart2Weight]

/-- Public non-vacuity witness showing that `(commonSinkPathOne 3 3, refutePathTwoWeight)` jointly
satisfies all standing and local hypotheses of Theorem 5.11 part (1). -/
theorem commonSinkPathOne_three_three_satisfies_path6_dot_part1_hypotheses :
    IsWeightedOrientedGraph (commonSinkPathOne 3 3) refutePathTwoWeight ∧
    refutePathTwoWeight (sinkVertexOne 3 3) = 1 ∧
    (∃ i : Fin 3, 2 ≤ refutePathTwoWeight (xVertexOne 3 3 i)) ∧
    (∃ j : Fin 3, 2 ≤ refutePathTwoWeight (yVertexOne 3 3 j)) ∧
    refutePathTwoWeight (xVertexOne 3 3 ⟨3 - 1, by omega⟩) = 1 := by
  have hz : sinkVertexOne 3 3 = (3 : Fin 7) := Fin.ext (val_sinkVertexOne 3 3)
  have hx1 : xVertexOne 3 3 ⟨1, by omega⟩ = (5 : Fin 7) :=
    Fin.ext (val_xVertexOne 3 3 ⟨1, by omega⟩)
  have hx2 : xVertexOne 3 3 ⟨3 - 1, by omega⟩ = (4 : Fin 7) :=
    Fin.ext (val_xVertexOne 3 3 ⟨3 - 1, by omega⟩)
  have hy2 : yVertexOne 3 3 ⟨2, by omega⟩ = (2 : Fin 7) :=
    Fin.ext (val_yVertexOne 3 3 ⟨2, by omega⟩)
  exact ⟨isWeightedOrientedGraph_commonSinkPathOne_part1, by rw [hz]; rfl,
    ⟨⟨1, by omega⟩, by rw [hx1]; decide⟩, ⟨⟨2, by omega⟩, by rw [hy2]; decide⟩,
    by rw [hx2]; rfl⟩

/-- Public non-vacuity witness showing that `(commonSinkPathOne 3 3, ![1, 2, 1, 1, 2, 1, 1])`
jointly satisfies all standing and local hypotheses of Theorem 5.11 part (2). -/
theorem commonSinkPathOne_three_three_satisfies_path6_dot_part2_hypotheses :
    IsWeightedOrientedGraph (commonSinkPathOne 3 3) ![1, 2, 1, 1, 2, 1, 1] ∧
    (![1, 2, 1, 1, 2, 1, 1] : Fin 7 → ℕ) (sinkVertexOne 3 3) = 1 ∧
    (∃ i : Fin 3, 2 ≤ (![1, 2, 1, 1, 2, 1, 1] : Fin 7 → ℕ) (xVertexOne 3 3 i)) ∧
    (∃ j : Fin 3, 2 ≤ (![1, 2, 1, 1, 2, 1, 1] : Fin 7 → ℕ) (yVertexOne 3 3 j)) ∧
    (![1, 2, 1, 1, 2, 1, 1] : Fin 7 → ℕ) (yVertexOne 3 3 ⟨3 - 1, by omega⟩) = 1 := by
  have hz : sinkVertexOne 3 3 = (3 : Fin 7) := Fin.ext (val_sinkVertexOne 3 3)
  have hx2 : xVertexOne 3 3 ⟨2, by omega⟩ = (4 : Fin 7) :=
    Fin.ext (val_xVertexOne 3 3 ⟨2, by omega⟩)
  have hy1 : yVertexOne 3 3 ⟨1, by omega⟩ = (1 : Fin 7) :=
    Fin.ext (val_yVertexOne 3 3 ⟨1, by omega⟩)
  have hy2 : yVertexOne 3 3 ⟨3 - 1, by omega⟩ = (2 : Fin 7) :=
    Fin.ext (val_yVertexOne 3 3 ⟨3 - 1, by omega⟩)
  exact ⟨isWeightedOrientedGraph_commonSinkPathOne_part2, by rw [hz]; rfl,
    ⟨⟨2, by omega⟩, by rw [hx2]; decide⟩, ⟨⟨1, by omega⟩, by rw [hy1]; decide⟩,
    by rw [hy2]; rfl⟩

/-- Disproof of `\label{path6.}` part (1) over every integral domain `R`. -/
theorem not_theorem_path6_dot_part1 (R : Type*) [CommRing R] [IsDomain R] :
    ¬ ∀ (m n : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n) (w : Fin (m + 1 + n) → ℕ),
      IsWeightedOrientedGraph (commonSinkPathOne m n) w →
      w (sinkVertexOne m n) = 1 →
      (∃ i : Fin n, 2 ≤ w (xVertexOne m n i)) →
      (∃ j : Fin m, 2 ≤ w (yVertexOne m n j)) →
      w (xVertexOne m n ⟨n - 1, by omega⟩) = 1 →
      ((∀ s : ℕ, 2 ≤ s →
          assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s =
            MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s) ↔
        ∃ (l : Fin m) (k : Fin n), 0 < l.val ∧ 0 < k.val ∧ k.val + 1 < n ∧
          nontrivialWeightVertices w =
            {v | (∃ i : Fin m, l ≤ i ∧ v = yVertexOne m n i) ∨
              (∃ j : Fin n, k ≤ j ∧ j.val + 1 < n ∧ v = xVertexOne m n j)}) := by
  intro h
  obtain ⟨hD, hz, hx, hy, hend⟩ :=
    commonSinkPathOne_three_three_satisfies_path6_dot_part1_hypotheses
  have hiff := h 3 3 (by omega) (by omega) refutePathTwoWeight hD hz hx hy hend
  exact assocSymbolicPow_three_ne_pow_commonSinkPathOne_part1 R
    (hiff.mpr path6_dot_part1_nontrivialWeightVertices 3 (by omega))

/-- Disproof of `\label{path6.}` part (2) over every integral domain `R`. -/
theorem not_theorem_path6_dot_part2 (R : Type*) [CommRing R] [IsDomain R] :
    ¬ ∀ (m n : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n) (w : Fin (m + 1 + n) → ℕ),
      IsWeightedOrientedGraph (commonSinkPathOne m n) w →
      w (sinkVertexOne m n) = 1 →
      (∃ i : Fin n, 2 ≤ w (xVertexOne m n i)) →
      (∃ j : Fin m, 2 ≤ w (yVertexOne m n j)) →
      w (yVertexOne m n ⟨m - 1, by omega⟩) = 1 →
      ((∀ s : ℕ, 2 ≤ s →
          assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s =
            MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s) ↔
        ∃ (l : Fin m) (k : Fin n), 0 < l.val ∧ l.val + 1 < m ∧ 0 < k.val ∧
          nontrivialWeightVertices w =
            {v | (∃ i : Fin m, l ≤ i ∧ i.val + 1 < m ∧ v = yVertexOne m n i) ∨
              (∃ j : Fin n, k ≤ j ∧ v = xVertexOne m n j)}) := by
  intro h
  obtain ⟨hD, hz, hx, hy, hend⟩ :=
    commonSinkPathOne_three_three_satisfies_path6_dot_part2_hypotheses
  have hiff := h 3 3 (by omega) (by omega) refutePathOnePart2Weight hD hz hx hy hend
  exact assocSymbolicPow_three_ne_pow_commonSinkPathOne_part2 R
    (hiff.mpr path6_dot_part2_nontrivialWeightVertices 3 (by omega))

/-- Disproof of `\label{path6r}` part (1) over every integral domain `R`. -/
theorem not_theorem_path6r_part1 (R : Type*) [CommRing R] [IsDomain R] :
    ¬ ∀ (m n : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n) (w : Fin (m + 1 + n) → ℕ),
      IsWeightedOrientedGraph (commonSinkPathOne m n) w →
      (∃ i : Fin n, 2 ≤ w (xVertexOne m n i)) →
      (∃ j : Fin m, 2 ≤ w (yVertexOne m n j)) →
      w (xVertexOne m n ⟨n - 1, by omega⟩) = 1 →
      ((∀ s : ℕ, 2 ≤ s →
          assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s =
            MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s) ↔
        ∃ (l : Fin m) (k : Fin n), 0 < l.val ∧ 0 < k.val ∧ k.val + 1 < n ∧
          nontrivialWeightVertices w \ {sinkVertexOne m n} =
            {v | (∃ i : Fin m, l ≤ i ∧ v = yVertexOne m n i) ∨
              (∃ j : Fin n, k ≤ j ∧ j.val + 1 < n ∧ v = xVertexOne m n j)}) := by
  intro h
  obtain ⟨hD, _, hx, hy, hend⟩ :=
    commonSinkPathOne_three_three_satisfies_path6_dot_part1_hypotheses
  obtain ⟨l, k, hl₀, hk₀, hk₁, hnt⟩ := path6_dot_part1_nontrivialWeightVertices
  have hnt_sdiff : nontrivialWeightVertices refutePathTwoWeight \ {sinkVertexOne 3 3} =
      {v | (∃ i : Fin 3, l ≤ i ∧ v = yVertexOne 3 3 i) ∨
        (∃ j : Fin 3, k ≤ j ∧ j.val + 1 < 3 ∧ v = xVertexOne 3 3 j)} := by
    rw [← hnt, Set.sdiff_singleton_eq_self]
    rw [mem_nontrivialWeightVertices_iff,
      (Fin.ext (val_sinkVertexOne 3 3) : sinkVertexOne 3 3 = (3 : Fin 7))]
    decide
  have hiff := h 3 3 (by omega) (by omega) refutePathTwoWeight hD hx hy hend
  exact assocSymbolicPow_three_ne_pow_commonSinkPathOne_part1 R
    (hiff.mpr ⟨l, k, hl₀, hk₀, hk₁, hnt_sdiff⟩ 3 (by omega))

/-- Disproof of `\label{path6r}` part (2) over every integral domain `R`. -/
theorem not_theorem_path6r_part2 (R : Type*) [CommRing R] [IsDomain R] :
    ¬ ∀ (m n : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n) (w : Fin (m + 1 + n) → ℕ),
      IsWeightedOrientedGraph (commonSinkPathOne m n) w →
      (∃ i : Fin n, 2 ≤ w (xVertexOne m n i)) →
      (∃ j : Fin m, 2 ≤ w (yVertexOne m n j)) →
      w (yVertexOne m n ⟨m - 1, by omega⟩) = 1 →
      ((∀ s : ℕ, 2 ≤ s →
          assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w) s =
            MvPolynomial.weightedEdgeIdeal R (commonSinkPathOne m n) w ^ s) ↔
        ∃ (l : Fin m) (k : Fin n), 0 < l.val ∧ l.val + 1 < m ∧ 0 < k.val ∧
          nontrivialWeightVertices w \ {sinkVertexOne m n} =
            {v | (∃ i : Fin m, l ≤ i ∧ i.val + 1 < m ∧ v = yVertexOne m n i) ∨
              (∃ j : Fin n, k ≤ j ∧ v = xVertexOne m n j)}) := by
  intro h
  obtain ⟨hD, _, hx, hy, hend⟩ :=
    commonSinkPathOne_three_three_satisfies_path6_dot_part2_hypotheses
  obtain ⟨l, k, hl₀, hl₁, hk₀, hnt⟩ := path6_dot_part2_nontrivialWeightVertices
  have hnt_sdiff : nontrivialWeightVertices refutePathOnePart2Weight \ {sinkVertexOne 3 3} =
      {v | (∃ i : Fin 3, l ≤ i ∧ i.val + 1 < 3 ∧ v = yVertexOne 3 3 i) ∨
        (∃ j : Fin 3, k ≤ j ∧ v = xVertexOne 3 3 j)} := by
    rw [← hnt, Set.sdiff_singleton_eq_self]
    rw [mem_nontrivialWeightVertices_iff,
      (Fin.ext (val_sinkVertexOne 3 3) : sinkVertexOne 3 3 = (3 : Fin 7))]
    decide
  have hiff := h 3 3 (by omega) (by omega) refutePathOnePart2Weight hD hx hy hend
  exact assocSymbolicPow_three_ne_pow_commonSinkPathOne_part2 R
    (hiff.mpr ⟨l, k, hl₀, hl₁, hk₀, hnt_sdiff⟩ 3 (by omega))

end Refutations

end Papers.arxiv_2205_03765
