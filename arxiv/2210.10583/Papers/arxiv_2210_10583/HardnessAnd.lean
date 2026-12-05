module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10583.HardnessOr
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness and Inapproximability of `LDand` and Conjunctive `LD-α` (`arXiv:2210.10583`)

This module formalizes the polynomial-time reduction from `Cslib.Complexity.ThreeExactCover`
(Appendix A, `main.tex:1120-1160, 1188-1197`) proving:

* **Theorem 1 (`thr:npand`, `main.tex:320`)**: `LDand` is NP-hard (`LDand_npHard`).
* **Corollary 1 (`cor:npalpha`, `main.tex:601`, conjunctive case)**: `LD-α` under `indAnd` is
  NP-hard (`LDAlphaAnd_npHard`, `LDAlphaAndPos_npHard`) and admits no polynomial-time algorithm
  with any positive multiplicative approximation factor unless `P = NP`
  (`LDAlphaAnd_inapprox_solution`, `LDAlphaAnd_inapprox_value`).
-/

public section

namespace Papers.arxiv_2210_10583

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Reduction Graph Construction (`main.tex:1123-1127`) -/

/-- Boolean test checking whether two lists share at least one element. -/
@[expose] def overlapBool (S₁ S₂ : List ℕ) : Bool :=
  S₁.any fun x ↦ decide (x ∈ S₂)

/-- `overlapBool S₁ S₂ = true` iff `S₁` and `S₂` share an element. -/
theorem overlapBool_eq_true_iff (S₁ S₂ : List ℕ) :
    overlapBool S₁ S₂ = true ↔ ∃ x, x ∈ S₁ ∧ x ∈ S₂ := by
  simp only [overlapBool, List.any_eq_true, decide_eq_true_eq]

/-- Edge list of the conjunctive reduction graph `buildAndGraph C`. -/
@[expose] def buildAndGraphEdges (C : List (List ℕ)) : List (ℕ × ℕ × List ℕ) :=
  ((List.range C.length).map fun i ↦
    (0, 1 + i, (List.range C.length).filter fun ℓ ↦ ℓ != i)) ++
  ((List.range C.length).flatMap fun i ↦
    (List.range C.length).flatMap fun j ↦
      if decide (i < j) && overlapBool (C.getD i []) (C.getD j []) then
        let ls := (List.range C.length).filter fun ℓ ↦ (ℓ != i) && (ℓ != j)
        (List.range (2 * C.length)).map fun t ↦
          let base := (C.length + 1) + 4 * C.length * (i * C.length + j) + 2 * t
          (base, base + 1, ls)
      else [])

/-- The conjunctive reduction graph `G` constructed from a 3-Exact-Cover instance `C`
(`main.tex:1123-1127`): vertex `0` is `z`, vertices `1 + i` (`i < N`) are `y_i` connected to `z`
with labels `L \ {i}`, and for each overlapping pair `i < j` we add `2N` disjoint edges on
`4N` dedicated vertices with labels `L \ {i, j}`. -/
@[expose] def buildAndGraph (C : List (List ℕ)) : LabeledGraphInstance :=
  ⟨C.length + 1 + 4 * C.length * C.length * C.length, C.length, buildAndGraphEdges C⟩

/-- Polynomial-time reduction from `ThreeExactCover` to `LDandDecision`. -/
@[expose] def reduceX3CToLDand (C : List (List ℕ)) : LabeledGraphInstance × ℚ :=
  let u := (dedupList C.flatten).length
  if !valid3XC C then (noGadgetInst, 1)
  else if (u == 0) || (u == 3) then (yesGadgetInst, 1 / 2)
  else if decide (u < 5) then (noGadgetInst, 1)
  else (buildAndGraph C, (u : ℚ) / ((u : ℚ) + 3))

/-- Polynomial-time reduction from `ThreeExactCover` to `LDAlphaAndDecision`. -/
@[expose] def reduceX3CToLDAlphaAnd (C : List (List ℕ)) : LabeledGraphInstance × ℚ × ℚ :=
  let u := (dedupList C.flatten).length
  if !valid3XC C then (noGadgetInst, 1, 1)
  else if (u == 0) || (u == 3) then (yesGadgetInst, 0, 1)
  else if decide (u < 5) then (noGadgetInst, 1, 1)
  else
    let G := buildAndGraph C
    let uq : ℚ := (u : ℚ)
    let vq : ℚ := (G.numVertices : ℚ)
    let δ : ℚ := 1 / (2 * ((uq + 3) * vq))
    (G, uq / (uq + 3) - δ, δ)

/-- Polynomial-time reduction from `ThreeExactCover` to `LDAlphaAndPos`. -/
@[expose] def reduceX3CToLDAlphaAndPos (C : List (List ℕ)) : LabeledGraphInstance × ℚ :=
  let p := reduceX3CToLDAlphaAnd C
  (p.1, p.2.1)

/-! ### Well-Formedness and Exact Edge/Vertex Counts -/

/-- Helper arithmetic injectivity for pair-gadget vertex addresses. -/
private lemma pairVertex_inj {N i₁ j₁ t₁ i₂ j₂ t₂ : ℕ}
    (hj₁ : j₁ < N) (hj₂ : j₂ < N) (ht₁ : t₁ < 2 * N) (ht₂ : t₂ < 2 * N)
    (heq : 4 * N * (i₁ * N + j₁) + 2 * t₁ = 4 * N * (i₂ * N + j₂) + 2 * t₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ t₁ = t₂ := by
  have hN : 0 < N := by omega
  have hslot : i₁ * N + j₁ = i₂ * N + j₂ := by
    have h1 : 2 * t₁ < 4 * N := by omega
    have h2 : 2 * t₂ < 4 * N := by omega
    have hdiv1 : (4 * N * (i₁ * N + j₁) + 2 * t₁) / (4 * N) = i₁ * N + j₁ := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, Nat.add_zero]
    have hdiv2 : (4 * N * (i₂ * N + j₂) + 2 * t₂) / (4 * N) = i₂ * N + j₂ := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, Nat.add_zero]
    rw [← hdiv1, ← hdiv2, heq]
  have ht : t₁ = t₂ := by rw [hslot] at heq; omega
  have hi : i₁ = i₂ := by
    have h1 : (i₁ * N + j₁) / N = i₁ := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hj₁, Nat.add_zero]
    have h2 : (i₂ * N + j₂) / N = i₂ := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hj₂, Nat.add_zero]
    rw [← h1, ← h2, hslot]
  have hj : j₁ = j₂ := by subst hi; omega
  exact ⟨hi, hj, ht⟩

/-- Helper arithmetic bound for pair-gadget vertex addresses. -/
private lemma pairVertex_lt {N i j t : ℕ} (hi : i < N) (hj : j < N) (ht : t < 2 * N) :
    N + 1 + 4 * N * (i * N + j) + 2 * t + 1 < N + 1 + 4 * N * N * N := by
  have hslot : i * N + j + 1 ≤ N * N := by nlinarith
  nlinarith

/-- `buildAndGraph C` is always well-formed. -/
theorem isWellFormed_buildAndGraph (C : List (List ℕ)) : (buildAndGraph C).IsWellFormed := by
  set N := C.length
  set starEdges := (List.range N).map fun i ↦
    (0, 1 + i, (List.range N).filter fun ℓ ↦ ℓ != i)
  set pairEdges := (List.range N).flatMap fun i ↦
    (List.range N).flatMap fun j ↦
      if decide (i < j) && overlapBool (C.getD i []) (C.getD j []) then
        let ls := (List.range N).filter fun ℓ ↦ (ℓ != i) && (ℓ != j)
        (List.range (2 * N)).map fun t ↦
          let base := (N + 1) + 4 * N * (i * N + j) + 2 * t
          (base, base + 1, ls)
      else []
  constructor
  · intro e he
    change e ∈ starEdges ++ pairEdges at he
    rcases List.mem_append.mp he with hs | hp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      rw [List.mem_range] at hi
      dsimp [buildAndGraph]
      refine ⟨by omega, by omega, fun ℓ hℓ ↦ ?_⟩
      simp only [List.mem_filter, List.mem_range] at hℓ
      exact hℓ.1
    · obtain ⟨i, hi, hp1⟩ := List.mem_flatMap.mp hp
      obtain ⟨j, hj, hp2⟩ := List.mem_flatMap.mp hp1
      rw [List.mem_range] at hi hj
      split_ifs at hp2 with hcond
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp2
        rw [List.mem_range] at ht
        dsimp [buildAndGraph]
        refine ⟨by omega, pairVertex_lt hi hj ht, fun ℓ hℓ ↦ ?_⟩
        simp only [List.mem_filter, List.mem_range] at hℓ
        exact hℓ.1
      · cases hp2
  · change ((starEdges ++ pairEdges).map fun t ↦ (t.1, t.2.1)).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · have hmap : (starEdges.map fun t ↦ (t.1, t.2.1)) =
          (List.range N).map fun i ↦ (0, 1 + i) := by
        simp [starEdges, List.map_map]
      rw [hmap]
      exact List.Nodup.map (fun _ _ h ↦ by simp at h; omega) List.nodup_range
    · have hmap : (pairEdges.map fun t ↦ (t.1, t.2.1)) =
          (List.range N).flatMap fun i ↦
            (List.range N).flatMap fun j ↦
              if decide (i < j) && overlapBool (C.getD i []) (C.getD j []) then
                (List.range (2 * N)).map fun t ↦
                  ((N + 1) + 4 * N * (i * N + j) + 2 * t,
                   (N + 1) + 4 * N * (i * N + j) + 2 * t + 1)
              else [] := by
        simp only [pairEdges, List.map_flatMap]
        congr 1; funext i; congr 1; funext j
        split_ifs <;> simp [List.map_map]
      rw [hmap, List.nodup_flatMap]
      constructor
      · intro i hi
        rw [List.mem_range] at hi
        rw [List.nodup_flatMap]
        constructor
        · intro j hj
          split_ifs
          · exact List.Nodup.map (fun _ _ h ↦ by simp at h; omega) List.nodup_range
          · exact List.nodup_nil
        · refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hne ↦ ?_) List.nodup_range
          rw [List.mem_range] at hj₁ hj₂
          intro x hx hy
          dsimp only at hx hy
          split_ifs at hx <;> split_ifs at hy
          · obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hx
            obtain ⟨t₂, ht₂, hpair⟩ := List.mem_map.mp hy
            rw [List.mem_range] at ht₁ ht₂
            simp only [Prod.mk.injEq] at hpair
            have ⟨_, hj_eq, _⟩ := pairVertex_inj (i₁ := i) (i₂ := i) hj₁ hj₂ ht₁ ht₂ (by omega)
            exact hne hj_eq
          · cases hy
          · cases hx
          · cases hx
      · refine List.Pairwise.imp_of_mem (fun {i₁ i₂} hi₁ hi₂ hne ↦ ?_) List.nodup_range
        rw [List.mem_range] at hi₁ hi₂
        intro x hx hy
        obtain ⟨j₁, hj₁, hx₁⟩ := List.mem_flatMap.mp hx
        obtain ⟨j₂, hj₂, hy₂⟩ := List.mem_flatMap.mp hy
        rw [List.mem_range] at hj₁ hj₂
        split_ifs at hx₁ <;> split_ifs at hy₂
        · obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hx₁
          obtain ⟨t₂, ht₂, hpair⟩ := List.mem_map.mp hy₂
          rw [List.mem_range] at ht₁ ht₂
          simp only [Prod.mk.injEq] at hpair
          have ⟨hi_eq, _, _⟩ := pairVertex_inj (i₁ := i₁) (i₂ := i₂) hj₁ hj₂ ht₁ ht₂ (by omega)
          exact hne hi_eq
        · cases hy₂
        · cases hx₁
        · cases hx₁
    · intro a ha b hb heq
      subst heq
      obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t₂, ht₂, h2⟩ := List.mem_map.mp hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht₁
      obtain ⟨i', _, hp1⟩ := List.mem_flatMap.mp ht₂
      obtain ⟨j', _, hp2⟩ := List.mem_flatMap.mp hp1
      split_ifs at hp2 with hcond
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp2
        simp only [Prod.mk.injEq] at h2
        omega
      · cases hp2

/-- The set of overlapping pairs `{i < j}` inside `B = L \ A`. -/
private def overlapPairs (C : List (List ℕ)) (B : Finset (Fin C.length)) :
    Finset (Fin C.length × Fin C.length) :=
  (B ×ˢ B).filter fun p ↦ p.1.val < p.2.val ∧ overlapBool C[p.1] C[p.2] = true

/-- Exact edge and vertex counts for `buildAndGraph C` under `indAnd`
(Appendix A, `main.tex:1132-1141`). -/
private lemma buildAndGraph_counts (C : List (List ℕ)) (A : Finset (Fin C.length)) :
    let G := buildAndGraph C
    let B := Finset.univ \ A
    let k := (overlapPairs C B).card
    (B = ∅ → G.toEdgeLabeledGraph.inducedEdges indAnd A = ∅) ∧
    (B.Nonempty →
      (G.toEdgeLabeledGraph.inducedEdges indAnd A).card = B.card + 2 * C.length * k ∧
      (G.toEdgeLabeledGraph.inducedVertices indAnd A).card = B.card + 1 + 4 * C.length * k) := by
  intro G B k
  have hwf := isWellFormed_buildAndGraph C
  let N := C.length
  let z0 : Fin G.numVertices := ⟨0, by dsimp [G, buildAndGraph]; omega⟩
  let starF : Finset (Sym2 (Fin G.numVertices)) :=
    B.image fun i ↦ s(z0, ⟨1 + i.val, by dsimp [G, buildAndGraph]; omega⟩)
  let pairIdx : Finset ((Fin N × Fin N) × Fin (2 * N)) := (overlapPairs C B) ×ˢ Finset.univ
  let pairV0 : ((Fin N × Fin N) × Fin (2 * N)) → Fin G.numVertices := fun q ↦
    ⟨N + 1 + 4 * N * (q.1.1.val * N + q.1.2.val) + 2 * q.2.val, by
      dsimp [G, buildAndGraph, N]
      exact lt_trans (by omega) (pairVertex_lt q.1.1.isLt q.1.2.isLt q.2.isLt)⟩
  let pairV1 : ((Fin N × Fin N) × Fin (2 * N)) → Fin G.numVertices := fun q ↦
    ⟨N + 1 + 4 * N * (q.1.1.val * N + q.1.2.val) + 2 * q.2.val + 1,
      by dsimp [G, buildAndGraph]; exact pairVertex_lt q.1.1.isLt q.1.2.isLt q.2.isLt⟩
  let pairF : Finset (Sym2 (Fin G.numVertices)) :=
    pairIdx.image fun q ↦ s(pairV0 q, pairV1 q)
  have hE_eq : G.toEdgeLabeledGraph.inducedEdges indAnd A = starF ∪ pairF := by
    ext e
    have hmem_ind : ∀ e' : Sym2 (Fin G.numVertices),
        e' ∈ G.toEdgeLabeledGraph.inducedEdges indAnd A ↔
        e' ∈ G.toEdgeLabeledGraph.graph.edgeFinset ∧
          A ⊆ G.toEdgeLabeledGraph.lab e' := by
      intro e'
      refine (EdgeLabeledGraph.mem_inducedEdges (G := G.toEdgeLabeledGraph)
        (f := indAnd) (B := A)).trans ?_
      exact and_congr_right fun _ ↦ indAnd_eq_true_iff _ _
    rw [hmem_ind e, G.mem_edgeFinset_iff_of_wellFormed hwf]
    simp only [Finset.mem_union]
    constructor
    · rintro ⟨⟨t, ht, hmap⟩, hsubA⟩
      have hlt := hwf.1 t ht
      have hu : t.1 < G.numVertices := lt_trans hlt.1 hlt.2.1
      have hv' : t.2.1 < G.numVertices := hlt.2.1
      have he_eq : e = s(⟨t.1, hu⟩, ⟨t.2.1, hv'⟩) := by
        induction e using Sym2.ind with
        | _ u v =>
          have hm : Sym2.map Fin.val s(u, v) = s(u.val, v.val) := rfl
          rw [hm] at hmap
          simp only [Sym2.eq_iff] at hmap ⊢
          rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
          · exact Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩
      rw [he_eq] at hsubA ⊢
      have hmem_t : ∀ ℓ ∈ A, ℓ.val ∈ t.2.2 := fun ℓ hℓA ↦
        (G.lab_of_mem_edges hwf ht hu hv' ℓ).mp (hsubA hℓA)
      change t ∈ ((List.range N).map fun i ↦
          (0, 1 + i, (List.range N).filter fun ℓ ↦ ℓ != i)) ++
        ((List.range N).flatMap fun i ↦
          (List.range N).flatMap fun j ↦
            if decide (i < j) && overlapBool (C.getD i []) (C.getD j []) then
              let ls := (List.range N).filter fun ℓ ↦ (ℓ != i) && (ℓ != j)
              (List.range (2 * N)).map fun t ↦
                let base := (N + 1) + 4 * N * (i * N + j) + 2 * t
                (base, base + 1, ls)
            else []) at ht
      rcases List.mem_append.mp ht with hs | hp
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
        rw [List.mem_range] at hi
        have hiB : (⟨i, hi⟩ : Fin N) ∈ B := by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, fun hiA ↦ ?_⟩
          have h := hmem_t ⟨i, hi⟩ hiA
          simp only [List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at h
          exact h.2 trivial
        left
        exact Finset.mem_image.mpr ⟨⟨i, hi⟩, hiB, rfl⟩
      · obtain ⟨i, hi, hp1⟩ := List.mem_flatMap.mp hp
        obtain ⟨j, hj, hp2⟩ := List.mem_flatMap.mp hp1
        rw [List.mem_range] at hi hj
        split_ifs at hp2 with hcond
        · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp hp2
          rw [List.mem_range] at ht0
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hiB : (⟨i, hi⟩ : Fin N) ∈ B := by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun hiA ↦ ?_⟩
            have h := hmem_t ⟨i, hi⟩ hiA
            simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
            exact h.2.1 trivial
          have hjB : (⟨j, hj⟩ : Fin N) ∈ B := by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun hjA ↦ ?_⟩
            have h := hmem_t ⟨j, hj⟩ hjA
            simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
            exact h.2.2 trivial
          have hov : overlapBool C[i] C[j] = true := by
            have h1 : C.getD i [] = C[i] := List.getD_eq_getElem _ _ hi
            have h2 : C.getD j [] = C[j] := List.getD_eq_getElem _ _ hj
            rw [← h1, ← h2]
            exact hcond.2
          have hp_mem : ((⟨i, hi⟩, ⟨j, hj⟩), ⟨t0, ht0⟩) ∈ pairIdx := by
            refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiB, hjB⟩, hcond.1, hov⟩
          right
          exact Finset.mem_image.mpr ⟨((⟨i, hi⟩, ⟨j, hj⟩), ⟨t0, ht0⟩), hp_mem, rfl⟩
        · cases hp2
    · rintro (hs | hp)
      · obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hs
        have hiNotA : i ∉ A := (Finset.mem_sdiff.mp hiB).2
        let ls := (List.range N).filter fun ℓ ↦ ℓ != i.val
        have ht : (0, 1 + i.val, ls) ∈ G.edges :=
          List.mem_append_left _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
        refine ⟨⟨(0, 1 + i.val, ls), ht, rfl⟩, fun ℓ hℓA ↦ ?_⟩
        refine (G.lab_of_mem_edges hwf ht _ _ ℓ).mpr ?_
        simp only [ls, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq]
        exact ⟨ℓ.isLt, fun heq ↦ hiNotA (Fin.ext heq.symm ▸ hℓA)⟩
      · obtain ⟨⟨⟨i, j⟩, t0⟩, hq, rfl⟩ := Finset.mem_image.mp hp
        have hpair := Finset.mem_filter.mp (Finset.mem_product.mp hq).1
        have hiB := (Finset.mem_product.mp hpair.1).1
        have hjB := (Finset.mem_product.mp hpair.1).2
        have hiNotA : i ∉ A := (Finset.mem_sdiff.mp hiB).2
        have hjNotA : j ∉ A := (Finset.mem_sdiff.mp hjB).2
        have hcond : (decide (i.val < j.val) &&
            overlapBool (C.getD i.val []) (C.getD j.val [])) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem _ _ i.isLt,
            List.getD_eq_getElem _ _ j.isLt]
          exact hpair.2
        let ls := (List.range N).filter fun ℓ ↦ (ℓ != i.val) && (ℓ != j.val)
        let base := (N + 1) + 4 * N * (i.val * N + j.val) + 2 * t0.val
        have ht : (base, base + 1, ls) ∈ G.edges := by
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt,
            List.mem_flatMap.mpr ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩⟩)
          simp only [hcond, ↓reduceIte]
          exact List.mem_map.mpr ⟨t0.val, List.mem_range.mpr t0.isLt, rfl⟩
        refine ⟨⟨(base, base + 1, ls), ht, rfl⟩, fun ℓ hℓA ↦ ?_⟩
        refine (G.lab_of_mem_edges hwf ht _ _ ℓ).mpr ?_
        simp only [ls, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨ℓ.isLt, fun heq ↦ hiNotA (Fin.ext heq.symm ▸ hℓA),
          fun heq ↦ hjNotA (Fin.ext heq.symm ▸ hℓA)⟩
  constructor
  · intro hB0
    have hstar0 : starF = ∅ := by simp [starF, hB0]
    have hpair0 : pairF = ∅ := by simp [pairF, pairIdx, overlapPairs, hB0]
    rw [hE_eq, hstar0, hpair0, Finset.empty_union]
  · intro hBne
    -- Pair vertex injectivity:
    have hpv0_inj : Function.Injective pairV0 := by
      rintro ⟨⟨i₁, j₁⟩, t₁⟩ ⟨⟨i₂, j₂⟩, t₂⟩ h
      simp only [pairV0, Fin.mk.injEq] at h
      have ⟨hi, hj, ht⟩ :=
        pairVertex_inj (i₁ := i₁.val) (i₂ := i₂.val) j₁.isLt j₂.isLt t₁.isLt t₂.isLt (by omega)
      exact Prod.ext (Prod.ext (Fin.ext hi) (Fin.ext hj)) (Fin.ext ht)
    have hpv1_inj : Function.Injective pairV1 := by
      rintro ⟨⟨i₁, j₁⟩, t₁⟩ ⟨⟨i₂, j₂⟩, t₂⟩ h
      simp only [pairV1, Fin.mk.injEq] at h
      have ⟨hi, hj, ht⟩ :=
        pairVertex_inj (i₁ := i₁.val) (i₂ := i₂.val) j₁.isLt j₂.isLt t₁.isLt t₂.isLt (by omega)
      exact Prod.ext (Prod.ext (Fin.ext hi) (Fin.ext hj)) (Fin.ext ht)
    have hpv01_ne : ∀ q₁ q₂, pairV0 q₁ ≠ pairV1 q₂ := by
      intro q₁ q₂ h
      simp only [pairV0, pairV1, Fin.mk.injEq] at h
      set A₁ := 2 * N * (q₁.1.1.val * N + q₁.1.2.val)
      set A₂ := 2 * N * (q₂.1.1.val * N + q₂.1.2.val)
      have h' : N + 1 + 2 * A₁ + 2 * q₁.2.val = N + 1 + 2 * A₂ + 2 * q₂.2.val + 1 := by
        dsimp [A₁, A₂]; linarith
      omega
    have hpairIdx_card : pairIdx.card = 2 * N * k := by
      simp [pairIdx, Finset.card_product, Fintype.card_fin, k, mul_comm]
    have hcard_star : starF.card = B.card := by
      refine Finset.card_image_of_injective B fun i j h ↦ ?_
      simp only [Sym2.eq_iff, Fin.mk.injEq, z0] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Fin.ext (by omega); omega]
    have hcard_pair : pairF.card = 2 * N * k := by
      rw [← hpairIdx_card]
      refine Finset.card_image_of_injective pairIdx fun q₁ q₂ h ↦ ?_
      simp only [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hpv0_inj h1
      · exact absurd h1 (hpv01_ne q₁ q₂)
    have hdisj_sp : Disjoint starF pairF := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨q, _, h⟩ := Finset.mem_image.mp he2
      simp only [Sym2.eq_iff, Fin.mk.injEq, z0, pairV0, pairV1] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hcardE : (G.toEdgeLabeledGraph.inducedEdges indAnd A).card = B.card + 2 * N * k := by
      rw [hE_eq, Finset.card_union_of_disjoint hdisj_sp, hcard_star, hcard_pair]
    -- Vertices:
    let Vstar : Finset (Fin G.numVertices) :=
      insert z0 (B.image fun i ↦ ⟨1 + i.val, by dsimp [G, buildAndGraph]; omega⟩)
    let Vp0 : Finset (Fin G.numVertices) := pairIdx.image pairV0
    let Vp1 : Finset (Fin G.numVertices) := pairIdx.image pairV1
    have hV_eq : G.toEdgeLabeledGraph.inducedVertices indAnd A = Vstar ∪ Vp0 ∪ Vp1 := by
      change incidentVertices (G.toEdgeLabeledGraph.inducedEdges indAnd A) = Vstar ∪ Vp0 ∪ Vp1
      rw [hE_eq]
      ext v
      simp only [mem_incidentVertices, Finset.mem_union, Vstar, Finset.mem_insert]
      constructor
      · rintro ⟨e, hs | hp, hve⟩
        · obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hs
          simp only [Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · left; left; left; rfl
          · left; left; right; exact Finset.mem_image.mpr ⟨i, hiB, rfl⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          simp only [Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · left; right; exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
          · right; exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
      · rintro (((rfl | hvy) | hv0) | hv1)
        · obtain ⟨i₀, hi₀⟩ := hBne
          exact ⟨s(z0, ⟨1 + i₀.val, by dsimp [G, buildAndGraph]; omega⟩),
            Or.inl (Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩), by simp⟩
        · obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hvy
          exact ⟨s(z0, ⟨1 + i.val, by dsimp [G, buildAndGraph]; omega⟩),
            Or.inl (Finset.mem_image.mpr ⟨i, hiB, rfl⟩), by simp⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv0
          exact ⟨s(pairV0 q, pairV1 q), Or.inr (Finset.mem_image.mpr ⟨q, hq, rfl⟩), by simp⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv1
          exact ⟨s(pairV0 q, pairV1 q), Or.inr (Finset.mem_image.mpr ⟨q, hq, rfl⟩), by simp⟩
    have hcard_Vstar : Vstar.card = B.card + 1 := by
      have hznot : z0 ∉ B.image fun i ↦ (⟨1 + i.val, by dsimp [G, buildAndGraph]; omega⟩ :
          Fin G.numVertices) := by
        intro h
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        simp only [z0, Fin.mk.injEq] at hi
        omega
      rw [Finset.card_insert_of_notMem hznot,
        Finset.card_image_of_injective B fun i j h ↦
          Fin.ext (by simp only [Fin.mk.injEq] at h; omega)]
    have hcard_Vp0 : Vp0.card = 2 * N * k := by
      rw [← hpairIdx_card]; exact Finset.card_image_of_injective _ hpv0_inj
    have hcard_Vp1 : Vp1.card = 2 * N * k := by
      rw [← hpairIdx_card]; exact Finset.card_image_of_injective _ hpv1_inj
    have hdisj_s0 : Disjoint Vstar Vp0 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv2
      rcases Finset.mem_insert.mp hv1 with h | h
      · simp only [pairV0, z0, Fin.mk.injEq] at h; omega
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        have := i.isLt
        simp only [pairV0, Fin.mk.injEq] at hi; omega
    have hdisj_s01 : Disjoint (Vstar ∪ Vp0) Vp1 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv2
      rcases Finset.mem_union.mp hv1 with hs | h0
      · rcases Finset.mem_insert.mp hs with h | h
        · simp only [pairV1, z0, Fin.mk.injEq] at h; omega
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
          have := i.isLt
          simp only [pairV1, Fin.mk.injEq] at hi; omega
      · obtain ⟨q', _, hq'⟩ := Finset.mem_image.mp h0
        exact hpv01_ne q' q hq'
    have hcardV : (G.toEdgeLabeledGraph.inducedVertices indAnd A).card =
        B.card + 1 + 4 * N * k := by
      rw [hV_eq, Finset.card_union_of_disjoint hdisj_s01, Finset.card_union_of_disjoint hdisj_s0,
        hcard_Vstar, hcard_Vp0, hcard_Vp1]
      ring
    exact ⟨hcardE, hcardV⟩

/-- Equivalence between `ThreeExactCover` membership and attaining density `≥ u / (u + 3)` on
`buildAndGraph C` (for valid `C` with `u ≥ 5`, Appendix A `main.tex:1128-1160`). -/
private lemma buildAndGraph_mem_LDand_iff {C : List (List ℕ)}
    (hv : valid3XC C = true) (hu5 : 5 ≤ (dedupList C.flatten).length) :
    (buildAndGraph C, ((dedupList C.flatten).length : ℚ) /
        (((dedupList C.flatten).length : ℚ) + 3)) ∈ LDandDecision ↔
      C ∈ ThreeExactCover := by
  rw [mem_LDandDecision]
  have htriple := (valid3XC_eq_true_iff C).mp hv
  let u := (dedupList C.flatten).length
  let N := C.length
  constructor
  · rintro ⟨A, hA⟩
    dsimp only [buildAndGraph] at A
    simp only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast] at hA
    set B := Finset.univ \ A
    set k := (overlapPairs C B).card
    have hcounts := buildAndGraph_counts C A
    have hBne : B.Nonempty := by
      by_contra hemp
      have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      have hE0 := hcounts.1 hB0
      have hd0 : (buildAndGraph C).toEdgeLabeledGraph.inducedDensity indAnd A = 0 := by
        change edgeDensity ((buildAndGraph C).toEdgeLabeledGraph.inducedEdges indAnd A) = 0
        rw [hE0, edgeDensity_empty]
      rw [hd0] at hA
      have hpos : (0 : ℝ) < (u : ℝ) / ((u : ℝ) + 3) := by positivity
      linarith
    obtain ⟨hE, hV⟩ := hcounts.2 hBne
    have hd_eq : (buildAndGraph C).toEdgeLabeledGraph.inducedDensity indAnd A =
        ((B.card + 2 * N * k : ℕ) : ℝ) / ((B.card + 1 + 4 * N * k : ℕ) : ℝ) := by
      change (((buildAndGraph C).toEdgeLabeledGraph.inducedEdges indAnd A).card : ℝ) /
        (((buildAndGraph C).toEdgeLabeledGraph.inducedVertices indAnd A).card : ℝ) = _
      rw [hE, hV]
    rw [hd_eq] at hA
    have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hkne
      have hBN : B.card ≤ N := by
        simpa [N, Fintype.card_fin] using Finset.card_le_univ B
      have hlt35 :
          ((B.card + 2 * N * k : ℕ) : ℝ) / ((B.card + 1 + 4 * N * k : ℕ) : ℝ) < 3 / 5 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hBN' : (B.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hBN
        have hk1' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        push_cast
        nlinarith
      have h35_lt : (3 / 5 : ℝ) < (u : ℝ) / ((u : ℝ) + 3) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        have hu5' : (5 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu5
        linarith
      linarith
    -- Since `k = 0`, all `{C[i] | i ∈ B}` are pairwise disjoint!
    rw [hk0] at hA
    have hdisj : (B : Set (Fin N)).PairwiseDisjoint (fun i ↦ (C[i]).toFinset) := by
      intro i hi j hj hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hmem : (i, j) ∈ overlapPairs C B := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hlt, ?_⟩
          exact (overlapBool_eq_true_iff _ _).mpr
            ⟨x, List.mem_toFinset.mp hxi, List.mem_toFinset.mp hxj⟩
        have hpos : 0 < k := Finset.card_pos.mpr ⟨(i, j), hmem⟩
        omega
      · have hmem : (j, i) ∈ overlapPairs C B := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hgt, ?_⟩
          exact (overlapBool_eq_true_iff _ _).mpr
            ⟨x, List.mem_toFinset.mp hxj, List.mem_toFinset.mp hxi⟩
        have hpos : 0 < k := Finset.card_pos.mpr ⟨(j, i), hmem⟩
        omega
    -- Hence `3 * B.card = (B.biUnion ...).card ≤ u`.
    have hbi_card : (B.biUnion fun i ↦ (C[i]).toFinset).card = 3 * B.card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun i _ ↦ by
        have ⟨hlen, hnd⟩ := htriple C[i] (List.getElem_mem i.isLt)
        rw [List.toFinset_card_of_nodup hnd, hlen], Finset.sum_const, smul_eq_mul, mul_comm]
    have hbi_sub : (B.biUnion fun i ↦ (C[i]).toFinset) ⊆ C.flatten.toFinset := by
      intro x hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      exact List.mem_toFinset.mpr (List.mem_flatten.mpr
        ⟨C[i], List.getElem_mem i.isLt, List.mem_toFinset.mp hxi⟩)
    have h3B_le : 3 * B.card ≤ u := by
      rw [← hbi_card]
      have : u = C.flatten.toFinset.card := length_dedupList C.flatten
      rw [this]
      exact Finset.card_le_card hbi_sub
    have h3B_ge : u ≤ 3 * B.card := by
      simp only [mul_zero, add_zero] at hA
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hA
      push_cast at hA
      have : (u : ℝ) ≤ 3 * (B.card : ℝ) := by linarith
      exact_mod_cast this
    have hbi_eq : (B.biUnion fun i ↦ (C[i]).toFinset) = C.flatten.toFinset := by
      apply Finset.eq_of_subset_of_card_le hbi_sub
      rw [hbi_card, ← length_dedupList C.flatten]
      omega
    refine ⟨htriple, B.image (fun i : Fin N ↦ C[i]), ?_, ?_⟩
    · intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact List.getElem_mem i.isLt
    · intro x hx
      have hx_bi : x ∈ B.biUnion fun i ↦ (C[i]).toFinset := hbi_eq ▸ List.mem_toFinset.mpr hx
      obtain ⟨i, hiB, hxi⟩ := Finset.mem_biUnion.mp hx_bi
      have huniq : (B.image (fun j : Fin N ↦ C[j])).filter (x ∈ ·) = {C[i]} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, hjB, rfl⟩, hxj⟩
          by_contra hne
          have hij : i ≠ j := fun h ↦ hne (congrArg _ h.symm)
          exact Finset.disjoint_left.mp (hdisj hiB hjB hij) hxi (List.mem_toFinset.mpr hxj)
        · rintro rfl
          exact ⟨⟨i, hiB, rfl⟩, List.mem_toFinset.mp hxi⟩
      rw [huniq, Finset.card_singleton]
  · rintro ⟨_, D, hDC, hcovD⟩
    have hex : ∀ S : {S // S ∈ D}, ∃ i : Fin N, C[i] = S.1 := fun ⟨S, hS⟩ ↦ by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (hDC S hS)
      exact ⟨⟨i, hi⟩, heq⟩
    choose idx hidx using hex
    let B : Finset (Fin N) := D.attach.image idx
    have hidx_inj : Function.Injective idx := fun S₁ S₂ h ↦ Subtype.ext (by
      rw [← hidx S₁, ← hidx S₂, h])
    have hB_card : B.card = D.card := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_attach]
    have h3D : u = 3 * D.card := by
      have hdisjD : (D : Set (List ℕ)).PairwiseDisjoint List.toFinset := by
        intro S₁ hS₁ S₂ hS₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have hx_flat : x ∈ C.flatten :=
          List.mem_flatten.mpr ⟨S₁, hDC S₁ hS₁, List.mem_toFinset.mp hx₁⟩
        have h1 := hcovD x hx_flat
        have hsub : ({S₁, S₂} : Finset (List ℕ)) ⊆ D.filter (x ∈ ·) := by
          intro S hS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hS₁, List.mem_toFinset.mp hx₁⟩
          · exact Finset.mem_filter.mpr ⟨hS₂, List.mem_toFinset.mp hx₂⟩
        have h2 : 2 ≤ (D.filter (x ∈ ·)).card :=
          (Finset.card_pair hne) ▸ Finset.card_le_card hsub
        omega
      have hunionD : D.biUnion List.toFinset = C.flatten.toFinset := by
        ext x
        simp only [Finset.mem_biUnion, List.mem_toFinset]
        constructor
        · rintro ⟨S, hS, hxS⟩; exact List.mem_flatten.mpr ⟨S, hDC S hS, hxS⟩
        · intro hx
          have h1 := hcovD x hx
          obtain ⟨S, hS⟩ := Finset.card_pos.mp (by omega : 0 < (D.filter (x ∈ ·)).card)
          obtain ⟨hSD, hxS⟩ := Finset.mem_filter.mp hS
          exact ⟨S, hSD, hxS⟩
      rw [show u = C.flatten.toFinset.card from length_dedupList C.flatten,
        ← hunionD, Finset.card_biUnion hdisjD,
        Finset.sum_congr rfl fun S hS ↦ by
          have ⟨hlen, hnd⟩ := htriple S (hDC S hS)
          rw [List.toFinset_card_of_nodup hnd, hlen],
        Finset.sum_const, smul_eq_mul, mul_comm]
    let A : Finset (Fin N) := Finset.univ \ B
    have hcomp : Finset.univ \ A = B := by
      ext i; simp [A]
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hk0 : (overlapPairs C B).card = 0 := by
      rw [Finset.card_eq_zero]
      ext ⟨i, j⟩
      simp only [overlapPairs, Finset.mem_filter, Finset.mem_product, overlapBool_eq_true_iff,
        Finset.notMem_empty, iff_false, not_and, not_exists]
      intro ⟨hiB, hjB⟩ hlt x hxi hxj
      obtain ⟨S₁, _, rfl⟩ := Finset.mem_image.mp hiB
      obtain ⟨S₂, _, rfl⟩ := Finset.mem_image.mp hjB
      have hneS : S₁.1 ≠ S₂.1 := fun heq ↦ by
        have hsub : S₁ = S₂ := Subtype.ext heq
        rw [hsub] at hlt
        exact lt_irrefl _ hlt
      rw [hidx S₁] at hxi
      rw [hidx S₂] at hxj
      have hx_flat : x ∈ C.flatten := List.mem_flatten.mpr ⟨S₁.1, hDC S₁.1 S₁.2, hxi⟩
      have h1 := hcovD x hx_flat
      have hsub : ({S₁.1, S₂.1} : Finset (List ℕ)) ⊆ D.filter (x ∈ ·) := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨S₁.2, hxi⟩
        · exact Finset.mem_filter.mpr ⟨S₂.2, hxj⟩
      have h2 : 2 ≤ (D.filter (x ∈ ·)).card :=
        (Finset.card_pair hneS) ▸ Finset.card_le_card hsub
      omega
    have hcounts := buildAndGraph_counts C A
    rw [hcomp] at hcounts
    obtain ⟨hE, hV⟩ := hcounts.2 hBne
    refine ⟨A, ?_⟩
    simp only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
    change _ ≤ (((buildAndGraph C).toEdgeLabeledGraph.inducedEdges indAnd A).card : ℝ) /
      (((buildAndGraph C).toEdgeLabeledGraph.inducedVertices indAnd A).card : ℝ)
    rw [hE, hV, hk0]
    simp only [mul_zero, add_zero]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3B : (u : ℝ) = 3 * (B.card : ℝ) := by exact_mod_cast (by omega : u = 3 * B.card)
    push_cast
    nlinarith

/-- Helper: when `valid3XC C = true` and `u = 0` or `u = 3`, `C ∈ ThreeExactCover`. -/
private lemma mem_threeExactCover_of_u_zero_or_three {C : List (List ℕ)}
    (hv : valid3XC C = true) (hu : (dedupList C.flatten).length = 0 ∨
      (dedupList C.flatten).length = 3) :
    C ∈ ThreeExactCover := by
  have htriple := (valid3XC_eq_true_iff C).mp hv
  rcases hu with hu0 | hu3
  · rw [length_dedupList, Finset.card_eq_zero] at hu0
    refine ⟨htriple, ∅, fun _ h ↦ ?_, fun x hx ↦ ?_⟩
    · cases h
    · have : x ∈ C.flatten.toFinset := List.mem_toFinset.mpr hx
      rw [hu0] at this; cases this
  · rw [length_dedupList] at hu3
    have hCne : C ≠ [] := by
      intro hnil; subst hnil; simp at hu3
    obtain ⟨S, rest, rfl⟩ := List.exists_cons_of_ne_nil hCne
    have ⟨hlen, hnd⟩ := htriple S (List.mem_cons_self ..)
    have hsub : S.toFinset ⊆ (S :: rest).flatten.toFinset := fun x hx ↦
      List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨S, by simp, List.mem_toFinset.mp hx⟩)
    have hcardS : S.toFinset.card = 3 := by rw [List.toFinset_card_of_nodup hnd, hlen]
    have heq : S.toFinset = (S :: rest).flatten.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨htriple, {S}, fun S' hS' ↦ by
      simp only [Finset.mem_singleton] at hS'
      exact hS' ▸ List.mem_cons_self .., ?_⟩
    intro x hx
    have hxS : x ∈ S := List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hx)
    simp [Finset.filter_singleton, hxS]

/-- Correctness of `reduceX3CToLDand`:
`reduceX3CToLDand C ∈ LDandDecision ↔ C ∈ ThreeExactCover`. -/
theorem reduceX3CToLDand_mem_iff (C : List (List ℕ)) :
    reduceX3CToLDand C ∈ LDandDecision ↔ C ∈ ThreeExactCover := by
  unfold reduceX3CToLDand
  set u := (dedupList C.flatten).length
  by_cases hv : valid3XC C = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h03 : ((u == 0) || (u == 3)) = true
    · simp only [h03, ↓reduceIte]
      have hu : u = 0 ∨ u = 3 := by simpa [Bool.or_eq_true, beq_iff_eq] using h03
      constructor
      · intro _; exact mem_threeExactCover_of_u_zero_or_three hv hu
      · intro _
        rw [mem_LDandDecision]
        let l0 : Fin yesGadgetInst.numLabels := ⟨0, by decide⟩
        refine ⟨{l0}, ?_⟩
        have hE : (yesGadgetInst.toEdgeLabeledGraph.inducedEdges indAnd {l0}).card = 1 := by decide
        have hV : (yesGadgetInst.toEdgeLabeledGraph.inducedVertices indAnd {l0}).card = 2 := by
          decide
        simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity, edgeDensity_eq_div]
        change ((1 / 2 : ℚ) : ℝ) ≤
          ((yesGadgetInst.toEdgeLabeledGraph.inducedEdges indAnd {l0}).card : ℝ) /
          ((yesGadgetInst.toEdgeLabeledGraph.inducedVertices indAnd {l0}).card : ℝ)
        rw [hE, hV]; norm_num
    · have h03' : ((u == 0) || (u == 3)) = false := Bool.eq_false_iff.mpr h03
      simp only [h03', Bool.false_eq_true, ↓reduceIte]
      by_cases hlt5 : decide (u < 5) = true
      · simp only [hlt5, ↓reduceIte]
        have hu_lt5 : u < 5 := decide_eq_true_eq.mp hlt5
        have hne0 : u ≠ 0 := by intro h; simp [h] at h03'
        have hne3 : u ≠ 3 := by intro h; simp [h] at h03'
        constructor
        · rintro ⟨B, hB⟩
          have h0 : noGadgetInst.toEdgeLabeledGraph.inducedDensity indAnd B = 0 := by
            have : noGadgetInst.toEdgeLabeledGraph.inducedEdges indAnd B = ∅ := by
              ext e
              induction e using Sym2.ind with
              | _ u _ => exact Fin.elim0 u
            simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity]
            rw [this, edgeDensity_empty]
          rw [h0] at hB; norm_num at hB
        · intro hC
          obtain ⟨q, hq⟩ := three_dvd_card_of_mem_threeExactCover hC
          have : u = 3 * q := (length_dedupList C.flatten).trans hq
          omega
      · have hlt5' : decide (u < 5) = false := Bool.eq_false_iff.mpr hlt5
        simp only [hlt5', Bool.false_eq_true, ↓reduceIte]
        have hu5 : 5 ≤ u := by
          have : ¬ u < 5 := by simpa using hlt5'
          omega
        exact buildAndGraph_mem_LDand_iff hv hu5
  · have hv' : valid3XC C = false := Bool.eq_false_iff.mpr hv
    simp only [hv', Bool.not_false, ↓reduceIte]
    constructor
    · rintro ⟨B, hB⟩
      have h0 : noGadgetInst.toEdgeLabeledGraph.inducedDensity indAnd B = 0 := by
        have : noGadgetInst.toEdgeLabeledGraph.inducedEdges indAnd B = ∅ := by
          ext e
          induction e using Sym2.ind with
          | _ u _ => exact Fin.elim0 u
        simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity]
        rw [this, edgeDensity_empty]
      rw [h0] at hB; norm_num at hB
    · intro hC
      exact absurd ((valid3XC_eq_true_iff C).mpr hC.1) hv

/-- Key `0`-vs-`>0` gap lemma for `reduceX3CToLDAlphaAnd` (Corollary 1, `main.tex:1196`):
on every `C : List (List ℕ)`, letting `(G, τ, δ) := reduceX3CToLDAlphaAnd C`:
- `G.IsWellFormed` and `0 < δ`;
- if `C ∈ ThreeExactCover`, then `∃ B, δ ≤ G.inducedAlphaDensity indAnd B τ`;
- if `C ∉ ThreeExactCover`, then `G.optAlphaDensity indAnd τ = 0` and
  `∀ B, G.inducedAlphaDensity indAnd B τ ≤ 0`. -/
theorem reduceX3CToLDAlphaAnd_gap (C : List (List ℕ)) :
    let p := reduceX3CToLDAlphaAnd C
    p.1.IsWellFormed ∧ 0 < p.2.2 ∧
    (C ∈ ThreeExactCover → ∃ B : Finset (Fin p.1.numLabels),
      (p.2.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedAlphaDensity indAnd B (p.2.1 : ℝ)) ∧
    (C ∉ ThreeExactCover →
      p.1.toEdgeLabeledGraph.optAlphaDensity indAnd (p.2.1 : ℝ) = 0 ∧
      ∀ B : Finset (Fin p.1.numLabels),
        p.1.toEdgeLabeledGraph.inducedAlphaDensity indAnd B (p.2.1 : ℝ) ≤ 0) := by
  suffices h : ∀ p : LabeledGraphInstance × ℚ × ℚ, p = reduceX3CToLDAlphaAnd C →
      p.1.IsWellFormed ∧ 0 < p.2.2 ∧
      (C ∈ ThreeExactCover → ∃ B : Finset (Fin p.1.numLabels),
        (p.2.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedAlphaDensity indAnd B (p.2.1 : ℝ)) ∧
      (C ∉ ThreeExactCover →
        p.1.toEdgeLabeledGraph.optAlphaDensity indAnd (p.2.1 : ℝ) = 0 ∧
        ∀ B : Finset (Fin p.1.numLabels),
          p.1.toEdgeLabeledGraph.inducedAlphaDensity indAnd B (p.2.1 : ℝ) ≤ 0) from h _ rfl
  intro p hp
  unfold reduceX3CToLDAlphaAnd at hp
  set u := (dedupList C.flatten).length
  by_cases hv : valid3XC C = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    by_cases h03 : ((u == 0) || (u == 3)) = true
    · simp only [h03, ↓reduceIte] at hp
      subst hp
      have hu : u = 0 ∨ u = 3 := by simpa [Bool.or_eq_true, beq_iff_eq] using h03
      refine ⟨isWellFormed_yesGadgetInst, by norm_num, ?_,
        fun hnot ↦ absurd (mem_threeExactCover_of_u_zero_or_three hv hu) hnot⟩
      intro _
      let l0 : Fin yesGadgetInst.numLabels := ⟨0, by decide⟩
      refine ⟨{l0}, ?_⟩
      have hE : (yesGadgetInst.toEdgeLabeledGraph.inducedEdges indAnd {l0}).card = 1 := by decide
      have hV : (yesGadgetInst.toEdgeLabeledGraph.inducedVertices indAnd {l0}).card = 2 := by decide
      simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity, edgeAlphaDensity_eq_sub]
      change ((1 : ℚ) : ℝ) ≤
        ((yesGadgetInst.toEdgeLabeledGraph.inducedEdges indAnd {l0}).card : ℝ) -
        ((0 : ℚ) : ℝ) * ((yesGadgetInst.toEdgeLabeledGraph.inducedVertices indAnd {l0}).card : ℝ)
      rw [hE, hV]; norm_num
    · have h03' : ((u == 0) || (u == 3)) = false := Bool.eq_false_iff.mpr h03
      simp only [h03', Bool.false_eq_true, ↓reduceIte] at hp
      by_cases hlt5 : decide (u < 5) = true
      · simp only [hlt5, ↓reduceIte] at hp
        subst hp
        have hu_lt5 : u < 5 := decide_eq_true_eq.mp hlt5
        have hne0 : u ≠ 0 := by intro h; simp [h] at h03'
        have hne3 : u ≠ 3 := by intro h; simp [h] at h03'
        refine ⟨isWellFormed_noGadgetInst, by norm_num, fun hC ↦ ?_, fun _ ↦ ?_⟩
        · obtain ⟨q, hq⟩ := three_dvd_card_of_mem_threeExactCover hC
          have : u = 3 * q := (length_dedupList C.flatten).trans hq
          omega
        · have hzero : ∀ B : Finset (Fin noGadgetInst.numLabels),
              noGadgetInst.toEdgeLabeledGraph.inducedAlphaDensity indAnd B ((1 : ℚ) : ℝ) = 0 := by
            intro B
            have : noGadgetInst.toEdgeLabeledGraph.inducedEdges indAnd B = ∅ := by
              ext e
              induction e using Sym2.ind with
              | _ u _ => exact Fin.elim0 u
            simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
            rw [this, edgeAlphaDensity_empty]
          refine ⟨le_antisymm (Finset.sup'_le _ _ fun B _ ↦ le_of_eq (hzero B))
            (le_of_eq (hzero ∅).symm |>.trans
              (noGadgetInst.toEdgeLabeledGraph.inducedAlphaDensity_le_optAlphaDensity indAnd _ ∅)),
            fun B ↦ le_of_eq (hzero B)⟩
      · have hlt5' : decide (u < 5) = false := Bool.eq_false_iff.mpr hlt5
        simp only [hlt5', Bool.false_eq_true, ↓reduceIte] at hp
        subst hp
        have hu5 : 5 ≤ u := by
          have : ¬ u < 5 := by simpa using hlt5'
          omega
        set G := buildAndGraph C
        set v := G.numVertices
        have hv_pos : 0 < v := by dsimp [v, G, buildAndGraph]; omega
        have hδ_pos : (0 : ℚ) < 1 / (2 * (((u : ℚ) + 3) * (v : ℚ))) := by positivity
        refine ⟨isWellFormed_buildAndGraph C, hδ_pos, ?_, ?_⟩
        · intro hC
          obtain ⟨B, hB⟩ := (buildAndGraph_mem_LDand_iff hv hu5).mpr hC
          simp only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast] at hB
          have hposθ : (0 : ℝ) < (u : ℝ) / ((u : ℝ) + 3) := by positivity
          have hBne : (G.toEdgeLabeledGraph.inducedEdges indAnd B).Nonempty :=
            edgeDensity_pos_iff.mp (lt_of_lt_of_le hposθ hB)
          refine ⟨B, ?_⟩
          simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
          rw [edgeAlphaDensity_eq_card_mul_sub hBne]
          have hVge1 : (1 : ℝ) ≤
              (incidentVertices (G.toEdgeLabeledGraph.inducedEdges indAnd B)).card :=
            Nat.one_le_cast.mpr (card_incidentVertices_pos hBne)
          have hdiff : ((1 / (2 * (((u : ℚ) + 3) * (v : ℚ))) : ℚ) : ℝ) ≤
              G.toEdgeLabeledGraph.inducedDensity indAnd B -
                (((u : ℚ) / ((u : ℚ) + 3) -
                  1 / (2 * (((u : ℚ) + 3) * (v : ℚ))) : ℚ) : ℝ) := by
            push_cast; linarith
          have hδ_posR : (0 : ℝ) < ((1 / (2 * (((u : ℚ) + 3) * (v : ℚ))) : ℚ) : ℝ) :=
            Rat.cast_pos.mpr hδ_pos
          simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity] at hdiff
          dsimp only [v] at hdiff hδ_posR
          nlinarith
        · intro hnot
          have hB_le : ∀ B : Finset (Fin G.numLabels),
              G.toEdgeLabeledGraph.inducedAlphaDensity indAnd B
                (((u : ℚ) / ((u : ℚ) + 3) -
                  1 / (2 * (((u : ℚ) + 3) * (v : ℚ))) : ℚ) : ℝ) ≤ 0 := by
            intro B
            by_cases hempE : G.toEdgeLabeledGraph.inducedEdges indAnd B = ∅
            · simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
              rw [hempE, edgeAlphaDensity_empty]
            · have hBne : (G.toEdgeLabeledGraph.inducedEdges indAnd B).Nonempty :=
                Finset.nonempty_iff_ne_empty.mpr hempE
              have hlt :
                  G.toEdgeLabeledGraph.inducedDensity indAnd B < (u : ℝ) / ((u : ℝ) + 3) := by
                by_contra hge
                push Not at hge
                apply hnot
                rw [← buildAndGraph_mem_LDand_iff hv hu5]
                refine ⟨B, ?_⟩
                simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast] using hge
              set m := (G.toEdgeLabeledGraph.inducedEdges indAnd B).card
              set n := (incidentVertices (G.toEdgeLabeledGraph.inducedEdges indAnd B)).card
              have hn_pos : 0 < n := card_incidentVertices_pos hBne
              have hn_le_v : n ≤ v := by
                have hcard := Finset.card_le_univ
                  (incidentVertices (G.toEdgeLabeledGraph.inducedEdges indAnd B))
                simpa [Fintype.card_fin, v] using hcard
              have hmn_lt : m * (u + 3) < u * n := by
                have hd1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
                have hd2 : (0 : ℝ) < (u : ℝ) + 3 := by positivity
                simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity,
                  edgeDensity_eq_div] at hlt
                rw [div_lt_div_iff₀ hd1 hd2] at hlt
                exact_mod_cast hlt
              have hgap_real : (m : ℝ) * ((u : ℝ) + 3) + 1 ≤ (u : ℝ) * (n : ℝ) := by
                exact_mod_cast (by omega : m * (u + 3) + 1 ≤ u * n)
              simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity,
                edgeAlphaDensity_eq_sub]
              change (m : ℝ) - _ * (n : ℝ) ≤ 0
              push_cast
              have hd2 : (0 : ℝ) < (u : ℝ) + 3 := by positivity
              have hvr : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv_pos
              have hnr : (n : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hn_le_v
              have hmul : (m : ℝ) * (2 * (((u : ℝ) + 3) * (v : ℝ))) ≤
                  ((u : ℝ) * (2 * (v : ℝ)) - 1) * (n : ℝ) := by nlinarith
              have hden : (0 : ℝ) < 2 * (((u : ℝ) + 3) * (v : ℝ)) := by positivity
              have hstep : ((u : ℝ) / ((u : ℝ) + 3) -
                  1 / (2 * (((u : ℝ) + 3) * (v : ℝ)))) * (n : ℝ) =
                  (((u : ℝ) * (2 * (v : ℝ)) - 1) * (n : ℝ)) /
                    (2 * (((u : ℝ) + 3) * (v : ℝ))) := by
                field_simp [ne_of_gt hd2, ne_of_gt hvr]
              rw [hstep, sub_nonpos, le_div_iff₀ hden]
              exact hmul
          refine ⟨le_antisymm (Finset.sup'_le _ _ fun B _ ↦ hB_le B) ?_, hB_le⟩
          let τR : ℝ := (((u : ℚ) / ((u : ℚ) + 3) -
              1 / (2 * (((u : ℚ) + 3) * (v : ℚ))) : ℚ) : ℝ)
          have h0 : G.toEdgeLabeledGraph.inducedAlphaDensity indAnd Finset.univ τR = 0 := by
            have hE0 : G.toEdgeLabeledGraph.inducedEdges indAnd Finset.univ = ∅ :=
              (buildAndGraph_counts C Finset.univ).1 (by simp)
            simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
            rw [hE0, edgeAlphaDensity_empty]
          exact h0 ▸ G.toEdgeLabeledGraph.inducedAlphaDensity_le_optAlphaDensity
            indAnd τR Finset.univ
  · have hv' : valid3XC C = false := Bool.eq_false_iff.mpr hv
    simp only [hv', Bool.not_false, ↓reduceIte] at hp
    subst hp
    refine ⟨isWellFormed_noGadgetInst, by norm_num, fun hC ↦
      absurd ((valid3XC_eq_true_iff C).mpr hC.1) hv, fun _ ↦ ?_⟩
    have hzero : ∀ B : Finset (Fin noGadgetInst.numLabels),
        noGadgetInst.toEdgeLabeledGraph.inducedAlphaDensity indAnd B ((1 : ℚ) : ℝ) = 0 := by
      intro B
      have : noGadgetInst.toEdgeLabeledGraph.inducedEdges indAnd B = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ u _ => exact Fin.elim0 u
      simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
      rw [this, edgeAlphaDensity_empty]
    refine ⟨le_antisymm (Finset.sup'_le _ _ fun B _ ↦ le_of_eq (hzero B))
      (le_of_eq (hzero ∅).symm |>.trans
        (noGadgetInst.toEdgeLabeledGraph.inducedAlphaDensity_le_optAlphaDensity indAnd _ ∅)),
      fun B ↦ le_of_eq (hzero B)⟩

/-! ### Polynomial-Time Computability of Conjunctive Reductions -/

/-- `overlapBool` is computable in polynomial time. -/
private theorem computableInPolyTime_overlapBool :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ overlapBool p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  unfold overlapBool
  exact ComputableInPolyTime.anyWithInput (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.decide_mem
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))

/-- `buildAndGraph` is computable in polynomial time. -/
theorem computableInPolyTime_buildAndGraph :
    ComputableInPolyTime buildAndGraph encNatSetList encLabeledGraphInstance := by
  unfold buildAndGraph
  have hNu : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.length) encNatSetList encUnary :=
    ComputableInPolyTime.length_list (encList encNat)
  have hNb : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.length) encNatSetList encNat :=
    ComputableInPolyTime.unary_to_binary.comp hNu
  have hnv : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ C.length + 1 + 4 * C.length * C.length * C.length)
      encNatSetList encNat := by
    have h4N : ComputableInPolyTime (fun C : List (List ℕ) ↦ 4 * C.length) encNatSetList encNat :=
      ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 4).prod hNb)
    have h4N2 : ComputableInPolyTime (fun C : List (List ℕ) ↦ 4 * C.length * C.length)
        encNatSetList encNat := ComputableInPolyTime.binary_mul.comp (h4N.prod hNb)
    have h4N3 : ComputableInPolyTime
        (fun C : List (List ℕ) ↦ 4 * C.length * C.length * C.length)
        encNatSetList encNat := ComputableInPolyTime.binary_mul.comp (h4N2.prod hNb)
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hNb (ComputableInPolyTime.const 1)) h4N3
  have hrange : ComputableInPolyTime (fun C : List (List ℕ) ↦ List.range C.length)
      encNatSetList (encList encUnary) :=
    ComputableInPolyTime.range.comp hNu
  have hstar : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ (List.range C.length).map fun i ↦
        (0, 1 + i, (List.range C.length).filter fun ℓ ↦ ℓ != i))
      encNatSetList (encList encLabeledEdge) := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    have hi_b : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ p.2)
        (encPair encNatSetList encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have h1i : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ 1 + p.2)
        (encPair encNatSetList encUnary) encNat :=
      ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) hi_b
    have hls_u : ComputableInPolyTime
        (fun p : List (List ℕ) × ℕ ↦ (List.range p.1.length).filter fun ℓ ↦ ℓ != p.2)
        (encPair encNatSetList encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrange.comp (ComputableInPolyTime.fst _ _)) ?_
      exact ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.beq
          (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hls : ComputableInPolyTime
        (fun p : List (List ℕ) × ℕ ↦ (List.range p.1.length).filter fun ℓ ↦ ℓ != p.2)
        (encPair encNatSetList encUnary) (encList encNat) := by
      simpa using (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hls_u
    exact (ComputableInPolyTime.const 0).prod (h1i.prod hls)
  have hpair : ComputableInPolyTime
      (fun C : List (List ℕ) ↦
        (List.range C.length).flatMap fun i ↦
          (List.range C.length).flatMap fun j ↦
            if decide (i < j) && overlapBool (C.getD i []) (C.getD j []) then
              let ls := (List.range C.length).filter fun ℓ ↦ (ℓ != i) && (ℓ != j)
              (List.range (2 * C.length)).map fun t ↦
                let base := (C.length + 1) + 4 * C.length * (i * C.length + j) + 2 * t
                (base, base + 1, ls)
            else [])
      encNatSetList (encList encLabeledEdge) := by
    refine ComputableInPolyTime.flatMapWithInput hrange ?_
    refine ComputableInPolyTime.flatMapWithInput (hrange.comp (ComputableInPolyTime.fst _ _)) ?_
    let encQ := encPair (encPair encNatSetList encUnary) encUnary
    have hC : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.1) encQ encNatSetList :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hi_u : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj_u : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hi_b : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp hi_u
    have hj_b : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp hj_u
    have hlt : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
        encQ encBool :=
      ComputableInPolyTime.binary_lt' hi_b hj_b
    have hCi : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.1.getD q.1.2 [])
        encQ (encList encNat) :=
      ComputableInPolyTime.listGetDWithInput hC hi_u []
    have hCj : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.1.getD q.2 [])
        encQ (encList encNat) :=
      ComputableInPolyTime.listGetDWithInput hC hj_u []
    have hov : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ ↦ overlapBool (q.1.1.getD q.1.2 []) (q.1.1.getD q.2 []))
        encQ encBool :=
      computableInPolyTime_overlapBool.comp (hCi.prod hCj)
    have hcond : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ ↦
          decide (q.1.2 < q.2) && overlapBool (q.1.1.getD q.1.2 []) (q.1.1.getD q.2 []))
        encQ encBool :=
      ComputableInPolyTime.bool_and.comp (hlt.prod hov)
    have hls_u : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ ↦
          (List.range q.1.1.length).filter fun ℓ ↦ (ℓ != q.1.2) && (ℓ != q.2))
        encQ (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrange.comp hC) ?_
      have hne1 : ComputableInPolyTime
          (fun w : ((List (List ℕ) × ℕ) × ℕ) × ℕ ↦ w.2 != w.1.1.2)
          (encPair encQ encUnary) encBool :=
        ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
            (hi_u.comp (ComputableInPolyTime.fst _ _)))
      have hne2 : ComputableInPolyTime
          (fun w : ((List (List ℕ) × ℕ) × ℕ) × ℕ ↦ w.2 != w.1.2)
          (encPair encQ encUnary) encBool :=
        ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
            (hj_u.comp (ComputableInPolyTime.fst _ _)))
      exact ComputableInPolyTime.bool_and.comp (hne1.prod hne2)
    have hls : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ ↦
          (List.range q.1.1.length).filter fun ℓ ↦ (ℓ != q.1.2) && (ℓ != q.2))
        encQ (encList encNat) := by
      simpa using (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hls_u
    have h2N : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ ↦ 2 * q.1.1.length)
        encQ encUnary := by
      have heq : (fun q : (List (List ℕ) × ℕ) × ℕ ↦ 2 * q.1.1.length) =
          (fun q : (List (List ℕ) × ℕ) × ℕ ↦ q.1.1.length + q.1.1.length) := by
        funext q; omega
      rw [heq]
      exact ComputableInPolyTime.unary_add.comp ((hNu.comp hC).prod (hNu.comp hC))
    have hrange2N : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ ↦ List.range (2 * q.1.1.length))
        encQ (encList encUnary) :=
      ComputableInPolyTime.range.comp h2N
    have hbranch : ComputableInPolyTime
        (fun q : (List (List ℕ) × ℕ) × ℕ ↦
          let ls := (List.range q.1.1.length).filter fun ℓ ↦ (ℓ != q.1.2) && (ℓ != q.2)
          (List.range (2 * q.1.1.length)).map fun t ↦
            let base :=
              (q.1.1.length + 1) + 4 * q.1.1.length * (q.1.2 * q.1.1.length + q.2) + 2 * t
            (base, base + 1, ls))
        encQ (encList encLabeledEdge) := by
      refine ComputableInPolyTime.mapWithInput hrange2N ?_
      let encW := encPair encQ encUnary
      have hq : ComputableInPolyTime (fun w : (((List (List ℕ) × ℕ) × ℕ) × ℕ) ↦ w.1) encW encQ :=
        ComputableInPolyTime.fst _ _
      have ht : ComputableInPolyTime (fun w : (((List (List ℕ) × ℕ) × ℕ) × ℕ) ↦ w.2) encW encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have hN' :
          ComputableInPolyTime (fun w : (((List (List ℕ) × ℕ) × ℕ) × ℕ) ↦ w.1.1.1.length)
            encW encNat := (hNb.comp hC).comp hq
      have hi' : ComputableInPolyTime (fun w : (((List (List ℕ) × ℕ) × ℕ) × ℕ) ↦ w.1.1.2)
          encW encNat := hi_b.comp hq
      have hj' : ComputableInPolyTime (fun w : (((List (List ℕ) × ℕ) × ℕ) × ℕ) ↦ w.1.2)
          encW encNat := hj_b.comp hq
      have hslot : ComputableInPolyTime
          (fun w : (((List (List ℕ) × ℕ) × ℕ) × ℕ) ↦ w.1.1.2 * w.1.1.1.length + w.1.2)
          encW encNat :=
        ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul.comp (hi'.prod hN')) hj'
      have h4N' : ComputableInPolyTime
          (fun w : (((List (List ℕ) × ℕ) × ℕ) × ℕ) ↦ 4 * w.1.1.1.length) encW encNat :=
        ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 4).prod hN')
      have hbase : ComputableInPolyTime
          (fun w : (((List (List ℕ) × ℕ) × ℕ) × ℕ) ↦
            (w.1.1.1.length + 1) +
              4 * w.1.1.1.length * (w.1.1.2 * w.1.1.1.length + w.1.2) + 2 * w.2)
          encW encNat :=
        ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_add' hN' (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.binary_mul.comp (h4N'.prod hslot)))
          (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod ht))
      have hbase1 : ComputableInPolyTime
          (fun w : (((List (List ℕ) × ℕ) × ℕ) × ℕ) ↦
            (w.1.1.1.length + 1) + 4 * w.1.1.1.length * (w.1.1.2 * w.1.1.1.length + w.1.2) +
              2 * w.2 + 1)
          encW encNat :=
        ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const 1)
      exact hbase.prod (hbase1.prod (hls.comp hq))
    exact hcond.ite hbranch (ComputableInPolyTime.const [])
  have hedges : ComputableInPolyTime buildAndGraphEdges encNatSetList (encList encLabeledEdge) :=
    (ComputableInPolyTime.listAppend encLabeledEdge).comp (hstar.prod hpair)
  exact computableInPolyTime_labeledGraphMk hnv hNb hedges

/-- Shared polynomial-time guards for `reduceX3CToLDand` and `reduceX3CToLDAlphaAnd*`. -/
private theorem computableInPolyTime_uNat :
    ComputableInPolyTime (fun C : List (List ℕ) ↦ (dedupList C.flatten).length)
      encNatSetList encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp
      ((computableInPolyTime_dedupList encNat).comp (ComputableInPolyTime.flatten encNat)))

private theorem computableInPolyTime_u03 :
    ComputableInPolyTime
      (fun C : List (List ℕ) ↦
        ((dedupList C.flatten).length == 0) || ((dedupList C.flatten).length == 3))
      encNatSetList encBool := by
  have h0 : ComputableInPolyTime (fun C : List (List ℕ) ↦ (dedupList C.flatten).length == 0)
      encNatSetList encBool :=
    ComputableInPolyTime.beq computableInPolyTime_uNat (ComputableInPolyTime.const 0)
  have h3 : ComputableInPolyTime (fun C : List (List ℕ) ↦ (dedupList C.flatten).length == 3)
      encNatSetList encBool :=
    ComputableInPolyTime.beq computableInPolyTime_uNat (ComputableInPolyTime.const 3)
  exact ComputableInPolyTime.bool_or.comp (h0.prod h3)

private theorem computableInPolyTime_ult5 :
    ComputableInPolyTime (fun C : List (List ℕ) ↦ decide ((dedupList C.flatten).length < 5))
      encNatSetList encBool :=
  ComputableInPolyTime.binary_lt' computableInPolyTime_uNat (ComputableInPolyTime.const 5)

/-- `reduceX3CToLDand` is computable in polynomial time. -/
theorem computableInPolyTime_reduceX3CToLDand :
    ComputableInPolyTime reduceX3CToLDand encNatSetList encLDInstance := by
  unfold reduceX3CToLDand
  have hu : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ ((dedupList C.flatten).length : ℚ)) encNatSetList encRat :=
    ComputableInPolyTime.rat_natCast.comp computableInPolyTime_uNat
  have hθ : ComputableInPolyTime
      (fun C : List (List ℕ) ↦
        ((dedupList C.flatten).length : ℚ) / (((dedupList C.flatten).length : ℚ) + 3))
      encNatSetList encRat :=
    ComputableInPolyTime.rat_div' hu
      (ComputableInPolyTime.rat_add' hu (ComputableInPolyTime.const 3))
  have hinv : ComputableInPolyTime (fun C : List (List ℕ) ↦ !valid3XC C) encNatSetList encBool :=
    ComputableInPolyTime.bool_not.comp computableInPolyTime_valid3XC
  exact hinv.ite (ComputableInPolyTime.const (noGadgetInst, 1))
    (computableInPolyTime_u03.ite (ComputableInPolyTime.const (yesGadgetInst, 1 / 2))
      (computableInPolyTime_ult5.ite (ComputableInPolyTime.const (noGadgetInst, 1))
        (computableInPolyTime_buildAndGraph.prod hθ)))

/-- `reduceX3CToLDAlphaAnd` is computable in polynomial time. -/
theorem computableInPolyTime_reduceX3CToLDAlphaAnd :
    ComputableInPolyTime reduceX3CToLDAlphaAnd encNatSetList encLDAlphaInstance := by
  unfold reduceX3CToLDAlphaAnd
  have hu : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ ((dedupList C.flatten).length : ℚ)) encNatSetList encRat :=
    ComputableInPolyTime.rat_natCast.comp computableInPolyTime_uNat
  have hv : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ ((buildAndGraph C).numVertices : ℚ)) encNatSetList encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (computableInPolyTime_numVertices.comp computableInPolyTime_buildAndGraph)
  have hu3 : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ ((dedupList C.flatten).length : ℚ) + 3) encNatSetList encRat :=
    ComputableInPolyTime.rat_add' hu (ComputableInPolyTime.const 3)
  have hδ : ComputableInPolyTime
      (fun C : List (List ℕ) ↦
        1 / (2 * ((((dedupList C.flatten).length : ℚ) + 3) *
          ((buildAndGraph C).numVertices : ℚ))))
      encNatSetList encRat :=
    ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.rat_mul' hu3 hv))
  have hτ : ComputableInPolyTime
      (fun C : List (List ℕ) ↦
        ((dedupList C.flatten).length : ℚ) / (((dedupList C.flatten).length : ℚ) + 3) -
          1 / (2 * ((((dedupList C.flatten).length : ℚ) + 3) *
            ((buildAndGraph C).numVertices : ℚ))))
      encNatSetList encRat :=
    ComputableInPolyTime.rat_sub' (ComputableInPolyTime.rat_div' hu hu3) hδ
  have hinv : ComputableInPolyTime (fun C : List (List ℕ) ↦ !valid3XC C) encNatSetList encBool :=
    ComputableInPolyTime.bool_not.comp computableInPolyTime_valid3XC
  exact hinv.ite (ComputableInPolyTime.const (noGadgetInst, 1, 1))
    (computableInPolyTime_u03.ite (ComputableInPolyTime.const (yesGadgetInst, 0, 1))
      (computableInPolyTime_ult5.ite (ComputableInPolyTime.const (noGadgetInst, 1, 1))
        (computableInPolyTime_buildAndGraph.prod (hτ.prod hδ))))

/-- `reduceX3CToLDAlphaAndPos` is computable in polynomial time. -/
theorem computableInPolyTime_reduceX3CToLDAlphaAndPos :
    ComputableInPolyTime reduceX3CToLDAlphaAndPos encNatSetList encLDInstance :=
  ((ComputableInPolyTime.fst encLabeledGraphInstance (encPair encRat encRat)).prod
    ((ComputableInPolyTime.fst encRat encRat).comp
      (ComputableInPolyTime.snd encLabeledGraphInstance (encPair encRat encRat)))).comp
    computableInPolyTime_reduceX3CToLDAlphaAnd

/-! ### Main Complexity Theorems for Conjunctive Case -/

/-- **Theorem 1 (`thr:npand`, `main.tex:320`)**: `LDand` is NP-hard. -/
theorem LDand_npHard : NPHard encLDInstance LDandDecision :=
  ThreeExactCover_npHard.trans
    ⟨reduceX3CToLDand, computableInPolyTime_reduceX3CToLDand,
      fun C ↦ (reduceX3CToLDand_mem_iff C).symm⟩

/-- **Corollary 1 (`cor:npalpha`, `main.tex:601`, conjunctive positivity form)**:
deciding whether `LD-α` under `indAnd` admits a subgraph of strictly positive `α`-density is
NP-hard. -/
theorem LDAlphaAndPos_npHard : NPHard encLDInstance LDAlphaAndPos := by
  refine ThreeExactCover_npHard.trans
    ⟨reduceX3CToLDAlphaAndPos, computableInPolyTime_reduceX3CToLDAlphaAndPos, fun C ↦ ?_⟩
  rw [mem_LDAlphaAndPos]; dsimp only [reduceX3CToLDAlphaAndPos]
  rcases reduceX3CToLDAlphaAnd_gap C with ⟨_, hδpos, hyes, hno⟩
  constructor
  · intro hC
    obtain ⟨B, hB⟩ := hyes hC
    exact ⟨B, lt_of_lt_of_le (Rat.cast_pos.mpr hδpos) hB⟩
  · rintro ⟨B, hB⟩
    by_contra hnot
    have hle := (hno hnot).2 B
    exact not_le_of_gt hB hle

/-- **Corollary 1 (`cor:npalpha`, `main.tex:601`, conjunctive threshold form)**:
`LD-α` under `indAnd` is NP-hard. -/
theorem LDAlphaAnd_npHard : NPHard encLDAlphaInstance LDAlphaAndDecision := by
  refine ThreeExactCover_npHard.trans
    ⟨reduceX3CToLDAlphaAnd, computableInPolyTime_reduceX3CToLDAlphaAnd, fun C ↦ ?_⟩
  rw [mem_LDAlphaAndDecision]
  rcases reduceX3CToLDAlphaAnd_gap C with ⟨_, hδpos, hyes, hno⟩
  constructor
  · exact hyes
  · rintro ⟨B, hB⟩
    by_contra hnot
    have hle := (hno hnot).2 B
    have hδR : (0 : ℝ) < ((reduceX3CToLDAlphaAnd C).2.2 : ℝ) := Rat.cast_pos.mpr hδpos
    linarith

/-- **Corollary 1 (`cor:npalpha`, `main.tex:601`, conjunctive inapproximability — solution form)**:
if any polynomial-time algorithm `A` outputs a label set achieving any positive multiplicative
approximation factor `ρ(I, α) > 0` of `optAlphaDensity indAnd` on well-formed instances, then
`P = NP` (for every encoding). -/
theorem LDAlphaAnd_inapprox_solution
    {A : LabeledGraphInstance × ℚ → List ℕ}
    (hA : ComputableInPolyTime A encLDInstance (encList encNat))
    {ρ : LabeledGraphInstance × ℚ → ℝ}
    (hρ : ∀ p, 0 < ρ p)
    (happrox : ∀ p : LabeledGraphInstance × ℚ, p.1.IsWellFormed →
      ρ p * p.1.toEdgeLabeledGraph.optAlphaDensity indAnd (p.2 : ℝ) ≤
        p.1.toEdgeLabeledGraph.inducedAlphaDensity indAnd (p.1.labelFinset (A p)) (p.2 : ℝ))
    {γ : Type} (enc : γ ↪ List Bool) :
    P enc = NP enc := by
  have hmemP : ThreeExactCover ∈ P encNatSetList := by
    rw [mem_P]
    have hval := computableInPolyTime_evalAlphaAnd.comp
      (computableInPolyTime_reduceX3CToLDAlphaAndPos.prod
        (hA.comp computableInPolyTime_reduceX3CToLDAlphaAndPos))
    have hdec := ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const 0) hval
    refine ⟨_, hdec, fun C ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [decide_eq_true_eq]
    rcases reduceX3CToLDAlphaAnd_gap C with ⟨hwf, hδpos, hyes, hno⟩
    have heval := evalAlphaAnd_eq hwf (reduceX3CToLDAlphaAnd C).2.1
      (A (reduceX3CToLDAlphaAndPos C))
    change C ∈ ThreeExactCover ↔
      0 < evalAlphaAnd (reduceX3CToLDAlphaAnd C).1 (reduceX3CToLDAlphaAnd C).2.1
        (A (reduceX3CToLDAlphaAndPos C))
    constructor
    · intro hC
      obtain ⟨B, hB⟩ := hyes hC
      have hopt_pos : 0 < (reduceX3CToLDAlphaAnd C).1.toEdgeLabeledGraph.optAlphaDensity
          indAnd ((reduceX3CToLDAlphaAnd C).2.1 : ℝ) :=
        lt_of_lt_of_le (Rat.cast_pos.mpr hδpos)
          (le_trans hB
            ((reduceX3CToLDAlphaAnd C).1.toEdgeLabeledGraph.inducedAlphaDensity_le_optAlphaDensity
              indAnd _ B))
      have hmul := mul_pos (hρ (reduceX3CToLDAlphaAndPos C)) hopt_pos
      have hge := happrox (reduceX3CToLDAlphaAndPos C) hwf
      have hposR : (0 : ℝ) < (evalAlphaAnd (reduceX3CToLDAlphaAnd C).1
          (reduceX3CToLDAlphaAnd C).2.1 (A (reduceX3CToLDAlphaAndPos C)) : ℝ) := by
        rw [heval]
        exact lt_of_lt_of_le hmul hge
      exact Rat.cast_pos.mp hposR
    · intro hposQ
      by_contra hnot
      have hposR : (0 : ℝ) < (evalAlphaAnd (reduceX3CToLDAlphaAnd C).1
          (reduceX3CToLDAlphaAnd C).2.1 (A (reduceX3CToLDAlphaAndPos C)) : ℝ) :=
        Rat.cast_pos.mpr hposQ
      rw [heval] at hposR
      have hle := (hno hnot).2
        ((reduceX3CToLDAlphaAnd C).1.labelFinset (A (reduceX3CToLDAlphaAndPos C)))
      linarith
  exact ThreeExactCover_npComplete.P_eq_NP_of_mem_P hmemP enc

/-- **Corollary 1 (`cor:npalpha`, `main.tex:601`, conjunctive inapproximability — value form)**:
if any polynomial-time algorithm `A : LabeledGraphInstance × ℚ → ℚ` approximates
`optAlphaDensity indAnd` within any positive multiplicative factor `ρ(I, α) > 0` on well-formed
instances (`ρ(p) * OPT ≤ A(p) ≤ OPT`), then `P = NP` (for every encoding). -/
theorem LDAlphaAnd_inapprox_value
    {A : LabeledGraphInstance × ℚ → ℚ}
    (hA : ComputableInPolyTime A encLDInstance encRat)
    {ρ : LabeledGraphInstance × ℚ → ℝ}
    (hρ : ∀ p, 0 < ρ p)
    (hlo : ∀ p : LabeledGraphInstance × ℚ, p.1.IsWellFormed →
      ρ p * p.1.toEdgeLabeledGraph.optAlphaDensity indAnd (p.2 : ℝ) ≤ (A p : ℝ))
    (hhi : ∀ p : LabeledGraphInstance × ℚ, p.1.IsWellFormed →
      (A p : ℝ) ≤ p.1.toEdgeLabeledGraph.optAlphaDensity indAnd (p.2 : ℝ))
    {γ : Type} (enc : γ ↪ List Bool) :
    P enc = NP enc := by
  have hmemP : ThreeExactCover ∈ P encNatSetList := by
    rw [mem_P]
    have hdec := ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const 0)
      (hA.comp computableInPolyTime_reduceX3CToLDAlphaAndPos)
    refine ⟨_, hdec, fun C ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [decide_eq_true_eq]
    rcases reduceX3CToLDAlphaAnd_gap C with ⟨hwf, hδpos, hyes, hno⟩
    constructor
    · intro hC
      obtain ⟨B, hB⟩ := hyes hC
      have hopt_pos : 0 < (reduceX3CToLDAlphaAnd C).1.toEdgeLabeledGraph.optAlphaDensity
          indAnd ((reduceX3CToLDAlphaAnd C).2.1 : ℝ) :=
        lt_of_lt_of_le (Rat.cast_pos.mpr hδpos)
          (le_trans hB
            ((reduceX3CToLDAlphaAnd C).1.toEdgeLabeledGraph.inducedAlphaDensity_le_optAlphaDensity
              indAnd _ B))
      have hposR : (0 : ℝ) < (A (reduceX3CToLDAlphaAndPos C) : ℝ) :=
        lt_of_lt_of_le (mul_pos (hρ (reduceX3CToLDAlphaAndPos C)) hopt_pos)
          (hlo (reduceX3CToLDAlphaAndPos C) hwf)
      exact Rat.cast_pos.mp hposR
    · intro hposQ
      by_contra hnot
      have hopt0 : (reduceX3CToLDAlphaAndPos C).1.toEdgeLabeledGraph.optAlphaDensity
          indAnd ((reduceX3CToLDAlphaAndPos C).2 : ℝ) = 0 := (hno hnot).1
      have hle := hhi (reduceX3CToLDAlphaAndPos C) hwf
      have hposR : (0 : ℝ) < (A (reduceX3CToLDAlphaAndPos C) : ℝ) := Rat.cast_pos.mpr hposQ
      linarith
  exact ThreeExactCover_npComplete.P_eq_NP_of_mem_P hmemP enc

end Papers.arxiv_2210_10583
