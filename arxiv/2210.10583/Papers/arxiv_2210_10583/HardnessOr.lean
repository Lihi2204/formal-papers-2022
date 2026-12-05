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

public import Papers.arxiv_2210_10583.HardnessCommon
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
# NP-Hardness and Inapproximability of `LDor` and Disjunctive `LD-α` (`arXiv:2210.10583`)

This module formalizes the polynomial-time reduction from `Cslib.Complexity.ThreeExactCover`
(Appendix A, `main.tex:1162-1197`) proving:

* **Theorem 3 (`thr:npor`, `main.tex:399`)**: `LDor` is NP-hard (`LDor_npHard`).
* **Corollary 1 (`cor:npalpha`, `main.tex:601`, disjunctive case)**: `LD-α` under `indOr` is
  NP-hard (`LDAlphaOr_npHard`, `LDAlphaOrPos_npHard`) and admits no polynomial-time algorithm
  with any positive multiplicative approximation factor unless `P = NP`
  (`LDAlphaOr_inapprox_solution`, `LDAlphaOr_inapprox_value`).
-/

public section

namespace Papers.arxiv_2210_10583

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Reduction Graph Construction (`main.tex:1166-1170`) -/

/-- Fixed yes-instance: single edge `(0, 1)` with label `0` (`d = 1/2`, `g(·; 0) = 1`). -/
@[expose] def yesGadgetInst : LabeledGraphInstance :=
  ⟨2, 1, [(0, 1, [0])]⟩

/-- Fixed no-instance: empty graph (`d = 0`, `g(·; α) = 0`). -/
@[expose] def noGadgetInst : LabeledGraphInstance :=
  ⟨0, 0, []⟩

/-- Edge list of the disjunctive reduction graph `buildOrGraph C`. -/
@[expose] def buildOrGraphEdges (C : List (List ℕ)) : List (ℕ × ℕ × List ℕ) :=
  ((List.range C.length).map fun i ↦ (0, 2 + i, [i])) ++
  ((dedupList C.flatten).zipIdx.flatMap fun p ↦
    [(0, 2 + C.length + p.2,
        (List.range C.length).filter fun i ↦ decide (p.1 ∈ C.getD i [])),
     (1, 2 + C.length + p.2,
        (List.range C.length).filter fun i ↦ decide (p.1 ∈ C.getD i []))])

/-- The disjunctive reduction graph `G` constructed from a 3-Exact-Cover instance `C`
(`main.tex:1166-1170`): vertices are `z₁ = 0`, `z₂ = 1`, `y_i = 2 + i` (`i < N`), and
`x_r = 2 + N + r` (`r < |U|`), where `U = dedupList C.flatten`. -/
@[expose] def buildOrGraph (C : List (List ℕ)) : LabeledGraphInstance :=
  ⟨2 + C.length + (dedupList C.flatten).length, C.length, buildOrGraphEdges C⟩

/-- Polynomial-time reduction from `ThreeExactCover` to `LDorDecision`. -/
@[expose] def reduceX3CToLDor (C : List (List ℕ)) : LabeledGraphInstance × ℚ :=
  if !valid3XC C then (noGadgetInst, 1)
  else if C.isEmpty then (yesGadgetInst, 1 / 2)
  else
    let u := (dedupList C.flatten).length
    (buildOrGraph C, (7 * (u : ℚ)) / (6 + 4 * (u : ℚ)))

/-- Polynomial-time reduction from `ThreeExactCover` to `LDAlphaOrDecision`. -/
@[expose] def reduceX3CToLDAlphaOr (C : List (List ℕ)) : LabeledGraphInstance × ℚ × ℚ :=
  if !valid3XC C then (noGadgetInst, 1, 1)
  else if C.isEmpty then (yesGadgetInst, 0, 1)
  else
    let G := buildOrGraph C
    let u : ℚ := ((dedupList C.flatten).length : ℚ)
    let v : ℚ := (G.numVertices : ℚ)
    let δ : ℚ := 1 / (2 * ((4 * u + 6) * v))
    (G, (7 * u) / (4 * u + 6) - δ, δ)

/-- Polynomial-time reduction from `ThreeExactCover` to `LDAlphaOrPos`. -/
@[expose] def reduceX3CToLDAlphaOrPos (C : List (List ℕ)) : LabeledGraphInstance × ℚ :=
  let p := reduceX3CToLDAlphaOr C
  (p.1, p.2.1)

/-! ### Well-Formedness and Exact Edge/Vertex Counts -/

/-- `yesGadgetInst` is well-formed. -/
theorem isWellFormed_yesGadgetInst : yesGadgetInst.IsWellFormed := by
  refine ⟨fun t ht ↦ ?_, by simp [yesGadgetInst]⟩
  simp only [yesGadgetInst, List.mem_singleton] at ht
  subst ht
  dsimp [yesGadgetInst]
  exact ⟨by omega, by omega, fun ℓ hℓ ↦ by simp at hℓ; omega⟩

/-- `noGadgetInst` is well-formed. -/
theorem isWellFormed_noGadgetInst : noGadgetInst.IsWellFormed := by
  refine ⟨fun _ h ↦ ?_, by simp [noGadgetInst]⟩
  cases h

/-- `buildOrGraph C` is always well-formed. -/
theorem isWellFormed_buildOrGraph (C : List (List ℕ)) : (buildOrGraph C).IsWellFormed := by
  set U := dedupList C.flatten
  set N := C.length
  set starEdges := (List.range N).map fun i ↦ (0, 2 + i, [i])
  set elemEdges := U.zipIdx.flatMap fun p ↦
    let ls := (List.range N).filter fun i ↦ decide (p.1 ∈ C.getD i [])
    [(0, 2 + N + p.2, ls), (1, 2 + N + p.2, ls)]
  constructor
  · intro t ht
    change t ∈ starEdges ++ elemEdges at ht
    rcases List.mem_append.mp ht with hs | he
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      rw [List.mem_range] at hi
      dsimp [buildOrGraph]
      exact ⟨by omega, by omega, fun ℓ hℓ ↦ by simp at hℓ; omega⟩
    · obtain ⟨⟨x, r⟩, hxr, hmem⟩ := List.mem_flatMap.mp he
      have hr : r < U.length := by
        rw [List.mem_zipIdx_iff_getElem?] at hxr
        rcases lt_or_ge r U.length with h | h
        · exact h
        · have : U[r]? = none := List.getElem?_eq_none h
          simp [this] at hxr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hUlen : U.length = (dedupList C.flatten).length := rfl
      rcases hmem with rfl | rfl
      · dsimp [buildOrGraph]
        exact ⟨by omega, by omega, fun ℓ hℓ ↦ by
          simp only [List.mem_filter, List.mem_range] at hℓ; exact hℓ.1⟩
      · dsimp [buildOrGraph]
        exact ⟨by omega, by omega, fun ℓ hℓ ↦ by
          simp only [List.mem_filter, List.mem_range] at hℓ; exact hℓ.1⟩
  · change ((starEdges ++ elemEdges).map fun t ↦ (t.1, t.2.1)).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · have hmap : (starEdges.map fun t ↦ (t.1, t.2.1)) =
          (List.range N).map fun i ↦ (0, 2 + i) := by
        simp [starEdges, List.map_map]
      rw [hmap]
      exact List.Nodup.map (fun _ _ h ↦ by simp at h; omega) List.nodup_range
    · have hmap : (elemEdges.map fun t ↦ (t.1, t.2.1)) =
          (List.range U.length).flatMap fun r ↦ [(0, 2 + N + r), (1, 2 + N + r)] := by
        have hzip : U.zipIdx.map Prod.snd = List.range U.length := by
          apply List.ext_getElem (by simp)
          intro i hi _
          simp
        calc
          (elemEdges.map fun t ↦ (t.1, t.2.1))
            = U.zipIdx.flatMap fun p ↦ [(0, 2 + N + p.2), (1, 2 + N + p.2)] := by
                simp [elemEdges, List.map_flatMap]
          _ = (U.zipIdx.map Prod.snd).flatMap fun r ↦ [(0, 2 + N + r), (1, 2 + N + r)] := by
                rw [List.flatMap_map]
          _ = (List.range U.length).flatMap fun r ↦ [(0, 2 + N + r), (1, 2 + N + r)] := by
                rw [hzip]
      rw [hmap]
      rw [List.nodup_flatMap]
      refine ⟨fun r _ ↦ by simp, ?_⟩
      refine List.Pairwise.imp_of_mem (fun {a b} _ _ hab ↦ ?_) List.nodup_range
      intro x hx hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
    · intro a ha b hb heq
      subst heq
      obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t₂, ht₂, h2⟩ := List.mem_map.mp hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht₁
      rw [List.mem_range] at hi
      obtain ⟨⟨x, r⟩, _, hmem⟩ := List.mem_flatMap.mp ht₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> simp only [Prod.mk.injEq] at h2 <;> omega

/-- Exact edge and vertex counts for `buildOrGraph C` under `indOr` on any nonempty label set `A`
(Appendix A, `main.tex:1174-1176`). -/
private lemma buildOrGraph_counts {C : List (List ℕ)} (hv : valid3XC C = true)
    (A : Finset (Fin C.length)) (hAne : A.Nonempty) :
    let G := buildOrGraph C
    let cov : Finset ℕ := A.biUnion fun i ↦ (C[i]).toFinset
    (G.toEdgeLabeledGraph.inducedEdges indOr A).card = 2 * cov.card + A.card ∧
    (G.toEdgeLabeledGraph.inducedVertices indOr A).card = 2 + cov.card + A.card ∧
    3 ≤ cov.card ∧ cov.card ≤ 3 * A.card ∧ cov.card ≤ (dedupList C.flatten).length := by
  intro G cov
  have htriple := (valid3XC_eq_true_iff C).mp hv
  have hwf := isWellFormed_buildOrGraph C
  let U := dedupList C.flatten
  let N := C.length
  -- Bounds on `cov.card`:
  have hcov_ge3 : 3 ≤ cov.card := by
    obtain ⟨i₀, hi₀⟩ := hAne
    have hsub : (C[i₀]).toFinset ⊆ cov :=
      Finset.subset_biUnion_of_mem (fun i ↦ (C[i]).toFinset) hi₀
    have ⟨hlen, hnd⟩ := htriple C[i₀] (List.getElem_mem i₀.isLt)
    have hcard3 : (C[i₀]).toFinset.card = 3 := by rw [List.toFinset_card_of_nodup hnd, hlen]
    exact hcard3 ▸ Finset.card_le_card hsub
  have hcov_le3A : cov.card ≤ 3 * A.card := by
    calc
      cov.card ≤ ∑ i ∈ A, (C[i]).toFinset.card := Finset.card_biUnion_le
      _ = ∑ _i ∈ A, 3 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have ⟨hlen, hnd⟩ := htriple C[i] (List.getElem_mem i.isLt)
            rw [List.toFinset_card_of_nodup hnd, hlen]
      _ = 3 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcov_sub_U : cov ⊆ U.toFinset := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    rw [List.mem_toFinset, mem_dedupList]
    exact List.mem_flatten.mpr ⟨C[i], List.getElem_mem i.isLt, List.mem_toFinset.mp hxi⟩
  have hcov_le_U : cov.card ≤ U.length := by
    rw [length_dedupList]
    have : U.toFinset = C.flatten.toFinset := by
      ext x; simp only [List.mem_toFinset, U, mem_dedupList]
    exact this ▸ Finset.card_le_card hcov_sub_U
  -- Use `evalAlphaOr_eq` / `eval_counts_eq_induced` via explicit finset decomposition!
  let covIdx : Finset (Fin U.length) := Finset.univ.filter fun r ↦ U[r] ∈ cov
  have hcovIdx_card : covIdx.card = cov.card := by
    refine Finset.card_bij (fun r _ ↦ U[r]) ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h
      exact List.nodup_iff_injective_getElem.mp (nodup_dedupList C.flatten) h
    · intro x hx
      have hxU : x ∈ U := List.mem_toFinset.mp (hcov_sub_U hx)
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hxU
      exact ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hUlen : U.length = (dedupList C.flatten).length := rfl
  let z1 : Fin G.numVertices := ⟨0, by dsimp [G, buildOrGraph]; omega⟩
  let z2 : Fin G.numVertices := ⟨1, by dsimp [G, buildOrGraph]; omega⟩
  let starF : Finset (Sym2 (Fin G.numVertices)) :=
    A.image fun i ↦ s(z1, ⟨2 + i.val, by dsimp [G, buildOrGraph]; omega⟩)
  let elemF0 : Finset (Sym2 (Fin G.numVertices)) :=
    covIdx.image fun r ↦ s(z1, ⟨2 + N + r.val, by dsimp [G, buildOrGraph, N]; omega⟩)
  let elemF1 : Finset (Sym2 (Fin G.numVertices)) :=
    covIdx.image fun r ↦ s(z2, ⟨2 + N + r.val, by dsimp [G, buildOrGraph, N]; omega⟩)
  have hE_eq : G.toEdgeLabeledGraph.inducedEdges indOr A = starF ∪ elemF0 ∪ elemF1 := by
    ext e
    have hmem_ind : ∀ e' : Sym2 (Fin G.numVertices),
        e' ∈ G.toEdgeLabeledGraph.inducedEdges indOr A ↔
        e' ∈ G.toEdgeLabeledGraph.graph.edgeFinset ∧
          ∃ ℓ ∈ A, ℓ ∈ G.toEdgeLabeledGraph.lab e' := by
      intro e'
      refine (EdgeLabeledGraph.mem_inducedEdges (G := G.toEdgeLabeledGraph)
        (f := indOr) (B := A)).trans ?_
      exact and_congr_right fun _ ↦ (indOr_eq_true_iff _ _).trans
        ⟨fun ⟨ℓ, h⟩ ↦ ⟨ℓ, (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩,
         fun ⟨ℓ, h1, h2⟩ ↦ ⟨ℓ, Finset.mem_inter.mpr ⟨h1, h2⟩⟩⟩
    rw [hmem_ind e, G.mem_edgeFinset_iff_of_wellFormed hwf]
    simp only [Finset.mem_union]
    constructor
    · rintro ⟨⟨t, ht, hmap⟩, ⟨ℓ, hℓA, hℓlab⟩⟩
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
      rw [he_eq] at hℓlab ⊢
      have hℓt : ℓ.val ∈ t.2.2 := (G.lab_of_mem_edges hwf ht hu hv' ℓ).mp hℓlab
      change t ∈ ((List.range N).map fun i ↦ (0, 2 + i, [i])) ++
        (U.zipIdx.flatMap fun p ↦
          let ls := (List.range N).filter fun i ↦ decide (p.1 ∈ C.getD i [])
          [(0, 2 + N + p.2, ls), (1, 2 + N + p.2, ls)]) at ht
      rcases List.mem_append.mp ht with hs | he
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
        simp only [List.mem_singleton] at hℓt
        have hi_eq : (⟨i, List.mem_range.mp hi⟩ : Fin C.length) = ℓ := Fin.ext hℓt.symm
        left; left
        exact Finset.mem_image.mpr ⟨ℓ, hℓA, by simp [z1, hℓt]⟩
      · obtain ⟨⟨x, r⟩, hxr, hmem⟩ := List.mem_flatMap.mp he
        have hr_spec : r < U.length ∧ U[r]? = some x := by
          rw [List.mem_zipIdx_iff_getElem?] at hxr
          rcases lt_or_ge r U.length with h | h
          · exact ⟨h, by simpa using hxr⟩
          · simp [List.getElem?_eq_none h] at hxr
        have hx_eq : U[r]'hr_spec.1 = x := by
          have := hr_spec.2
          rw [List.getElem?_eq_getElem hr_spec.1] at this
          exact Option.some.inj this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hℓt
          have hxr_cov : (⟨r, hr_spec.1⟩ : Fin U.length) ∈ covIdx := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change U[r]'hr_spec.1 ∈ cov
            rw [hx_eq]
            refine Finset.mem_biUnion.mpr ⟨ℓ, hℓA, List.mem_toFinset.mpr ?_⟩
            have hget : C.getD ℓ.val [] = C[ℓ.val]'ℓ.isLt := List.getD_eq_getElem _ _ ℓ.isLt
            exact hget ▸ hℓt.2
          left; right
          exact Finset.mem_image.mpr ⟨⟨r, hr_spec.1⟩, hxr_cov, by simp [z1]⟩
        · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hℓt
          have hxr_cov : (⟨r, hr_spec.1⟩ : Fin U.length) ∈ covIdx := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change U[r]'hr_spec.1 ∈ cov
            rw [hx_eq]
            refine Finset.mem_biUnion.mpr ⟨ℓ, hℓA, List.mem_toFinset.mpr ?_⟩
            have hget : C.getD ℓ.val [] = C[ℓ.val]'ℓ.isLt := List.getD_eq_getElem _ _ ℓ.isLt
            exact hget ▸ hℓt.2
          right
          exact Finset.mem_image.mpr ⟨⟨r, hr_spec.1⟩, hxr_cov, by simp [z2]⟩
    · intro hor
      rcases hor with (hs | he0) | he1
      · obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hs
        have ht : (0, 2 + i.val, [i.val]) ∈ G.edges :=
          List.mem_append_left _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
        refine ⟨⟨(0, 2 + i.val, [i.val]), ht, rfl⟩, ⟨i, hiA, ?_⟩⟩
        exact (G.lab_of_mem_edges hwf ht _ _ i).mpr (by simp)
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he0
        have hr_cov := (Finset.mem_filter.mp hr).2
        obtain ⟨i, hiA, hri⟩ := Finset.mem_biUnion.mp hr_cov
        let ls := (List.range N).filter fun j ↦ decide (U[r] ∈ C.getD j [])
        have hxr_zip : (U[r], r.val) ∈ U.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]; simp
        have ht : (0, 2 + N + r.val, ls) ∈ G.edges :=
          List.mem_append_right _
            (List.mem_flatMap.mpr ⟨(U[r], r.val), hxr_zip, by simp [ls, N]⟩)
        refine ⟨⟨(0, 2 + N + r.val, ls), ht, rfl⟩, ⟨i, hiA, ?_⟩⟩
        refine (G.lab_of_mem_edges hwf ht _ _ i).mpr ?_
        simp only [ls, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨i.isLt, by rw [List.getD_eq_getElem _ _ i.isLt]; exact List.mem_toFinset.mp hri⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he1
        have hr_cov := (Finset.mem_filter.mp hr).2
        obtain ⟨i, hiA, hri⟩ := Finset.mem_biUnion.mp hr_cov
        let ls := (List.range N).filter fun j ↦ decide (U[r] ∈ C.getD j [])
        have hxr_zip : (U[r], r.val) ∈ U.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]; simp
        have ht : (1, 2 + N + r.val, ls) ∈ G.edges :=
          List.mem_append_right _
            (List.mem_flatMap.mpr ⟨(U[r], r.val), hxr_zip, by simp [ls, N]⟩)
        refine ⟨⟨(1, 2 + N + r.val, ls), ht, rfl⟩, ⟨i, hiA, ?_⟩⟩
        refine (G.lab_of_mem_edges hwf ht _ _ i).mpr ?_
        simp only [ls, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨i.isLt, by rw [List.getD_eq_getElem _ _ i.isLt]; exact List.mem_toFinset.mp hri⟩
  -- Edge cardinality:
  have hcard_star : starF.card = A.card := by
    refine Finset.card_image_of_injective A fun i j h ↦ ?_
    simp only [Sym2.eq_iff, Fin.mk.injEq, z1] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Fin.ext (by omega); omega]
  have hcard_elem0 : elemF0.card = cov.card := by
    rw [← hcovIdx_card]
    refine Finset.card_image_of_injective covIdx fun r₁ r₂ h ↦ ?_
    simp only [Sym2.eq_iff, Fin.mk.injEq, z1] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Fin.ext (by omega); omega]
  have hcard_elem1 : elemF1.card = cov.card := by
    rw [← hcovIdx_card]
    refine Finset.card_image_of_injective covIdx fun r₁ r₂ h ↦ ?_
    simp only [Sym2.eq_iff, Fin.mk.injEq, z2] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Fin.ext (by omega); omega]
  have hdisj_se0 : Disjoint starF elemF0 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨r, _, h⟩ := Finset.mem_image.mp he2
    simp only [Sym2.eq_iff, Fin.mk.injEq, z1] at h
    have hi := i.isLt
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hdisj_se1 : Disjoint (starF ∪ elemF0) elemF1 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he2
    rcases Finset.mem_union.mp he1 with hs | he0
    · obtain ⟨i, _, h⟩ := Finset.mem_image.mp hs
      simp only [Sym2.eq_iff, Fin.mk.injEq, z1, z2] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · obtain ⟨r', _, h⟩ := Finset.mem_image.mp he0
      simp only [Sym2.eq_iff, Fin.mk.injEq, z1, z2] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hcardE : (G.toEdgeLabeledGraph.inducedEdges indOr A).card = 2 * cov.card + A.card := by
    rw [hE_eq, Finset.card_union_of_disjoint hdisj_se1, Finset.card_union_of_disjoint hdisj_se0,
      hcard_star, hcard_elem0, hcard_elem1]
    omega
  -- Vertex cardinality:
  let Vz : Finset (Fin G.numVertices) := {z1, z2}
  let Vy : Finset (Fin G.numVertices) :=
    A.image fun i ↦ ⟨2 + i.val, by dsimp [G, buildOrGraph]; omega⟩
  let Vx : Finset (Fin G.numVertices) :=
    covIdx.image fun r ↦ ⟨2 + N + r.val, by dsimp [G, buildOrGraph, N]; omega⟩
  have hV_eq : G.toEdgeLabeledGraph.inducedVertices indOr A = Vz ∪ Vy ∪ Vx := by
    change incidentVertices (G.toEdgeLabeledGraph.inducedEdges indOr A) = Vz ∪ Vy ∪ Vx
    rw [hE_eq]
    ext v
    simp only [mem_incidentVertices, Finset.mem_union, Vz, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨e, (he | he) | he, hve⟩
      · obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp he
        simp only [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · left; left; left; rfl
        · left; right; exact Finset.mem_image.mpr ⟨i, hiA, rfl⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he
        simp only [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · left; left; left; rfl
        · right; exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he
        simp only [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · left; left; right; rfl
        · right; exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
    · rintro (((rfl | rfl) | hvy) | hvx)
      · obtain ⟨i₀, hi₀⟩ := hAne
        exact ⟨s(z1, ⟨2 + i₀.val, by dsimp [G, buildOrGraph]; omega⟩),
          Or.inl (Or.inl (Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩)), by simp⟩
      · obtain ⟨r₀, hr₀⟩ : covIdx.Nonempty := Finset.card_pos.mp (by omega)
        exact ⟨s(z2, ⟨2 + N + r₀.val, by dsimp [G, buildOrGraph, N]; omega⟩),
          Or.inr (Finset.mem_image.mpr ⟨r₀, hr₀, rfl⟩), by simp⟩
      · obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hvy
        exact ⟨s(z1, ⟨2 + i.val, by dsimp [G, buildOrGraph]; omega⟩),
          Or.inl (Or.inl (Finset.mem_image.mpr ⟨i, hiA, rfl⟩)), by simp⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hvx
        exact ⟨s(z1, ⟨2 + N + r.val, by dsimp [G, buildOrGraph, N]; omega⟩),
          Or.inl (Or.inr (Finset.mem_image.mpr ⟨r, hr, rfl⟩)), by simp⟩
  have hcard_Vz : Vz.card = 2 :=
    Finset.card_pair (by intro h; have := congrArg Fin.val h; simp [z1, z2] at this)
  have hcard_Vy : Vy.card = A.card :=
    Finset.card_image_of_injective A fun i j h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
  have hcard_Vx : Vx.card = cov.card := by
    rw [← hcovIdx_card]
    exact Finset.card_image_of_injective covIdx fun r₁ r₂ h ↦
      Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
  have hdisj_zy : Disjoint Vz Vy := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2
    simp only [Vz, Finset.mem_insert, Finset.mem_singleton, z1, z2, Fin.mk.injEq] at hv1
    omega
  have hdisj_zyx : Disjoint (Vz ∪ Vy) Vx := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv2
    rcases Finset.mem_union.mp hv1 with hz | hy
    · simp only [Vz, Finset.mem_insert, Finset.mem_singleton, z1, z2, Fin.mk.injEq] at hz
      omega
    · obtain ⟨i, _, h⟩ := Finset.mem_image.mp hy
      have hi := i.isLt
      simp only [Fin.mk.injEq] at h
      omega
  have hcardV : (G.toEdgeLabeledGraph.inducedVertices indOr A).card = 2 + cov.card + A.card := by
    rw [hV_eq, Finset.card_union_of_disjoint hdisj_zyx, Finset.card_union_of_disjoint hdisj_zy,
      hcard_Vz, hcard_Vy, hcard_Vx]
    omega
  exact ⟨hcardE, hcardV, hcov_ge3, hcov_le3A, hcov_le_U⟩

/-- Core algebraic inequality of Theorem 3 (`main.tex:1178-1185`): for `3 ≤ k ≤ 3t` and `k ≤ u`,
`(2k + t) / (2 + k + t) ≤ 7u / (6 + 4u)`, with equality iff `k = u ∧ 3t = k`. -/
private lemma or_density_bound {k t u : ℕ} (hk3 : 3 ≤ k) (hkt : k ≤ 3 * t) (hku : k ≤ u) :
    ((2 * k + t : ℕ) : ℝ) / ((2 + k + t : ℕ) : ℝ) ≤ (7 * (u : ℝ)) / (6 + 4 * (u : ℝ)) ∧
    (((2 * k + t : ℕ) : ℝ) / ((2 + k + t : ℕ) : ℝ) = (7 * (u : ℝ)) / (6 + 4 * (u : ℝ)) ↔
      k = u ∧ 3 * t = k) := by
  have hd1 : (0 : ℝ) < (2 + k + t : ℕ) := by positivity
  have hd2 : (0 : ℝ) < 6 + 4 * (u : ℝ) := by positivity
  have hd3 : (0 : ℝ) < 6 + 4 * (k : ℝ) := by positivity
  have hstep1 : ((2 * k + t : ℕ) : ℝ) / ((2 + k + t : ℕ) : ℝ) ≤
      (7 * (k : ℝ)) / (6 + 4 * (k : ℝ)) := by
    rw [div_le_div_iff₀ hd1 hd3]
    push_cast
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hkt' : (k : ℝ) ≤ 3 * t := by exact_mod_cast hkt
    nlinarith
  have hstep2 : (7 * (k : ℝ)) / (6 + 4 * (k : ℝ)) ≤ (7 * (u : ℝ)) / (6 + 4 * (u : ℝ)) := by
    rw [div_le_div_iff₀ hd3 hd2]
    have hku' : (k : ℝ) ≤ u := by exact_mod_cast hku
    nlinarith
  refine ⟨le_trans hstep1 hstep2, ?_⟩
  constructor
  · intro heq
    have h1eq : ((2 * k + t : ℕ) : ℝ) / ((2 + k + t : ℕ) : ℝ) =
        (7 * (k : ℝ)) / (6 + 4 * (k : ℝ)) := le_antisymm hstep1 (heq ▸ hstep2)
    have h2eq : (7 * (k : ℝ)) / (6 + 4 * (k : ℝ)) = (7 * (u : ℝ)) / (6 + 4 * (u : ℝ)) :=
      le_antisymm hstep2 (heq ▸ hstep1)
    rw [div_eq_div_iff (ne_of_gt hd3) (ne_of_gt hd2)] at h2eq
    have hku_eq : (k : ℝ) = u := by linarith
    have hku_nat : k = u := by exact_mod_cast hku_eq
    rw [div_eq_div_iff (ne_of_gt hd1) (ne_of_gt hd3)] at h1eq
    push_cast at h1eq
    have hfact : ((k : ℝ) - 2) * (3 * (t : ℝ) - (k : ℝ)) = 0 := by linarith
    have hk2 : (k : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith
    have h3t : 3 * (t : ℝ) - (k : ℝ) = 0 := (mul_eq_zero.mp hfact).resolve_left hk2
    have h3t_nat : 3 * t = k := by exact_mod_cast (show (3 * t : ℝ) = k by linarith)
    exact ⟨hku_nat, h3t_nat⟩
  · rintro ⟨rfl, h3t⟩
    rw [div_eq_div_iff (ne_of_gt hd1) (ne_of_gt hd2)]
    push_cast
    have h3t' : 3 * (t : ℝ) = k := by exact_mod_cast h3t
    nlinarith

/-- Equivalence between `ThreeExactCover` membership and attaining density `≥ 7u / (6 + 4u)`
on `buildOrGraph C` (for valid nonempty `C`). -/
private lemma buildOrGraph_mem_LDor_iff {C : List (List ℕ)}
    (hv : valid3XC C = true) (hne : C.isEmpty = false) :
    (buildOrGraph C, (7 * ((dedupList C.flatten).length : ℚ)) /
        (6 + 4 * ((dedupList C.flatten).length : ℚ))) ∈ LDorDecision ↔
      C ∈ ThreeExactCover := by
  rw [mem_LDorDecision]
  have htriple := (valid3XC_eq_true_iff C).mp hv
  let U := dedupList C.flatten
  let u := U.length
  have hu_pos : 3 ≤ u := by
    cases C with
    | nil => simp at hne
    | cons S rest =>
      have ⟨hlen, hnd⟩ := htriple S (List.mem_cons_self ..)
      have hsub : S.toFinset ⊆ (S :: rest).flatten.toFinset := by
        intro x hx
        rw [List.mem_toFinset]
        exact List.mem_flatten.mpr ⟨S, by simp, List.mem_toFinset.mp hx⟩
      have hcard3 : S.toFinset.card = 3 := by rw [List.toFinset_card_of_nodup hnd, hlen]
      change 3 ≤ (dedupList (S :: rest).flatten).length
      rw [length_dedupList]
      exact hcard3 ▸ Finset.card_le_card hsub
  have hθ_pos : (0 : ℝ) < (7 * ((dedupList C.flatten).length : ℝ)) /
      (6 + 4 * ((dedupList C.flatten).length : ℝ)) := by
    have : 0 < (dedupList C.flatten).length := by dsimp [u, U] at hu_pos; omega
    positivity
  constructor
  · rintro ⟨A, hA⟩
    dsimp only [buildOrGraph] at A
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast] at hA
    have hAne : A.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hA
      have h0 : (buildOrGraph C).toEdgeLabeledGraph.inducedDensity indOr
          (∅ : Finset (Fin C.length)) = 0 := by
        change edgeDensity ((buildOrGraph C).toEdgeLabeledGraph.inducedEdges indOr
          (∅ : Finset (Fin C.length))) = 0
        have he0 : (buildOrGraph C).toEdgeLabeledGraph.inducedEdges indOr
            (∅ : Finset (Fin C.length)) = ∅ :=
          EdgeLabeledGraph.inducedEdges_indOr_empty _
        rw [he0, edgeDensity_empty]
      rw [h0] at hA
      linarith
    obtain ⟨hE, hV, hk3, hkt, hku⟩ := buildOrGraph_counts hv A hAne
    set cov : Finset ℕ := A.biUnion fun i ↦ (C[i]).toFinset
    have hd_eq : (buildOrGraph C).toEdgeLabeledGraph.inducedDensity indOr A =
        ((2 * cov.card + A.card : ℕ) : ℝ) / ((2 + cov.card + A.card : ℕ) : ℝ) := by
      change (((buildOrGraph C).toEdgeLabeledGraph.inducedEdges indOr A).card : ℝ) /
        (((buildOrGraph C).toEdgeLabeledGraph.inducedVertices indOr A).card : ℝ) = _
      rw [hE, hV]
    rw [hd_eq] at hA
    obtain ⟨hle, heq_iff⟩ := or_density_bound hk3 hkt hku
    have ⟨hcov_u, h3A_cov⟩ := heq_iff.mp (le_antisymm hle hA)
    -- `cov = C.flatten.toFinset` and `3 * A.card = cov.card`, giving an exact cover.
    have hcov_eq : cov = C.flatten.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
        exact List.mem_toFinset.mpr (List.mem_flatten.mpr
          ⟨C[i], List.getElem_mem i.isLt, List.mem_toFinset.mp hxi⟩)
      · rw [hcov_u, length_dedupList]
    have hsum_eq :
        ∑ i ∈ A, (C[i]).toFinset.card = (A.biUnion fun i ↦ (C[i]).toFinset).card := by
      have h3 : ∑ i ∈ A, (C[i]).toFinset.card = 3 * A.card := by
        rw [Finset.sum_congr rfl fun i _ ↦ by
          have ⟨hlen, hnd⟩ := htriple C[i] (List.getElem_mem i.isLt)
          rw [List.toFinset_card_of_nodup hnd, hlen], Finset.sum_const, smul_eq_mul, mul_comm]
      exact h3.trans h3A_cov
    have hdisj : (A : Set (Fin C.length)).PairwiseDisjoint (fun i ↦ (C[i]).toFinset) := by
      intro i hi j hj hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxi hxj
      -- If `C[i]` and `C[j]` overlap at `x`, then `card (biUnion) < sum card`!
      have hlt_pair : ((C[i]).toFinset ∪ (C[j]).toFinset).card <
          (C[i]).toFinset.card + (C[j]).toFinset.card := by
        have hinter : 0 < ((C[i]).toFinset ∩ (C[j]).toFinset).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩
        have h := Finset.card_union_add_card_inter (C[i]).toFinset (C[j]).toFinset
        omega
      let rest := (A.erase i).erase j
      have hiA : i ∈ A := hi
      have hjA : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have hA_eq : A = insert i (insert j rest) := by
        rw [Finset.insert_erase hjA, Finset.insert_erase hiA]
      have hcard_lt : (A.biUnion fun k ↦ (C[k]).toFinset).card <
          ∑ k ∈ A, (C[k]).toFinset.card := by
        have hbi : A.biUnion (fun k ↦ (C[k]).toFinset) =
            ((C[i]).toFinset ∪ (C[j]).toFinset) ∪ rest.biUnion (fun k ↦ (C[k]).toFinset) := by
          conv_lhs => rw [hA_eq]
          simp [Finset.biUnion_insert, Finset.union_assoc]
        have hsum_split : ∑ k ∈ A, (C[k]).toFinset.card =
            (C[i]).toFinset.card + (C[j]).toFinset.card +
              ∑ k ∈ rest, (C[k]).toFinset.card := by
          conv_lhs => rw [hA_eq]
          rw [Finset.sum_insert (by simp [rest, hij]),
            Finset.sum_insert (by simp [rest])]
          ring
        have h1 := Finset.card_union_le ((C[i]).toFinset ∪ (C[j]).toFinset)
          (rest.biUnion fun k ↦ (C[k]).toFinset)
        have h2 : (rest.biUnion fun k ↦ (C[k]).toFinset).card ≤
            ∑ k ∈ rest, (C[k]).toFinset.card := Finset.card_biUnion_le
        rw [hbi, hsum_split]
        omega
      omega
    have hinj : Set.InjOn (fun i : Fin C.length ↦ C[i]) A := by
      intro i hi j hj heq
      dsimp only at heq
      by_contra hne
      have hd := hdisj hi hj hne
      have ⟨hlen, _⟩ := htriple C[i] (List.getElem_mem i.isLt)
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < C[i].length)
      exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hx)
        (List.mem_toFinset.mpr (heq ▸ hx))
    refine ⟨htriple, A.image (fun i : Fin C.length ↦ C[i]), ?_, ?_⟩
    · intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact List.getElem_mem i.isLt
    · intro x hx
      have hx_cov : x ∈ cov := hcov_eq ▸ List.mem_toFinset.mpr hx
      obtain ⟨i, hiA, hxi⟩ := Finset.mem_biUnion.mp hx_cov
      have huniq : (A.image (fun j : Fin C.length ↦ C[j])).filter (x ∈ ·) = {C[i]} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, hjA, rfl⟩, hxj⟩
          by_contra hne
          have hij : i ≠ j := fun h ↦ hne (congrArg _ h.symm)
          exact Finset.disjoint_left.mp (hdisj hiA hjA hij) hxi (List.mem_toFinset.mpr hxj)
        · rintro rfl
          exact ⟨⟨i, hiA, rfl⟩, List.mem_toFinset.mp hxi⟩
      rw [huniq, Finset.card_singleton]
  · rintro ⟨_, D, hDC, hcovD⟩
    -- Pick one index `i(S) : Fin C.length` for each `S ∈ D`.
    have hex : ∀ S : {S // S ∈ D}, ∃ i : Fin C.length, C[i] = S.1 := fun ⟨S, hS⟩ ↦ by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (hDC S hS)
      exact ⟨⟨i, hi⟩, heq⟩
    choose idx hidx using hex
    let A : Finset (Fin C.length) := D.attach.image idx
    have hidx_inj : Function.Injective idx := fun S₁ S₂ h ↦ Subtype.ext (by
      rw [← hidx S₁, ← hidx S₂, h])
    have hA_card : A.card = D.card := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_attach]
    have hcov_eq : (A.biUnion fun i ↦ (C[i]).toFinset) = C.flatten.toFinset := by
      ext x
      simp only [Finset.mem_biUnion, A, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, List.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨S, hS, rfl⟩, hxS⟩
        rw [hidx ⟨S, hS⟩] at hxS
        exact List.mem_flatten.mpr ⟨S, hDC S hS, hxS⟩
      · intro hx
        have h1 := hcovD x hx
        obtain ⟨S, hS⟩ := Finset.card_pos.mp (by omega : 0 < (D.filter (x ∈ ·)).card)
        obtain ⟨hSD, hxS⟩ := Finset.mem_filter.mp hS
        exact ⟨idx ⟨S, hSD⟩, ⟨S, hSD, rfl⟩, by rw [hidx ⟨S, hSD⟩]; exact hxS⟩
    have h3D : C.flatten.toFinset.card = 3 * D.card := by
      obtain ⟨q, hq⟩ := three_dvd_card_of_mem_threeExactCover ⟨htriple, D, hDC, hcovD⟩
      -- Directly verify `q = D.card` by computing `card_biUnion`:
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
      rw [← hunionD, Finset.card_biUnion hdisjD,
        Finset.sum_congr rfl fun S hS ↦ by
          have ⟨hlen, hnd⟩ := htriple S (hDC S hS)
          rw [List.toFinset_card_of_nodup hnd, hlen],
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hAne : A.Nonempty := Finset.card_pos.mp (by
      rw [hA_card]
      have : C.flatten.toFinset.card = u := (length_dedupList C.flatten).symm
      omega)
    obtain ⟨hE, hV, hk3, hkt, hku⟩ := buildOrGraph_counts hv A hAne
    refine ⟨A, ?_⟩
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
    change _ ≤ (((buildOrGraph C).toEdgeLabeledGraph.inducedEdges indOr A).card : ℝ) /
      (((buildOrGraph C).toEdgeLabeledGraph.inducedVertices indOr A).card : ℝ)
    rw [hE, hV]
    have hcov_card : (A.biUnion fun i ↦ (C[i]).toFinset).card = (dedupList C.flatten).length := by
      rw [hcov_eq, length_dedupList]
    have h3A : 3 * A.card = (dedupList C.flatten).length := by
      rw [hA_card, ← h3D, length_dedupList]
    have heq := (or_density_bound hk3 hkt hku).2.mpr ⟨hcov_card, by omega⟩
    exact le_of_eq heq.symm

/-- Correctness of `reduceX3CToLDor`: `reduceX3CToLDor C ∈ LDorDecision ↔ C ∈ ThreeExactCover`. -/
theorem reduceX3CToLDor_mem_iff (C : List (List ℕ)) :
    reduceX3CToLDor C ∈ LDorDecision ↔ C ∈ ThreeExactCover := by
  unfold reduceX3CToLDor
  by_cases hv : valid3XC C = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hemp : C.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hCnil : C = [] := List.isEmpty_iff.mp hemp
      subst hCnil
      constructor
      · intro _
        refine ⟨fun _ h ↦ ?_, ∅, fun _ h ↦ ?_, fun _ h ↦ by simp at h⟩ <;> cases h
      · intro _
        rw [mem_LDorDecision]
        let l0 : Fin yesGadgetInst.numLabels := ⟨0, by decide⟩
        refine ⟨{l0}, ?_⟩
        have hE : (yesGadgetInst.toEdgeLabeledGraph.inducedEdges indOr {l0}).card = 1 := by decide
        have hV : (yesGadgetInst.toEdgeLabeledGraph.inducedVertices indOr {l0}).card = 2 := by
          decide
        simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity, edgeDensity_eq_div]
        change ((1 / 2 : ℚ) : ℝ) ≤
          ((yesGadgetInst.toEdgeLabeledGraph.inducedEdges indOr {l0}).card : ℝ) /
          ((yesGadgetInst.toEdgeLabeledGraph.inducedVertices indOr {l0}).card : ℝ)
        rw [hE, hV]; norm_num
    · have hemp' : C.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hemp', Bool.false_eq_true, ↓reduceIte]
      exact buildOrGraph_mem_LDor_iff hv hemp'
  · have hv' : valid3XC C = false := Bool.eq_false_iff.mpr hv
    simp only [hv', Bool.not_false, ↓reduceIte]
    constructor
    · rintro ⟨B, hB⟩
      have h0 : noGadgetInst.toEdgeLabeledGraph.inducedDensity indOr B = 0 := by
        have : noGadgetInst.toEdgeLabeledGraph.inducedEdges indOr B = ∅ := by
          ext e
          induction e using Sym2.ind with
          | _ u _ => exact Fin.elim0 u
        simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity]
        rw [this, edgeDensity_empty]
      rw [h0] at hB
      norm_num at hB
    · intro hC
      exact absurd ((valid3XC_eq_true_iff C).mpr hC.1) hv

/-- Key `0`-vs-`>0` gap lemma for `reduceX3CToLDAlphaOr` (Corollary 1, `main.tex:1188-1196`):
on every `C : List (List ℕ)`, letting `(G, τ, δ) := reduceX3CToLDAlphaOr C`:
- `G.IsWellFormed` and `0 < δ`;
- if `C ∈ ThreeExactCover`, then `∃ B, δ ≤ G.inducedAlphaDensity indOr B τ`;
- if `C ∉ ThreeExactCover`, then `∀ B, G.inducedAlphaDensity indOr B τ ≤ 0` and
  `G.optAlphaDensity indOr τ = 0`. -/
theorem reduceX3CToLDAlphaOr_gap (C : List (List ℕ)) :
    let p := reduceX3CToLDAlphaOr C
    p.1.IsWellFormed ∧ 0 < p.2.2 ∧
    (C ∈ ThreeExactCover → ∃ B : Finset (Fin p.1.numLabels),
      (p.2.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedAlphaDensity indOr B (p.2.1 : ℝ)) ∧
    (C ∉ ThreeExactCover →
      p.1.toEdgeLabeledGraph.optAlphaDensity indOr (p.2.1 : ℝ) = 0 ∧
      ∀ B : Finset (Fin p.1.numLabels),
        p.1.toEdgeLabeledGraph.inducedAlphaDensity indOr B (p.2.1 : ℝ) ≤ 0) := by
  suffices h : ∀ p : LabeledGraphInstance × ℚ × ℚ, p = reduceX3CToLDAlphaOr C →
      p.1.IsWellFormed ∧ 0 < p.2.2 ∧
      (C ∈ ThreeExactCover → ∃ B : Finset (Fin p.1.numLabels),
        (p.2.2 : ℝ) ≤ p.1.toEdgeLabeledGraph.inducedAlphaDensity indOr B (p.2.1 : ℝ)) ∧
      (C ∉ ThreeExactCover →
        p.1.toEdgeLabeledGraph.optAlphaDensity indOr (p.2.1 : ℝ) = 0 ∧
        ∀ B : Finset (Fin p.1.numLabels),
          p.1.toEdgeLabeledGraph.inducedAlphaDensity indOr B (p.2.1 : ℝ) ≤ 0) from h _ rfl
  intro p hp
  unfold reduceX3CToLDAlphaOr at hp
  by_cases hv : valid3XC C = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    by_cases hemp : C.isEmpty = true
    · simp only [hemp, ↓reduceIte] at hp
      subst hp
      have hCnil : C = [] := List.isEmpty_iff.mp hemp
      subst hCnil
      refine ⟨isWellFormed_yesGadgetInst, by norm_num, ?_, ?_⟩
      · intro _
        let l0 : Fin yesGadgetInst.numLabels := ⟨0, by decide⟩
        refine ⟨{l0}, ?_⟩
        have hE : (yesGadgetInst.toEdgeLabeledGraph.inducedEdges indOr {l0}).card = 1 := by decide
        have hV : (yesGadgetInst.toEdgeLabeledGraph.inducedVertices indOr {l0}).card = 2 := by
          decide
        simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity,
          edgeAlphaDensity_eq_sub]
        change ((1 : ℚ) : ℝ) ≤
          ((yesGadgetInst.toEdgeLabeledGraph.inducedEdges indOr {l0}).card : ℝ) -
          ((0 : ℚ) : ℝ) * ((yesGadgetInst.toEdgeLabeledGraph.inducedVertices indOr {l0}).card : ℝ)
        rw [hE, hV]; norm_num
      · intro hnot
        have hmem : ([] : List (List ℕ)) ∈ ThreeExactCover := by
          refine ⟨fun _ h ↦ ?_, ∅, fun _ h ↦ ?_, fun _ h ↦ by simp at h⟩ <;> cases h
        exact absurd hmem hnot
    · have hemp' : C.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hemp', Bool.false_eq_true, ↓reduceIte] at hp
      subst hp
      set G := buildOrGraph C
      set u : ℕ := (dedupList C.flatten).length
      set v : ℕ := G.numVertices
      have hv_pos : 0 < v := by dsimp [v, G, buildOrGraph]; omega
      have hδ_pos : (0 : ℚ) < 1 / (2 * ((4 * (u : ℚ) + 6) * (v : ℚ))) := by positivity
      refine ⟨isWellFormed_buildOrGraph C, hδ_pos, ?_, ?_⟩
      · intro hC
        have hmem := (buildOrGraph_mem_LDor_iff hv hemp').mpr hC
        obtain ⟨B, hB⟩ := hmem
        simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast] at hB
        have hBne : (G.toEdgeLabeledGraph.inducedEdges indOr B).Nonempty := by
          have hu_pos : 0 < u := by
            cases C with
            | nil => simp at hemp'
            | cons S rest =>
              have ⟨hlen, hnd⟩ := (valid3XC_eq_true_iff _).mp hv S (List.mem_cons_self ..)
              have h3 : S.toFinset.card = 3 := by rw [List.toFinset_card_of_nodup hnd, hlen]
              have hsub : S.toFinset ⊆ (S :: rest).flatten.toFinset := fun x hx ↦
                List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨S, by simp, List.mem_toFinset.mp hx⟩)
              have : 3 ≤ u := by
                change 3 ≤ (dedupList (S :: rest).flatten).length
                rw [length_dedupList]
                exact h3 ▸ Finset.card_le_card hsub
              omega
          have hpos : (0 : ℝ) < (7 * (u : ℝ)) / (6 + 4 * (u : ℝ)) := by positivity
          exact edgeDensity_pos_iff.mp (lt_of_lt_of_le hpos hB)
        refine ⟨B, ?_⟩
        simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
        rw [edgeAlphaDensity_eq_card_mul_sub hBne]
        have hVge1 : (1 : ℝ) ≤
            (incidentVertices (G.toEdgeLabeledGraph.inducedEdges indOr B)).card :=
          Nat.one_le_cast.mpr (card_incidentVertices_pos hBne)
        have hdiff : ((1 / (2 * ((4 * (u : ℚ) + 6) * (v : ℚ))) : ℚ) : ℝ) ≤
            G.toEdgeLabeledGraph.inducedDensity indOr B -
              (((7 * (u : ℚ)) / (4 * (u : ℚ) + 6) -
                1 / (2 * ((4 * (u : ℚ) + 6) * (v : ℚ))) : ℚ) : ℝ) := by
          push_cast
          have heq : (6 : ℝ) + 4 * (u : ℝ) = 4 * (u : ℝ) + 6 := by ring
          rw [heq] at hB
          linarith
        have hδ_posR : (0 : ℝ) < ((1 / (2 * ((4 * (u : ℚ) + 6) * (v : ℚ))) : ℚ) : ℝ) :=
          Rat.cast_pos.mpr hδ_pos
        simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity] at hdiff
        dsimp only [v] at hdiff hδ_posR
        nlinarith
      · intro hnot
        have hB_le : ∀ B : Finset (Fin G.numLabels),
            G.toEdgeLabeledGraph.inducedAlphaDensity indOr B
              (((7 * (u : ℚ)) / (4 * (u : ℚ) + 6) -
                1 / (2 * ((4 * (u : ℚ) + 6) * (v : ℚ))) : ℚ) : ℝ) ≤ 0 := by
          intro B
          by_cases hempE : G.toEdgeLabeledGraph.inducedEdges indOr B = ∅
          · simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
            rw [hempE, edgeAlphaDensity_empty]
          · have hBne : (G.toEdgeLabeledGraph.inducedEdges indOr B).Nonempty :=
              Finset.nonempty_iff_ne_empty.mpr hempE
            have hlt : G.toEdgeLabeledGraph.inducedDensity indOr B <
                (7 * (u : ℝ)) / (4 * (u : ℝ) + 6) := by
              by_contra hge
              push Not at hge
              apply hnot
              rw [← buildOrGraph_mem_LDor_iff hv hemp']
              refine ⟨B, ?_⟩
              simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
              have heq : (6 : ℝ) + 4 * (u : ℝ) = 4 * (u : ℝ) + 6 := by ring
              rwa [heq]
            set m := (G.toEdgeLabeledGraph.inducedEdges indOr B).card
            set n := (incidentVertices (G.toEdgeLabeledGraph.inducedEdges indOr B)).card
            have hn_pos : 0 < n := card_incidentVertices_pos hBne
            have hn_le_v : n ≤ v := by
              have hcard := Finset.card_le_univ
                (incidentVertices (G.toEdgeLabeledGraph.inducedEdges indOr B))
              simpa [Fintype.card_fin, v] using hcard
            have hmn_lt : m * (4 * u + 6) < 7 * u * n := by
              have hd1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
              have hd2 : (0 : ℝ) < 4 * (u : ℝ) + 6 := by positivity
              simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity, edgeDensity_eq_div] at hlt
              rw [div_lt_div_iff₀ hd1 hd2] at hlt
              exact_mod_cast hlt
            have hgap_nat : m * (4 * u + 6) + 1 ≤ 7 * u * n := by omega
            have hgap_real : (m : ℝ) * (4 * (u : ℝ) + 6) + 1 ≤ 7 * (u : ℝ) * (n : ℝ) := by
              exact_mod_cast hgap_nat
            simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity,
          edgeAlphaDensity_eq_sub]
            change (m : ℝ) - _ * (n : ℝ) ≤ 0
            push_cast
            have hd2 : (0 : ℝ) < 4 * (u : ℝ) + 6 := by positivity
            have hvr : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv_pos
            have hnr : (n : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hn_le_v
            have hmul : (m : ℝ) * (2 * ((4 * (u : ℝ) + 6) * (v : ℝ))) ≤
                (7 * (u : ℝ) * (2 * (v : ℝ)) - 1) * (n : ℝ) := by nlinarith
            have hden : (0 : ℝ) < 2 * ((4 * (u : ℝ) + 6) * (v : ℝ)) := by positivity
            have hstep : ((7 * (u : ℝ)) / (4 * (u : ℝ) + 6) -
                1 / (2 * ((4 * (u : ℝ) + 6) * (v : ℝ)))) * (n : ℝ) =
                ((7 * (u : ℝ) * (2 * (v : ℝ)) - 1) * (n : ℝ)) /
                  (2 * ((4 * (u : ℝ) + 6) * (v : ℝ))) := by
              field_simp [ne_of_gt hd2, ne_of_gt hvr]
            rw [hstep, sub_nonpos, le_div_iff₀ hden]
            exact hmul
        refine ⟨le_antisymm (Finset.sup'_le _ _ fun B _ ↦ hB_le B) ?_, hB_le⟩
        let τR : ℝ := (((7 * (u : ℚ)) / (4 * (u : ℚ) + 6) -
            1 / (2 * ((4 * (u : ℚ) + 6) * (v : ℚ))) : ℚ) : ℝ)
        have h0 : G.toEdgeLabeledGraph.inducedAlphaDensity indOr ∅ τR = 0 := by
          simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
          rw [EdgeLabeledGraph.inducedEdges_indOr_empty, edgeAlphaDensity_empty]
        exact h0 ▸ G.toEdgeLabeledGraph.inducedAlphaDensity_le_optAlphaDensity indOr τR ∅
  · have hv' : valid3XC C = false := Bool.eq_false_iff.mpr hv
    simp only [hv', Bool.not_false, ↓reduceIte] at hp
    subst hp
    refine ⟨isWellFormed_noGadgetInst, by norm_num, fun hC ↦
      absurd ((valid3XC_eq_true_iff C).mpr hC.1) hv, fun _ ↦ ?_⟩
    have hzero : ∀ B : Finset (Fin noGadgetInst.numLabels),
        noGadgetInst.toEdgeLabeledGraph.inducedAlphaDensity indOr B ((1 : ℚ) : ℝ) = 0 := by
      intro B
      have : noGadgetInst.toEdgeLabeledGraph.inducedEdges indOr B = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ u _ => exact Fin.elim0 u
      simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
      rw [this, edgeAlphaDensity_empty]
    refine ⟨le_antisymm (Finset.sup'_le _ _ fun B _ ↦ le_of_eq (hzero B))
      (le_of_eq (hzero ∅).symm |>.trans
        (noGadgetInst.toEdgeLabeledGraph.inducedAlphaDensity_le_optAlphaDensity indOr _ ∅)),
      fun B ↦ le_of_eq (hzero B)⟩

/-! ### Polynomial-Time Computability of Disjunctive Reductions -/

/-- `buildOrGraph` is computable in polynomial time. -/
theorem computableInPolyTime_buildOrGraph :
    ComputableInPolyTime buildOrGraph encNatSetList encLabeledGraphInstance := by
  unfold buildOrGraph
  have hU : ComputableInPolyTime (fun C : List (List ℕ) ↦ dedupList C.flatten)
      encNatSetList (encList encNat) :=
    (computableInPolyTime_dedupList encNat).comp (ComputableInPolyTime.flatten encNat)
  have hNu : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.length) encNatSetList encUnary :=
    ComputableInPolyTime.length_list (encList encNat)
  have hNb : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.length) encNatSetList encNat :=
    ComputableInPolyTime.unary_to_binary.comp hNu
  have hUb : ComputableInPolyTime (fun C : List (List ℕ) ↦ (dedupList C.flatten).length)
      encNatSetList encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp hU)
  have hnv : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ 2 + C.length + (dedupList C.flatten).length)
      encNatSetList encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 2) hNb) hUb
  have hrange : ComputableInPolyTime (fun C : List (List ℕ) ↦ List.range C.length)
      encNatSetList (encList encUnary) :=
    ComputableInPolyTime.range.comp hNu
  have hstar : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ (List.range C.length).map fun i ↦ (0, 2 + i, [i]))
      encNatSetList (encList encLabeledEdge) := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    have hi : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ p.2)
        (encPair encNatSetList encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have h2i : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ 2 + p.2)
        (encPair encNatSetList encUnary) encNat :=
      ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 2) hi
    have hsing : ComputableInPolyTime (fun p : List (List ℕ) × ℕ ↦ [p.2])
        (encPair encNatSetList encUnary) (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp (hi.prod (ComputableInPolyTime.const []))
    exact (ComputableInPolyTime.const 0).prod (h2i.prod hsing)
  have hUzip : ComputableInPolyTime (fun C : List (List ℕ) ↦ (dedupList C.flatten).zipIdx)
      encNatSetList (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hU
  have helem : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ (dedupList C.flatten).zipIdx.flatMap fun p ↦
        [(0, 2 + C.length + p.2,
            (List.range C.length).filter fun i ↦ decide (p.1 ∈ C.getD i [])),
         (1, 2 + C.length + p.2,
            (List.range C.length).filter fun i ↦ decide (p.1 ∈ C.getD i []))])
      encNatSetList (encList encLabeledEdge) := by
    refine ComputableInPolyTime.flatMapWithInput hUzip ?_
    have hls_u : ComputableInPolyTime
        (fun q : List (List ℕ) × (ℕ × ℕ) ↦
          (List.range q.1.length).filter fun i ↦ decide (q.2.1 ∈ q.1.getD i []))
        (encPair encNatSetList (encPair encNat encUnary)) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrange.comp (ComputableInPolyTime.fst _ _)) ?_
      have hget : ComputableInPolyTime
          (fun w : (List (List ℕ) × (ℕ × ℕ)) × ℕ ↦ w.1.1.getD w.2 [])
          (encPair (encPair encNatSetList (encPair encNat encUnary)) encUnary) (encList encNat) :=
        ComputableInPolyTime.listGetDWithInput
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) []
      have hx : ComputableInPolyTime
          (fun w : (List (List ℕ) × (ℕ × ℕ)) × ℕ ↦ w.1.2.1)
          (encPair (encPair encNatSetList (encPair encNat encUnary)) encUnary) encNat :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.decide_mem hget hx
    have hls : ComputableInPolyTime
        (fun q : List (List ℕ) × (ℕ × ℕ) ↦
          (List.range q.1.length).filter fun i ↦ decide (q.2.1 ∈ q.1.getD i []))
        (encPair encNatSetList (encPair encNat encUnary)) (encList encNat) := by
      simpa using (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hls_u
    have hvr : ComputableInPolyTime
        (fun q : List (List ℕ) × (ℕ × ℕ) ↦ 2 + q.1.length + q.2.2)
        (encPair encNatSetList (encPair encNat encUnary)) encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 2)
          (hNb.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
    have he0 : ComputableInPolyTime
        (fun q : List (List ℕ) × (ℕ × ℕ) ↦
          (0, 2 + q.1.length + q.2.2,
            (List.range q.1.length).filter fun i ↦ decide (q.2.1 ∈ q.1.getD i [])))
        (encPair encNatSetList (encPair encNat encUnary)) encLabeledEdge :=
      (ComputableInPolyTime.const 0).prod (hvr.prod hls)
    have he1 : ComputableInPolyTime
        (fun q : List (List ℕ) × (ℕ × ℕ) ↦
          (1, 2 + q.1.length + q.2.2,
            (List.range q.1.length).filter fun i ↦ decide (q.2.1 ∈ q.1.getD i [])))
        (encPair encNatSetList (encPair encNat encUnary)) encLabeledEdge :=
      (ComputableInPolyTime.const 1).prod (hvr.prod hls)
    exact he0.cons' (he1.cons' (ComputableInPolyTime.const []))
  have hedges : ComputableInPolyTime buildOrGraphEdges encNatSetList (encList encLabeledEdge) :=
    hstar.listAppend' helem
  exact computableInPolyTime_labeledGraphMk hnv hNb hedges

/-- `reduceX3CToLDor` is computable in polynomial time. -/
theorem computableInPolyTime_reduceX3CToLDor :
    ComputableInPolyTime reduceX3CToLDor encNatSetList encLDInstance := by
  unfold reduceX3CToLDor
  have hu : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ ((dedupList C.flatten).length : ℚ)) encNatSetList encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp
          ((computableInPolyTime_dedupList encNat).comp (ComputableInPolyTime.flatten encNat))))
  have hθ : ComputableInPolyTime
      (fun C : List (List ℕ) ↦
        (7 * ((dedupList C.flatten).length : ℚ)) / (6 + 4 * ((dedupList C.flatten).length : ℚ)))
      encNatSetList encRat :=
    ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 7) hu)
      (ComputableInPolyTime.rat_add' (ComputableInPolyTime.const 6)
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 4) hu))
  have hmain := computableInPolyTime_buildOrGraph.prod hθ
  have hemp : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.isEmpty) encNatSetList encBool :=
    ComputableInPolyTime.listIsEmpty' (encList encNat)
  have hinv : ComputableInPolyTime (fun C : List (List ℕ) ↦ !valid3XC C) encNatSetList encBool :=
    ComputableInPolyTime.bool_not.comp computableInPolyTime_valid3XC
  exact hinv.ite (ComputableInPolyTime.const (noGadgetInst, 1))
    (hemp.ite (ComputableInPolyTime.const (yesGadgetInst, 1 / 2)) hmain)

/-- `reduceX3CToLDAlphaOr` is computable in polynomial time. -/
theorem computableInPolyTime_reduceX3CToLDAlphaOr :
    ComputableInPolyTime reduceX3CToLDAlphaOr encNatSetList encLDAlphaInstance := by
  unfold reduceX3CToLDAlphaOr
  have hu : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ ((dedupList C.flatten).length : ℚ)) encNatSetList encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp
          ((computableInPolyTime_dedupList encNat).comp (ComputableInPolyTime.flatten encNat))))
  have hv : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ ((buildOrGraph C).numVertices : ℚ)) encNatSetList encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (computableInPolyTime_numVertices.comp computableInPolyTime_buildOrGraph)
  have h4u6 : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ 4 * ((dedupList C.flatten).length : ℚ) + 6)
      encNatSetList encRat :=
    ComputableInPolyTime.rat_add'
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 4) hu)
      (ComputableInPolyTime.const 6)
  have hδ : ComputableInPolyTime
      (fun C : List (List ℕ) ↦
        1 / (2 * ((4 * ((dedupList C.flatten).length : ℚ) + 6) *
          ((buildOrGraph C).numVertices : ℚ))))
      encNatSetList encRat :=
    ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.rat_mul' h4u6 hv))
  have hτ : ComputableInPolyTime
      (fun C : List (List ℕ) ↦
        (7 * ((dedupList C.flatten).length : ℚ)) / (4 * ((dedupList C.flatten).length : ℚ) + 6) -
          1 / (2 * ((4 * ((dedupList C.flatten).length : ℚ) + 6) *
            ((buildOrGraph C).numVertices : ℚ))))
      encNatSetList encRat :=
    ComputableInPolyTime.rat_sub'
      (ComputableInPolyTime.rat_div'
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 7) hu) h4u6) hδ
  have hmain := computableInPolyTime_buildOrGraph.prod (hτ.prod hδ)
  have hemp : ComputableInPolyTime (fun C : List (List ℕ) ↦ C.isEmpty) encNatSetList encBool :=
    ComputableInPolyTime.listIsEmpty' (encList encNat)
  have hinv : ComputableInPolyTime (fun C : List (List ℕ) ↦ !valid3XC C) encNatSetList encBool :=
    ComputableInPolyTime.bool_not.comp computableInPolyTime_valid3XC
  exact hinv.ite (ComputableInPolyTime.const (noGadgetInst, 1, 1))
    (hemp.ite (ComputableInPolyTime.const (yesGadgetInst, 0, 1)) hmain)

/-- `reduceX3CToLDAlphaOrPos` is computable in polynomial time. -/
theorem computableInPolyTime_reduceX3CToLDAlphaOrPos :
    ComputableInPolyTime reduceX3CToLDAlphaOrPos encNatSetList encLDInstance :=
  ((ComputableInPolyTime.fst encLabeledGraphInstance (encPair encRat encRat)).prod
    ((ComputableInPolyTime.fst encRat encRat).comp
      (ComputableInPolyTime.snd encLabeledGraphInstance (encPair encRat encRat)))).comp
    computableInPolyTime_reduceX3CToLDAlphaOr

/-! ### Main Complexity Theorems for Disjunctive Case -/

/-- **Theorem 3 (`thr:npor`, `main.tex:399`)**: `LDor` is NP-hard. -/
theorem LDor_npHard : NPHard encLDInstance LDorDecision :=
  ThreeExactCover_npHard.trans
    ⟨reduceX3CToLDor, computableInPolyTime_reduceX3CToLDor,
      fun C ↦ (reduceX3CToLDor_mem_iff C).symm⟩

/-- **Corollary 1 (`cor:npalpha`, `main.tex:601`, disjunctive positivity form)**:
deciding whether `LD-α` under `indOr` admits a subgraph of strictly positive `α`-density is
NP-hard. -/
theorem LDAlphaOrPos_npHard : NPHard encLDInstance LDAlphaOrPos := by
  refine ThreeExactCover_npHard.trans
    ⟨reduceX3CToLDAlphaOrPos, computableInPolyTime_reduceX3CToLDAlphaOrPos, fun C ↦ ?_⟩
  rw [mem_LDAlphaOrPos]; dsimp only [reduceX3CToLDAlphaOrPos]
  rcases reduceX3CToLDAlphaOr_gap C with ⟨_, hδpos, hyes, hno⟩
  constructor
  · intro hC
    obtain ⟨B, hB⟩ := hyes hC
    exact ⟨B, lt_of_lt_of_le (Rat.cast_pos.mpr hδpos) hB⟩
  · rintro ⟨B, hB⟩
    by_contra hnot
    have hle := (hno hnot).2 B
    exact not_le_of_gt hB hle

/-- **Corollary 1 (`cor:npalpha`, `main.tex:601`, disjunctive threshold form)**:
`LD-α` under `indOr` is NP-hard. -/
theorem LDAlphaOr_npHard : NPHard encLDAlphaInstance LDAlphaOrDecision := by
  refine ThreeExactCover_npHard.trans
    ⟨reduceX3CToLDAlphaOr, computableInPolyTime_reduceX3CToLDAlphaOr, fun C ↦ ?_⟩
  rw [mem_LDAlphaOrDecision]
  rcases reduceX3CToLDAlphaOr_gap C with ⟨_, hδpos, hyes, hno⟩
  constructor
  · exact hyes
  · rintro ⟨B, hB⟩
    by_contra hnot
    have hle := (hno hnot).2 B
    have hδR : (0 : ℝ) < ((reduceX3CToLDAlphaOr C).2.2 : ℝ) := Rat.cast_pos.mpr hδpos
    linarith

/-- **Corollary 1 (`cor:npalpha`, `main.tex:601`, disjunctive inapproximability — solution form)**:
if any polynomial-time algorithm `A` outputs a label set achieving any positive multiplicative
approximation factor `ρ(I, α) > 0` of `optAlphaDensity indOr` on well-formed instances, then
`P = NP` (for every encoding). -/
theorem LDAlphaOr_inapprox_solution
    {A : LabeledGraphInstance × ℚ → List ℕ}
    (hA : ComputableInPolyTime A encLDInstance (encList encNat))
    {ρ : LabeledGraphInstance × ℚ → ℝ}
    (hρ : ∀ p, 0 < ρ p)
    (happrox : ∀ p : LabeledGraphInstance × ℚ, p.1.IsWellFormed →
      ρ p * p.1.toEdgeLabeledGraph.optAlphaDensity indOr (p.2 : ℝ) ≤
        p.1.toEdgeLabeledGraph.inducedAlphaDensity indOr (p.1.labelFinset (A p)) (p.2 : ℝ))
    {γ : Type} (enc : γ ↪ List Bool) :
    P enc = NP enc := by
  have hmemP : ThreeExactCover ∈ P encNatSetList := by
    rw [mem_P]
    have hval := computableInPolyTime_evalAlphaOr.comp
      (computableInPolyTime_reduceX3CToLDAlphaOrPos.prod
        (hA.comp computableInPolyTime_reduceX3CToLDAlphaOrPos))
    have hdec := ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const 0) hval
    refine ⟨_, hdec, fun C ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [decide_eq_true_eq]
    rcases reduceX3CToLDAlphaOr_gap C with ⟨hwf, hδpos, hyes, hno⟩
    have heval := evalAlphaOr_eq hwf (reduceX3CToLDAlphaOr C).2.1
      (A (reduceX3CToLDAlphaOrPos C))
    change C ∈ ThreeExactCover ↔
      0 < evalAlphaOr (reduceX3CToLDAlphaOr C).1 (reduceX3CToLDAlphaOr C).2.1
        (A (reduceX3CToLDAlphaOrPos C))
    constructor
    · intro hC
      obtain ⟨B, hB⟩ := hyes hC
      have hopt_pos : 0 < (reduceX3CToLDAlphaOr C).1.toEdgeLabeledGraph.optAlphaDensity
          indOr ((reduceX3CToLDAlphaOr C).2.1 : ℝ) :=
        lt_of_lt_of_le (Rat.cast_pos.mpr hδpos)
          (le_trans hB
            ((reduceX3CToLDAlphaOr C).1.toEdgeLabeledGraph.inducedAlphaDensity_le_optAlphaDensity
              indOr _ B))
      have hmul := mul_pos (hρ (reduceX3CToLDAlphaOrPos C)) hopt_pos
      have hge := happrox (reduceX3CToLDAlphaOrPos C) hwf
      have hposR : (0 : ℝ) < (evalAlphaOr (reduceX3CToLDAlphaOr C).1
          (reduceX3CToLDAlphaOr C).2.1 (A (reduceX3CToLDAlphaOrPos C)) : ℝ) := by
        rw [heval]
        exact lt_of_lt_of_le hmul hge
      exact Rat.cast_pos.mp hposR
    · intro hposQ
      by_contra hnot
      have hposR : (0 : ℝ) < (evalAlphaOr (reduceX3CToLDAlphaOr C).1
          (reduceX3CToLDAlphaOr C).2.1 (A (reduceX3CToLDAlphaOrPos C)) : ℝ) :=
        Rat.cast_pos.mpr hposQ
      rw [heval] at hposR
      have hle := (hno hnot).2
        ((reduceX3CToLDAlphaOr C).1.labelFinset (A (reduceX3CToLDAlphaOrPos C)))
      linarith
  exact ThreeExactCover_npComplete.P_eq_NP_of_mem_P hmemP enc

/-- **Corollary 1 (`cor:npalpha`, `main.tex:601`, disjunctive inapproximability — value form)**:
if any polynomial-time algorithm `A : LabeledGraphInstance × ℚ → ℚ` approximates
`optAlphaDensity indOr` within any positive multiplicative factor `ρ(I, α) > 0` on well-formed
instances (`ρ(p) * OPT ≤ A(p) ≤ OPT`), then `P = NP` (for every encoding). -/
theorem LDAlphaOr_inapprox_value
    {A : LabeledGraphInstance × ℚ → ℚ}
    (hA : ComputableInPolyTime A encLDInstance encRat)
    {ρ : LabeledGraphInstance × ℚ → ℝ}
    (hρ : ∀ p, 0 < ρ p)
    (hlo : ∀ p : LabeledGraphInstance × ℚ, p.1.IsWellFormed →
      ρ p * p.1.toEdgeLabeledGraph.optAlphaDensity indOr (p.2 : ℝ) ≤ (A p : ℝ))
    (hhi : ∀ p : LabeledGraphInstance × ℚ, p.1.IsWellFormed →
      (A p : ℝ) ≤ p.1.toEdgeLabeledGraph.optAlphaDensity indOr (p.2 : ℝ))
    {γ : Type} (enc : γ ↪ List Bool) :
    P enc = NP enc := by
  have hmemP : ThreeExactCover ∈ P encNatSetList := by
    rw [mem_P]
    have hdec := ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const 0)
      (hA.comp computableInPolyTime_reduceX3CToLDAlphaOrPos)
    refine ⟨_, hdec, fun C ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [decide_eq_true_eq]
    rcases reduceX3CToLDAlphaOr_gap C with ⟨hwf, hδpos, hyes, hno⟩
    constructor
    · intro hC
      obtain ⟨B, hB⟩ := hyes hC
      have hopt_pos : 0 < (reduceX3CToLDAlphaOr C).1.toEdgeLabeledGraph.optAlphaDensity
          indOr ((reduceX3CToLDAlphaOr C).2.1 : ℝ) :=
        lt_of_lt_of_le (Rat.cast_pos.mpr hδpos)
          (le_trans hB
            ((reduceX3CToLDAlphaOr C).1.toEdgeLabeledGraph.inducedAlphaDensity_le_optAlphaDensity
              indOr _ B))
      have hposR : (0 : ℝ) < (A (reduceX3CToLDAlphaOrPos C) : ℝ) :=
        lt_of_lt_of_le (mul_pos (hρ (reduceX3CToLDAlphaOrPos C)) hopt_pos)
          (hlo (reduceX3CToLDAlphaOrPos C) hwf)
      exact Rat.cast_pos.mp hposR
    · intro hposQ
      by_contra hnot
      have hopt0 : (reduceX3CToLDAlphaOrPos C).1.toEdgeLabeledGraph.optAlphaDensity
          indOr ((reduceX3CToLDAlphaOrPos C).2 : ℝ) = 0 := (hno hnot).1
      have hle := hhi (reduceX3CToLDAlphaOrPos C) hwf
      have hposR : (0 : ℝ) < (A (reduceX3CToLDAlphaOrPos C) : ℝ) := Rat.cast_pos.mpr hposQ
      linarith
  exact ThreeExactCover_npComplete.P_eq_NP_of_mem_P hmemP enc

end Papers.arxiv_2210_10583
