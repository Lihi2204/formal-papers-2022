module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09800.LatticeComponents

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Claims 10–12, Conclusion, and Theorem 2 (Harborth's Conjecture)

Remainder-component inductive bound (Claim 10), outer-boundary lattice agreement (Claim 11),
hexagonal-isoperimetric excess bound (Claim 12), final contradiction, and the full proof of
Harborth's conjecture `e ≤ 3n - √(12n - 3)` (`e ≤ ⌊3n - √(12n - 3)⌋₊`) for all matchstick graphs
in Jérémy Lavollée and Konrad Swanepoel, *A tight bound for the number of edges of matchstick
graphs* (`arXiv:2209.09800`, `main.tex`), proved under standard
Lean axioms.

## Main declarations

- **Claims 10–12**: `claim10_remainder_sqrt_bound`, `claim11_nonLatticeBoundary_lt`,
  `claim12_faceExcess_lt`.
- **Main theorem (Theorem 2)**:
  `IsMatchstickDrawing.natCard_edgeSet_le`, `IsMatchstickGraph.natCard_edgeSet_le`,
  `IsMatchstickGraph.card_edgeFinset_le`, `IsMatchstickGraph.card_edgeFinset_le_floor`.
- **Non-vacuity and tightness witnesses (`n = 3` and `n = 7`)**:
  `exists_matchstickGraph_tight_three`, `exists_matchstickGraph_tight_seven`.

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Theorem `\label{thm1}` (`main.tex:64–67`) and Abstract floor bound (`main.tex:42, 60`):
  `IsMatchstickGraph.natCard_edgeSet_le`, `IsMatchstickGraph.card_edgeFinset_le`,
  `IsMatchstickGraph.card_edgeFinset_le_floor`, and tightness witnesses.
- Section 2.6 (`main.tex:427–526`): Claims 10 and 11.
- Section 2.7 (`main.tex:651–684`): Claim 12 and Section 2.7 conclusion.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open EuclideanGeometry Function MeasureTheory Set SimpleGraph

/-! ### 1. Shared cycle-boundary and lattice-component helper lemmas -/

section SharedHelpers

private lemma val_finRotate_eq_mod {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ k => rw [finRotate_apply, Fin.val_add]; simp

private lemma sym2_cycle_step_injective {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    Function.Injective (fun i : Fin C.length ↦
      s(C[i.1], C[(finRotate C.length i).1]'(finRotate C.length i).2)) := by
  intro i j heq
  have hn : 3 ≤ C.length := hC.2.1
  have hmod_i := val_finRotate_eq_mod hC.length_pos i
  have hmod_j := val_finRotate_eq_mod hC.length_pos j
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp h1)
  · exfalso
    have hi : i.1 = (j.1 + 1) % C.length :=
      ((List.Nodup.getElem_inj_iff hC.1).mp h1).trans hmod_j
    have hj : (i.1 + 1) % C.length = j.1 :=
      hmod_i.symm.trans ((List.Nodup.getElem_inj_iff hC.1).mp h2)
    by_cases hij1 : i.1 + 1 < C.length <;> by_cases hjj1 : j.1 + 1 < C.length
    · rw [Nat.mod_eq_of_lt hij1] at hj; rw [Nat.mod_eq_of_lt hjj1] at hi; omega
    · have hj_eq : j.1 + 1 = C.length := by have := j.2; omega
      rw [Nat.mod_eq_of_lt hij1] at hj; rw [hj_eq, Nat.mod_self] at hi; omega
    · have hi_eq : i.1 + 1 = C.length := by have := i.2; omega
      rw [hi_eq, Nat.mod_self] at hj; rw [Nat.mod_eq_of_lt hjj1] at hi; omega
    · have hj_eq : j.1 + 1 = C.length := by have := j.2; omega
      have hi_eq : i.1 + 1 = C.length := by have := i.2; omega
      rw [hj_eq, Nat.mod_self] at hi; omega

private lemma ncard_cycleEdgeSet_eq {V : Type*} {H : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle H C) : (ChenYuPlanar.cycleEdgeSet C).ncard = C.length := by
  let f : Fin C.length → Sym2 V :=
    fun i ↦ s(C[i.1], C[(finRotate C.length i).1]'(finRotate C.length i).2)
  have hrange : Set.range f = ChenYuPlanar.cycleEdgeSet C := by
    ext e
    refine ⟨fun ⟨i, he⟩ ↦ ⟨i.1, i.2, ?_⟩, fun ⟨k, hk, he⟩ ↦ ⟨⟨k, hk⟩, ?_⟩⟩
    · have hf : f i = s(C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) := by
        dsimp [f]; simp only [val_finRotate_eq_mod hC.length_pos i]
      exact hf ▸ he.symm
    · have hf :
          f ⟨k, hk⟩ = s(C[k], C[(k + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) := by
        dsimp [f]; simp only [val_finRotate_eq_mod hC.length_pos ⟨k, hk⟩]
      exact hf.symm ▸ he.symm
  rw [← hrange, Set.ncard_range_of_injective (sym2_cycle_step_injective hC), Nat.card_fin]

private lemma ncard_cycleEdgeSet_incident_mem'' {V : Type*} {H : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle H C) {v : V} (hv : v ∈ C) :
    ({e ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ e} : Set (Sym2 V)).ncard = 2 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  have hn : 3 ≤ C.length := hC.2.1
  let kp : ℕ := if k = 0 then C.length - 1 else k - 1
  let kn : ℕ := if k + 1 = C.length then 0 else k + 1
  have hkp : kp < C.length := by dsimp [kp]; split_ifs <;> omega
  have hkn : kn < C.length := by dsimp [kn]; split_ifs <;> omega
  have hkn_mod : (k + 1) % C.length = kn := by
    dsimp [kn]; split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hkp_succ : (kp + 1) % C.length = k := by
    dsimp [kp]; split_ifs with h
    · subst h; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk]
  let e₁ : Sym2 V := s(C[k], C[kn])
  let e₂ : Sym2 V := s(C[kp], C[k])
  have hidx : ∀ {a b : ℕ} (ha : a < C.length) (hb : b < C.length),
      C[a]'ha = C[b]'hb → a = b := fun _ _ h ↦ (List.Nodup.getElem_inj_iff hC.1).mp h
  have hne : e₁ ≠ e₂ := by
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · have := hidx hk hkp h1; dsimp [kp] at this; split_ifs at this <;> omega
    · have := hidx hkn hkp h2; dsimp [kn, kp] at this; split_ifs at this <;> omega
  have hset : {e ∈ ChenYuPlanar.cycleEdgeSet C | C[k] ∈ e} = {e₁, e₂} := by
    ext e; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hmem⟩
      rcases Sym2.mem_iff.mp hmem with h1 | h2
      · have hik : i = k := (hidx hk hi h1).symm; subst hik; left; simp only [e₁, hkn_mod]
      · have hi1 : (i + 1) % C.length = k := (hidx hk _ h2).symm
        have hikp : i = kp := by
          dsimp [kp]; by_cases hi_end : i + 1 = C.length
          · rw [hi_end, Nat.mod_self] at hi1; subst hi1; simp; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hi1; subst hi1; simp
        subst hikp; right; simp only [e₂, hkp_succ]
    · rintro (rfl | rfl)
      · refine ⟨⟨k, hk, ?_⟩, Sym2.mem_mk_left _ _⟩; simp only [e₁, hkn_mod]
      · refine ⟨⟨kp, hkp, ?_⟩, Sym2.mem_mk_right _ _⟩; simp only [e₂, hkp_succ]
  rw [hset, Set.ncard_pair hne]

private lemma ncard_inter_latticeComponent_verts_le_sub_two {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hD : IsMatchstickDrawing G p) {K₁ : G.Subgraph} (hK₁ : IsLatticeComponent G p K₁)
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C) (hout : ∃ y ∈ C, y ∉ K₁.verts) :
    (K₁.verts ∩ {x | x ∈ C}).ncard ≤ C.length - 2 := by
  classical
  by_contra hgt
  have hC_card : ({x | x ∈ C} : Set V).ncard = C.length := by
    have hEq : {x | x ∈ C} = (C.toFinset : Set V) := by ext x; simp
    rw [hEq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hC.1]
  have hle_len : (K₁.verts ∩ {x | x ∈ C}).ncard ≤ C.length := by
    rw [← hC_card]
    exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
  obtain ⟨y₀, hy₀C, hy₀_not⟩ := hout
  have hssub : K₁.verts ∩ {x | x ∈ C} ⊂ {x | x ∈ C} :=
    ⟨Set.inter_subset_right, fun hsub ↦ hy₀_not (hsub hy₀C).1⟩
  have hlt_len : (K₁.verts ∩ {x | x ∈ C}).ncard < C.length := by
    rw [← hC_card]
    exact Set.ncard_lt_ncard hssub (Set.toFinite _)
  have heq_sub1 : (K₁.verts ∩ {x | x ∈ C}).ncard = C.length - 1 := by omega
  have hdiff_one : ({x | x ∈ C} \ (K₁.verts ∩ {x | x ∈ C})).ncard = 1 := by
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_right : K₁.verts ∩ {x | x ∈ C} ⊆ {x | x ∈ C}) (Set.toFinite _)
    rw [hC_card, heq_sub1] at h
    omega
  have hall_other : ∀ z ∈ C, z ≠ y₀ → z ∈ K₁.verts := fun z hzC hzy ↦ by
    by_contra hz_not
    have hy_mem : y₀ ∈ {x | x ∈ C} \ (K₁.verts ∩ {x | x ∈ C}) :=
      ⟨hy₀C, fun h ↦ hy₀_not h.1⟩
    have hz_mem : z ∈ {x | x ∈ C} \ (K₁.verts ∩ {x | x ∈ C}) :=
      ⟨hzC, fun h ↦ hz_not h.1⟩
    have hsub : ({y₀, z} : Set V) ⊆ {x | x ∈ C} \ (K₁.verts ∩ {x | x ∈ C}) := by
      rintro w (rfl | rfl) <;> assumption
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hzy.symm, hdiff_one] at hle
    omega
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy₀C
  have hn3 : 3 ≤ C.length := hC.2.1
  let kp : ℕ := if k = 0 then C.length - 1 else k - 1
  let kn : ℕ := if k + 1 = C.length then 0 else k + 1
  have hkp : kp < C.length := by dsimp [kp]; split_ifs <;> omega
  have hkn : kn < C.length := by dsimp [kn]; split_ifs <;> omega
  have hkp_ne_k : kp ≠ k := by dsimp [kp]; split_ifs <;> omega
  have hkn_ne_k : kn ≠ k := by dsimp [kn]; split_ifs <;> omega
  have hkp_ne_kn : kp ≠ kn := by dsimp [kp, kn]; split_ifs <;> omega
  let u := C[kp]'hkp
  let w := C[kn]'hkn
  have huk : u ≠ C[k] := fun heq ↦ hkp_ne_k ((List.Nodup.getElem_inj_iff hC.1).mp heq)
  have hwk : w ≠ C[k] := fun heq ↦ hkn_ne_k ((List.Nodup.getElem_inj_iff hC.1).mp heq)
  have huw : u ≠ w := fun heq ↦ hkp_ne_kn ((List.Nodup.getElem_inj_iff hC.1).mp heq)
  have huK : u ∈ K₁.verts := hall_other u (List.getElem_mem _) huk
  have hwK : w ∈ K₁.verts := hall_other w (List.getElem_mem _) hwk
  have h_adj_uk : G.Adj u C[k] := by
    have hsucc : (kp + 1) % C.length = k := by
      dsimp [kp]; split_ifs with h
      · subst h; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk]
    simpa only [u, hsucc] using hC.2.2 kp hkp
  have h_adj_kw : G.Adj C[k] w := by
    have hsucc : (k + 1) % C.length = kn := by
      dsimp [kn]; split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    simpa only [w, hsucc] using hC.2.2 k hk
  obtain ⟨L₁, hL₁, hsub₁⟩ := liesOnTriangularLattice_iff.mp hK₁.liesOnTriangularLattice
  have hyL₁ : p C[k] ∈ L₁ :=
    mem_of_isTriangularLattice_of_dist_eq_one hL₁
      (hsub₁ (mem_image_of_mem p huK)) (hsub₁ (mem_image_of_mem p hwK))
      (hD.injective.ne huw) (hD.dist_eq_one h_adj_uk.symm) (hD.dist_eq_one h_adj_kw)
  have hlat_sup : LiesOnTriangularLattice (p '' (K₁ ⊔ cycleSubgraph G C).verts) := by
    refine liesOnTriangularLattice_iff.mpr ⟨L₁, hL₁, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx1 | hxC
    · exact hsub₁ (mem_image_of_mem p hx1)
    · rw [cycleSubgraph_verts, mem_ofPred_eq] at hxC
      by_cases hxk : x = C[k]
      · exact hxk ▸ hyL₁
      · exact hsub₁ (mem_image_of_mem p (hall_other x hxC hxk))
  have h2_sup : (K₁ ⊔ cycleSubgraph G C).coe.IsVertexConnected 2 :=
    isVertexConnected_two_sup_cycle_of_two_mem_inter hK₁.isVertexConnected_two hC
      ⟨u, w, huw, huK, List.getElem_mem _, hwK, List.getElem_mem _⟩
  have hle : K₁ ⊔ cycleSubgraph G C ≤ K₁ := (isLatticeComponent_iff.mp hK₁).2 ⟨h2_sup, hlat_sup⟩
    le_sup_left
  exact hy₀_not (hle.1 (Or.inr (by rw [cycleSubgraph_verts]; exact List.getElem_mem _)))

end SharedHelpers

/-! ### 2. Claim 10: remainder-enlargement inductive bound -/

section ClaimTen

universe u

variable {V : Type u}

/-- **Claim 10 (`\label{eq1}`, `main.tex:427–512`)**: enlarging `G - K₁` by the boundary
attachment vertices `K ⊆ K₁.verts` gives `√(12 * (n - n₁)) < 6F + √(12n - 3) - √(12n₁ - 3)`.
-/
theorem claim10_remainder_sqrt_bound [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p)
    (h2 : G.IsVertexConnected 2) (hn147 : 147 ≤ Nat.card V)
    (hF_ub : (D.faceExcess : ℝ) < (1 / 11) * Real.sqrt (12 * (Nat.card V : ℝ) - 3) - 1)
    (hgt : 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) <
      (G.edgeSet.ncard : ℝ))
    (hIH : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W < Nat.card V → IsMatchstickGraph H →
      (Nat.card H.edgeSet : ℝ) ≤
        3 * (Nat.card W : ℝ) - Real.sqrt (12 * (Nat.card W : ℝ) - 3))
    {K₁ : G.Subgraph} (hK₁ : IsLatticeComponent G p K₁)
    (hn₁_gt : 3 * (Nat.card V : ℝ) / 4 < (Nat.card K₁.verts : ℝ)) :
    Real.sqrt (12 * ((Nat.card V - Nat.card K₁.verts : ℕ) : ℝ)) <
      6 * (D.faceExcess : ℝ) + Real.sqrt (12 * (Nat.card V : ℝ) - 3) -
        Real.sqrt (12 * (Nat.card K₁.verts : ℝ) - 3) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let K : Set V := {v ∈ K₁.verts | ∃ w ∉ K₁.verts, G.Adj v w}
  have hK_sub : K ⊆ K₁.verts := fun _ h ↦ h.1
  have hK_ne : K.Nonempty := by
    by_contra hK_empty
    rw [Set.not_nonempty_iff_eq_empty] at hK_empty
    have hn₁_pos : 0 < Nat.card K₁.verts := by
      have := hK₁.three_le_natCard_verts; omega
    obtain ⟨⟨v₀⟩, _⟩ := Nat.card_pos_iff.mp hn₁_pos
    have hallV : K₁.verts = Set.univ := by
      ext z; simp only [Set.mem_univ, iff_true]
      obtain ⟨q⟩ := (h2.connected (by decide)).preconnected v₀.1 z
      have hwalk : ∀ {a b : V} (w : G.Walk a b), a ∈ K₁.verts → b ∈ K₁.verts := by
        intro a b w ha
        induction w with
        | nil => exact ha
        | @cons x y c hxy _ ih =>
          apply ih
          by_contra hy
          have hxK : x ∈ K := ⟨ha, y, hy, hxy⟩
          rw [hK_empty] at hxK; exact hxK
      exact hwalk q v₀.2
    have hLat : LiesOnTriangularLattice (Set.range p) := by
      rw [← Set.image_univ, ← hallV]
      exact hK₁.liesOnTriangularLattice
    have hbound := (D.matchstick.isPennyGraph_of_liesOnTriangularLattice hLat).natCard_edgeSet_le
    rw [Nat.card_coe_set_eq] at hbound
    linarith
  have hK_ncard_pos : 1 ≤ K.ncard := (Set.ncard_pos (Set.toFinite K)).mpr hK_ne
  let badFaces : Finset (List V) :=
    D.innerFaces.filter fun C ↦ 4 ≤ C.length ∧ ∃ y ∈ C, y ∉ K₁.verts
  have hK_cov : ∀ v ∈ K, ∃ C ∈ badFaces, v ∈ K₁.verts ∩ {x | x ∈ C} := by
    intro v hv
    obtain ⟨hvK₁, w, hw_not, hvw⟩ := hv
    have hgt1 : 1 < Nat.card K₁.verts := by
      have := hK₁.three_le_natCard_verts; omega
    let _ : Fintype K₁.verts := Fintype.ofFinite K₁.verts
    have hgt1' : 1 < Fintype.card K₁.verts := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨u₀, hu₀⟩ := Fintype.exists_ne_of_one_lt_card hgt1' ⟨v, hvK₁⟩
    obtain ⟨q⟩ := (hK₁.isVertexConnected_two.connected (by decide)).preconnected ⟨v, hvK₁⟩ u₀
    have hex_in : ∃ e_in ∈ G.edgeSet, v ∈ e_in ∧ e_in ∈ K₁.edgeSet := by
      cases q with
      | nil => exact (hu₀ rfl).elim
      | @cons _ u₁ _ hadj _ =>
        exact ⟨s(v, u₁.1), G.mem_edgeSet.mpr (K₁.adj_sub hadj),
          Sym2.mem_mk_left _ _, Subgraph.mem_edgeSet.mpr hadj⟩
    obtain ⟨e_in, he_in_G, hve_in, he_in_K⟩ := hex_in
    let e_out : Sym2 V := s(v, w)
    have he_out_notK : e_out ∉ K₁.edgeSet := fun hm ↦ by
      rw [Subgraph.mem_edgeSet] at hm
      exact hw_not (K₁.edge_vert hm.symm)
    have hchain := D.vertex_innerFaces_chain v
      (G.mem_edgeSet.mpr hvw) he_in_G (Sym2.mem_mk_left _ _) hve_in
    have hex_cross : ∀ {e₁ e₂ : Sym2 V},
        Relation.ReflTransGen
          (fun f₁ f₂ ↦ ∃ C ∈ D.innerFaces, v ∈ C ∧ v ∈ f₁ ∧ v ∈ f₂ ∧
            f₁ ∈ ChenYuPlanar.cycleEdgeSet C ∧ f₂ ∈ ChenYuPlanar.cycleEdgeSet C) e₁ e₂ →
        e₁ ∉ K₁.edgeSet → e₂ ∈ K₁.edgeSet →
        ∃ C ∈ D.innerFaces, ∃ f₁ f₂ : Sym2 V,
          v ∈ C ∧ f₁ ∉ K₁.edgeSet ∧ f₂ ∈ K₁.edgeSet ∧
          f₁ ∈ ChenYuPlanar.cycleEdgeSet C ∧ f₂ ∈ ChenYuPlanar.cycleEdgeSet C := by
      intro e₁ e₂ hrel hnot hin
      induction hrel with
      | refl => exact (hnot hin).elim
      | @tail a b _ hstep ih =>
        by_cases ha : a ∈ K₁.edgeSet
        · exact ih ha
        · obtain ⟨C, hC, hvC, _, _, haC, hbC⟩ := hstep
          exact ⟨C, hC, a, b, hvC, ha, hin, haC, hbC⟩
    obtain ⟨C, hC, f₁, f₂, hvC, hf₁_notK, hf₂K, hf₁C, hf₂C⟩ :=
      hex_cross hchain he_out_notK he_in_K
    have hy_out : ∃ y ∈ C, y ∉ K₁.verts := by
      by_contra hall
      push Not at hall
      refine hf₁_notK ?_
      refine Sym2.ind (fun x y hCxy ↦ ?_) f₁ hf₁C
      have hadj : G.Adj x y := (D.inner_isSimpleCycle C hC).adj_of_mem_cycleEdgeSet hCxy
      have hx := hall x (ChenYuPlanar.mem_of_mem_cycleEdgeSet hCxy).1
      have hy := hall y (ChenYuPlanar.mem_of_mem_cycleEdgeSet hCxy).2
      exact Subgraph.mem_edgeSet.mpr (hK₁.isInduced hx hy hadj)
    have h2_in : 2 ≤ (K₁.verts ∩ {x | x ∈ C}).ncard := by
      refine Sym2.ind (fun a b hf₂K hf₂C ↦ ?_) f₂ hf₂K hf₂C
      rw [Subgraph.mem_edgeSet] at hf₂K
      have hab : a ≠ b := hf₂K.ne
      have hsub : ({a, b} : Set V) ⊆ K₁.verts ∩ {x | x ∈ C} := by
        rintro z (rfl | rfl)
        · exact ⟨K₁.edge_vert hf₂K, (ChenYuPlanar.mem_of_mem_cycleEdgeSet hf₂C).1⟩
        · exact ⟨K₁.edge_vert hf₂K.symm, (ChenYuPlanar.mem_of_mem_cycleEdgeSet hf₂C).2⟩
      rw [← Set.ncard_pair hab]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle_sub2 := ncard_inter_latticeComponent_verts_le_sub_two D.matchstick hK₁
      (D.inner_isSimpleCycle C hC) hy_out
    have hC4 : 4 ≤ C.length := by omega
    exact ⟨C, Finset.mem_filter.mpr ⟨hC, hC4, hy_out⟩, hvK₁, hvC⟩
  have hK_ncard_le : K.ncard ≤ 2 * D.faceExcess := by
    have hsub : K ⊆ ⋃ C ∈ badFaces, K₁.verts ∩ {x | x ∈ C} := fun v hv ↦
      let ⟨C, hC, hvC⟩ := hK_cov v hv
      Set.mem_iUnion₂.mpr ⟨C, hC, hvC⟩
    have hle1 : K.ncard ≤ (⋃ C ∈ badFaces, K₁.verts ∩ {x | x ∈ C}).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle2 := Finset.set_ncard_biUnion_le badFaces (fun C ↦ K₁.verts ∩ {x | x ∈ C})
    have hsum_le : ∑ C ∈ badFaces, (K₁.verts ∩ {x | x ∈ C}).ncard ≤
        ∑ C ∈ badFaces, 2 * (C.length - 3) := Finset.sum_le_sum fun C hC ↦ by
      obtain ⟨hC_in, hC4, hy⟩ := Finset.mem_filter.mp hC
      have hsub2 := ncard_inter_latticeComponent_verts_le_sub_two D.matchstick hK₁
        (D.inner_isSimpleCycle C hC_in) hy
      omega
    have hsum_tot : ∑ C ∈ badFaces, 2 * (C.length - 3) ≤ 2 * D.faceExcess := by
      rw [← Finset.mul_sum, MatchstickFaceDecomp.faceExcess_def]
      exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _)
    omega
  let S : Set V := K₁.vertsᶜ ∪ K
  let G' : SimpleGraph S := G.induce S
  have hn₁_le : Nat.card K₁.verts ≤ Nat.card V := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hS_card : Nat.card S = Nat.card V - Nat.card K₁.verts + K.ncard := by
    have hdisj : Disjoint K₁.vertsᶜ K := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2.1
    have hcomp := Set.ncard_add_ncard_compl K₁.verts (Set.toFinite _) (Set.toFinite _)
    rw [← Nat.card_coe_set_eq K₁.verts] at hcomp
    rw [Nat.card_coe_set_eq, Set.ncard_union_eq hdisj]
    omega
  have hk_lt_n1 : K.ncard < Nat.card K₁.verts := by
    have hn_real : (147 : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hn147
    have hrad_lt : Real.sqrt (12 * (Nat.card V : ℝ) - 3) < 4 * (Nat.card V : ℝ) := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    have hk_real : (K.ncard : ℝ) < (Nat.card K₁.verts : ℝ) := by
      have hkF : (K.ncard : ℝ) ≤ 2 * (D.faceExcess : ℝ) := by exact_mod_cast hK_ncard_le
      linarith
    exact_mod_cast hk_real
  have hS_lt : Nat.card S < Nat.card V := by omega
  have hedge_split : G.edgeSet.ncard ≤ K₁.coe.edgeSet.ncard + G'.edgeSet.ncard := by
    let E₁ : Set (Sym2 V) := Sym2.map Subtype.val '' K₁.coe.edgeSet
    let E' : Set (Sym2 V) := Sym2.map Subtype.val '' G'.edgeSet
    have hcov : G.edgeSet ⊆ E₁ ∪ E' := by
      intro e he
      refine Sym2.ind (fun x y hxy ↦ ?_) e he
      rw [mem_edgeSet] at hxy
      by_cases hx : x ∈ K₁.verts <;> by_cases hy : y ∈ K₁.verts
      · exact Or.inl ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hK₁.isInduced hx hy hxy, rfl⟩
      · exact Or.inr ⟨s(⟨x, Or.inr ⟨hx, y, hy, hxy⟩⟩, ⟨y, Or.inl hy⟩), hxy, rfl⟩
      · exact Or.inr ⟨s(⟨x, Or.inl hx⟩, ⟨y, Or.inr ⟨hy, x, hx, hxy.symm⟩⟩), hxy, rfl⟩
      · exact Or.inr ⟨s(⟨x, Or.inl hx⟩, ⟨y, Or.inl hy⟩), hxy, rfl⟩
    have h1 := Set.ncard_le_ncard hcov (Set.toFinite _)
    have h2 := Set.ncard_union_le E₁ E'
    have hE₁ : E₁.ncard = K₁.coe.edgeSet.ncard :=
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
    have hE' : E'.ncard = G'.edgeSet.ncard :=
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
    omega
  have hpenny₁ : (K₁.coe.edgeSet.ncard : ℝ) ≤
      3 * (Nat.card K₁.verts : ℝ) - Real.sqrt (12 * (Nat.card K₁.verts : ℝ) - 3) := by
    have hp := ((D.matchstick.subgraph K₁).isPennyGraph_of_liesOnTriangularLattice
      hK₁.liesOnTriangularLattice_range).natCard_edgeSet_le
    rwa [Nat.card_coe_set_eq] at hp
  have ih' : (G'.edgeSet.ncard : ℝ) ≤
      3 * (Nat.card S : ℝ) - Real.sqrt (12 * (Nat.card S : ℝ) - 3) := by
    have h := hIH hS_lt (D.matchstick.isMatchstickGraph.induce S)
    rwa [Nat.card_coe_set_eq] at h
  rw [hS_card] at ih'
  have hedges_real : (G.edgeSet.ncard : ℝ) ≤
      (K₁.coe.edgeSet.ncard : ℝ) + (G'.edgeSet.ncard : ℝ) := by
    exact_mod_cast hedge_split
  have hcast_n : ((Nat.card K₁.verts : ℝ) +
      ((Nat.card V - Nat.card K₁.verts + K.ncard : ℕ) : ℝ)) =
      (Nat.card V : ℝ) + (K.ncard : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hn₁_le]; ring
  have hcond : Real.sqrt (12 * ((Nat.card V - Nat.card K₁.verts + K.ncard : ℕ) : ℝ) - 3) <
      3 * (K.ncard : ℝ) + Real.sqrt (12 * (Nat.card V : ℝ) - 3) -
        Real.sqrt (12 * (Nat.card K₁.verts : ℝ) - 3) := by
    linarith only [hgt, hedges_real, hpenny₁, ih', hcast_n]
  exact claim10_sqrt_bound hn₁_le hK_ncard_pos hK_ncard_le hcond

end ClaimTen

/-! ### 3. Claims 11 & 12: outer-boundary lattice agreement and improved `F` upper bound -/

section ClaimsElevenTwelve

universe u

variable {V : Type u}

private lemma cycle_edge_inter_latticeComponent_le_sub_three [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p)
    {K₁ : G.Subgraph} (hK₁ : IsLatticeComponent G p K₁)
    {Γ : List V} (hΓ : ChenYuPlanar.IsSimpleCycle G Γ) (hΓ4 : 4 ≤ Γ.length)
    (hnotle : ¬ (cycleSubgraph G Γ ≤ K₁)) :
    (ChenYuPlanar.cycleEdgeSet Γ ∩ K₁.edgeSet).ncard ≤ Γ.length - 3 := by
  classical
  have hout : ∃ v ∈ Γ, v ∉ K₁.verts := by
    by_contra hall
    push Not at hall
    apply hnotle
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [cycleSubgraph_verts, mem_ofPred_eq] at hx
      exact hall x hx
    · rw [cycleSubgraph_adj] at hxy
      exact hK₁.isInduced
        (hall x (ChenYuPlanar.mem_of_mem_cycleEdgeSet hxy.2).1)
        (hall y (ChenYuPlanar.mem_of_mem_cycleEdgeSet hxy.2).2) hxy.1
  obtain ⟨v, hvΓ, hv_notK⟩ := hout
  let M : Set (Sym2 V) := ChenYuPlanar.cycleEdgeSet Γ \ K₁.edgeSet
  have hE_sum : (ChenYuPlanar.cycleEdgeSet Γ ∩ K₁.edgeSet).ncard + M.ncard = Γ.length := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (ChenYuPlanar.cycleEdgeSet Γ) K₁.edgeSet
      (Set.toFinite _)
    rwa [ncard_cycleEdgeSet_eq hΓ] at h
  suffices hM3 : 3 ≤ M.ncard by omega
  by_contra hM_lt
  have hM_le2 : M.ncard ≤ 2 := by omega
  let Iv : Set (Sym2 V) := {e ∈ ChenYuPlanar.cycleEdgeSet Γ | v ∈ e}
  have hIv_sub : Iv ⊆ M := fun e ⟨heΓ, hve⟩ ↦ ⟨heΓ, fun heK ↦ by
    refine Sym2.ind (fun a b heK hve ↦ ?_) e heK hve
    rw [Subgraph.mem_edgeSet] at heK
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact hv_notK (K₁.edge_vert heK)
    · exact hv_notK (K₁.edge_vert heK.symm)⟩
  have hIv_card : Iv.ncard = 2 := ncard_cycleEdgeSet_incident_mem'' hΓ hvΓ
  have hM_eq : Iv = M := Set.eq_of_subset_of_ncard_le hIv_sub (by omega) (Set.toFinite _)
  have hall_other : ∀ w ∈ Γ, w ≠ v → w ∈ K₁.verts := fun w hwΓ hwv ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hwΓ
    let kp : ℕ := if k = 0 then Γ.length - 1 else k - 1
    let kn : ℕ := if k + 1 = Γ.length then 0 else k + 1
    have hkp : kp < Γ.length := by dsimp [kp]; split_ifs <;> omega
    have hkn : kn < Γ.length := by dsimp [kn]; split_ifs <;> omega
    have hkp_ne_kn : kp ≠ kn := by dsimp [kp, kn]; split_ifs <;> omega
    let u₁ := Γ[kp]'hkp
    let u₂ := Γ[kn]'hkn
    have hu₁₂ : u₁ ≠ u₂ := fun heq ↦ hkp_ne_kn ((List.Nodup.getElem_inj_iff hΓ.1).mp heq)
    have h_exists_u : ∃ u : V, u ≠ v ∧ s(Γ[k], u) ∈ ChenYuPlanar.cycleEdgeSet Γ := by
      by_cases h1 : u₁ = v
      · refine ⟨u₂, fun h2 ↦ hu₁₂ (h1.trans h2.symm), ⟨k, hk, ?_⟩⟩
        have hsucc : (k + 1) % Γ.length = kn := by
          dsimp [kn]; split_ifs with h
          · rw [h, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        simp only [u₂, hsucc]
      · refine ⟨u₁, h1, ⟨kp, hkp, ?_⟩⟩
        have hsucc : (kp + 1) % Γ.length = k := by
          dsimp [kp]; split_ifs with h
          · subst h; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk]
        simp only [u₁, hsucc]
        exact Sym2.eq_swap
    obtain ⟨u, huv, hwuΓ⟩ := h_exists_u
    have hnot_Iv : s(Γ[k], u) ∉ Iv := fun hmem ↦ by
      rcases Sym2.mem_iff.mp hmem.2 with h1 | h2
      · exact hwv h1.symm
      · exact huv h2.symm
    rw [hM_eq] at hnot_Iv
    have hmemK : s(Γ[k], u) ∈ K₁.edgeSet := by
      by_contra hnotK
      exact hnot_Iv ⟨hwuΓ, hnotK⟩
    rw [Subgraph.mem_edgeSet] at hmemK
    exact K₁.edge_vert hmemK
  have hout' : ∃ y ∈ Γ, y ∉ K₁.verts := ⟨v, hvΓ, hv_notK⟩
  have hle_sub2 := ncard_inter_latticeComponent_verts_le_sub_two hD hK₁ hΓ hout'
  have hsub_compl : ({x | x ∈ Γ} \ {v} : Set V) ⊆ K₁.verts ∩ {x | x ∈ Γ} := by
    rintro x ⟨hxΓ, hxv⟩
    exact ⟨hall_other x hxΓ hxv, hxΓ⟩
  have hcard_Γ : ({x | x ∈ Γ} : Set V).ncard = Γ.length := by
    have hEq : {x | x ∈ Γ} = (Γ.toFinset : Set V) := by ext x; simp
    rw [hEq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hΓ.1]
  have hcard_diff : ({x | x ∈ Γ} \ {v} : Set V).ncard = Γ.length - 1 := by
    have h := Set.ncard_sdiff_singleton_add_one
      (show v ∈ ({x | x ∈ Γ} : Set V) from hvΓ) (Set.toFinite _)
    omega
  have hle_card := Set.ncard_le_ncard hsub_compl (Set.toFinite _)
  omega

/-- **Claim 11 (`\label{b*upperbound}`, `main.tex:513–526`)**: the number `b_*` of boundary
edges of `D` not on the boundary of `DK₁` satisfies `b_* < √(12n - 3) - √(12n₁ - 3)`. -/
theorem claim11_nonLatticeBoundary_lt [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p)
    (hgt : 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) <
      (G.edgeSet.ncard : ℝ))
    {K₁ : G.Subgraph} (hK₁ : IsLatticeComponent G p K₁)
    (DK₁ : MatchstickFaceDecomp K₁.coe (p ∘ Subtype.val)) :
    ((ChenYuPlanar.cycleEdgeSet D.outerCycle \
        (Sym2.map Subtype.val '' ChenYuPlanar.cycleEdgeSet DK₁.outerCycle)).ncard : ℝ) <
      Real.sqrt (12 * (Nat.card V : ℝ) - 3) -
        Real.sqrt (12 * (Nat.card K₁.verts : ℝ) - 3) := by
  classical
  let E₁ : Set (Sym2 V) :=
    Sym2.map Subtype.val '' ChenYuPlanar.cycleEdgeSet DK₁.outerCycle
  let Eout : Set (Sym2 V) := ChenYuPlanar.cycleEdgeSet D.outerCycle
  have hE₁_subK : E₁ ⊆ K₁.edgeSet := by
    rintro _ ⟨eH, heH, rfl⟩
    refine Sym2.ind (fun u v heH ↦ ?_) eH heH
    exact Subgraph.mem_edgeSet.mpr (DK₁.outer_isOuterCycle.cycle.adj_of_mem_cycleEdgeSet heH)
  have hE₁_ncard : E₁.ncard = DK₁.outerLength := by
    have hinj : Function.Injective (Sym2.map (Subtype.val : K₁.verts → V)) :=
      Sym2.map.injective Subtype.val_injective
    rw [Set.ncard_image_of_injective _ hinj, MatchstickFaceDecomp.outerLength_def,
      ncard_cycleEdgeSet_eq DK₁.outer_isOuterCycle.cycle]
  have hEout_ncard : Eout.ncard = D.outerLength := by
    rw [MatchstickFaceDecomp.outerLength_def, ncard_cycleEdgeSet_eq D.outer_isOuterCycle.cycle]
  let badNonTri : Finset (List V) :=
    D.innerFaces.filter fun Γ ↦ 4 ≤ Γ.length ∧ ¬ (cycleSubgraph G Γ ≤ K₁)
  have hE₁_sdiff_cov : E₁ \ Eout ⊆ ⋃ Γ ∈ badNonTri, ChenYuPlanar.cycleEdgeSet Γ ∩ K₁.edgeSet := by
    rintro e ⟨he₁, heNotOut⟩
    obtain ⟨Γ, hΓ, heΓ, hnotle⟩ :=
      exists_outside_innerFace_of_mem_subgraph_outerCycle D DK₁ he₁ heNotOut
    have h3 := D.three_le_length_innerFace hΓ
    have hΓ4 : 4 ≤ Γ.length := by
      by_contra hlt4
      have hlen3 : Γ.length = 3 := by omega
      obtain ⟨KΓ, hKΓ, hleΓ⟩ := exists_mem_latticeComponents_of_mem_innerFaces_three D hΓ hlen3
      have heKΓ : e ∈ KΓ.edgeSet := Sym2.ind (fun _ _ h ↦ hleΓ.2 ((cycleSubgraph_adj G Γ).mpr
        ⟨(D.inner_isSimpleCycle Γ hΓ).adj_of_mem_cycleEdgeSet h, h⟩)) e heΓ
      have hK_eq : KΓ = K₁ := by
        by_contra hne
        exact Set.disjoint_left.mp
          (IsLatticeComponent.edgeSet_disjoint D.matchstick
            (mem_latticeComponents_iff.mp hKΓ) hK₁ hne)
          heKΓ (hE₁_subK he₁)
      exact hnotle (hK_eq ▸ hleΓ)
    exact Set.mem_iUnion₂.mpr ⟨Γ, Finset.mem_filter.mpr ⟨hΓ, hΓ4, hnotle⟩, heΓ, hE₁_subK he₁⟩
  have hE₁_sdiff_le : (E₁ \ Eout).ncard ≤ D.faceExcess := by
    have h1 := Set.ncard_le_ncard hE₁_sdiff_cov (Set.toFinite _)
    have h2 := Finset.set_ncard_biUnion_le badNonTri
      (fun Γ ↦ ChenYuPlanar.cycleEdgeSet Γ ∩ K₁.edgeSet)
    have h3 : ∑ Γ ∈ badNonTri, (ChenYuPlanar.cycleEdgeSet Γ ∩ K₁.edgeSet).ncard ≤
        ∑ Γ ∈ badNonTri, (Γ.length - 3) := Finset.sum_le_sum fun Γ hΓ ↦ by
      obtain ⟨hΓ_in, hΓ4, hnotle⟩ := Finset.mem_filter.mp hΓ
      exact cycle_edge_inter_latticeComponent_le_sub_three D.matchstick hK₁
        (D.inner_isSimpleCycle Γ hΓ_in) hΓ4 hnotle
    have h4 : ∑ Γ ∈ badNonTri, (Γ.length - 3) ≤ D.faceExcess := by
      rw [MatchstickFaceDecomp.faceExcess_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ Nat.zero_le _
    omega
  have hsplit₁ : (E₁ ∩ Eout).ncard + (E₁ \ Eout).ncard = DK₁.outerLength := by
    rw [← hE₁_ncard]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard E₁ Eout (Set.toFinite _)
  have hsplit_out : (E₁ ∩ Eout).ncard + (Eout \ E₁).ncard = D.outerLength := by
    rw [← hEout_ncard, Set.inter_comm]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard Eout E₁ (Set.toFinite _)
  have hnat_bound : DK₁.outerLength + (Eout \ E₁).ncard ≤ D.outerLength + D.faceExcess := by
    omega
  have h7 := claim7_matchstickPhi_le_outerLength hK₁ DK₁
  have h3 := claim3_outerLength_lt D hgt
  rw [matchstickPhi_eq] at h7 h3
  have hcast : (DK₁.outerLength : ℝ) + ((Eout \ E₁).ncard : ℝ) ≤
      (D.outerLength : ℝ) + (D.faceExcess : ℝ) := by
    exact_mod_cast hnat_bound
  linarith

/-- **Claim 12 (`\label{Fbound2}`, `main.tex:651–664`)**: applying the hexagon-constrained
isoperimetric inequality (`eight_sqrt_three_mul_area_le`) together with Claim 11 yields
`F < (1 / 6) * (√(12n - 3) - √(12n₁ - 3)) + 1 / 2`. -/
theorem claim12_faceExcess_lt [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p)
    (h2 : G.IsVertexConnected 2) (hn : 4 < Nat.card V)
    (hmax : ∀ G' : SimpleGraph V, IsMatchstickGraph G' → G'.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hgt : 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) <
      (G.edgeSet.ncard : ℝ))
    (hIH : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W < Nat.card V → IsMatchstickGraph H →
      (Nat.card H.edgeSet : ℝ) ≤
        3 * (Nat.card W : ℝ) - Real.sqrt (12 * (Nat.card W : ℝ) - 3))
    {K₁ : G.Subgraph} (hK₁ : IsLatticeComponent G p K₁) :
    (D.faceExcess : ℝ) <
      (1 / 6) * (Real.sqrt (12 * (Nat.card V : ℝ) - 3) -
        Real.sqrt (12 * (Nat.card K₁.verts : ℝ) - 3)) + 1 / 2 := by
  classical
  have h6 := claim6_card_ge_147_and_faceExcess_lt D h2 hn hmax hgt hIH
  obtain ⟨hn147, _, hF_ub⟩ := h6
  let DK₁ : MatchstickFaceDecomp K₁.coe (p ∘ Subtype.val) :=
    (D.matchstick.subgraph K₁).faceDecomp hK₁.isVertexConnected_two
  obtain ⟨L₁, hL₁, hL₁_sub⟩ := liesOnTriangularLattice_iff.mp hK₁.liesOnTriangularLattice
  obtain ⟨H_hex, hH_reg, _, _, hH_par⟩ :=
    exists_isRegular_hexagon_edgeVec_parallel_of_isTriangularLattice hL₁
  let E₁ : Set (Sym2 V) :=
    Sym2.map Subtype.val '' ChenYuPlanar.cycleEdgeSet DK₁.outerCycle
  let Eout : Set (Sym2 V) := ChenYuPlanar.cycleEdgeSet D.outerCycle
  let b_star : ℕ := (Eout \ E₁).ncard
  have hb_star_lt := claim11_nonLatticeBoundary_lt D hgt hK₁ DK₁
  have hE₁_subK : E₁ ⊆ K₁.edgeSet := by
    rintro _ ⟨eH, heH, rfl⟩
    refine Sym2.ind (fun u v heH ↦ ?_) eH heH
    exact Subgraph.mem_edgeSet.mpr (DK₁.outer_isOuterCycle.cycle.adj_of_mem_cycleEdgeSet heH)
  have hnonhex_le :
      nonHexagonPerimeter H_hex (cyclePolygon p D.outerCycle) ≤ (b_star : ℝ) := by
    let C := D.outerCycle
    have hC := D.outer_isOuterCycle.cycle
    let stepEdge : Fin C.length → Sym2 V := fun i ↦
      s(C[i.1], C[(finRotate C.length i).1]'(finRotate C.length i).2)
    have hstep_mem : ∀ i : Fin C.length, stepEdge i ∈ Eout := fun i ↦ by
      refine ⟨i.1, i.2, ?_⟩
      dsimp only [stepEdge, C]
      have hrot := val_finRotate_eq_mod hC.length_pos i
      simp only [hrot]
    have hstep_par : ∀ i : Fin C.length, stepEdge i ∈ E₁ →
        IsParallelToHexagonSide H_hex ((cyclePolygon p D.outerCycle).edgeVec i) := fun i hi ↦ by
      have heK : stepEdge i ∈ K₁.edgeSet := hE₁_subK hi
      rw [Subgraph.mem_edgeSet] at heK
      have huK : C[i.1] ∈ K₁.verts := K₁.edge_vert heK
      have hvK : C[(finRotate C.length i).1] ∈ K₁.verts := K₁.edge_vert heK.symm
      have hadj : G.Adj C[i.1] (C[(finRotate C.length i).1]'(finRotate C.length i).2) := by
        dsimp only [C]
        have hrot := val_finRotate_eq_mod hC.length_pos i
        simpa only [hrot] using hC.2.2 i.1 i.2
      have hdist : Dist.dist (p C[i.1]) (p C[(finRotate C.length i).1]) = 1 :=
        D.matchstick.dist_eq_one hadj
      rw [isParallelToHexagonSide_iff, Polygon.edgeVec_def, vsub_eq_sub,
        cyclePolygon_apply, cyclePolygon_apply]
      exact hH_par (hL₁_sub (mem_image_of_mem p huK)) (hL₁_sub (mem_image_of_mem p hvK)) hdist
    have hlen_one : ∀ i : Fin C.length, (cyclePolygon p D.outerCycle).edgeLength i = 1 := fun i ↦
      D.matchstick.edgeLength_cyclePolygon hC i
    rw [nonHexagonPerimeter_def]
    have hsum_le :
        (∑ i : Fin C.length,
          if IsParallelToHexagonSide H_hex ((cyclePolygon p D.outerCycle).edgeVec i)
          then 0 else (cyclePolygon p D.outerCycle).edgeLength i) ≤
        ∑ i : Fin C.length, if stepEdge i ∈ Eout \ E₁ then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hpar : IsParallelToHexagonSide H_hex ((cyclePolygon p D.outerCycle).edgeVec i)
      · rw [ite_eq_left hpar]
        split_ifs <;> norm_num
      · have hnotE₁ : stepEdge i ∉ E₁ := fun hi ↦ hpar (hstep_par i hi)
        have hmem_diff : stepEdge i ∈ Eout \ E₁ := ⟨hstep_mem i, hnotE₁⟩
        rw [ite_eq_right hpar, ite_eq_left hmem_diff, hlen_one i]
    have hcount_le : (Finset.univ.filter (fun i : Fin C.length ↦ stepEdge i ∈ Eout \ E₁)).card ≤
        b_star := by
      let S_idx : Set (Sym2 V) := stepEdge '' {i : Fin C.length | stepEdge i ∈ Eout \ E₁}
      have hinj : Function.Injective stepEdge := sym2_cycle_step_injective hC
      have hncard_idx : S_idx.ncard =
          (Finset.univ.filter (fun i : Fin C.length ↦ stepEdge i ∈ Eout \ E₁)).card := by
        rw [Set.ncard_image_of_injective _ hinj]
        have hEq : {i : Fin C.length | stepEdge i ∈ Eout \ E₁} =
            (Finset.univ.filter (fun i : Fin C.length ↦ stepEdge i ∈ Eout \ E₁) :
              Set (Fin C.length)) := by ext i; simp
        rw [hEq, Set.ncard_coe_finset]
      have hsub : S_idx ⊆ Eout \ E₁ := by rintro _ ⟨i, hi, rfl⟩; exact hi
      rw [← hncard_idx]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hsum_count :
        (∑ i : Fin C.length, if stepEdge i ∈ Eout \ E₁ then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun i : Fin C.length ↦ stepEdge i ∈ Eout \ E₁)).card : ℝ) := by
      rw [Finset.sum_boole]
    have hcast_le :
        ((Finset.univ.filter (fun i : Fin C.length ↦ stepEdge i ∈ Eout \ E₁)).card : ℝ) ≤
          (b_star : ℝ) := by
      exact_mod_cast hcount_le
    linarith [hsum_le, hsum_count, hcast_le]
  have : NeZero D.outerCycle.length := neZero_length_of_isSimpleCycle D.outer_isOuterCycle.cycle
  have hiso_hex := eight_sqrt_three_mul_area_le D.isSimple_outerCycle hH_reg hnonhex_le
  rw [D.perimeter_outerCycle] at hiso_hex
  have hf3_gt := claim4_faceCount_three_gt D hn hgt
  have hn_ge : (1 / 4 : ℝ) ≤ (Nat.card V : ℝ) := by
    have : (5 : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast (by omega : 5 ≤ Nat.card V)
    linarith
  rw [matchstickPhi_sq_div_six hn_ge] at hf3_gt
  have harea_lb : (Real.sqrt 3 / 4) * (D.faceCount 3 : ℝ) <
      volume.real (cyclePolygon p D.outerCycle).enclosedRegion := by
    have h5 := claim5_two_le_faceExcess D h2 hn hmax hgt hIH
    exact D.sqrt_three_div_four_mul_faceCount_three_lt_area (by omega)
  have harea_mul : 6 * (D.faceCount 3 : ℝ) <
      8 * Real.sqrt 3 * volume.real (cyclePolygon p D.outerCycle).enclosedRegion := by
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlhs : 8 * Real.sqrt 3 * ((Real.sqrt 3 / 4) * (D.faceCount 3 : ℝ)) =
        6 * (D.faceCount 3 : ℝ) := by
      calc
        8 * Real.sqrt 3 * ((Real.sqrt 3 / 4) * (D.faceCount 3 : ℝ))
            = 2 * (Real.sqrt 3 ^ 2) * (D.faceCount 3 : ℝ) := by ring
        _ = 2 * 3 * (D.faceCount 3 : ℝ) := by rw [hsq3]
        _ = 6 * (D.faceCount 3 : ℝ) := by ring
    have hmul := mul_lt_mul_of_pos_left harea_lb (by positivity : 0 < 8 * Real.sqrt 3)
    linarith
  have hiso_bound :
      12 * (Nat.card V : ℝ) + 6 - 6 * Real.sqrt (12 * (Nat.card V : ℝ) - 3) -
          6 * (D.faceExcess : ℝ) ≤
        ((D.outerLength : ℝ) + (2 / Real.sqrt 3 - 1) * (b_star : ℝ)) ^ 2 := by
    linarith
  have hn₁_pos : 1 ≤ Nat.card K₁.verts := by
    have := hK₁.three_le_natCard_verts; omega
  have hn₁_le : Nat.card K₁.verts ≤ Nat.card V := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  exact claim12_excess_lt hn147 hn₁_pos hn₁_le D.three_le_outerLength
    (claim3_outerLength_lt D hgt) hF_ub (Nat.cast_nonneg _) hb_star_lt hiso_bound

end ClaimsElevenTwelve

/-! ### 4. Conclusion, Theorem 2, floor bound, and tightness witnesses -/

section MainTheorem

universe u

private theorem matchstick_edge_bound_strong :
    ∀ (n : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → IsMatchstickGraph G →
      (Nat.card G.edgeSet : ℝ) ≤
        3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn hG
    by_cases hn0 : n = 0
    · subst hn0
      let _ : IsEmpty V := Finite.card_eq_zero_iff.mp hn
      have hE : G.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e _ ↦
        Sym2.ind (fun x _ ↦ isEmptyElim x) e
      rw [hE, show Nat.card (∅ : Set (Sym2 V)) = 0 by simp, Nat.cast_zero, hn, Nat.cast_zero,
        mul_zero, zero_sub, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
      norm_num
    · by_cases hn4 : n ≤ 4
      · let _ : Fintype V := Fintype.ofFinite V
        let _ : Nonempty V := Nat.card_pos_iff.mp (by omega) |>.1
        have h := hG.natCard_edgeSet_le_of_card_le_four (by rwa [← Nat.card_eq_fintype_card, hn])
        rwa [← Nat.card_eq_fintype_card] at h
      · have hn_gt4 : 4 < n := by omega
        by_contra hnot
        push Not at hnot
        classical
        let _ : Finite (SimpleGraph V) := by
          let f : SimpleGraph V → (V → V → Prop) := fun H ↦ H.Adj
          exact Finite.of_injective f fun H₁ H₂ h ↦ SimpleGraph.ext (funext₂ (congrFun₂ h))
        let _ : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
        let S : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ IsMatchstickGraph H
        have hGS : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩
        obtain ⟨Gmax, hGmax_S, hGmax_max⟩ := S.exists_max_image (fun H ↦ H.edgeSet.ncard) ⟨G, hGS⟩
        have hGmax_m : IsMatchstickGraph Gmax := (Finset.mem_filter.mp hGmax_S).2
        have hmax : ∀ H : SimpleGraph V, IsMatchstickGraph H →
            H.edgeSet.ncard ≤ Gmax.edgeSet.ncard := fun H hH ↦
          hGmax_max H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩)
        have hle_max : G.edgeSet.ncard ≤ Gmax.edgeSet.ncard := hmax G hG
        have hgt_max : 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) <
            (Gmax.edgeSet.ncard : ℝ) := by
          have hcast : (Nat.card G.edgeSet : ℝ) ≤ (Gmax.edgeSet.ncard : ℝ) := by
            rw [Nat.card_coe_set_eq]; exact_mod_cast hle_max
          linarith
        have hIH : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
            Nat.card W < Nat.card V → IsMatchstickGraph H →
            (Nat.card H.edgeSet : ℝ) ≤
              3 * (Nat.card W : ℝ) - Real.sqrt (12 * (Nat.card W : ℝ) - 3) :=
          fun {W} _ {H} hlt hH ↦ ih (Nat.card W) (hn ▸ hlt) rfl hH
        obtain ⟨p, hp⟩ := isMatchstickGraph_iff.mp hGmax_m
        have hdeg : ∀ v : V, 3 ≤ (Gmax.neighborSet v).ncard :=
          claim1_min_degree (hn ▸ hn_gt4) hGmax_m hgt_max hIH
        have h2 : Gmax.IsVertexConnected 2 :=
          claim2_isVertexConnected_two (hn ▸ hn_gt4) hp hmax hgt_max hIH
        let D : MatchstickFaceDecomp Gmax p := hp.faceDecomp h2
        have h5 : 2 ≤ D.faceExcess :=
          claim5_two_le_faceExcess D h2 (hn ▸ hn_gt4) hmax hgt_max hIH
        obtain ⟨hn147, _, hF_ub⟩ :=
          claim6_card_ge_147_and_faceExcess_lt D h2 (hn ▸ hn_gt4) hmax hgt_max hIH
        obtain ⟨K₁, hK₁_mem, _, hn₁_gt⟩ :=
          claim9_exists_largest_latticeComponent D h2 (hn ▸ hn_gt4) hmax hgt_max hIH hdeg
        have hK₁ : IsLatticeComponent Gmax p K₁ := mem_latticeComponents_iff.mp hK₁_mem
        have heq1 := claim10_remainder_sqrt_bound D h2 hn147 hF_ub hgt_max hIH hK₁ hn₁_gt
        have hF2_ub := claim12_faceExcess_lt D h2 (hn ▸ hn_gt4) hmax hgt_max hIH hK₁
        have hn₁_le : Nat.card K₁.verts ≤ Nat.card V := by
          rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        exact conclusion_contradiction (by omega) hn₁_le h5 hn₁_gt heq1 hF2_ub

/-- **Theorem 2 (`\label{thm1}`, `main.tex:64–67`) — `IsMatchstickDrawing` form**: any finite
matchstick drawing `(G, p)` in the Euclidean plane satisfies `|E(G)| ≤ 3 |V| - √(12 |V| - 3)`. -/
theorem IsMatchstickDrawing.natCard_edgeSet_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p) :
    (Nat.card G.edgeSet : ℝ) ≤
      3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) :=
  matchstick_edge_bound_strong (Nat.card V) rfl hD.isMatchstickGraph

/-- **Theorem 2 (`\label{thm1}`, `main.tex:64–67`) — `Nat.card` form**: every finite matchstick
graph `G` satisfies `|E(G)| ≤ 3 |V| - √(12 |V| - 3)`. -/
theorem IsMatchstickGraph.natCard_edgeSet_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMatchstickGraph G) :
    (Nat.card G.edgeSet : ℝ) ≤
      3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) :=
  matchstick_edge_bound_strong (Nat.card V) rfl hG

/-- **Theorem 2 (`\label{thm1}`, `main.tex:64–67`) — `edgeFinset` form**: every finite matchstick
graph `G` satisfies
`(G.edgeFinset.card : ℝ) ≤ 3 * (Fintype.card V : ℝ) - √(12 * (Fintype.card V : ℝ) - 3)`. -/
theorem IsMatchstickGraph.card_edgeFinset_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMatchstickGraph G) :
    (G.edgeFinset.card : ℝ) ≤
      3 * (Fintype.card V : ℝ) - Real.sqrt (12 * (Fintype.card V : ℝ) - 3) := by
  have h := hG.natCard_edgeSet_le
  rwa [Nat.card_eq_fintype_card, G.card_edgeSet, Nat.card_eq_fintype_card] at h

/-- **Harborth's Conjecture (`main.tex:42`)**: every finite matchstick graph `G` has at most
`⌊3 * (Fintype.card V : ℝ) - √(12 * (Fintype.card V : ℝ) - 3)⌋₊` edges. -/
theorem IsMatchstickGraph.card_edgeFinset_le_floor {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMatchstickGraph G) :
    G.edgeFinset.card ≤
      ⌊3 * (Fintype.card V : ℝ) - Real.sqrt (12 * (Fintype.card V : ℝ) - 3)⌋₊ := by
  have h := hG.card_edgeFinset_le
  have hnonneg : (0 : ℝ) ≤ 3 * (Fintype.card V : ℝ) - Real.sqrt (12 * (Fintype.card V : ℝ) - 3) :=
    le_trans (Nat.cast_nonneg _) h
  exact (Nat.le_floor_iff hnonneg).mpr h

/-- Non-vacuity and floor tightness at `n = 3`: the equilateral triangle `(⊤ : SimpleGraph (Fin 3))`
is a matchstick graph attaining `|E| = 3 = ⌊3 · 3 - √(12 · 3 - 3)⌋₊`. -/
theorem exists_matchstickGraph_tight_three :
    ∃ G : SimpleGraph (Fin 3), IsMatchstickGraph G ∧
      Nat.card G.edgeSet = 3 ∧
      Nat.card G.edgeSet =
        ⌊3 * (Fintype.card (Fin 3) : ℝ) -
          Real.sqrt (12 * (Fintype.card (Fin 3) : ℝ) - 3)⌋₊ := by
  refine ⟨⊤, isMatchstickGraph_top_fin_three, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    exact card_edgeFinset_top_fin_three_eq_floor.1
  · rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    exact card_edgeFinset_top_fin_three_eq_floor.1.trans
      card_edgeFinset_top_fin_three_eq_floor.2.symm

/-- Non-vacuity and exact real/floor tightness at `n = 7`: the unit regular hexagon wheel `W_6`
(`unitWheelSixGraph`) is a $2$-connected matchstick graph attaining
`|E| = 12 = 3 · 7 - √(12 · 7 - 3) = ⌊3 · 7 - √(12 · 7 - 3)⌋₊`. -/
theorem exists_matchstickGraph_tight_seven :
    ∃ G : SimpleGraph (Fin 7), IsMatchstickGraph G ∧ G.IsVertexConnected 2 ∧
      (Nat.card G.edgeSet : ℝ) =
        3 * (Fintype.card (Fin 7) : ℝ) - Real.sqrt (12 * (Fintype.card (Fin 7) : ℝ) - 3) ∧
      Nat.card G.edgeSet =
        ⌊3 * (Fintype.card (Fin 7) : ℝ) -
          Real.sqrt (12 * (Fintype.card (Fin 7) : ℝ) - 3)⌋₊ := by
  refine ⟨unitWheelSixGraph, isPennyGraph_unitWheelSixGraph.isMatchstickGraph,
    isVertexConnected_two_unitWheelSixGraph, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    exact unitWheelSixGraph_tightness.1
  · rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    have hle := isPennyGraph_unitWheelSixGraph.isMatchstickGraph.card_edgeFinset_le_floor
    have hge : ⌊3 * (Fintype.card (Fin 7) : ℝ) -
        Real.sqrt (12 * (Fintype.card (Fin 7) : ℝ) - 3)⌋₊ ≤
          unitWheelSixGraph.edgeFinset.card := by
      rw [← unitWheelSixGraph_tightness.1]
      exact (Nat.floor_natCast unitWheelSixGraph.edgeFinset.card).le
    exact le_antisymm hle hge

end MainTheorem

end Papers.arxiv_2209_09800
