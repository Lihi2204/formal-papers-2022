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

public import Papers.arxiv_2209_09800.PlaneFaces
public import Papers.arxiv_2209_09800.PlanarGeometry

import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.Path.Arc

/-!
# Outer-Boundary Chord Crosscut Decomposition for `F = 1` Quadrilaterals

Jordan crosscut decomposition along an interior edge of a quadrilateral inner face whose four
vertices all lie on the outer cycle (`main.tex:227–235`), splitting the graph into two vertex
covers `A` and `B` of size at least `3` sharing the chord endpoints while forcing `5 ≤ b`.

## Main declarations

- `Papers.arxiv_2209_09800.exists_chord_split_of_quad_on_outerCycle`

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Claim `\label{Fgeq2}` (`main.tex:227–235`): outer-boundary chord crosscut decomposition
  ($b \ge 5$, $n_1, n_2 \ge 3$, $n_1 + n_2 = n + 2$, $e_1 + e_2 = e + 1$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open EuclideanGeometry Function MeasureTheory Set SimpleGraph Topology
open scoped EuclideanGeometry Real unitInterval

section ChordCrosscut

private lemma val_finRotate_eq_mod {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ k => rw [finRotate_apply, Fin.val_add]; simp

private lemma ncard_cycleEdgeSet_incident_mem {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) {v : V} (hv : v ∈ C) :
    ({e ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ e}).ncard = 2 := by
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

private lemma ncard_cycleEdgeSet_eq_length {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) : (ChenYuPlanar.cycleEdgeSet C).ncard = C.length := by
  let f : Fin C.length → Sym2 V :=
    fun i ↦ s(C[i.1], C[(finRotate C.length i).1]'(finRotate C.length i).2)
  have hinj : Function.Injective f := by
    intro i j heq
    have hn : 3 ≤ C.length := hC.2.1
    have hval := fun x : Fin C.length ↦ val_finRotate_eq_mod hC.length_pos x
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp h1)
    · exfalso
      have hi : i.1 = (j.1 + 1) % C.length :=
        ((List.Nodup.getElem_inj_iff hC.1).mp h1).trans (hval j)
      have hj : (i.1 + 1) % C.length = j.1 :=
        (hval i).symm.trans ((List.Nodup.getElem_inj_iff hC.1).mp h2)
      by_cases hij1 : i.1 + 1 < C.length <;> by_cases hjj1 : j.1 + 1 < C.length
      · rw [Nat.mod_eq_of_lt hij1] at hj; rw [Nat.mod_eq_of_lt hjj1] at hi; omega
      · have hj_eq : j.1 + 1 = C.length := by have := j.2; omega
        rw [Nat.mod_eq_of_lt hij1] at hj; rw [hj_eq, Nat.mod_self] at hi; omega
      · have hi_eq : i.1 + 1 = C.length := by have := i.2; omega
        rw [hi_eq, Nat.mod_self] at hj; rw [Nat.mod_eq_of_lt hjj1] at hi; omega
      · have hj_eq : j.1 + 1 = C.length := by have := j.2; omega
        have hi_eq : i.1 + 1 = C.length := by have := i.2; omega
        rw [hj_eq, Nat.mod_self] at hi; omega
  have hrange : range f = ChenYuPlanar.cycleEdgeSet C := by
    ext e
    refine ⟨fun ⟨i, he⟩ ↦ ⟨i.1, i.2, ?_⟩, fun ⟨k, hk, he⟩ ↦ ⟨⟨k, hk⟩, ?_⟩⟩
    · have hf : f i = s(C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) := by
        dsimp [f]; simp only [val_finRotate_eq_mod hC.length_pos i]
      exact hf ▸ he.symm
    · have hf : f ⟨k, hk⟩ = s(C[k], C[(k + 1) % C.length]'(Nat.mod_lt _ hC.length_pos)) := by
        dsimp [f]; simp only [val_finRotate_eq_mod hC.length_pos ⟨k, hk⟩]
      exact hf.symm ▸ he.symm
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

private lemma ncard_setOf_mem_list {α : Type*} {L : List α} (hnd : L.Nodup) :
    ({x : α | x ∈ L}).ncard = L.length := by
  classical
  have hEq : {x : α | x ∈ L} = (L.toFinset : Set α) := by ext x; simp
  rw [hEq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

private lemma exists_quad_edge_notMem_outerCycle {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (D : MatchstickFaceDecomp G p) (hn : 5 ≤ Nat.card V)
    {Q : List V} (hQ : Q ∈ D.innerFaces) (hQlen : Q.length = 4)
    (hQout : ∀ v ∈ Q, v ∈ D.outerCycle) :
    ∃ p₀ q₀ : V, G.Adj p₀ q₀ ∧ s(p₀, q₀) ∈ ChenYuPlanar.cycleEdgeSet Q ∧
      s(p₀, q₀) ∉ ChenYuPlanar.cycleEdgeSet D.outerCycle := by
  by_contra hall
  push Not at hall
  have hsubE : ChenYuPlanar.cycleEdgeSet Q ⊆ ChenYuPlanar.cycleEdgeSet D.outerCycle := by
    rintro e he
    refine Sym2.ind (fun u v he ↦ ?_) e he
    exact hall u v ((D.inner_isSimpleCycle Q hQ).adj_of_mem_cycleEdgeSet he) he
  have hinc_eq : ∀ x ∈ Q,
      {e ∈ ChenYuPlanar.cycleEdgeSet Q | x ∈ e} =
        {e ∈ ChenYuPlanar.cycleEdgeSet D.outerCycle | x ∈ e} := fun x hxQ ↦ by
    have hxOut := hQout x hxQ
    refine Set.eq_of_subset_of_ncard_le (fun e he ↦ ⟨hsubE he.1, he.2⟩) ?_ (Set.toFinite _)
    rw [ncard_cycleEdgeSet_incident_mem (D.inner_isSimpleCycle Q hQ) hxQ,
      ncard_cycleEdgeSet_incident_mem D.outer_isOuterCycle.cycle hxOut]
  let q₀ := Q[0]'(by omega)
  have hq₀Q : q₀ ∈ Q := List.getElem_mem _
  obtain ⟨r, hr, hq₀_eq⟩ := List.mem_iff_getElem.mp (hQout q₀ hq₀Q)
  let C' := D.outerCycle.rotate r
  have hC'len : C'.length = D.outerCycle.length := List.length_rotate _ _
  have hC'0 : C'[0]'(by rw [hC'len]; have := D.three_le_outerLength; omega) = q₀ := by
    simp only [C', List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hr, hq₀_eq]
  have hC'mem_Q : ∀ k : ℕ, (hk : k < C'.length) → C'[k]'hk ∈ Q := by
    intro k
    induction k with
    | zero => intro _; rw [hC'0]; exact hq₀Q
    | succ m ih =>
      intro hm
      have hm_lt : m < C'.length := by omega
      have hmQ : C'[m]'hm_lt ∈ Q := ih hm_lt
      have heC' : s(C'[m]'hm_lt, C'[m + 1]'hm) ∈ ChenYuPlanar.cycleEdgeSet D.outerCycle := by
        rw [← ChenYuPlanar.cycleEdgeSet_rotate D.outerCycle r]
        have hm_rot : m + 1 < (D.outerCycle.rotate r).length := hm
        exact ⟨m, hm_lt, by simp only [Nat.mod_eq_of_lt hm_rot]; rfl⟩
      have heQ : s(C'[m]'hm_lt, C'[m + 1]'hm) ∈ ChenYuPlanar.cycleEdgeSet Q := by
        have hmem : s(C'[m]'hm_lt, C'[m + 1]'hm) ∈
            {e ∈ ChenYuPlanar.cycleEdgeSet D.outerCycle | C'[m]'hm_lt ∈ e} :=
          ⟨heC', Sym2.mem_mk_left _ _⟩
        rw [← hinc_eq _ hmQ] at hmem
        exact hmem.1
      exact (ChenYuPlanar.mem_of_mem_cycleEdgeSet heQ).2
  have hV_sub : {x : V | x ∈ D.outerCycle} ⊆ {x : V | x ∈ Q} := fun x hx ↦ by
    have hx' : x ∈ C' := List.mem_rotate.mpr hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx'
    exact hC'mem_Q k hk
  have hlen_le : D.outerCycle.length ≤ 4 := by
    rw [← ncard_setOf_mem_list D.outer_isOuterCycle.cycle.1, ← hQlen,
      ← ncard_setOf_mem_list (D.inner_isSimpleCycle Q hQ).1]
    exact Set.ncard_le_ncard hV_sub (Set.toFinite _)
  have hEqE : ChenYuPlanar.cycleEdgeSet Q = ChenYuPlanar.cycleEdgeSet D.outerCycle := by
    refine Set.eq_of_subset_of_ncard_le hsubE ?_ (Set.toFinite _)
    rw [ncard_cycleEdgeSet_eq_length (D.inner_isSimpleCycle Q hQ),
      ncard_cycleEdgeSet_eq_length D.outer_isOuterCycle.cycle, hQlen]
    exact hlen_le
  have hcurve :
      ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
        (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) Q =
      ChenYuPlanar.cycleCurve (planeToComplexL2 ∘ p)
        (fun u v (_ : G.Adj u v) ↦ straightLineArc p u v) D.outerCycle := by
    ext z
    simp only [ChenYuPlanar.mem_cycleCurve_iff, hEqE]
  have henc_eq : (cyclePolygon p D.outerCycle).enclosedRegion =
      (cyclePolygon p Q).enclosedRegion := by
    rw [D.matchstick.enclosedRegion_cyclePolygon D.outer_isOuterCycle.cycle,
      D.matchstick.enclosedRegion_cyclePolygon (D.inner_isSimpleCycle Q hQ), hcurve]
  have hallV : ∀ w : V, w ∈ Q := fun w ↦ by
    have hw_out : p w ∈ (cyclePolygon p D.outerCycle).enclosedRegion := by
      rw [D.matchstick.enclosedRegion_cyclePolygon D.outer_isOuterCycle.cycle, mem_preimage]
      exact D.outer_isOuterCycle.vertex_mem_filledHull w
    rw [henc_eq] at hw_out
    have hw_bdry : p w ∈ (cyclePolygon p Q).boundary ℝ :=
      (Polygon.mem_enclosedRegion_iff.mp hw_out).resolve_left (D.inner_open_vertex_notMem Q hQ w)
    obtain ⟨j, s, hs, hxj⟩ := Polygon.mem_boundary_iff.mp hw_bdry
    have hQcyc := D.inner_isSimpleCycle Q hQ
    have hj_adj : G.Adj Q[j.1] (Q[(finRotate Q.length j).1]'(finRotate Q.length j).2) := by
      simpa only [val_finRotate_eq_mod hQcyc.length_pos j] using hQcyc.2.2 j.1 j.2
    have hseg : p w ∈ segment ℝ (p Q[j.1])
        (p (Q[(finRotate Q.length j).1]'(finRotate Q.length j).2)) := by
      rw [← hxj]; exact ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, by ring, by
        simp [Polygon.edgePath, AffineMap.lineMap_apply_module, cyclePolygon_apply]⟩
    rw [← insert_endpoints_openSegment] at hseg
    rcases hseg with h1 | h2 | hopen
    · rw [D.matchstick.injective h1]; exact List.getElem_mem _
    · rw [D.matchstick.injective h2]; exact List.getElem_mem _
    · exact (D.matchstick.vertex_notMem_openSegment hj_adj w hopen).elim
  have hcard_le : Nat.card V ≤ 4 := by
    rw [← Set.ncard_univ (α := V), ← hQlen,
      ← ncard_setOf_mem_list (D.inner_isSimpleCycle Q hQ).1]
    exact Set.ncard_le_ncard (fun w _ ↦ hallV w) (Set.toFinite _)
  omega

/-- **Chord crosscut decomposition (`main.tex:227–235`)**: if `5 ≤ Nat.card V` and all four
vertices of a quadrilateral inner face `Q` lie on `D.outerCycle`, then `5 ≤ D.outerLength` and
some edge of `Q` acts as an interior crosscut splitting `V` into two vertex covers `A, B` of size
at least `3` meeting at the chord endpoints and splitting the edge count as
`e + 1 = |E(G[A])| + |E(G[B])|`. -/
theorem exists_chord_split_of_quad_on_outerCycle {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (D : MatchstickFaceDecomp G p) (hn : 5 ≤ Nat.card V)
    {Q : List V} (hQ : Q ∈ D.innerFaces) (hQlen : Q.length = 4)
    (hQout : ∀ v ∈ Q, v ∈ D.outerCycle) :
    5 ≤ D.outerLength ∧
      ∃ A B : Set V,
        3 ≤ A.ncard ∧ 3 ≤ B.ncard ∧
        A.ncard + B.ncard = Nat.card V + 2 ∧
        G.edgeSet.ncard + 1 = (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
  classical
  obtain ⟨p₀, q₀, hadj, hsQ, hsOut⟩ := exists_quad_edge_notMem_outerCycle D hn hQ hQlen hQout
  have hp₀Q : p₀ ∈ Q := (ChenYuPlanar.mem_of_mem_cycleEdgeSet hsQ).1
  have hq₀Q : q₀ ∈ Q := (ChenYuPlanar.mem_of_mem_cycleEdgeSet hsQ).2
  have hp₀Out : p₀ ∈ D.outerCycle := hQout p₀ hp₀Q
  have hq₀Out : q₀ ∈ D.outerCycle := hQout q₀ hq₀Q
  have hpq : p₀ ≠ q₀ := hadj.ne
  have hQcyc := D.inner_isSimpleCycle Q hQ
  obtain ⟨k₀, hk₀, hsk₀⟩ := hsQ
  let Q' := Q.rotate k₀
  have hQ'len : Q'.length = 4 := by rw [List.length_rotate, hQlen]
  have h0 : 0 < Q'.length := by omega
  have h1 : 1 < Q'.length := by omega
  have h2 : 2 < Q'.length := by omega
  have h3 : 3 < Q'.length := by omega
  have hQ'cyc : ChenYuPlanar.IsSimpleCycle G Q' := hQcyc.rotate k₀
  have hQ'01 : s(p₀, q₀) = s(Q'[0]'h0, Q'[1]'h1) := by
    have h0eq : Q'[0]'h0 = Q[k₀]'hk₀ := by
      simp [Q', List.getElem_rotate, Nat.mod_eq_of_lt hk₀]
    have h1eq : Q'[1]'h1 = Q[(k₀ + 1) % Q.length]'(Nat.mod_lt _ (by omega)) := by
      simp only [Q', List.getElem_rotate]
      congr 1; rw [Nat.add_comm 1 k₀]
    rw [h0eq, h1eq]; exact hsk₀
  let r := Q'[2]'h2
  let s := Q'[3]'h3
  have hr_Q : r ∈ Q := List.mem_rotate.mp (List.getElem_mem _)
  have hs_Q : s ∈ Q := List.mem_rotate.mp (List.getElem_mem _)
  have hr_Out : r ∈ D.outerCycle := hQout r hr_Q
  have hs_Out : s ∈ D.outerCycle := hQout s hs_Q
  have hrs_adj : G.Adj r s := by
    simpa [r, s, hQ'len] using hQ'cyc.2.2 2 (by omega)
  have hrs_ne : r ≠ s := hrs_adj.ne
  have hr_not : r ≠ p₀ ∧ r ≠ q₀ := by
    have hidx : ∀ {a b : ℕ} (ha : a < Q'.length) (hb : b < Q'.length),
        Q'[a]'ha = Q'[b]'hb → a = b := fun _ _ h ↦ (List.Nodup.getElem_inj_iff hQ'cyc.1).mp h
    rcases Sym2.eq_iff.mp hQ'01 with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact ⟨fun h ↦ by have := hidx h2 h0 (h.trans hp); omega,
        fun h ↦ by have := hidx h2 h1 (h.trans hq); omega⟩
    · exact ⟨fun h ↦ by have := hidx h2 h1 (h.trans hp); omega,
        fun h ↦ by have := hidx h2 h0 (h.trans hq); omega⟩
  have hs_not : s ≠ p₀ ∧ s ≠ q₀ := by
    have hidx : ∀ {a b : ℕ} (ha : a < Q'.length) (hb : b < Q'.length),
        Q'[a]'ha = Q'[b]'hb → a = b := fun _ _ h ↦ (List.Nodup.getElem_inj_iff hQ'cyc.1).mp h
    rcases Sym2.eq_iff.mp hQ'01 with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact ⟨fun h ↦ by have := hidx h3 h0 (h.trans hp); omega,
        fun h ↦ by have := hidx h3 h1 (h.trans hq); omega⟩
    · exact ⟨fun h ↦ by have := hidx h3 h1 (h.trans hp); omega,
        fun h ↦ by have := hidx h3 h0 (h.trans hq); omega⟩
  let ν : V → ℂ := planeToComplexL2 ∘ p
  let γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v) := fun u v _ ↦ straightLineArc p u v
  have hPl := D.matchstick.isPlanarDrawing
  have hOut := D.outer_isOuterCycle
  obtain ⟨P₁, P₂, hP₁, hP₂, hV₁₂, hcovV, hcovE, hE₁₂⟩ :=
    hOut.cycle.split_at hp₀Out hq₀Out hpq
  let Q_ch : G.Walk p₀ q₀ := Walk.cons hadj .nil
  have hQ_ch_path : Q_ch.IsPath := by rw [Walk.isPath_def]; simp [Q_ch, hpq]
  have hV₁Q : ∀ x ∈ P₁.support, x ∈ Q_ch.support → x = p₀ ∨ x = q₀ := fun x _ hxQ ↦ by
    simpa [Q_ch] using hxQ
  have hVQ₂ : ∀ x ∈ Q_ch.support, x ∈ P₂.support → x = p₀ ∨ x = q₀ := fun x hxQ _ ↦ by
    simpa [Q_ch] using hxQ
  have hE₁Q : ∀ e ∈ P₁.edges, e ∉ Q_ch.edges := fun e he1 heQ ↦ by
    simp only [Q_ch, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false] at heQ
    subst heQ; exact hsOut ((hcovE _).mpr (.inl he1))
  have hEQ₂ : ∀ e ∈ Q_ch.edges, e ∉ P₂.edges := fun e heQ he2 ↦ by
    simp only [Q_ch, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false] at heQ
    subst heQ; exact hsOut ((hcovE _).mpr (.inr he2))
  let α₁ := walkPath γ P₁
  let γ_arc := walkPath γ Q_ch
  let α₂ := walkPath γ P₂
  have htriad : TauCeti.IsThetaTriad α₁ γ_arc α₂ :=
    ChenYuPlanar.IsPlanarDrawing.isThetaTriad_of_paths
      hPl hpq hP₁ hQ_ch_path hP₂ hV₁Q hVQ₂ hV₁₂ hE₁Q hEQ₂ hE₁₂
  have hC_eq : ChenYuPlanar.cycleCurve ν γ D.outerCycle = range α₁ ∪ range α₂ :=
    ChenYuPlanar.cycleCurve_eq_range_union hPl hpq hcovE
  have hcross : γ_arc '' Ioo (0 : unitInterval) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [← hC_eq, ← TauCeti.jordanInside_def]
    simpa only [γ_arc, Q_ch, walkPath_cons_nil] using
      hOut.edge_image_Ioo_subset_jordanInside hadj hsOut
  let C₁ := range α₁ ∪ range γ_arc
  let C₂ := range α₂ ∪ range γ_arc
  let A : Set V := {x : V | ν x ∈ TauCeti.filledHull C₁}
  let B : Set V := {x : V | ν x ∈ TauCeti.filledHull C₂}
  have hfh_eq := htriad.filledHull_eq_union_of_crosscut hcross
  have hdisj_in := htriad.disjoint_inside_of_crosscut hcross
  have hsdiff_eq := htriad.inside_sdiff_range_eq_union_of_crosscut hcross
  have hAB_univ : A ∪ B = Set.univ := by
    ext x; simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    have hx := hOut.vertex_mem_filledHull x
    rw [hC_eq, hfh_eq] at hx
    exact hx
  have hAB_inter : A ∩ B = {p₀, q₀} := by
    ext x; simp only [A, B, mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx₁, hx₂⟩
      by_cases h1 : ν x ∈ C₁
      · by_cases h2 : ν x ∈ C₂
        · rcases h1 with hα₁ | hγ
          · rcases h2 with hα₂ | hγ
            · have hinter : ν x ∈ range α₁ ∩ range α₂ := ⟨hα₁, hα₂⟩
              rw [(TauCeti.isThetaTriad_iff.mp htriad).2.2.2.2.2] at hinter
              rcases hinter with hEq | hEq
              · exact .inl (hPl.injective_vertex hEq)
              · exact .inr (hPl.injective_vertex hEq)
            · have hnot : ν x ∉ γ_arc '' Ioo (0 : unitInterval) 1 := by
                simpa only [γ_arc, Q_ch, walkPath_cons_nil] using
                  hPl.vertex_notMem_image_Ioo hadj x
              rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
                (TauCeti.isThetaTriad_iff.mp htriad).2.1] at hnot
              by_contra hnot_pq
              exact hnot ⟨hγ, fun hm ↦ hm.elim (fun h ↦ hnot_pq (.inl (hPl.injective_vertex h)))
                (fun h ↦ hnot_pq (.inr (hPl.injective_vertex h)))⟩
          · have hnot : ν x ∉ γ_arc '' Ioo (0 : unitInterval) 1 := by
              simpa only [γ_arc, Q_ch, walkPath_cons_nil] using
                hPl.vertex_notMem_image_Ioo hadj x
            rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
              (TauCeti.isThetaTriad_iff.mp htriad).2.1] at hnot
            by_contra hnot_pq
            exact hnot ⟨hγ, fun hm ↦ hm.elim (fun h ↦ hnot_pq (.inl (hPl.injective_vertex h)))
              (fun h ↦ hnot_pq (.inr (hPl.injective_vertex h)))⟩
        · have hmem2 : ν x ∈ (TauCeti.filledHull (range α₁ ∪ range α₂) \
              (range α₁ ∪ range α₂)) \ range γ_arc := by
            rw [hsdiff_eq]; exact .inr ⟨hx₂, h2⟩
          exact (hmem2.1.2 (h1.elim Or.inl fun hγ ↦ (hmem2.2 hγ).elim)).elim
      · by_cases h2 : ν x ∈ C₂
        · have hmem1 : ν x ∈ (TauCeti.filledHull (range α₁ ∪ range α₂) \
              (range α₁ ∪ range α₂)) \ range γ_arc := by
            rw [hsdiff_eq]; exact .inl ⟨hx₁, h1⟩
          exact (hmem1.1.2 (h2.elim Or.inr fun hγ ↦ (hmem1.2 hγ).elim)).elim
        · exact (Set.disjoint_left.mp hdisj_in ⟨hx₁, h1⟩ ⟨hx₂, h2⟩).elim
    · rintro (rfl | rfl)
      · exact ⟨TauCeti.subset_filledHull (Or.inl α₁.source_mem_range),
          TauCeti.subset_filledHull (Or.inl α₂.source_mem_range)⟩
      · exact ⟨TauCeti.subset_filledHull (Or.inl α₁.target_mem_range),
          TauCeti.subset_filledHull (Or.inl α₂.target_mem_range)⟩
  have hcard_sum : A.ncard + B.ncard = Nat.card V + 2 := by
    have h := Set.ncard_union_add_ncard_inter A B
    rw [hAB_univ, hAB_inter, Set.ncard_univ, Set.ncard_pair hpq, eq_comm] at h
    exact h
  have hP₁_len : 2 ≤ P₁.length := by
    by_contra hlt
    cases P₁ with
    | nil => exact hpq rfl
    | cons _ q =>
      cases q with
      | nil => exact hsOut ((hcovE _).mpr (.inl (by simp)))
      | cons _ _ => simp at hlt
  have hP₂_len : 2 ≤ P₂.length := by
    by_contra hlt
    cases P₂ with
    | nil => exact hpq rfl
    | cons _ q =>
      cases q with
      | nil => exact hsOut ((hcovE _).mpr (.inr (by simp)))
      | cons _ _ => simp at hlt
  have hP₁_subA : {x : V | x ∈ P₁.support} ⊆ A := fun x hx ↦
    TauCeti.subset_filledHull (Or.inl (ChenYuPlanar.vertex_mem_range_walkPath hPl P₁ hx))
  have hP₂_subB : {x : V | x ∈ P₂.support} ⊆ B := fun x hx ↦
    TauCeti.subset_filledHull (Or.inl (ChenYuPlanar.vertex_mem_range_walkPath hPl P₂ hx))
  have hA_card : 3 ≤ A.ncard := by
    have h1 : 3 ≤ ({x : V | x ∈ P₁.support}).ncard := by
      rw [ncard_setOf_mem_list hP₁.support_nodup, Walk.length_support]; omega
    exact h1.trans (Set.ncard_le_ncard hP₁_subA (Set.toFinite _))
  have hB_card : 3 ≤ B.ncard := by
    have h1 : 3 ≤ ({x : V | x ∈ P₂.support}).ncard := by
      rw [ncard_setOf_mem_list hP₂.support_nodup, Walk.length_support]; omega
    exact h1.trans (Set.ncard_le_ncard hP₂_subB (Set.toFinite _))
  have hmem_cl_Ioo : ∀ {x y : ℂ} (α : _root_.Path x y),
      x ∈ closure (α '' Ioo (0 : unitInterval) 1) ∧ y ∈ closure (α '' Ioo (0 : unitInterval) 1) :=
    fun α ↦ by
      refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
      · obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (α.continuous.continuousAt (x := 0)) ε hε
        let t₀ : unitInterval := ⟨min (δ / 2) (1 / 2),
          ⟨le_min (half_pos hδ).le (by norm_num), (min_le_right _ _).trans (by norm_num)⟩⟩
        refine ⟨α t₀, ⟨t₀, ⟨Subtype.mk_lt_mk.mpr (lt_min (half_pos hδ) (by norm_num)),
          Subtype.mk_lt_mk.mpr ((min_le_right _ _).trans_lt (by norm_num))⟩, rfl⟩, ?_⟩
        rw [_root_.dist_comm]; simpa [α.source] using hb (show dist t₀ 0 < δ by
          change |(t₀ : ℝ) - 0| < δ; rw [sub_zero, abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ))
      · obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (α.continuous.continuousAt (x := 1)) ε hε
        let r₀ : ℝ := min (δ / 2) (1 / 2)
        have hr₀ : 0 < r₀ := lt_min (half_pos hδ) (by norm_num)
        have hr₁ : r₀ ≤ 1 / 2 := min_le_right _ _
        let t₁ : unitInterval := ⟨1 - r₀, ⟨by linarith, by linarith⟩⟩
        refine ⟨α t₁, ⟨t₁, ⟨Subtype.mk_lt_mk.mpr (by linarith),
          Subtype.mk_lt_mk.mpr (by linarith)⟩, rfl⟩, ?_⟩
        rw [_root_.dist_comm]; simpa [α.target] using hb (show dist t₁ 1 < δ by
          change |(1 - r₀) - 1| < δ; rw [show 1 - r₀ - 1 = -r₀ by ring, abs_neg, abs_of_pos hr₀]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  let E_A : Set (Sym2 V) := Sym2.map (Subtype.val : A → V) '' (G.induce A).edgeSet
  let E_B : Set (Sym2 V) := Sym2.map (Subtype.val : B → V) '' (G.induce B).edgeSet
  have himg_ind : ∀ S : Set V,
      Sym2.map (Subtype.val : S → V) '' (G.induce S).edgeSet =
        {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S} := fun S ↦ by
    ext e; refine ⟨?_, ?_⟩
    · rintro ⟨e', he', rfl⟩
      refine Sym2.ind (fun x y he' ↦ ?_) e' he'
      simp only [Sym2.map_mk, mem_edgeSet, comap_adj, Function.Embedding.coe_subtype] at he' ⊢
      exact ⟨he', fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ x.2) (· ▸ y.2)⟩
    · rintro ⟨heG, hmem⟩
      refine Sym2.ind (fun x y heG hmem ↦ ?_) e heG hmem
      exact ⟨s(⟨x, hmem x (Sym2.mem_mk_left x y)⟩, ⟨y, hmem y (Sym2.mem_mk_right x y)⟩),
        heG, rfl⟩
  have hEA : E_A = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ A} := himg_ind A
  have hEB : E_B = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ B} := himg_ind B
  have hE_union : E_A ∪ E_B = G.edgeSet := by
    rw [hEA, hEB]; ext e
    refine Sym2.ind (fun u w ↦ ?_) e
    simp only [mem_union, mem_ofPred_eq, mem_edgeSet]
    refine ⟨fun h ↦ h.elim And.left And.left, fun huv ↦ ?_⟩
    by_cases he_pq : s(u, w) = s(p₀, q₀)
    · refine .inl ⟨huv, fun z hz ↦ ?_⟩
      have hzp : z ∈ s(p₀, q₀) := he_pq ▸ hz
      rcases Sym2.mem_iff.mp hzp with hz0 | hz0
      · have hm : z ∈ A ∩ B := by rw [hAB_inter, hz0]; simp
        exact hm.1
      · have hm : z ∈ A ∩ B := by rw [hAB_inter, hz0]; simp
        exact hm.1
    · by_cases he_out : s(u, w) ∈ ChenYuPlanar.cycleEdgeSet D.outerCycle
      · rcases (hcovE _).mp he_out with he1 | he2
        · refine .inl ⟨huv, fun z hz ↦ hP₁_subA ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact P₁.fst_mem_support_of_mem_edges he1
          · exact P₁.snd_mem_support_of_mem_edges he1
        · refine .inr ⟨huv, fun z hz ↦ hP₂_subB ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact P₂.fst_mem_support_of_mem_edges he2
          · exact P₂.snd_mem_support_of_mem_edges he2
      · let U_e : Set ℂ := γ huv '' Ioo (0 : unitInterval) 1
        have hUe_conn : IsPreconnected U_e :=
          (isConnected_Ioo (by norm_num : (0 : unitInterval) < 1)).isPreconnected.image _
            (γ huv).continuous.continuousOn
        have hUe_disj_γ : Disjoint U_e (range γ_arc) := by
          refine Set.disjoint_left.mpr fun z hzU hzγ ↦ ?_
          have hγ_sub : range γ_arc =
              γ_arc '' Ioo (0 : unitInterval) 1 ∪ {ν p₀, ν q₀} := by
            rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
                (TauCeti.isThetaTriad_iff.mp htriad).2.1, sdiff_union_self,
              union_eq_left.mpr]
            rintro _ (rfl | rfl) <;> [exact γ_arc.source_mem_range; exact γ_arc.target_mem_range]
          rw [hγ_sub] at hzγ
          rcases hzγ with hioo | (rfl | rfl)
          · have hdj : Disjoint (γ huv '' Ioo 0 1) (γ hadj '' Ioo 0 1) :=
              hPl.disjoint_image_Ioo huv hadj he_pq
            exact Set.disjoint_left.mp hdj hzU (by simpa [γ_arc, Q_ch] using hioo)
          · exact hPl.vertex_notMem_image_Ioo huv p₀ hzU
          · exact hPl.vertex_notMem_image_Ioo huv q₀ hzU
        have hUe_sub : U_e ⊆
            (TauCeti.filledHull C₁ \ C₁) ∪ (TauCeti.filledHull C₂ \ C₂) := by
          rw [← hsdiff_eq, ← hC_eq, ← TauCeti.jordanInside_def]
          intro z hz
          exact ⟨hOut.edge_image_Ioo_subset_jordanInside huv he_out hz,
            fun hzγ ↦ Set.disjoint_left.mp hUe_disj_γ hz hzγ⟩
        have hJC₁ := htriad.isJordanCurve_union_left
        have hJC₂ := htriad.symm₂₃.isJordanCurve_union_mid
        rcases hUe_conn.subset_or_subset hJC₁.isClosed.isOpen_filledHull_sdiff
            hJC₂.isClosed.isOpen_filledHull_sdiff hdisj_in hUe_sub with h1 | h2
        · have hcl : closure U_e ⊆ TauCeti.filledHull C₁ :=
            closure_minimal (h1.trans (fun _ h ↦ h.1)) hJC₁.isClosed.isClosed_filledHull
          obtain ⟨hu_cl, hw_cl⟩ := hmem_cl_Ioo (γ huv)
          exact .inl ⟨huv, fun z hz ↦ (Sym2.mem_iff.mp hz).elim
            (fun h ↦ h ▸ hcl hu_cl) (fun h ↦ h ▸ hcl hw_cl)⟩
        · have hcl : closure U_e ⊆ TauCeti.filledHull C₂ :=
            closure_minimal (h2.trans (fun _ h ↦ h.1)) hJC₂.isClosed.isClosed_filledHull
          obtain ⟨hu_cl, hw_cl⟩ := hmem_cl_Ioo (γ huv)
          exact .inr ⟨huv, fun z hz ↦ (Sym2.mem_iff.mp hz).elim
            (fun h ↦ h ▸ hcl hu_cl) (fun h ↦ h ▸ hcl hw_cl)⟩
  have hE_inter : E_A ∩ E_B = {s(p₀, q₀)} := by
    rw [hEA, hEB]; ext e
    refine Sym2.ind (fun u w ↦ ?_) e
    simp only [mem_inter_iff, mem_ofPred_eq, mem_edgeSet, mem_singleton_iff]
    constructor
    · rintro ⟨⟨huv, hA⟩, ⟨_, hB⟩⟩
      have hu : u ∈ A ∩ B := ⟨hA u (Sym2.mem_mk_left u w), hB u (Sym2.mem_mk_left u w)⟩
      have hw : w ∈ A ∩ B := ⟨hA w (Sym2.mem_mk_right u w), hB w (Sym2.mem_mk_right u w)⟩
      rw [hAB_inter] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact (huv.ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (huv.ne rfl).elim
    · rintro heq
      have hsub : ∀ z ∈ s(u, w), z ∈ A ∩ B := fun z hz ↦ by
        rw [hAB_inter]; exact Sym2.mem_iff.mp (heq ▸ hz)
      have hadj' : G.Adj u w := by
        have h : s(u, w) ∈ G.edgeSet := heq ▸ G.mem_edgeSet.mpr hadj
        simpa using h
      exact ⟨⟨hadj', fun z hz ↦ (hsub z hz).1⟩, ⟨hadj', fun z hz ↦ (hsub z hz).2⟩⟩
  have hE_card : G.edgeSet.ncard + 1 =
      (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
    have hinj_A : Function.Injective (Sym2.map (Subtype.val : A → V)) :=
      Sym2.map.injective Subtype.val_injective
    have hinj_B : Function.Injective (Sym2.map (Subtype.val : B → V)) :=
      Sym2.map.injective Subtype.val_injective
    have h := Set.ncard_union_add_ncard_inter E_A E_B
    rw [hE_union, hE_inter, Set.ncard_singleton,
      Set.ncard_image_of_injective _ hinj_A, Set.ncard_image_of_injective _ hinj_B] at h
    omega
  have hb5 : 5 ≤ D.outerLength := by
    let I₁ : Set V := {x : V | x ∈ P₁.support} \ {p₀, q₀}
    let I₂ : Set V := {x : V | x ∈ P₂.support} \ {p₀, q₀}
    have hI₁_card : 1 ≤ I₁.ncard := by
      have hsub : ({p₀, q₀} : Set V) ⊆ {x | x ∈ P₁.support} := by
        rintro x (rfl | rfl) <;> [exact P₁.start_mem_support; exact P₁.end_mem_support]
      have hsp := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
      rw [Set.ncard_pair hpq, ncard_setOf_mem_list hP₁.support_nodup, Walk.length_support] at hsp
      dsimp only [I₁]; omega
    have hI₂_card : 1 ≤ I₂.ncard := by
      have hsub : ({p₀, q₀} : Set V) ⊆ {x | x ∈ P₂.support} := by
        rintro x (rfl | rfl) <;> [exact P₂.start_mem_support; exact P₂.end_mem_support]
      have hsp := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
      rw [Set.ncard_pair hpq, ncard_setOf_mem_list hP₂.support_nodup, Walk.length_support] at hsp
      dsimp only [I₂]; omega
    have hrs_mem : s(r, s) ∈ E_A ∪ E_B := hE_union ▸ G.mem_edgeSet.mpr hrs_adj
    have htwo_I : 2 ≤ I₁.ncard ∨ 2 ≤ I₂.ncard := by
      rcases hrs_mem with hrsA | hrsB
      · rw [hEA] at hrsA
        have hrA : r ∈ A := hrsA.2 r (Sym2.mem_mk_left r s)
        have hsA : s ∈ A := hrsA.2 s (Sym2.mem_mk_right r s)
        have hr_notB : r ∉ B := fun hrB ↦ by
          have hmem : r ∈ ({p₀, q₀} : Set V) := hAB_inter ▸ (⟨hrA, hrB⟩ : r ∈ A ∩ B)
          exact hmem.elim hr_not.1 hr_not.2
        have hs_notB : s ∉ B := fun hsB ↦ by
          have hmem : s ∈ ({p₀, q₀} : Set V) := hAB_inter ▸ (⟨hsA, hsB⟩ : s ∈ A ∩ B)
          exact hmem.elim hs_not.1 hs_not.2
        have hr₁ : r ∈ I₁ :=
          ⟨((hcovV r).mp hr_Out).resolve_right fun hr2 ↦ hr_notB (hP₂_subB hr2),
            fun h ↦ h.elim hr_not.1 hr_not.2⟩
        have hs₁ : s ∈ I₁ :=
          ⟨((hcovV s).mp hs_Out).resolve_right fun hs2 ↦ hs_notB (hP₂_subB hs2),
            fun h ↦ h.elim hs_not.1 hs_not.2⟩
        have hsub : ({r, s} : Set V) ⊆ I₁ := by rintro x (rfl | rfl) <;> assumption
        left; rw [← Set.ncard_pair hrs_ne]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
      · rw [hEB] at hrsB
        have hrB : r ∈ B := hrsB.2 r (Sym2.mem_mk_left r s)
        have hsB : s ∈ B := hrsB.2 s (Sym2.mem_mk_right r s)
        have hr_notA : r ∉ A := fun hrA ↦ by
          have hmem : r ∈ ({p₀, q₀} : Set V) := hAB_inter ▸ (⟨hrA, hrB⟩ : r ∈ A ∩ B)
          exact hmem.elim hr_not.1 hr_not.2
        have hs_notA : s ∉ A := fun hsA ↦ by
          have hmem : s ∈ ({p₀, q₀} : Set V) := hAB_inter ▸ (⟨hsA, hsB⟩ : s ∈ A ∩ B)
          exact hmem.elim hs_not.1 hs_not.2
        have hr₂ : r ∈ I₂ :=
          ⟨((hcovV r).mp hr_Out).resolve_left fun hr1 ↦ hr_notA (hP₁_subA hr1),
            fun h ↦ h.elim hr_not.1 hr_not.2⟩
        have hs₂ : s ∈ I₂ :=
          ⟨((hcovV s).mp hs_Out).resolve_left fun hs1 ↦ hs_notA (hP₁_subA hs1),
            fun h ↦ h.elim hs_not.1 hs_not.2⟩
        have hsub : ({r, s} : Set V) ⊆ I₂ := by rintro x (rfl | rfl) <;> assumption
        right; rw [← Set.ncard_pair hrs_ne]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hdisj₁₂ : Disjoint I₁ I₂ := Set.disjoint_left.mpr fun x ⟨hx1, hnot⟩ ⟨hx2, _⟩ ↦
      hnot (hV₁₂ x hx1 hx2)
    have hdisj_pq : Disjoint (I₁ ∪ I₂) {p₀, q₀} :=
      Set.disjoint_left.mpr fun x hx ↦ hx.elim (fun h ↦ h.2) (fun h ↦ h.2)
    have hcov_out : {x : V | x ∈ D.outerCycle} = I₁ ∪ I₂ ∪ {p₀, q₀} := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff,
        I₁, I₂]
      constructor
      · intro hx
        by_cases hpq' : x = p₀ ∨ x = q₀
        · exact .inr hpq'
        · exact .inl (((hcovV x).mp hx).imp (fun h ↦ ⟨h, hpq'⟩) (fun h ↦ ⟨h, hpq'⟩))
      · rintro ((⟨hx1, _⟩ | ⟨hx2, _⟩) | (rfl | rfl))
        · exact (hcovV x).mpr (.inl hx1)
        · exact (hcovV x).mpr (.inr hx2)
        · exact hp₀Out
        · exact hq₀Out
    rw [MatchstickFaceDecomp.outerLength_def, ← ncard_setOf_mem_list D.outer_isOuterCycle.cycle.1,
      hcov_out, Set.ncard_union_eq hdisj_pq, Set.ncard_union_eq hdisj₁₂, Set.ncard_pair hpq]
    omega
  exact ⟨hb5, A, B, hA_card, hB_card, hcard_sum, hE_card⟩

end ChordCrosscut

end Papers.arxiv_2209_09800
