module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Novi H. Bong, Joshua Carlson, Bryan Curtis,
Ruth Haas, and Leslie Hogben, "Isomorphisms and properties of TAR reconfiguration graphs for
zero forcing and other X-set parameters", arXiv:2205.09668 (v1),
https://arxiv.org/abs/2205.09668v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2205_09668.UniversalTar
public import Papers.arxiv_2205_09668.Families

/-!
# Poset Intervals and Induced Hypercubes in TAR Graphs (`arXiv:2205.09668`, Section 2.1)

This module formalizes the poset-interval and induced-hypercube foundations of Section 2.1
(Lemma 2.1, Remark 2.2, and Lemma 2.3) of Bong, Carlson, Curtis, Haas, and Hogben,
*Isomorphisms and properties of TAR reconfiguration graphs for zero forcing and other $X$-set
parameters* (`arXiv:2205.09668v1`):

- Closure of $X$-sets under union (`XSetParam.isXSet_union`) and shortest-path distance
  $\mathrm{dist}(S, S') = |S' \setminus S|$ on comparable $X$-sets
  (`XSetParam.dist_xtar_of_subset`).
- Isomorphism between intervals $[S_0, T_0]$ in the power-set Hasse diagram or in
  $\mathscr{X}^{\mathrm{TAR}}(G)$ and the hypercube graph $Q_{|T_0 \setminus S_0|}$
  (`hasseInduceIccIsoHypercubeGraph`, `XSetParam.xtarInduceIccIsoHypercubeGraph`).
- **Remark 2.2** (`interval_of_hasse_induce_iso_hypercubeGraph`) and **Lemma 2.1**
  (`XSetParam.interval_of_xtar_induce_iso_hypercubeGraph`): every induced hypercube $Q_t$ in the
  power-set Hasse diagram or in $\mathscr{X}^{\mathrm{TAR}}(G)$ is an interval $[S_0, T_0]$ of
  length $|T_0 \setminus S_0| = t$.
- **Lemma 2.3** (`XSetParam.subset_image_univ_of_isMinimalXSet`): for any TAR isomorphism
  $\varphi : \mathscr{X}^{\mathrm{TAR}}(G) \simeq_g \mathscr{X}^{\mathrm{TAR}}(G')$, every minimal
  $X$-set of $G'$ is contained in $\varphi(V(G))$.

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09668

open SimpleGraph

universe u

/-! ### Poset Intervals, Induced Hypercubes, and Lemma 2.1 / Remark 2.2 / Lemma 2.3 -/

section PosetIntervals

private def walkOfAdjSeq {α : Type*} {H : SimpleGraph α} :
    ∀ (m : ℕ) (x : ℕ → α), (∀ k < m, H.Adj (x k) (x (k + 1))) → H.Walk (x 0) (x m)
  | 0, _, _ => .nil
  | m + 1, x, h =>
    .cons (h 0 (Nat.zero_lt_succ m))
      (walkOfAdjSeq m (fun i ↦ x (i + 1)) fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk))

private lemma length_walkOfAdjSeq {α : Type*} {H : SimpleGraph α} :
    ∀ (m : ℕ) (x : ℕ → α) (h : ∀ k < m, H.Adj (x k) (x (k + 1))),
      (walkOfAdjSeq m x h).length = m
  | 0, _, _ => rfl
  | m + 1, x, h =>
    congrArg (· + 1)
      (length_walkOfAdjSeq m (fun i ↦ x (i + 1)) fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk))

private lemma connected_of_iso_hypercubeGraph {α : Type*} {H : SimpleGraph α} {t : ℕ}
    (e : H ≃g hypercubeGraph t) : H.Connected := by
  have : Nonempty α := ⟨e.symm (fun _ ↦ false)⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := connected_hypercubeGraph t (e u) (e v)
  exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩

private lemma hasse_set_adj_iff_insert {V : Type*} {A B : Set V} :
    (SimpleGraph.hasse (Set V)).Adj A B ↔
      (∃ x ∉ A, B = insert x A) ∨ (∃ x ∉ B, A = insert x B) := by
  rw [hasse_adj, Set.covBy_iff_exists_insert, Set.covBy_iff_exists_insert]
  simp only [eq_comm (a := insert _ _)]

private lemma hasse_induce_adj_iff_insert {V : Type*} {U : Set (Set V)} {u v : U} :
    ((SimpleGraph.hasse (Set V)).induce U).Adj u v ↔
      (∃ x ∉ u.1, v.1 = insert x u.1) ∨ (∃ x ∉ v.1, u.1 = insert x v.1) :=
  hasse_set_adj_iff_insert

private lemma hasse_set_adj_iff_symmDiff_encard {V : Type*} {A B : Set V} :
    (SimpleGraph.hasse (Set V)).Adj A B ↔ (symmDiff A B).encard = 1 := by
  rw [hasse_set_adj_iff_insert, Set.encard_eq_one]
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · rintro (⟨x, hxA, rfl⟩ | ⟨x, hxB, rfl⟩)
    · refine ⟨x, Set.ext fun z ↦ ?_⟩
      by_cases hzx : z = x <;> simp_all [Set.mem_symmDiff]
    · refine ⟨x, Set.ext fun z ↦ ?_⟩
      by_cases hzx : z = x <;> simp_all [Set.mem_symmDiff]
  · have hmem : x ∈ symmDiff A B := hx ▸ Set.mem_singleton x
    rcases Set.mem_symmDiff.mp hmem with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
    · refine Or.inr ⟨x, hxB, Set.ext fun z ↦ ?_⟩
      by_cases hzx : z = x
      · subst hzx; simp [hxA]
      · have hnot := Set.mem_symmDiff.not.mp (show z ∉ symmDiff A B by rw [hx]; exact hzx)
        by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;> simp_all
    · refine Or.inl ⟨x, hxA, Set.ext fun z ↦ ?_⟩
      by_cases hzx : z = x
      · subst hzx; simp [hxB]
      · have hnot := Set.mem_symmDiff.not.mp (show z ∉ symmDiff A B by rw [hx]; exact hzx)
        by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;> simp_all

private lemma ncard_symmDiff_le_walk_hasse_induce {V : Type*} [Finite V] {U : Set (Set V)} :
    ∀ {u v : U} (w : ((SimpleGraph.hasse (Set V)).induce U).Walk u v),
      (symmDiff u.1 v.1).ncard ≤ w.length
  | _, _, .nil => by simp
  | a, c, .cons (v := b) hadj w' => by
    have h1 : (symmDiff a.1 b.1).ncard = 1 :=
      Set.ncard_eq_one.mpr (Set.encard_eq_one.mp (hasse_set_adj_iff_symmDiff_encard.mp hadj))
    have hsub : symmDiff a.1 c.1 ⊆ symmDiff a.1 b.1 ∪ symmDiff b.1 c.1 :=
      symmDiff_triangle a.1 b.1 c.1
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_union_le (symmDiff a.1 b.1) (symmDiff b.1 c.1))
    have ih := ncard_symmDiff_le_walk_hasse_induce w'
    simp only [Walk.length_cons]
    omega

/-- Isomorphism between the interval `Set.Icc S₀ T₀` in `SimpleGraph.hasse (Set V)` and the
hypercube `hypercubeGraph (T₀ \ S₀).ncard` for `S₀ ⊆ T₀` on a finite vertex type. -/
noncomputable def hasseInduceIccIsoHypercubeGraph {V : Type*} [Finite V]
    {S₀ T₀ : Set V} (hST : S₀ ⊆ T₀) :
    (SimpleGraph.hasse (Set V)).induce (Set.Icc S₀ T₀) ≃g hypercubeGraph (T₀ \ S₀).ncard := by
  classical
  have hc : Nat.card ↥(T₀ \ S₀) = (T₀ \ S₀).ncard := Nat.card_coe_set_eq (T₀ \ S₀)
  let eD : ↥(T₀ \ S₀) ≃ Fin (T₀ \ S₀).ncard := hc ▸ Finite.equivFin ↥(T₀ \ S₀)
  refine
    { toFun := fun A i ↦ decide ((eD.symm i).1 ∈ A.1)
      invFun := fun f ↦ ⟨S₀ ∪ {z ∈ T₀ \ S₀ | ∃ h : z ∈ T₀ \ S₀, f (eD ⟨z, h⟩) = true},
        ⟨Set.subset_union_left, Set.union_subset hST fun z hz ↦ hz.1.1⟩⟩
      left_inv := fun A ↦ Subtype.ext <| Set.ext fun z ↦ by
        simp only [Set.mem_union, Set.mem_sep_iff]
        refine ⟨fun hz ↦ ?_, fun hzA ↦ ?_⟩
        · rcases hz with hzS | ⟨_, h, htrue⟩
          · exact A.2.1 hzS
          · simpa using htrue
        · by_cases hzS : z ∈ S₀
          · exact Or.inl hzS
          · have hzD : z ∈ T₀ \ S₀ := ⟨A.2.2 hzA, hzS⟩
            exact Or.inr ⟨hzD, hzD, by simp [hzA]⟩
      right_inv := fun f ↦ funext fun i ↦ by
        have hi := (eD.symm i).2
        cases hfi : f i <;> simp [hi.1, hi.2, hfi]
      map_rel_iff' := fun {A B} ↦ by
        change (hypercubeGraph (T₀ \ S₀).ncard).Adj _ _ ↔ (SimpleGraph.hasse (Set V)).Adj A.1 B.1
        rw [hypercubeGraph_adj, hasse_set_adj_iff_symmDiff_encard, Set.encard_eq_one]
        refine ⟨fun ⟨i, hne, hall⟩ ↦ ⟨(eD.symm i).1, Set.ext fun z ↦ ?_⟩,
          fun ⟨z, hz⟩ ↦ ?_⟩
        · simp only [Set.mem_symmDiff, Set.mem_singleton_iff]
          by_cases hzi : z = (eD.symm i).1
          · subst hzi
            refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
            by_cases hA : (eD.symm i).1 ∈ A.1 <;> by_cases hB : (eD.symm i).1 ∈ B.1 <;>
              simp_all
          · refine ⟨fun h ↦ (hzi ?_).elim, fun h ↦ (hzi h).elim⟩
            by_cases hzS : z ∈ S₀
            · rcases h with ⟨_, hnotB⟩ | ⟨_, hnotA⟩
              · exact (hnotB (B.2.1 hzS)).elim
              · exact (hnotA (A.2.1 hzS)).elim
            · have hzT : z ∈ T₀ := by
                rcases h with ⟨hA, _⟩ | ⟨hB, _⟩
                · exact A.2.2 hA
                · exact B.2.2 hB
              have hzD : z ∈ T₀ \ S₀ := ⟨hzT, hzS⟩
              have hjne : eD ⟨z, hzD⟩ ≠ i := fun heq ↦
                hzi (congrArg Subtype.val (eD.symm_apply_apply ⟨z, hzD⟩ ▸ congrArg eD.symm heq))
              have heq := hall (eD ⟨z, hzD⟩) hjne
              rcases h with ⟨hA, hB⟩ | ⟨hB, hA⟩ <;> simp [hA, hB] at heq
        · have hzmem : z ∈ symmDiff A.1 B.1 := hz ▸ Set.mem_singleton z
          have hzD : z ∈ T₀ \ S₀ := by
            rcases Set.mem_symmDiff.mp hzmem with ⟨hA, hB⟩ | ⟨hB, hA⟩
            · exact ⟨A.2.2 hA, fun hzS ↦ hB (B.2.1 hzS)⟩
            · exact ⟨B.2.2 hB, fun hzS ↦ hA (A.2.1 hzS)⟩
          refine ⟨eD ⟨z, hzD⟩, ?_, fun j hj ↦ ?_⟩
          · rcases Set.mem_symmDiff.mp hzmem with ⟨hA, hB⟩ | ⟨hB, hA⟩ <;> simp [hA, hB]
          · have hzj : (eD.symm j).1 ≠ z := fun heq ↦
              hj (eD.apply_symm_apply j ▸ congrArg eD (Subtype.ext heq))
            have hnot : (eD.symm j).1 ∉ symmDiff A.1 B.1 := by rw [hz]; exact hzj
            by_cases hA : (eD.symm j).1 ∈ A.1 <;> by_cases hB : (eD.symm j).1 ∈ B.1
            · simp [hA, hB]
            · exact (hnot (Set.mem_symmDiff.mpr (Or.inl ⟨hA, hB⟩))).elim
            · exact (hnot (Set.mem_symmDiff.mpr (Or.inr ⟨hB, hA⟩))).elim
            · simp [hA, hB] }

private lemma exists_unique_top_of_hasse_induce_iso_hypercubeGraph {V : Type*} [Finite V]
    {t : ℕ} {U : Set (Set V)}
    (e : (SimpleGraph.hasse (Set V)).induce U ≃g hypercubeGraph t) :
    ∃ T₀ ∈ U, ∀ A ∈ U, A ⊆ T₀ := by
  let H := (SimpleGraph.hasse (Set V)).induce U
  have hconn : H.Connected := connected_of_iso_hypercubeGraph e
  have hex_max : ∀ A ∈ U, ∃ M ∈ U, A ⊆ M ∧ ∀ B ∈ U, M ⊆ B → B = M := fun A hA ↦ by
    have hbdd : BddAbove {k : ℕ | ∃ M ∈ U, A ⊆ M ∧ M.ncard = k} :=
      ⟨Nat.card V, fun _ ⟨M, _, _, hk⟩ ↦
        hk ▸ (Set.ncard_le_ncard (Set.subset_univ M) (Set.toFinite _)).trans
          (by simp [Set.ncard_univ])⟩
    obtain ⟨M, hMU, hAM, hcard⟩ := Nat.sSup_mem
      (s := {k : ℕ | ∃ M ∈ U, A ⊆ M ∧ M.ncard = k}) ⟨A.ncard, A, hA, Set.Subset.rfl, rfl⟩ hbdd
    refine ⟨M, hMU, hAM, fun B hBU hMB ↦ ?_⟩
    have hle : B.ncard ≤ M.ncard := hcard ▸ le_csSup hbdd ⟨B, hBU, hAM.trans hMB, rfl⟩
    exact (Set.eq_of_subset_of_ncard_le hMB hle (Set.toFinite B)).symm
  have huniq_max : ∀ u v : U, (∀ w : U, u.1 ⊆ w.1 → w = u) →
      (∀ w : U, v.1 ⊆ w.1 → w = v) → u = v := by
    intro u v hu_max hv_max
    by_contra huv
    have hnadj : ¬ H.Adj u v := by
      intro hadj
      rcases hasse_induce_adj_iff_insert.mp hadj with ⟨x, _, hvu⟩ | ⟨x, _, huv'⟩
      · exact huv (hu_max v (hvu ▸ Set.subset_insert x u.1)).symm
      · exact huv (hv_max u (huv' ▸ Set.subset_insert x v.1))
    set L := H.dist u v
    have hL2 : 2 ≤ L := hconn.one_lt_dist_of_ne_of_not_adj huv hnadj
    let IsMinSeq : (ℕ → U) → Prop := fun x ↦
      x 0 = u ∧ x L = v ∧ ∀ k < L, H.Adj (x k) (x (k + 1))
    have hex_up : ∀ x : ℕ → U, IsMinSeq x →
        ∃ k, 1 ≤ k ∧ k ≤ L ∧ (x (k - 1)).1 ⊆ (x k).1 := by
      intro x ⟨hx0, hxL, hadj⟩
      by_contra hno
      push Not at hno
      have hanti : ∀ k ≤ L, (x k).1 ⊆ u.1 := by
        intro k hk
        induction k with
        | zero => rw [hx0]
        | succ k ih =>
          have hklt : k < L := Nat.lt_of_succ_le hk
          have hns : ¬ (x k).1 ⊆ (x (k + 1)).1 := hno (k + 1) (by omega) hk
          rcases hasse_induce_adj_iff_insert.mp (hadj k hklt) with ⟨z, _, h1⟩ | ⟨z, _, h2⟩
          · exact (hns (h1 ▸ Set.subset_insert z (x k).1)).elim
          · exact (h2 ▸ Set.subset_insert z (x (k + 1)).1).trans (ih (Nat.le_of_lt hklt))
      exact huv (hv_max u (hxL ▸ hanti L le_rfl))
    classical
    let dOf : {x : ℕ → U // IsMinSeq x} → ℕ := fun x ↦ Nat.find (hex_up x.1 x.2)
    obtain ⟨p₀, hp₀⟩ := hconn.exists_walk_length_eq_dist u v
    have hx₀ : IsMinSeq p₀.getVert :=
      ⟨p₀.getVert_zero, by rw [show L = p₀.length from hp₀.symm]; exact p₀.getVert_length,
        fun k hk ↦ p₀.adj_getVert_succ (by omega)⟩
    have hex_d : ∃ d : ℕ, ∃ x : {x : ℕ → U // IsMinSeq x}, dOf x = d :=
      ⟨dOf ⟨p₀.getVert, hx₀⟩, ⟨p₀.getVert, hx₀⟩, rfl⟩
    set d := Nat.find hex_d
    obtain ⟨⟨x, hx_seq⟩, hxd⟩ := Nat.find_spec hex_d
    obtain ⟨hx0, hxL, hadj_x⟩ := hx_seq
    have hd_eq : dOf ⟨x, hx0, hxL, hadj_x⟩ = d := hxd
    have hd_spec : 1 ≤ d ∧ d ≤ L ∧ (x (d - 1)).1 ⊆ (x d).1 :=
      hd_eq ▸ Nat.find_spec (hex_up x ⟨hx0, hxL, hadj_x⟩)
    have hd2 : 2 ≤ d := by
      by_contra hlt2
      have hd1 : d = 1 := by omega
      have hu1 : u.1 ⊆ (x 1).1 := by simpa [hd1, hx0] using hd_spec.2.2
      have hadj01 : H.Adj u u := by
        have h01 := hadj_x 0 (by omega)
        rwa [hx0, hu_max (x 1) hu1] at h01
      exact H.loopless.irrefl u hadj01
    set a := x (d - 2)
    set b := x (d - 1)
    set c := x d
    have hadj_ab : H.Adj a b := by
      simpa [a, b, show d - 2 + 1 = d - 1 by omega] using hadj_x (d - 2) (by omega)
    have hadj_bc : H.Adj b c := by
      simpa [b, c, show d - 1 + 1 = d by omega] using hadj_x (d - 1) (by omega)
    have hac_ne : a ≠ c := by
      intro hac
      let y : ℕ → U := fun m ↦ if m ≤ d - 2 then x m else x (m + 2)
      have hy0 : y 0 = u := by simp [y, hx0]
      have hyL : y (L - 2) = v := by
        by_cases hle : L - 2 ≤ d - 2
        · have hdL : d = L := by omega
          have hLd : L - 2 = d - 2 := by omega
          have hy_eq : y (L - 2) = a := by simp [y, a, hLd]
          rw [hy_eq, hac]
          simp [c, hdL, hxL]
        · simp [y, hle, show L - 2 + 2 = L by omega, hxL]
      have hy_adj : ∀ k < L - 2, H.Adj (y k) (y (k + 1)) := by
        intro k hk
        by_cases hk1 : k + 1 ≤ d - 2
        · have hk0 : k ≤ d - 2 := by omega
          simpa [y, hk0, hk1] using hadj_x k (by omega)
        · by_cases hk0 : k ≤ d - 2
          · have hkeq : k = d - 2 := by omega
            subst hkeq
            have h1 : y (d - 2) = c := by simp [y, a, hac]
            have h2 : y (d - 2 + 1) = x (d + 1) := by
              simp [y, show ¬ (d - 2 + 1 ≤ d - 2) by omega, show d - 2 + 1 + 2 = d + 1 by omega]
            rw [h1, h2]
            exact hadj_x d (by omega)
          · simpa [y, hk0, hk1, show k + 1 + 2 = k + 2 + 1 by omega] using
              hadj_x (k + 2) (by omega)
      let w_short := walkOfAdjSeq (L - 2) y hy_adj
      have hdist_le : H.dist (y 0) (y (L - 2)) ≤ L - 2 :=
        (dist_le w_short).trans_eq (length_walkOfAdjSeq (L - 2) y hy_adj)
      rw [hy0, hyL] at hdist_le
      omega
    have hnot_ab : ¬ a.1 ⊆ b.1 := by
      have hlt_d : d - 1 < Nat.find (hex_up x ⟨hx0, hxL, hadj_x⟩) := by
        change d - 1 < dOf ⟨x, hx0, hxL, hadj_x⟩
        omega
      have hmin := Nat.find_min (hex_up x ⟨hx0, hxL, hadj_x⟩) hlt_d
      intro hab
      exact hmin ⟨by omega, by omega, by simpa [a, b, show d - 1 - 1 = d - 2 by omega] using hab⟩
    obtain ⟨za, hza_not, ha_eq⟩ : ∃ za ∉ b.1, a.1 = insert za b.1 := by
      rcases hasse_induce_adj_iff_insert.mp hadj_ab with ⟨z, _, hb_eq⟩ | hba
      · exact (hnot_ab (hb_eq ▸ Set.subset_insert z a.1)).elim
      · exact hba
    obtain ⟨zc, hzc_not, hc_eq⟩ : ∃ zc ∉ b.1, c.1 = insert zc b.1 := by
      rcases hasse_induce_adj_iff_insert.mp hadj_bc with hbc | ⟨z, hzc, hb_eq⟩
      · exact hbc
      · have hss : c.1 ⊂ b.1 :=
          ⟨hb_eq ▸ Set.subset_insert z c.1, fun h ↦ hzc (h (hb_eq ▸ Set.mem_insert z c.1))⟩
        exact (hss.2 hd_spec.2.2).elim
    have hza_ne_zc : za ≠ zc := fun heq ↦
      hac_ne (Subtype.ext (by rw [ha_eq, hc_eq, heq]))
    obtain ⟨ia, hia⟩ := hypercubeGraph_adj_iff_exists_update_not.mp (e.map_adj_iff.mpr hadj_ab.symm)
    obtain ⟨ic, hic⟩ := hypercubeGraph_adj_iff_exists_update_not.mp (e.map_adj_iff.mpr hadj_bc)
    have hia_ne_ic : ia ≠ ic := fun heq ↦
      hac_ne (e.injective (by rw [hia, hic, heq]))
    let w' : Fin t → Bool := Function.update (e a) ic (!(e a ic))
    have hadj_aw' : (hypercubeGraph t).Adj (e a) w' :=
      hypercubeGraph_adj_iff_exists_update_not.mpr ⟨ic, rfl⟩
    have hw'_eq_c : w' = Function.update (e c) ia (!(e c ia)) := by
      funext j
      by_cases hjc : j = ic
      · subst hjc; simp [w', hia, hic, Function.update_of_ne hia_ne_ic.symm]
      · by_cases hja : j = ia
        · subst hja; simp [w', hia, hic, Function.update_of_ne hia_ne_ic]
        · simp [w', hia, hic, hja, hjc]
    have hadj_cw' : (hypercubeGraph t).Adj (e c) w' :=
      hypercubeGraph_adj_iff_exists_update_not.mpr ⟨ia, hw'_eq_c⟩
    let w : U := e.symm w'
    have hwb_ne : w ≠ b := by
      intro hwb
      have hval := congrFun (show w' = e b by simpa [w] using congrArg e hwb) ia
      simp [w', hia, Function.update_of_ne hia_ne_ic] at hval
    have hadj_aw : H.Adj a w := by
      have h1 := e.symm.map_adj_iff.mpr hadj_aw'
      rwa [e.symm_apply_apply] at h1
    have hadj_wc : H.Adj w c := by
      have h1 := (e.symm.map_adj_iff.mpr hadj_cw').symm
      rwa [e.symm_apply_apply] at h1
    by_cases haw_sub : a.1 ⊆ w.1
    · let x' : ℕ → U := Function.update x (d - 1) w
      have hx'0 : x' 0 = u := by
        simp [x', Function.update_of_ne (by omega : 0 ≠ d - 1), hx0]
      have hx'L : x' L = v := by
        simp [x', Function.update_of_ne (by omega : L ≠ d - 1), hxL]
      have hx'_adj : ∀ k < L, H.Adj (x' k) (x' (k + 1)) := by
        intro k hk
        by_cases hk1 : k = d - 2
        · subst hk1
          simpa [x', a, show d - 2 + 1 = d - 1 by omega,
            Function.update_of_ne (by omega : d - 2 ≠ d - 1)] using hadj_aw
        · by_cases hk2 : k = d - 1
          · subst hk2
            simpa [x', c, show d - 1 + 1 = d by omega,
              Function.update_of_ne (by omega : d ≠ d - 1)] using hadj_wc
          · simpa [x', Function.update_of_ne hk2,
              Function.update_of_ne (by omega : k + 1 ≠ d - 1)] using hadj_x k hk
      have hx'_seq : IsMinSeq x' := ⟨hx'0, hx'L, hx'_adj⟩
      have hd'_le : dOf ⟨x', hx'_seq⟩ ≤ d - 1 := by
        refine Nat.find_min' (hex_up x' hx'_seq) ⟨by omega, by omega, ?_⟩
        simpa [x', a, show d - 1 - 1 = d - 2 by omega,
          Function.update_of_ne (by omega : d - 2 ≠ d - 1)] using haw_sub
      exact Nat.find_min hex_d (m := dOf ⟨x', hx'_seq⟩) (by omega) ⟨⟨x', hx'_seq⟩, rfl⟩
    · obtain ⟨zw, hzw_not, ha_eq_w⟩ : ∃ zw ∉ w.1, a.1 = insert zw w.1 := by
        rcases hasse_induce_adj_iff_insert.mp hadj_aw with ⟨z, _, hw_eq⟩ | hwa
        · exact (haw_sub (hw_eq ▸ Set.subset_insert z a.1)).elim
        · exact hwa
      have hcard_a : a.1.ncard = b.1.ncard + 1 := by
        rw [ha_eq, Set.ncard_insert_of_notMem hza_not (Set.toFinite _)]
      have hcard_c : c.1.ncard = b.1.ncard + 1 := by
        rw [hc_eq, Set.ncard_insert_of_notMem hzc_not (Set.toFinite _)]
      have hcard_aw : a.1.ncard = w.1.ncard + 1 := by
        rw [ha_eq_w, Set.ncard_insert_of_notMem hzw_not (Set.toFinite _)]
      have hcard_wb : w.1.ncard = b.1.ncard := by omega
      have hwc_sub : w.1 ⊆ c.1 := by
        rcases hasse_induce_adj_iff_insert.mp hadj_wc with ⟨z, _, hc_eq_w⟩ | ⟨z, hzw', hw_eq_c⟩
        · exact hc_eq_w ▸ Set.subset_insert z w.1
        · have hcw_card : w.1.ncard = c.1.ncard + 1 := by
            rw [hw_eq_c, Set.ncard_insert_of_notMem hzw' (Set.toFinite _)]
          omega
      have hwa_sub : w.1 ⊆ a.1 := ha_eq_w ▸ Set.subset_insert zw w.1
      have hwb_sub : w.1 ⊆ b.1 := by
        intro y hyw
        rcases (ha_eq ▸ hwa_sub hyw : y ∈ insert za b.1) with rfl | hyb
        · rcases (hc_eq ▸ hwc_sub hyw : y ∈ insert zc b.1) with h_eq | hyb
          · exact (hza_ne_zc h_eq).elim
          · exact hyb
        · exact hyb
      exact hwb_ne (Subtype.ext
        (Set.eq_of_subset_of_ncard_le hwb_sub hcard_wb.ge (Set.toFinite b.1)))
  obtain ⟨u₀⟩ := hconn.nonempty
  obtain ⟨T₀, hT₀U, _, hT₀max⟩ := hex_max u₀.1 u₀.2
  refine ⟨T₀, hT₀U, fun A hAU ↦ ?_⟩
  obtain ⟨M, hMU, hAM, hMmax⟩ := hex_max A hAU
  have heq : (⟨M, hMU⟩ : U) = ⟨T₀, hT₀U⟩ :=
    huniq_max ⟨M, hMU⟩ ⟨T₀, hT₀U⟩
      (fun w hw ↦ Subtype.ext (hMmax w.1 w.2 hw))
      (fun w hw ↦ Subtype.ext (hT₀max w.1 w.2 hw))
  have hMT : M = T₀ := congrArg Subtype.val heq
  exact hMT ▸ hAM

/-- **Remark 2.2** (`main.tex:378–379`): if the subgraph of the power-set cover graph
`SimpleGraph.hasse (Set V)` induced by `U` is isomorphic to `hypercubeGraph t` on `[Finite V]`,
then `U` is an interval `Set.Icc S₀ T₀` with `S₀ ⊆ T₀` and `(T₀ \ S₀).ncard = t`. -/
theorem interval_of_hasse_induce_iso_hypercubeGraph {V : Type*} [Finite V] {t : ℕ}
    {U : Set (Set V)} (e : (SimpleGraph.hasse (Set V)).induce U ≃g hypercubeGraph t) :
    ∃ S₀ T₀ : Set V, S₀ ⊆ T₀ ∧ (T₀ \ S₀).ncard = t ∧ U = Set.Icc S₀ T₀ := by
  obtain ⟨T₀, hT₀U, hleT₀⟩ := exists_unique_top_of_hasse_induce_iso_hypercubeGraph e
  let eCompl : (SimpleGraph.hasse (Set V)).induce (compl '' U) ≃g
      (SimpleGraph.hasse (Set V)).induce U :=
    { toFun := fun B ↦ ⟨B.1ᶜ, by
        obtain ⟨A, hAU, hAB⟩ := B.2
        simpa [← hAB] using hAU⟩
      invFun := fun A ↦ ⟨A.1ᶜ, ⟨A.1, A.2, rfl⟩⟩
      left_inv := fun B ↦ Subtype.ext (compl_compl B.1)
      right_inv := fun A ↦ Subtype.ext (compl_compl A.1)
      map_rel_iff' := fun {B₁ B₂} ↦ by
        change (SimpleGraph.hasse (Set V)).Adj B₁.1ᶜ B₂.1ᶜ ↔
          (SimpleGraph.hasse (Set V)).Adj B₁.1 B₂.1
        rw [hasse_set_adj_iff_symmDiff_encard, hasse_set_adj_iff_symmDiff_encard]
        have hsd : symmDiff B₁.1ᶜ B₂.1ᶜ = symmDiff B₁.1 B₂.1 := by simp
        rw [hsd] }
  obtain ⟨C₀, ⟨S₀, hS₀U, rfl⟩, hleC₀⟩ :=
    exists_unique_top_of_hasse_induce_iso_hypercubeGraph (eCompl.trans e)
  have hS₀le : ∀ A ∈ U, S₀ ⊆ A := fun A hAU ↦
    Set.compl_subset_compl.mp (hleC₀ Aᶜ ⟨A, hAU, rfl⟩)
  have hST : S₀ ⊆ T₀ := hS₀le T₀ hT₀U
  have hU_sub : U ⊆ Set.Icc S₀ T₀ := fun A hAU ↦ ⟨hS₀le A hAU, hleT₀ A hAU⟩
  let uS : U := ⟨S₀, hS₀U⟩
  let uT : U := ⟨T₀, hT₀U⟩
  have hconnH := connected_of_iso_hypercubeGraph e
  obtain ⟨p, hp⟩ := hconnH.exists_walk_length_eq_dist uS uT
  have hdiff_le_dist : (T₀ \ S₀).ncard ≤ ((SimpleGraph.hasse (Set V)).induce U).dist uS uT := by
    have hsd : symmDiff S₀ T₀ = T₀ \ S₀ := by
      ext z
      simp only [Set.mem_symmDiff, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun ⟨hzS, hzT⟩ ↦ (hzT (hST hzS)).elim) id, Or.inr⟩
    exact hp ▸ hsd ▸ ncard_symmDiff_le_walk_hasse_induce p
  have hdist_le_t : ((SimpleGraph.hasse (Set V)).induce U).dist uS uT ≤ t := by
    rw [← e.dist_eq uS uT]
    change (hammingGraph (Fin t) Bool).dist (e uS) (e uT) ≤ t
    rw [dist_hammingGraph]
    exact hammingDist_le_card_fintype.trans_eq (Fintype.card_fin t)
  have hdiff_le_t : (T₀ \ S₀).ncard ≤ t := hdiff_le_dist.trans hdist_le_t
  have hpow_card : ∀ n : ℕ, Nat.card (Fin n → Bool) = 2 ^ n := fun n ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hU_card : U.ncard = 2 ^ t := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, hpow_card]
  have hIcc_card : (Set.Icc S₀ T₀).ncard = 2 ^ (T₀ \ S₀).ncard := by
    rw [← Nat.card_coe_set_eq,
      Nat.card_congr (hasseInduceIccIsoHypercubeGraph hST).toEquiv, hpow_card]
  have hpow_le : 2 ^ t ≤ 2 ^ (T₀ \ S₀).ncard :=
    hU_card ▸ hIcc_card ▸ Set.ncard_le_ncard hU_sub (Set.toFinite _)
  have ht_le_diff : t ≤ (T₀ \ S₀).ncard :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  have hdiff_eq : (T₀ \ S₀).ncard = t := le_antisymm hdiff_le_t ht_le_diff
  have hU_eq : U = Set.Icc S₀ T₀ :=
    Set.eq_of_subset_of_ncard_le hU_sub (by rw [hU_card, hIcc_card, hdiff_eq]) (Set.toFinite _)
  exact ⟨S₀, T₀, hST, hdiff_eq, hU_eq⟩

namespace XSetParam

variable (X : XSetParam.{u}) {V W : Type u}

/-- **Join-semilattice remark** (`main.tex:359`): $X$-sets are closed under binary union. -/
lemma isXSet_union {G : SimpleGraph V} {S T : Set V} (hS : X.IsXSet G S) :
    X.IsXSet G (S ∪ T) :=
  X.mono hS Set.subset_union_left

/-- Canonical isomorphism between `X.xtar G` and the subgraph of `SimpleGraph.hasse (Set V)`
induced by `{A : Set V | X.IsXSet G A}`. -/
def xtarIsoHasseInduce (G : SimpleGraph V) :
    X.xtar G ≃g (SimpleGraph.hasse (Set V)).induce {A : Set V | X.IsXSet G A} where
  toFun S := ⟨S.1, S.2⟩
  invFun S := ⟨S.1, S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {S₁ S₂} := by
    change (SimpleGraph.hasse (Set V)).Adj S₁.1 S₂.1 ↔ (X.xtar G).Adj S₁ S₂
    rw [hasse_set_adj_iff_symmDiff_encard, X.xtar_adj]

/-- Every walk in `X.xtar G` on a finite graph has length at least `(symmDiff S.1 T.1).ncard`. -/
theorem ncard_symmDiff_le_walk_xtar [Finite V] {G : SimpleGraph V}
    {S T : {A : Set V // X.IsXSet G A}} (w : (X.xtar G).Walk S T) :
    (symmDiff S.1 T.1).ncard ≤ w.length := by
  have h := ncard_symmDiff_le_walk_hasse_induce (w.map (X.xtarIsoHasseInduce G).toHom)
  rwa [Walk.length_map] at h

/-- **Comparable interval distance** (`main.tex:359`): for comparable $X$-sets `S.1 ⊆ S'.1` on a
finite graph, the shortest-path distance in `X.xtar G` equals `(S'.1 \ S.1).ncard`. -/
theorem dist_xtar_of_subset [Finite V] {G : SimpleGraph V}
    {S S' : {A : Set V // X.IsXSet G A}} (hSS' : S.1 ⊆ S'.1) :
    (X.xtar G).dist S S' = (S'.1 \ S.1).ncard := by
  have hex_walk : ∀ (m : ℕ) (A : {B : Set V // X.IsXSet G B}),
      A.1 ⊆ S'.1 → (S'.1 \ A.1).ncard = m → ∃ w : (X.xtar G).Walk A S', w.length = m := by
    intro m
    induction m with
    | zero =>
      intro A hA hm
      have hdiff : S'.1 \ A.1 = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hm
      have heq : A = S' := Subtype.ext (Set.Subset.antisymm hA (Set.sdiff_eq_empty.mp hdiff))
      exact heq ▸ ⟨.nil, rfl⟩
    | succ m ih =>
      intro A hA hm
      obtain ⟨x, hxS', hxA⟩ := Set.nonempty_of_ncard_ne_zero (s := S'.1 \ A.1) (by omega)
      let A' : {B : Set V // X.IsXSet G B} :=
        ⟨insert x A.1, X.mono A.2 (Set.subset_insert x A.1)⟩
      have hadj : (X.xtar G).Adj A A' := X.xtar_adj_iff_insert.mpr (Or.inl ⟨x, hxA, rfl⟩)
      have hdiff' : S'.1 \ A'.1 = (S'.1 \ A.1) \ {x} := by
        ext z
        simp only [A', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun ⟨hzS', hzx, hzA⟩ ↦ ⟨⟨hzS', hzA⟩, hzx⟩,
          fun ⟨⟨hzS', hzA⟩, hzx⟩ ↦ ⟨hzS', hzx, hzA⟩⟩
      have hm' : (S'.1 \ A'.1).ncard = m := by
        rw [hdiff']
        have hmem : x ∈ S'.1 \ A.1 := ⟨hxS', hxA⟩
        have h1 := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
        omega
      obtain ⟨w', hw'⟩ := ih A' (Set.insert_subset hxS' hA) hm'
      exact ⟨.cons hadj w', by simp [hw']⟩
  obtain ⟨w, hw⟩ := hex_walk (S'.1 \ S.1).ncard S hSS' rfl
  apply le_antisymm (hw ▸ dist_le w)
  obtain ⟨p, hp⟩ := (X.connected_xtar G).exists_walk_length_eq_dist S S'
  have hsd : symmDiff S.1 S'.1 = S'.1 \ S.1 := by
    ext z
    simp only [Set.mem_symmDiff, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨hzS, hzS'⟩ ↦ (hzS' (hSS' hzS)).elim) id, Or.inr⟩
  exact hp ▸ hsd ▸ X.ncard_symmDiff_le_walk_xtar p

/-- Every interval `[S₀, T₀]` (`S₀ ⊆ T₀`) with `X.IsXSet G S₀` induces a hypercube
`hypercubeGraph (T₀ \ S₀).ncard` in `X.xtar G`. -/
noncomputable def xtarInduceIccIsoHypercubeGraph [Finite V] {G : SimpleGraph V}
    {S₀ T₀ : Set V} (hS₀ : X.IsXSet G S₀) (hST : S₀ ⊆ T₀) :
    (X.xtar G).induce {A : {B : Set V // X.IsXSet G B} | S₀ ⊆ A.1 ∧ A.1 ⊆ T₀} ≃g
      hypercubeGraph (T₀ \ S₀).ncard := by
  let e₁ : (X.xtar G).induce {A : {B : Set V // X.IsXSet G B} | S₀ ⊆ A.1 ∧ A.1 ⊆ T₀} ≃g
      (SimpleGraph.hasse (Set V)).induce (Set.Icc S₀ T₀) :=
    { toFun := fun A ↦ ⟨A.1.1, A.2⟩
      invFun := fun B ↦ ⟨⟨B.1, X.mono hS₀ B.2.1⟩, B.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {A₁ A₂} ↦ by
        change (SimpleGraph.hasse (Set V)).Adj A₁.1.1 A₂.1.1 ↔ (X.xtar G).Adj A₁.1 A₂.1
        rw [hasse_set_adj_iff_symmDiff_encard, X.xtar_adj] }
  exact e₁.trans (hasseInduceIccIsoHypercubeGraph hST)

/-- **Lemma 2.1** (`\label{interval}`, `main.tex:361–375`): if an induced subgraph of `X.xtar G` on
`U` is isomorphic to `hypercubeGraph t` on `[Finite V]`, then `Subtype.val '' U` is an interval
`Set.Icc S₀ T₀` in `(Set V, ⊆)` of length `(T₀ \ S₀).ncard = t` (with `S₀, T₀` both $X$-sets). -/
theorem interval_of_xtar_induce_iso_hypercubeGraph [Finite V] {G : SimpleGraph V} {t : ℕ}
    {U : Set {A : Set V // X.IsXSet G A}}
    (e : (X.xtar G).induce U ≃g hypercubeGraph t) :
    ∃ S₀ T₀ : Set V, X.IsXSet G S₀ ∧ X.IsXSet G T₀ ∧ S₀ ⊆ T₀ ∧
      (T₀ \ S₀).ncard = t ∧ Subtype.val '' U = Set.Icc S₀ T₀ := by
  have hmem : ∀ B : Subtype.val '' U, X.IsXSet G B.1 := fun B ↦ by
    obtain ⟨A, _, hAB⟩ := B.2
    exact hAB ▸ A.2
  have hU : ∀ B : Subtype.val '' U,
      (⟨B.1, hmem B⟩ : {A : Set V // X.IsXSet G A}) ∈ U := fun B ↦ by
    obtain ⟨A, hAU, hAB⟩ := B.2
    have heq : (⟨B.1, hmem B⟩ : {A : Set V // X.IsXSet G A}) = A := Subtype.ext hAB.symm
    exact heq ▸ hAU
  let eH : (SimpleGraph.hasse (Set V)).induce (Subtype.val '' U) ≃g (X.xtar G).induce U :=
    { toFun := fun B ↦ ⟨⟨B.1, hmem B⟩, hU B⟩
      invFun := fun A ↦ ⟨A.1.1, ⟨A.1, A.2, rfl⟩⟩
      left_inv := fun B ↦ Subtype.ext rfl
      right_inv := fun A ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := fun {B₁ B₂} ↦ by
        change (X.xtar G).Adj ⟨B₁.1, hmem B₁⟩ ⟨B₂.1, hmem B₂⟩ ↔
          (SimpleGraph.hasse (Set V)).Adj B₁.1 B₂.1
        rw [X.xtar_adj, hasse_set_adj_iff_symmDiff_encard] }
  obtain ⟨S₀, T₀, hST, hcard, hIcc⟩ :=
    interval_of_hasse_induce_iso_hypercubeGraph (eH.trans e)
  have hS₀_mem : S₀ ∈ Subtype.val '' U := hIcc.symm ▸ ⟨le_rfl, hST⟩
  have hT₀_mem : T₀ ∈ Subtype.val '' U := hIcc.symm ▸ ⟨hST, le_rfl⟩
  obtain ⟨AS, _, hAS⟩ := hS₀_mem
  obtain ⟨AT, _, hAT⟩ := hT₀_mem
  exact ⟨S₀, T₀, hAS ▸ AS.2, hAT ▸ AT.2, hST, hcard, hIcc⟩

/-- **Lemma 2.3** (`\label{lem:ord_pres}`, `main.tex:381–386`): for any TAR isomorphism
`φ : X.xtar G ≃g X.xtar G'` between finite graphs, every minimal $X$-set `Y'` of `G'` is contained
in `(φ ⟨Set.univ, X.isXSet_univ G⟩).1`. -/
theorem subset_image_univ_of_isMinimalXSet [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (φ : X.xtar G ≃g X.xtar G')
    {Y' : Set W} (hY' : X.IsMinimalXSet G' Y') :
    Y' ⊆ (φ ⟨Set.univ, X.isXSet_univ G⟩).1 := by
  have hY'X : X.IsXSet G' Y' := ((X.isMinimalXSet_iff G' Y').mp hY').1
  let uY' : {B : Set W // X.IsXSet G' B} := ⟨Y', hY'X⟩
  let uY : {A : Set V // X.IsXSet G A} := φ.symm uY'
  let I : Set {A : Set V // X.IsXSet G A} := {A | uY.1 ⊆ A.1 ∧ A.1 ⊆ Set.univ}
  let eI : (X.xtar G').induce (φ '' I) ≃g (X.xtar G).induce I :=
    { toFun := fun B ↦ ⟨φ.symm B.1, by
        obtain ⟨A, hAI, hAB⟩ := B.2
        simpa [← hAB] using hAI⟩
      invFun := fun A ↦ ⟨φ A.1, ⟨A.1, A.2, rfl⟩⟩
      left_inv := fun B ↦ Subtype.ext (φ.apply_symm_apply B.1)
      right_inv := fun A ↦ Subtype.ext (φ.symm_apply_apply A.1)
      map_rel_iff' := φ.symm.map_adj_iff }
  obtain ⟨Z', W', hZ'X, _, hZW', _, hIcc⟩ :=
    X.interval_of_xtar_induce_iso_hypercubeGraph
      (eI.trans (X.xtarInduceIccIsoHypercubeGraph uY.2 (Set.subset_univ uY.1)))
  have hY'_mem : Y' ∈ Subtype.val '' (φ '' I) :=
    ⟨uY', ⟨uY, ⟨le_rfl, Set.subset_univ _⟩, φ.apply_symm_apply uY'⟩, rfl⟩
  have hUniv_mem : (φ ⟨Set.univ, X.isXSet_univ G⟩).1 ∈ Subtype.val '' (φ '' I) :=
    ⟨φ ⟨Set.univ, X.isXSet_univ G⟩,
      ⟨⟨Set.univ, X.isXSet_univ G⟩, ⟨Set.subset_univ _, le_rfl⟩, rfl⟩, rfl⟩
  rw [hIcc] at hY'_mem hUniv_mem
  have hZ'_eq : Z' = Y' := by
    by_contra hne
    exact ((X.isMinimalXSet_iff G' Y').mp hY').2 Z'
      ⟨hY'_mem.1, fun h ↦ hne (Set.Subset.antisymm hY'_mem.1 h)⟩ hZ'X
  exact hZ'_eq ▸ hUniv_mem.1

end XSetParam

end PosetIntervals

end Papers.arxiv_2205_09668
