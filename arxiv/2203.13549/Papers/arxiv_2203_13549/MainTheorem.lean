module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolai Karol, "An existence criterion for a cycle such that the vertex set beyond this cycle is
independent", arXiv:2203.13549 (v3), https://arxiv.org/abs/2203.13549. Original paper copyright (c)
2020 Nikolai Karol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2203_13549.Defs

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Papers.arxiv_2203_13549.CaseOne
import Papers.arxiv_2203_13549.CaseTwoClaims
import Papers.arxiv_2203_13549.ClaimFive
import Papers.arxiv_2203_13549.ClaimsOneTwo
import Papers.arxiv_2203_13549.WalkSurgery

/-!
# Main Degree Criterion for Cycles with Independent Complement

Formalizes the final Case 2 contradiction and the main degree criterion (Theorem 1) in
Nikolai Karol, *An existence criterion for a cycle such that the vertex set beyond this cycle is
independent* (`arXiv:2203.13549v3`, `publicationeng21.11.tex`), together with a non-Hamiltonian
intended-domain benchmark (`completeBipartiteFourSix`, $K_{4, 6}$ on `Fin 10`).

## Main declarations

- `Papers.arxiv_2203_13549.caseTwo_contradiction`: rules out Case 2 for a maximum-length cycle–path
  decomposition in a 2-vertex-connected counterexample on at least `6` vertices.
- `Papers.arxiv_2203_13549.hasIndepComplementCycle_of_three_mul_minDegree`: every 2-vertex-connected
  finite graph `G` satisfying `Fintype.card V + 2 ≤ 3 * G.minDegree` has a cycle whose complement
  is an independent set (Theorem 1, natural-number form).
- `Papers.arxiv_2203_13549.hasIndepComplementCycle_of_minDegree_real`: real-valued degree
  formulation `((Fintype.card V : ℝ) + 2) / 3 ≤ (G.minDegree : ℝ)` of Theorem 1.
- `Papers.arxiv_2203_13549.completeBipartiteFourSix`: the complete bipartite graph $K_{4, 6}$ on
  `Fin 10`, with `completeBipartiteFourSix_def`, `completeBipartiteFourSix_adj`,
  `instDecidableRelAdjCompleteBipartiteFourSix`, `completeBipartiteFourSix_isVertexConnected_two`,
  `completeBipartiteFourSix_minDegree`, `completeBipartiteFourSix_not_isHamiltonian`, and
  `completeBipartiteFourSix_hasIndepComplementCycle`.

## Source correspondence

- Final Case 2 splice contradiction (`publicationeng21.11.tex`, lines 597–606, Figure 20):
  `Papers.arxiv_2203_13549.caseTwo_contradiction`.
- Theorem 1 (`publicationeng21.11.tex`, lines 126–178, 597–598):
  `Papers.arxiv_2203_13549.hasIndepComplementCycle_of_three_mul_minDegree`,
  `Papers.arxiv_2203_13549.hasIndepComplementCycle_of_minDegree_real`.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2203_13549

/-! ### Final Case 2 contradiction -/

private lemma cycDist_add_symm {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    (j.val + r - i.val) % r + (i.val + r - j.val) % r = r := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  by_cases hlt : i.val < j.val
  · have h1 : (j.val + r - i.val) % r = j.val - i.val := by
      rw [show j.val + r - i.val = (j.val - i.val) + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i.val + r - j.val) % r = i.val + r - j.val := Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (j.val + r - i.val) % r = j.val + r - i.val := Nat.mod_eq_of_lt (by omega)
    have h2 : (i.val + r - j.val) % r = i.val - j.val := by
      rw [show i.val + r - j.val = (i.val - j.val) + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma caseTwo_half_arc_contradiction {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hno : ¬ HasIndepComplementCycle G)
    {u p q : V} {c : G.Walk u u} {H₀ : G.Walk p q}
    (hc : c.IsCycle) (hH₀ : H₀.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ H₀.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ H₀.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (hr_upper : 3 * c.length ≤ 2 * Fintype.card V)
    (f : Fin c.length → V) (hf : Function.Injective f)
    (hadj : ∀ k : Fin c.length,
      G.Adj (f k) (f ⟨(k.val + 1) % c.length, Nat.mod_lt _ (by have := hc.three_le_length; omega)⟩))
    (hsupp : ∀ v, v ∈ c.support ↔ v ∈ Set.range f)
    {i₀ j₀ : Fin c.length} (hij : i₀ ≠ j₀)
    (hp_adj : G.Adj p (f i₀)) (hq_adj : G.Adj q (f j₀))
    (hd_le : 2 * ((j₀.val + c.length - i₀.val) % c.length) ≤ c.length) :
    False := by
  have hr3 : 3 ≤ c.length := hc.three_le_length
  have hcard : c.length + (H₀.length + 1) = Fintype.card V :=
    HasCyclePathDecomp.card_eq hc hH₀ hdisj hcov
  obtain ⟨hd1, hdr, _, p₂, _, _, hp₂, hp₂_len, _, _, _, hp₁₂_union, hp_int⟩ :=
    fin_cycle_two_arcs hr3 f hf hadj hij
  set d_T := (j₀.val + c.length - i₀.val) % c.length
  let q_walk : G.Walk (f j₀) q := p₂.append (Walk.cons hp_adj.symm H₀)
  let C : G.Walk q q := Walk.cons hq_adj q_walk
  have hp₂_c : ∀ v, v ∈ p₂.support → v ∈ c.support := fun v hv ↦
    (hsupp v).mpr ((hp₁₂_union v).mpr (Or.inr hv))
  have hq_path : q_walk.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append']
    exact ⟨hp₂.support_nodup, hH₀.support_nodup, fun w hv2 hvh ↦ hdisj w (hp₂_c w hv2) hvh⟩
  have he_not_mem : s(q, f j₀) ∉ q_walk.edges := by
    rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
    rintro (he | he | he)
    · exact hdisj q (hp₂_c q (Walk.fst_mem_support_of_mem_edges p₂ he)) H₀.end_mem_support
    · rcases Sym2.eq_iff.mp he with ⟨hq_fi, -⟩ | ⟨-, hfj_fi⟩
      · exact hdisj q (hq_fi ▸ ((hsupp (f i₀)).mpr ⟨i₀, rfl⟩)) H₀.end_mem_support
      · exact hij (hf hfj_fi).symm
    · exact hdisj (f j₀) ((hsupp (f j₀)).mpr ⟨j₀, rfl⟩)
        (Walk.snd_mem_support_of_mem_edges H₀ he)
  have hC : C.IsCycle := (Walk.cons_isCycle_iff q_walk hq_adj).mpr ⟨hq_path, he_not_mem⟩
  have hsub : c.length - d_T + d_T = c.length := Nat.sub_add_cancel hdr.le
  have hC_len : C.length + d_T = Fintype.card V + 1 := by
    dsimp only [C, q_walk]
    rw [Walk.length_cons, Walk.length_append, Walk.length_cons, hp₂_len]
    linarith
  by_cases hd1_eq : d_T = 1
  · exact hno (Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hC
      ((Nat.sub_le (Fintype.card V) 1).trans (by linarith)))
  · obtain ⟨q_int, hq_int, -, hq_int_supp⟩ := hp_int (by omega : 2 ≤ d_T)
    have hC_supp : ∀ v, v ∈ C.support ↔ v ∈ p₂.support ∨ v ∈ H₀.support := by
      intro v
      simp only [C, q_walk, Walk.support_cons, Walk.support_append, List.tail_cons,
        List.mem_cons, List.mem_append]
      exact ⟨fun h ↦ h.elim (fun hvq ↦ Or.inr (hvq ▸ H₀.end_mem_support)) id, Or.inr⟩
    have hdecomp : HasCyclePathDecomp G C.length := by
      rw [hasCyclePathDecomp_iff]
      refine ⟨q, C, _, _, q_int, hC, rfl, hq_int, ?_, ?_⟩
      · intro v hvC hvq
        rcases (hC_supp v).mp hvC with hvp₂ | hvH
        · exact ((hq_int_supp v).mp hvq).2 hvp₂
        · exact hdisj v ((hsupp v).mpr ((hq_int_supp v).mp hvq).1) hvH
      · intro v
        rcases hcov v with hvc | hvH
        · by_cases hvp₂ : v ∈ p₂.support
          · exact Or.inl ((hC_supp v).mpr (Or.inl hvp₂))
          · exact Or.inr ((hq_int_supp v).mpr ⟨(hsupp v).mp hvc, hvp₂⟩)
        · exact Or.inl ((hC_supp v).mpr (Or.inr hvH))
    have hle := hrmax C.length hdecomp
    linarith

/-- In a 2-vertex-connected finite graph `G` on at least `6` vertices satisfying
`Fintype.card V + 2 ≤ 3 * G.minDegree` and admitting no cycle with independent complement, a
maximum-cycle-length vertex-disjoint cycle–path partition `(c, h)` with `h : G.Walk a b`,
`Fintype.card V ≤ 2 * c.length`, `3 * c.length ≤ 2 * Fintype.card V`, and no two distinct vertices
of `c` adjacent to `a` and `b` respectively cannot exist. -/
theorem caseTwo_contradiction {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.IsVertexConnected 2)
    (hcard : 6 ≤ Fintype.card V)
    (hdeg : Fintype.card V + 2 ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G)
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (hr_half : Fintype.card V ≤ 2 * c.length)
    (hr_upper : 3 * c.length ≤ 2 * Fintype.card V)
    (hcase2 : ∀ t₁ t₂ : V, t₁ ∈ c.support → t₂ ∈ c.support → t₁ ≠ t₂ →
      G.Adj a t₁ → ¬ G.Adj b t₂) :
    False := by
  obtain ⟨_, ch, hch, hch_supp⟩ :=
    claimFour hdeg hno hc hh hdisj hcov hrmax hr_half hcase2
  obtain ⟨p, q, p₀, q₀, H₀, _, hp₀, hq₀, hpq₀, hp_adj, hq_adj, hH₀, hH₀_supp⟩ :=
    exists_cross_hamiltonian_path_of_caseTwo hconn hcard hdeg hno hc hh hdisj hcov
      hrmax hr_half hr_upper hch hch_supp
  obtain ⟨f, hf, -, hadj, hsupp⟩ := Walk.IsCycle.exists_fin_param hc
  obtain ⟨i₀, rfl⟩ := (hsupp p₀).mp hp₀
  obtain ⟨j₀, rfl⟩ := (hsupp q₀).mp hq₀
  have hij : i₀ ≠ j₀ := fun hEq ↦ hpq₀ (congrArg f hEq)
  have hdisj_H₀ : ∀ v, v ∈ c.support → v ∉ H₀.support :=
    fun v hvc hvH ↦ hdisj v hvc ((hH₀_supp v).mp hvH)
  have hcov_H₀ : ∀ v, v ∈ c.support ∨ v ∈ H₀.support :=
    fun v ↦ (hcov v).imp_right (hH₀_supp v).mpr
  have hsum := cycDist_add_symm hij
  by_cases hd : 2 * ((j₀.val + c.length - i₀.val) % c.length) ≤ c.length
  · exact caseTwo_half_arc_contradiction hno hc hH₀ hdisj_H₀ hcov_H₀ hrmax hr_upper
      f hf hadj hsupp hij hp_adj hq_adj hd
  · have hdisj_rev : ∀ v, v ∈ c.support → v ∉ H₀.reverse.support := fun v hvc hvr ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hvr
      exact hdisj_H₀ v hvc hvr
    have hcov_rev : ∀ v, v ∈ c.support ∨ v ∈ H₀.reverse.support := fun v ↦ by
      rw [Walk.support_reverse, List.mem_reverse]
      exact hcov_H₀ v
    exact caseTwo_half_arc_contradiction hno hc hH₀.reverse hdisj_rev hcov_rev hrmax hr_upper
      f hf hadj hsupp hij.symm hq_adj hp_adj (by omega)

/-! ### Main degree criterion -/

/-- Every 2-vertex-connected finite simple graph `G` satisfying
`Fintype.card V + 2 ≤ 3 * G.minDegree` contains a cycle whose complement vertex set is
independent. -/
theorem hasIndepComplementCycle_of_three_mul_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.IsVertexConnected 2)
    (hdeg : Fintype.card V + 2 ≤ 3 * G.minDegree) :
    HasIndepComplementCycle G := by
  by_cases hlt : Fintype.card V < 6
  · exact hasIndepComplementCycle_of_card_lt_six hconn hlt
  have hcard : 6 ≤ Fintype.card V := by omega
  by_contra hno
  classical
  obtain ⟨G', hle, hno', hmax'⟩ := exists_maximal_supergraph_not_hasIndepComplementCycle hno
  have hconn' : G'.IsVertexConnected 2 := hconn.mono hle
  have hmin_le : G.minDegree ≤ G'.minDegree := minDegree_mono_of_le hle
  have hdeg' : Fintype.card V + 2 ≤ 3 * G'.minDegree := by omega
  have hdeg_weak : Fintype.card V ≤ 3 * G'.minDegree := by omega
  have hham := exists_hamiltonian_path_of_maximal_counterexample hcard hdeg_weak hno' hmax'
  obtain ⟨r, hr_decomp, hrmax, -⟩ := exists_max_cyclePathDecomp hcard hdeg_weak hno' hham
  have hr_half : Fintype.card V ≤ 2 * r :=
    card_le_two_mul_max_cyclePathDecomp hcard hdeg_weak hno' hham hrmax
  rw [hasCyclePathDecomp_iff] at hr_decomp
  obtain ⟨u, c, a, b, h, hc, rfl, hh, hdisj, hcov⟩ := hr_decomp
  have hnot_case1 :=
    not_exists_distinct_endpoint_neighbors_on_cycle hdeg' hno' hc hh hdisj hcov hrmax
  have hcase2 : ∀ t₁ t₂ : V, t₁ ∈ c.support → t₂ ∈ c.support → t₁ ≠ t₂ →
      G'.Adj a t₁ → ¬ G'.Adj b t₂ :=
    fun t₁ t₂ ht₁ ht₂ hne hat₁ hbt₂ ↦ hnot_case1 ⟨t₁, t₂, ht₁, ht₂, hne, hat₁, hbt₂⟩
  have hr_upper : 3 * c.length ≤ 2 * Fintype.card V :=
    caseTwo_three_mul_length_le_two_mul_card hdeg_weak hc hh hdisj hcov hcase2
  exact caseTwo_contradiction hconn' hcard hdeg' hno' hc hh hdisj hcov
    hrmax hr_half hr_upper hcase2

/-- Every 2-vertex-connected finite simple graph `G` with minimum degree at least
`((Fintype.card V : ℝ) + 2) / 3` contains a cycle whose complement vertex set is independent. -/
theorem hasIndepComplementCycle_of_minDegree_real {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.IsVertexConnected 2)
    (hdeg : ((Fintype.card V : ℝ) + 2) / 3 ≤ (G.minDegree : ℝ)) :
    HasIndepComplementCycle G := by
  have hnat : Fintype.card V + 2 ≤ 3 * G.minDegree := by
    have hreal : (Fintype.card V + 2 : ℝ) ≤ (3 * G.minDegree : ℝ) := by linarith
    exact_mod_cast hreal
  exact hasIndepComplementCycle_of_three_mul_minDegree hconn hnat

/-! ### Non-Hamiltonian intended-domain benchmark ($K_{4, 6}$ on `Fin 10`) -/

/-- The complete bipartite graph $K_{4, 6}$ on `Fin 10`, with partite sets `{u | u.val < 4}` and
`{u | 4 ≤ u.val}`. -/
def completeBipartiteFourSix : SimpleGraph (Fin 10) where
  Adj u v := (u.val < 4 ∧ 4 ≤ v.val) ∨ (4 ≤ u.val ∧ v.val < 4)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by omega) (fun ⟨h1, h2⟩ ↦ by omega)⟩

/-- Unfolding lemma for adjacency in `completeBipartiteFourSix`. -/
theorem completeBipartiteFourSix_def (u v : Fin 10) :
    completeBipartiteFourSix.Adj u v ↔
      (u.val < 4 ∧ 4 ≤ v.val) ∨ (4 ≤ u.val ∧ v.val < 4) :=
  Iff.rfl

@[simp, grind =]
theorem completeBipartiteFourSix_adj {u v : Fin 10} :
    completeBipartiteFourSix.Adj u v ↔
      (u.val < 4 ∧ 4 ≤ v.val) ∨ (4 ≤ u.val ∧ v.val < 4) :=
  Iff.rfl

/-- Decidable adjacency relation for `completeBipartiteFourSix`. -/
instance instDecidableRelAdjCompleteBipartiteFourSix :
    DecidableRel completeBipartiteFourSix.Adj := fun u v ↦ by
  rw [completeBipartiteFourSix_adj]
  infer_instance

/-- The complete bipartite graph `completeBipartiteFourSix` ($K_{4, 6}$) is 2-vertex-connected. -/
theorem completeBipartiteFourSix_isVertexConnected_two :
    completeBipartiteFourSix.IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  · intro s hs ⟨u, hu⟩ ⟨v, hv⟩
    have hsle : s.encard ≤ 1 := ENat.lt_two_iff.mp hs
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp hsle
    let a0 : Fin 10 := ⟨0, by omega⟩
    let a1 : Fin 10 := ⟨1, by omega⟩
    let b0 : Fin 10 := ⟨4, by omega⟩
    let b1 : Fin 10 := ⟨5, by omega⟩
    have h_left : ∃ a : Fin 10, a.val < 4 ∧ a ∉ s := by
      by_cases ha0 : a0 ∈ s
      · refine ⟨a1, by simp [a1], fun ha1 ↦ ?_⟩
        have heq := congrArg Fin.val (hsub ha0 ha1)
        simp [a0, a1] at heq
      · exact ⟨a0, by simp [a0], ha0⟩
    have h_right : ∃ b : Fin 10, 4 ≤ b.val ∧ b ∉ s := by
      by_cases hb0 : b0 ∈ s
      · refine ⟨b1, by simp [b1], fun hb1 ↦ ?_⟩
        have heq := congrArg Fin.val (hsub hb0 hb1)
        simp [b0, b1] at heq
      · exact ⟨b0, by simp [b0], hb0⟩
    obtain ⟨a, ha_lt, ha_not⟩ := h_left
    obtain ⟨b, hb_ge, hb_not⟩ := h_right
    have hreach : ∀ x : ↥(sᶜ), (completeBipartiteFourSix.induce sᶜ).Reachable ⟨a, ha_not⟩ x := by
      rintro ⟨x, hx⟩
      by_cases hx4 : 4 ≤ x.val
      · have hadj : completeBipartiteFourSix.Adj a x :=
          completeBipartiteFourSix_adj.mpr (Or.inl ⟨ha_lt, hx4⟩)
        exact Adj.reachable hadj
      · have hadj1 : completeBipartiteFourSix.Adj a b :=
          completeBipartiteFourSix_adj.mpr (Or.inl ⟨ha_lt, hb_ge⟩)
        have hadj2 : completeBipartiteFourSix.Adj b x :=
          completeBipartiteFourSix_adj.mpr (Or.inr ⟨hb_ge, Nat.lt_of_not_ge hx4⟩)
        have h1 : (completeBipartiteFourSix.induce sᶜ).Reachable ⟨a, ha_not⟩ ⟨b, hb_not⟩ :=
          Adj.reachable hadj1
        have h2 : (completeBipartiteFourSix.induce sᶜ).Reachable ⟨b, hb_not⟩ ⟨x, hx⟩ :=
          Adj.reachable hadj2
        exact h1.trans h2
    exact (hreach ⟨u, hu⟩).symm.trans (hreach ⟨v, hv⟩)

/-- The complete bipartite graph `completeBipartiteFourSix` ($K_{4, 6}$) has minimum degree `4`. -/
theorem completeBipartiteFourSix_minDegree : completeBipartiteFourSix.minDegree = 4 := by
  decide

/-- The complete bipartite graph `completeBipartiteFourSix` ($K_{4, 6}$) is not Hamiltonian. -/
theorem completeBipartiteFourSix_not_isHamiltonian :
    ¬ completeBipartiteFourSix.IsHamiltonian := by
  intro hH
  obtain ⟨u, c, hc⟩ := hH (by decide)
  have hlen : c.length = 10 := by
    rw [hc.length_eq, Fintype.card_fin]
  have hstep : ∀ i : ℕ, i < 10 →
      ((c.getVert i).val < 4 ↔ ¬ (c.getVert (i + 1)).val < 4) := by
    intro i hi
    have hadj := completeBipartiteFourSix_adj.mp (c.adj_getVert_succ (hlen ▸ hi))
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hpar : ∀ k : ℕ, 2 * k + 1 < 10 →
      (((c.getVert (2 * k)).val < 4 ↔ (c.getVert 0).val < 4) ∧
        ((c.getVert (2 * k + 1)).val < 4 ↔ ¬ (c.getVert 0).val < 4)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Iff.rfl, ?_⟩
      have hs := hstep 0 (by omega)
      tauto
    | succ m ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih (by omega)
      have h_even : (c.getVert (2 * (m + 1))).val < 4 ↔ (c.getVert 0).val < 4 := by
        have hs := hstep (2 * m + 1) (by omega)
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at hs
        tauto
      have h_odd : (c.getVert (2 * (m + 1) + 1)).val < 4 ↔ ¬ (c.getVert 0).val < 4 := by
        have hs := hstep (2 * (m + 1)) (by omega)
        tauto
      exact ⟨h_even, h_odd⟩
  by_cases h0 : (c.getVert 0).val < 4
  · let g : Fin 5 → Fin 4 := fun k ↦
      ⟨(c.getVert (2 * k.val)).val, (hpar k.val (by omega)).1.mpr h0⟩
    have hg : Function.Injective g := fun k₁ k₂ hEq ↦ by
      have hval : (g k₁).val = (g k₂).val := congrArg Fin.val hEq
      have hv : c.getVert (2 * k₁.val) = c.getVert (2 * k₂.val) := Fin.ext hval
      have hinj := hc.isCycle.getVert_injOn'
        (by rw [hlen]; omega : 2 * k₁.val ≤ c.length - 1)
        (by rw [hlen]; omega : 2 * k₂.val ≤ c.length - 1) hv
      exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective g hg
    simp at hcard
  · let g : Fin 5 → Fin 4 := fun k ↦
      ⟨(c.getVert (2 * k.val + 1)).val, (hpar k.val (by omega)).2.mpr h0⟩
    have hg : Function.Injective g := fun k₁ k₂ hEq ↦ by
      have hval : (g k₁).val = (g k₂).val := congrArg Fin.val hEq
      have hv : c.getVert (2 * k₁.val + 1) = c.getVert (2 * k₂.val + 1) := Fin.ext hval
      have hinj := hc.isCycle.getVert_injOn'
        (by rw [hlen]; omega : 2 * k₁.val + 1 ≤ c.length - 1)
        (by rw [hlen]; omega : 2 * k₂.val + 1 ≤ c.length - 1) hv
      exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective g hg
    simp at hcard

/-- The non-Hamiltonian graph `completeBipartiteFourSix` ($K_{4, 6}$) contains a cycle whose
complement vertex set is independent, verified directly via the real-degree criterion
`hasIndepComplementCycle_of_minDegree_real`. -/
theorem completeBipartiteFourSix_hasIndepComplementCycle :
    HasIndepComplementCycle completeBipartiteFourSix := by
  refine hasIndepComplementCycle_of_minDegree_real completeBipartiteFourSix_isVertexConnected_two ?_
  rw [Fintype.card_fin, completeBipartiteFourSix_minDegree]
  norm_num

end Papers.arxiv_2203_13549
