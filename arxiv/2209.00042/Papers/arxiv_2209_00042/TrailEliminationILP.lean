module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v4),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.TrailTarjanAndCuts

/-!
# Trail Elimination ILP, Algorithm 1, and Repaired Model 2 for $k$-FDT

Third part of the formalization of Section 3.2 and repaired Appendix B of Dias, Williams, Mumey,
and Tomescu
(`arXiv:2209.00042v4`):

1. **Repaired Model 2 (`SatisfiesRepairedModPT`)**: soundness
   (`hasFDT_implies_satisfiesRepairedModPT`) and completeness under absence of violating cuts
   (`repairedModPT_gives_hasFDT_of_no_violating`), yielding `hasFDT_iff_forall_repairedModPT` and
   `hasFDT_iff_exists_full_repairedModPT`.
2. **Algorithm 1 (`algoTrailIter`, `algoTrail`, `algoTrail_termination_and_correctness`)**:
   iterative cut generation terminating in at most `Nat.card (SCSubgraph N.digraph) + 1` steps and
   returning `true` iff `HasFDT N k`.
3. **Exact-$k$ and literal Model 2 (`SatisfiesExactTrailCons`, `SatisfiesExactRepairedModPT`,
   `hasExactFDT_iff_forall_repairedModPT`, `PaperModPT_WithFlowBigM`)**: exact-$k$ variant and
   flow-bounded big-$M$ variant.
-/

public section

namespace Papers.arxiv_2209_00042

open Finset Relation TauCeti

section Algorithm1AndRepairedModPT

/-- Repaired Model 2 parameterized by `Cset`, using `M = N.maxEdgeFlow` in
`SatisfiesProdLin` and `M = C.edges.card` in `SatisfiesSubTrail`. -/
def SatisfiesRepairedModPT {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (Cset : Finset (SCSubgraph N.digraph))
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (beta : SCSubgraph N.digraph → Fin k → ℤ) : Prop :=
  SatisfiesTrailCons N x ∧ (∀ i : Fin k, 0 < w i) ∧
  (∀ i u v (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
  (∀ u v (e : N.digraph.AdjHom u v), N.intFlow e = ∑ i : Fin k, pi i e) ∧
  (∀ i u v (e : N.digraph.AdjHom u v),
    SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
  (∀ C ∈ Cset, ∀ i : Fin k, SatisfiesSubTrail C (C.edges.card : ℤ) (x i) (beta C i))

/-- Definitional equality for `SatisfiesRepairedModPT`. -/
theorem satisfiesRepairedModPT_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (Cset : Finset (SCSubgraph N.digraph)) (x : Fin k → Assignment N.digraph.AdjHom ℤ)
    (w : Fin k → ℤ) (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (beta : SCSubgraph N.digraph → Fin k → ℤ) :
    SatisfiesRepairedModPT N k Cset x w pi beta =
      (SatisfiesTrailCons N x ∧ (∀ i : Fin k, 0 < w i) ∧
        (∀ i u v (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
        (∀ u v (e : N.digraph.AdjHom u v), N.intFlow e = ∑ i : Fin k, pi i e) ∧
        (∀ i u v (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
        (∀ C ∈ Cset, ∀ i : Fin k,
          SatisfiesSubTrail C (C.edges.card : ℤ) (x i) (beta C i))) := by rfl

/-- Biconditional characterization for `SatisfiesRepairedModPT`. -/
theorem satisfiesRepairedModPT_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (Cset : Finset (SCSubgraph N.digraph)) (x : Fin k → Assignment N.digraph.AdjHom ℤ)
    (w : Fin k → ℤ) (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (beta : SCSubgraph N.digraph → Fin k → ℤ) :
    SatisfiesRepairedModPT N k Cset x w pi beta ↔
      SatisfiesTrailCons N x ∧ (∀ i : Fin k, 0 < w i) ∧
        (∀ i u v (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
        (∀ u v (e : N.digraph.AdjHom u v), N.intFlow e = ∑ i : Fin k, pi i e) ∧
        (∀ i u v (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
        (∀ C ∈ Cset, ∀ i : Fin k,
          SatisfiesSubTrail C (C.edges.card : ℤ) (x i) (beta C i)) := by rfl

private lemma int_isBinary_iff {x : ℤ} :
    Optimization.IsBinary (x : ℝ) ↔ x = 0 ∨ x = 1 :=
  ⟨fun h ↦ h.imp Int.cast_eq_zero.mp fun h1 ↦ by exact_mod_cast h1,
    fun h ↦ h.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1])⟩

private lemma eq_mul_of_satisfiesProdLin {M x w pi : ℤ}
    (h0 : 0 ≤ pi) (hprod : SatisfiesProdLin M x w pi) : pi = x * w := by
  rw [satisfiesProdLin_iff] at hprod
  rcases int_isBinary_iff.mp hprod.1 with rfl | rfl <;> simp at hprod ⊢ <;> omega

private lemma weight_le_maxEdgeFlow_of_sum_eq {V : Type*} [Fintype V] (N : FlowNetwork V)
    {m : ℕ} (D : FlowDecomposition N m) (i : Fin m)
    (hsrc : (D.walks i).1 = N.source) (hdst : (D.walks i).2.1 = N.sink)
    (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)) :
    (D.weights i : ℤ) ≤ (N.maxEdgeFlow : ℤ) := by
  classical
  have hst := N.source_ne_sink_of_nonempty_edge hedge
  have hne_nil : (D.walks i).2.2.arrows ≠ [] := by
    intro hnil; rcases hwi : D.walks i with ⟨a₀, b₀, p₀⟩; rw [hwi] at hsrc hdst hnil
    cases p₀ with
    | nil => exact hst (hsrc.symm.trans hdst)
    | cons _ _ => simp at hnil
  obtain ⟨⟨a, b, e⟩, ha⟩ := List.exists_mem_of_ne_nil _ hne_nil
  have hcnt : (1 : ℤ) ≤ ((D.walks i).2.2.arrows.count ⟨a, b, e⟩ : ℤ) := by
    exact_mod_cast List.count_pos_iff.mpr ha
  have hsum_eq : (∑ j : Fin m, walkAssignment (D.walks j).2.2 (D.weights j : ℤ) e) =
      N.intFlow e := by
    simpa [Finset.sum_apply] using congrFun (congrFun (congrFun D.sum_eq a) b) e
  have hle_sum : walkAssignment (D.walks i).2.2 (D.weights i : ℤ) e ≤ N.intFlow e := by
    rw [← hsum_eq]
    refine Finset.single_le_sum
      (f := fun j : Fin m ↦ walkAssignment (D.walks j).2.2 (D.weights j : ℤ) e)
      (fun j _ ↦ ?_) (Finset.mem_univ i)
    rw [walkAssignment_eq_count]; exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hwi_le : (D.weights i : ℤ) ≤ walkAssignment (D.walks i).2.2 (D.weights i : ℤ) e := by
    rw [walkAssignment_eq_count]; exact le_mul_of_one_le_right (Int.natCast_nonneg _) hcnt
  have hmax : N.intFlow e ≤ (N.maxEdgeFlow : ℤ) := by
    rw [N.intFlow_apply]; exact_mod_cast N.le_maxEdgeFlow e
  omega

private lemma satisfiesRepairedModPT_of_decomp {V : Type*} [Fintype V] (N : FlowNetwork V)
    {k m : ℕ} (hm : m ≤ k) (D : FlowDecomposition N m)
    (hD : ∀ i : Fin m, (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink ∧
      IsTrail (D.walks i).2.2) (Cset : Finset (SCSubgraph N.digraph)) :
    ∃ x w pi beta, SatisfiesRepairedModPT N k Cset x w pi beta ∧
      ∀ (i : Fin k) (hi : (i : ℕ) < m), x i = walkAssignment (D.walks ⟨i, hi⟩).2.2 (1 : ℤ) := by
  classical
  let x : Fin k → Assignment N.digraph.AdjHom ℤ := fun i ⦃u v⦄ e ↦
    if h : (i : ℕ) < m then
      if (⟨u, v, e⟩ : Σ a b : V, N.digraph.AdjHom a b) ∈ (D.walks ⟨i, h⟩).2.2.arrows then 1
      else 0
    else 0
  let w : Fin k → ℤ := fun i ↦ if h : (i : ℕ) < m then (D.weights ⟨i, h⟩ : ℤ) else 1
  let pi : Fin k → Assignment N.digraph.AdjHom ℤ := fun i ⦃u v⦄ e ↦ x i e * w i
  have hx_bin : ∀ i u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ) :=
    fun i u v e ↦ by dsimp [x]; split_ifs <;> exact int_isBinary_iff.mpr (by simp)
  have hx_wa : ∀ (i : Fin k) (hi : (i : ℕ) < m),
      x i = walkAssignment (D.walks ⟨i, hi⟩).2.2 (1 : ℤ) := fun i hi ↦
    walkAssignment_trail_eq_indicator (D.walks ⟨i, hi⟩).2.2 (hD ⟨i, hi⟩).2.2 (x i) (hx_bin i)
      fun _ _ _ ↦ by dsimp only [x]; rw [dite_eq_left hi]; split_ifs with hmem <;> simp [hmem]
  have hw_pos : ∀ i : Fin k, 0 < w i := fun i ↦ by
    dsimp [w]; split_ifs with hi
    · exact Int.natCast_pos.mpr (D.weights_pos ⟨i, hi⟩)
    · exact zero_lt_one
  have hpi_nn : ∀ i u v (e : N.digraph.AdjHom u v), 0 ≤ pi i e := fun i u v e ↦ by
    dsimp [pi]; rcases int_isBinary_iff.mp (hx_bin i u v e) with h0 | h1
    · simp [h0]
    · simp only [h1, one_mul]; exact (hw_pos i).le
  have hw_le_max : ∀ i : Fin k, Nonempty (Σ u v : V, N.digraph.AdjHom u v) →
      w i ≤ (N.maxEdgeFlow : ℤ) := fun i hedge ↦ by
    dsimp [w]; split_ifs with hi
    · exact weight_le_maxEdgeFlow_of_sum_eq N D ⟨i, hi⟩ (hD ⟨i, hi⟩).1 (hD ⟨i, hi⟩).2.1 hedge
    · have := N.maxEdgeFlow_pos_of_nonempty hedge; omega
  have hx_cons : SatisfiesTrailCons N x := by
    rw [satisfiesTrailCons_iff_forall_single]
    intro i; by_cases hi : (i : ℕ) < m
    · rw [hx_wa i hi]; obtain ⟨hsrc, hdst, htr⟩ := hD ⟨i, hi⟩
      rcases hwi : D.walks ⟨i, hi⟩ with ⟨a₀, b₀, p₀⟩
      rw [hwi] at hsrc hdst htr; dsimp only at hsrc hdst htr; subst hsrc hdst
      exact single_trail_cons_of_trail N p₀ htr
    · have hx0 : x i = 0 := by funext u v e; simp [x, hi]
      rw [hx0, satisfiesSingleTrailCons_iff]
      exact ⟨fun _ _ _ ↦ int_isBinary_iff.mpr (.inl rfl), by simp, fun _ _ _ ↦ by simp⟩
  have hflow : ∀ u v (e : N.digraph.AdjHom u v), N.intFlow e = ∑ i : Fin k, pi i e := by
    intro u v e
    have hsum_D : N.intFlow e =
        ∑ j : Fin m, walkAssignment (D.walks j).2.2 (D.weights j : ℤ) e := by
      simpa [Finset.sum_apply] using (congrFun (congrFun (congrFun D.sum_eq u) v) e).symm
    rw [hsum_D, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ (i : ℕ) < m)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ (i : ℕ) < m), pi i e = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [pi, x, (Finset.mem_filter.mp hi).2]
    rw [hzero, add_zero]
    refine Finset.sum_bij
      (fun (j : Fin m) _ ↦ (⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ : Fin k))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun (i : Fin k) hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ ?_
    dsimp only [pi, x, w]
    simp_rw [dite_eq_left j.2]
    split_ifs with hmem
    · rw [walkAssignment_eq_count, List.count_eq_one_of_mem (hD j).2.2 hmem]; simp [mul_comm]
    · rw [walkAssignment_eq_count, List.count_eq_zero.mpr hmem]; simp
  have hprod : ∀ i u v (e : N.digraph.AdjHom u v),
      SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e) := fun i u v e ↦
    (satisfiesProdLin_iff_eq_mul (hpi_nn i u v e) (hw_pos i).le
      (hw_le_max i ⟨⟨u, v, e⟩⟩)).mpr ⟨hx_bin i u v e, rfl⟩
  have helim : ∀ C (i : Fin k), SatisfiesTrailElimImp C (x i) := fun C i ↦ by
    by_cases hi : (i : ℕ) < m
    · obtain ⟨hsrc, hdst, _⟩ := hD ⟨i, hi⟩
      rcases hwi : D.walks ⟨i, hi⟩ with ⟨a₀, b₀, p₀⟩
      rw [hwi] at hsrc hdst; dsimp only at hsrc hdst; subst hsrc hdst
      refine satisfiesTrailElimImp_of_trail N (p := p₀) (hx_bin i) (fun a ↦ ?_) C
      dsimp only [x]; rw [dite_eq_left hi, hwi]; split_ifs with hmem <;> simp [hmem]
    · rw [satisfiesTrailElimImp_iff]; intro hsum
      rw [Finset.sum_eq_zero fun a _ ↦ by simp [x, hi]] at hsum
      have := C.edges_nonempty.card_pos; omega
  have hsub : ∀ C (i : Fin k), ∃ b : ℤ, SatisfiesSubTrail C (C.edges.card : ℤ) (x i) b :=
    fun C i ↦ (exists_satisfiesSubTrail_iff C (C.edges.card : ℤ) le_rfl (x i) (hx_bin i)).mpr
      ((satisfiesTrailElimImp_iff_disj C (x i) (hx_bin i)).mp (helim C i))
  exact ⟨x, w, pi, fun C i ↦ (hsub C i).choose,
    ⟨hx_cons, hw_pos, hpi_nn, hflow, hprod, fun C _ i ↦ (hsub C i).choose_spec⟩, hx_wa⟩

/-- Soundness of repaired Model 2: if `HasFDT N k`, then `SatisfiesRepairedModPT N k Cset` is
satisfiable for every `Cset`. -/
theorem hasFDT_implies_satisfiesRepairedModPT {V : Type*} [Fintype V] (N : FlowNetwork V)
    (k : ℕ) (hfdt : HasFDT N k) (Cset : Finset (SCSubgraph N.digraph)) :
    ∃ x w pi beta, SatisfiesRepairedModPT N k Cset x w pi beta := by
  obtain ⟨m, hm, D, hD⟩ := hfdt
  obtain ⟨x, w, pi, beta, hsat, _⟩ := satisfiesRepairedModPT_of_decomp N hm D hD Cset
  exact ⟨x, w, pi, beta, hsat⟩

private lemma not_mem_Cset_of_isViolating {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (Cset : Finset (SCSubgraph N.digraph)) {x : Fin k → Assignment N.digraph.AdjHom ℤ}
    {w : Fin k → ℤ} {pi : Fin k → Assignment N.digraph.AdjHom ℤ}
    {beta : SCSubgraph N.digraph → Fin k → ℤ}
    (hsat : SatisfiesRepairedModPT N k Cset x w pi beta) {i : Fin k} {C : SCSubgraph N.digraph}
    (hviol : IsViolatingSCSubgraph N C (x i)) : C ∉ Cset := by
  intro hmem
  have hx_bin := ((satisfiesTrailCons_iff N x).mp hsat.1).1
  have himp := (satisfiesTrailElimImp_iff_disj C (x i) (hx_bin i)).mpr
    ((exists_satisfiesSubTrail_iff C (C.edges.card : ℤ) le_rfl (x i) (hx_bin i)).mp
      ⟨beta C i, hsat.2.2.2.2.2 C hmem i⟩)
  rw [satisfiesTrailElimImp_iff] at himp
  rw [isViolatingSCSubgraph_iff] at hviol
  have hsum_in : ∑ a ∈ C.edges, x i a.2.2 = (C.edges.card : ℤ) := by
    calc ∑ a ∈ C.edges, x i a.2.2 = ∑ _ ∈ C.edges, (1 : ℤ) :=
          Finset.sum_congr rfl fun a ha ↦ hviol.2.1 a ha
      _ = (C.edges.card : ℤ) := by simp
  have h1 := himp hsum_in; rw [Finset.sum_eq_zero fun a ha ↦ hviol.2.2 a ha] at h1; omega

private lemma flowDecomposition_of_active_trails {V : Type*} [Fintype V] (N : FlowNetwork V)
    {k m : ℕ} (f : Fin m → Fin k) (hf : Function.Injective f)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (hx_bin : ∀ i u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ))
    (hw_pos : ∀ i : Fin k, 0 < w i)
    (hflow : ∀ u v (e : N.digraph.AdjHom u v), N.intFlow e = ∑ i : Fin k, pi i e)
    (hpi_eq : ∀ i u v (e : N.digraph.AdjHom u v), pi i e = x i e * w i)
    (hzero : ∀ i : Fin k, (∀ j : Fin m, f j ≠ i) → x i = 0)
    (htrail : ∀ j : Fin m, ∃ p : ArrowWalk N.digraph.AdjHom N.source N.sink,
      IsTrail p ∧ ∀ a, a ∈ p.arrows ↔ x (f j) a.2.2 = 1) :
    ∃ D : FlowDecomposition N m, ∀ j : Fin m,
      (D.walks j).1 = N.source ∧ (D.walks j).2.1 = N.sink ∧ IsTrail (D.walks j).2.2 := by
  classical
  let walks : Fin m → Σ a b : V, ArrowWalk N.digraph.AdjHom a b :=
    fun j ↦ ⟨N.source, N.sink, (htrail j).choose⟩
  let weights : Fin m → ℕ := fun j ↦ (w (f j)).toNat
  have hw_pos' : ∀ j : Fin m, 0 < weights j := fun j ↦ by
    have := hw_pos (f j); dsimp [weights]; omega
  have hsum_eq : (∑ j : Fin m, walkAssignment (walks j).2.2 (weights j : ℤ)) = N.intFlow := by
    ext u v e; simp only [Finset.sum_apply]; rw [hflow u v e]
    let img : Finset (Fin k) := Finset.univ.image f
    have hsplit : ∑ i : Fin k, pi i e = ∑ j : Fin m, pi (f j) e := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ img)]
      have hfilt : Finset.univ.filter (· ∈ img) = img := by ext i; simp
      have hz : ∑ i ∈ Finset.univ.filter (· ∉ img), pi i e = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hnot : ∀ j : Fin m, f j ≠ i := fun j hj ↦
            (Finset.mem_filter.mp hi).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          simp [hpi_eq i u v e, hzero i hnot]
      rw [hfilt, hz, add_zero, Finset.sum_image fun a _ b _ h ↦ hf h]
    rw [hsplit]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [walks, weights]; rw [walkAssignment_eq_count, hpi_eq]
    have hspec := (htrail j).choose_spec
    have hw_nat : ((w (f j)).toNat : ℤ) = w (f j) := by have := hw_pos (f j); omega
    rw [hw_nat, mul_comm]
    rcases int_isBinary_iff.mp (hx_bin (f j) u v e) with hx0 | hx1
    · have hnm : (⟨u, v, e⟩ : Σ a b : V, N.digraph.AdjHom a b) ∉ (htrail j).choose.arrows :=
        fun hm ↦ by have := (hspec.2 ⟨u, v, e⟩).mp hm; dsimp only at this; omega
      rw [List.count_eq_zero.mpr hnm, hx0]; simp
    · rw [List.count_eq_one_of_mem hspec.1 ((hspec.2 _).mpr hx1), hx1]; simp
  exact ⟨⟨walks, weights, hw_pos', hsum_eq⟩, fun j ↦ ⟨rfl, rfl, (htrail j).choose_spec.1⟩⟩

/-- Completeness of cut elimination: `SatisfiesRepairedModPT N k Cset` with no violating
`SCSubgraph` yields `HasFDT N k`. -/
theorem repairedModPT_gives_hasFDT_of_no_violating {V : Type*} [Fintype V] (N : FlowNetwork V)
    (k : ℕ) (Cset : Finset (SCSubgraph N.digraph))
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (beta : SCSubgraph N.digraph → Fin k → ℤ)
    (hsat : SatisfiesRepairedModPT N k Cset x w pi beta)
    (hnoviol : ∀ (i : Fin k) (C : SCSubgraph N.digraph), ¬ IsViolatingSCSubgraph N C (x i)) :
    HasFDT N k := by
  classical
  let active : Finset (Fin k) := Finset.univ.filter fun i ↦ x i ≠ 0
  let eFin := (Finset.equivFin active).symm
  let f : Fin active.card → Fin k := fun j ↦ (eFin j).1
  have hzero : ∀ i : Fin k, (∀ j : Fin active.card, f j ≠ i) → x i = 0 := fun i hi ↦ by
    by_contra hne
    exact hi (eFin.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩) (by simp [f])
  have hx_bin := ((satisfiesTrailCons_iff N x).mp hsat.1).1
  obtain ⟨D, hD⟩ := flowDecomposition_of_active_trails N f
    (fun _ _ h ↦ eFin.injective (Subtype.ext h)) x w pi hx_bin hsat.2.1 hsat.2.2.2.1
    (fun i u v e ↦ eq_mul_of_satisfiesProdLin (hsat.2.2.1 i u v e) (hsat.2.2.2.2.1 i u v e))
    hzero fun j ↦ by
      by_contra hnot
      obtain ⟨C, hC⟩ := exists_violating_scSubgraph_of_not_trail N (x (f j))
        ((satisfiesTrailCons_iff_forall_single N x).mp hsat.1 (f j))
        (Finset.mem_filter.mp (eFin j).2).2 hnot
      exact hnoviol (f j) C hC
  exact ⟨active.card, (Finset.card_filter_le _ _).trans (by simp), D, hD⟩

/-- Fuel-bounded execution of Algorithm 1 from cut set `Cset`. -/
noncomputable def algoTrailIter {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ) :
    ℕ → Finset (SCSubgraph N.digraph) → Bool
  | 0, _ => false
  | fuel + 1, Cset => by
    classical
    exact
      if hfeas : ∃ x w pi beta, SatisfiesRepairedModPT N k Cset x w pi beta then
        let x := hfeas.choose
        if hviol : ∃ (i : Fin k) (C : SCSubgraph N.digraph), IsViolatingSCSubgraph N C (x i) then
          algoTrailIter N k fuel (insert hviol.choose_spec.choose Cset)
        else true
      else false

/-- Base case of `algoTrailIter` at fuel `0`. -/
theorem algoTrailIter_zero {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (Cset : Finset (SCSubgraph N.digraph)) : algoTrailIter N k 0 Cset = false := by rfl

/-- Recursive step of `algoTrailIter` at `fuel + 1`. -/
theorem algoTrailIter_succ {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (fuel : ℕ) (Cset : Finset (SCSubgraph N.digraph)) :
    algoTrailIter N k (fuel + 1) Cset =
      (by
        classical
        exact
          if hfeas : ∃ x w pi beta, SatisfiesRepairedModPT N k Cset x w pi beta then
            let x := hfeas.choose
            if hviol : ∃ (i : Fin k) (C : SCSubgraph N.digraph),
                IsViolatingSCSubgraph N C (x i) then
              algoTrailIter N k fuel (insert hviol.choose_spec.choose Cset)
            else true
          else false) := by rfl

/-- Algorithm 1 initialized at `∅`. -/
noncomputable def algoTrail {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ) : Bool :=
  algoTrailIter N k (Nat.card (SCSubgraph N.digraph) + 1) ∅

/-- Definitional equality for `algoTrail`. -/
theorem algoTrail_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ) :
    algoTrail N k = algoTrailIter N k (Nat.card (SCSubgraph N.digraph) + 1) ∅ := by rfl

/-- Application unfolding for `algoTrail`. -/
theorem algoTrail_apply {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ) :
    algoTrail N k = algoTrailIter N k (Nat.card (SCSubgraph N.digraph) + 1) ∅ := by rfl

/-- Correctness invariant for `algoTrailIter`: given sufficient fuel, `algoTrailIter N k fuel
Cset = true` iff `HasFDT N k`. -/
theorem algoTrailIter_correct {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ) :
    ∀ (fuel : ℕ) (Cset : Finset (SCSubgraph N.digraph)),
      Nat.card (SCSubgraph N.digraph) - Cset.card + 1 ≤ fuel →
      (algoTrailIter N k fuel Cset = true ↔ HasFDT N k)
  | 0, _, h => by omega
  | fuel + 1, Cset, hfuel => by
    classical
    rw [algoTrailIter_succ]
    split_ifs with hfeas
    · obtain ⟨w, pi, beta, hsat⟩ := hfeas.choose_spec
      dsimp only
      split_ifs with hviol
      · let C := hviol.choose_spec.choose
        have hC_not : C ∉ Cset :=
          not_mem_Cset_of_isViolating N k Cset hsat hviol.choose_spec.choose_spec
        have : Fintype (SCSubgraph N.digraph) := Fintype.ofFinite _
        have hle_card : (insert C Cset).card ≤ Nat.card (SCSubgraph N.digraph) := by
          rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
        have hcard_ins := Finset.card_insert_of_notMem hC_not
        exact algoTrailIter_correct N k fuel (insert C Cset) (by omega)
      · exact iff_of_true rfl
          (repairedModPT_gives_hasFDT_of_no_violating N k Cset _ w pi beta hsat
            fun i C hC ↦ hviol ⟨i, C, hC⟩)
    · exact ⟨by simp, fun hfdt ↦
        absurd (hasFDT_implies_satisfiesRepairedModPT N k hfdt Cset) hfeas⟩

/-- **Finite termination and correctness of Algorithm 1**: terminates in
at most `Nat.card (SCSubgraph N.digraph) + 1` steps and returns `true` iff `HasFDT N k`. -/
theorem algoTrail_termination_and_correctness {V : Type*} [Fintype V] (N : FlowNetwork V)
    (k : ℕ) :
    (∀ (fuel : ℕ) (Cset : Finset (SCSubgraph N.digraph)),
      Nat.card (SCSubgraph N.digraph) - Cset.card + 1 ≤ fuel →
      (algoTrailIter N k fuel Cset = true ↔ HasFDT N k)) ∧
    (algoTrail N k = true ↔ HasFDT N k) :=
  ⟨algoTrailIter_correct N k, algoTrailIter_correct N k _ ∅ (by simp)⟩

/-- Global Model 2 equivalence over all finite families `Cset`. -/
theorem hasFDT_iff_forall_repairedModPT {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ) :
    HasFDT N k ↔ ∀ Cset : Finset (SCSubgraph N.digraph),
      ∃ x w pi beta, SatisfiesRepairedModPT N k Cset x w pi beta := by
  refine ⟨fun hfdt Cset ↦ hasFDT_implies_satisfiesRepairedModPT N k hfdt Cset, fun hall ↦ ?_⟩
  obtain ⟨x, w, pi, beta, hsat⟩ := hall (fullSCSubgraphSet N.digraph)
  exact repairedModPT_gives_hasFDT_of_no_violating N k _ x w pi beta hsat fun i C hviol ↦
    not_mem_Cset_of_isViolating N k _ hsat hviol (mem_fullSCSubgraphSet N.digraph C)

/-- Full-enumeration Model 2 equivalence at `fullSCSubgraphSet N.digraph`. -/
theorem hasFDT_iff_exists_full_repairedModPT {V : Type*} [Fintype V] (N : FlowNetwork V)
    (k : ℕ) :
    HasFDT N k ↔ ∃ x w pi beta,
      SatisfiesRepairedModPT N k (fullSCSubgraphSet N.digraph) x w pi beta := by
  refine ⟨fun hfdt ↦ hasFDT_implies_satisfiesRepairedModPT N k hfdt _,
    fun ⟨x, w, pi, beta, h⟩ ↦ ?_⟩
  exact repairedModPT_gives_hasFDT_of_no_violating N k _ x w pi beta h fun i C hviol ↦
    not_mem_Cset_of_isViolating N k _ h hviol (mem_fullSCSubgraphSet N.digraph C)

end Algorithm1AndRepairedModPT

section ExactKAndLiteralModel2

/-- Exact-`k` trail flow conservation constraint `\eqref{eqn:flow-conservation-trail2}`. -/
def SatisfiesExactTrailCons {V : Type*} [Fintype V] (N : FlowNetwork V) {k : ℕ}
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) : Prop :=
  (∀ i u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
  (∀ i : Fin k, excessAt (x i) N.source = -1 ∧ excessAt (x i) N.sink = 1 ∧
    ∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0)

/-- Definitional equality for `SatisfiesExactTrailCons`. -/
theorem satisfiesExactTrailCons_def {V : Type*} [Fintype V] (N : FlowNetwork V) {k : ℕ}
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesExactTrailCons N x =
      ((∀ i u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
        (∀ i : Fin k, excessAt (x i) N.source = -1 ∧ excessAt (x i) N.sink = 1 ∧
          ∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0)) := by rfl

/-- Biconditional characterization for `SatisfiesExactTrailCons`. -/
theorem satisfiesExactTrailCons_iff {V : Type*} [Fintype V] (N : FlowNetwork V) {k : ℕ}
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesExactTrailCons N x ↔
      (∀ i u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
      (∀ i : Fin k, excessAt (x i) N.source = -1 ∧ excessAt (x i) N.sink = 1 ∧
        ∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0) := by rfl

/-- Pointwise `if`-expression characterization of `SatisfiesExactTrailCons` when
`N.source ≠ N.sink`. -/
theorem satisfiesExactTrailCons_iff_excessAt_ite {V : Type*} [Fintype V] [DecidableEq V]
    (N : FlowNetwork V) {k : ℕ} (hst : N.source ≠ N.sink)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesExactTrailCons N x ↔
      (∀ i u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
      (∀ (i : Fin k) (v : V), excessAt (x i) v =
        (if v = N.source then -1 else 0) + (if v = N.sink then 1 else 0)) := by
  rw [satisfiesExactTrailCons_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨fun ⟨hs, ht, hmid⟩ v ↦ ?_, fun hall ↦ ?_⟩
  · by_cases hvs : v = N.source <;> by_cases hvt : v = N.sink
    · exact absurd (hvs.symm.trans hvt) hst
    · subst hvs; simp [hst, hs]
    · subst hvt; simp [hst.symm, ht]
    · simp [hvs, hvt, hmid v hvs hvt]
  · refine ⟨?_, ?_, fun v hvs hvt ↦ ?_⟩
    · have := hall N.source; simpa [hst] using this
    · have := hall N.sink; simpa [hst.symm] using this
    · have := hall v; simpa [hvs, hvt] using this

/-- Every assignment satisfying exact-`k` trail conservation also satisfies relaxed trail
conservation. -/
theorem SatisfiesExactTrailCons.toTrailCons {V : Type*} [Fintype V] {N : FlowNetwork V} {k : ℕ}
    {x : Fin k → Assignment N.digraph.AdjHom ℤ} (h : SatisfiesExactTrailCons N x) :
    SatisfiesTrailCons N x := by
  rw [satisfiesExactTrailCons_iff] at h; rw [satisfiesTrailCons_iff]
  refine ⟨h.1, fun i ↦ ?_, fun i v hvs hvt ↦ (h.2 i).2.2 v hvs hvt⟩
  have hs := (h.2 i).1
  have hsum_in : ∑ u : V, ∑ e : N.digraph.AdjHom u N.source, x i e = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦ absurd e.down (N.isSource_source u)
  rw [excessAt_def, hsum_in, zero_sub] at hs; omega

/-- Exact-`k` repaired Model 2. -/
def SatisfiesExactRepairedModPT {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (Cset : Finset (SCSubgraph N.digraph)) (x : Fin k → Assignment N.digraph.AdjHom ℤ)
    (w : Fin k → ℤ) (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (beta : SCSubgraph N.digraph → Fin k → ℤ) : Prop :=
  SatisfiesExactTrailCons N x ∧ (∀ i : Fin k, 0 < w i) ∧
  (∀ i u v (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
  (∀ u v (e : N.digraph.AdjHom u v), N.intFlow e = ∑ i : Fin k, pi i e) ∧
  (∀ i u v (e : N.digraph.AdjHom u v),
    SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
  (∀ C ∈ Cset, ∀ i : Fin k, SatisfiesSubTrail C (C.edges.card : ℤ) (x i) (beta C i))

/-- Definitional equality for `SatisfiesExactRepairedModPT`. -/
theorem satisfiesExactRepairedModPT_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (Cset : Finset (SCSubgraph N.digraph)) (x : Fin k → Assignment N.digraph.AdjHom ℤ)
    (w : Fin k → ℤ) (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (beta : SCSubgraph N.digraph → Fin k → ℤ) :
    SatisfiesExactRepairedModPT N k Cset x w pi beta =
      (SatisfiesExactTrailCons N x ∧ (∀ i : Fin k, 0 < w i) ∧
        (∀ i u v (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
        (∀ u v (e : N.digraph.AdjHom u v), N.intFlow e = ∑ i : Fin k, pi i e) ∧
        (∀ i u v (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
        (∀ C ∈ Cset, ∀ i : Fin k,
          SatisfiesSubTrail C (C.edges.card : ℤ) (x i) (beta C i))) := by rfl

/-- Biconditional characterization for `SatisfiesExactRepairedModPT`. -/
theorem satisfiesExactRepairedModPT_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (Cset : Finset (SCSubgraph N.digraph)) (x : Fin k → Assignment N.digraph.AdjHom ℤ)
    (w : Fin k → ℤ) (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (beta : SCSubgraph N.digraph → Fin k → ℤ) :
    SatisfiesExactRepairedModPT N k Cset x w pi beta ↔
      SatisfiesExactTrailCons N x ∧ (∀ i : Fin k, 0 < w i) ∧
        (∀ i u v (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
        (∀ u v (e : N.digraph.AdjHom u v), N.intFlow e = ∑ i : Fin k, pi i e) ∧
        (∀ i u v (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
        (∀ C ∈ Cset, ∀ i : Fin k,
          SatisfiesSubTrail C (C.edges.card : ℤ) (x i) (beta C i)) := by rfl

/-- Coercion from exact-`k` repaired Model 2 feasibility to `SatisfiesRepairedModPT`. -/
theorem SatisfiesExactRepairedModPT.toRepairedModPT {V : Type*} [Fintype V]
    {N : FlowNetwork V} {k : ℕ} {Cset : Finset (SCSubgraph N.digraph)}
    {x : Fin k → Assignment N.digraph.AdjHom ℤ} {w : Fin k → ℤ}
    {pi : Fin k → Assignment N.digraph.AdjHom ℤ} {beta : SCSubgraph N.digraph → Fin k → ℤ}
    (h : SatisfiesExactRepairedModPT N k Cset x w pi beta) :
    SatisfiesRepairedModPT N k Cset x w pi beta := ⟨h.1.toTrailCons, h.2⟩

/-- Exact-$k$ soundness and completeness: on any flow network
with at least one edge, `HasExactFDT N k` holds iff `SatisfiesExactRepairedModPT N k Cset` is
feasible for all `Cset`. -/
theorem hasExactFDT_iff_forall_repairedModPT {V : Type*} [Fintype V] (N : FlowNetwork V)
    (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)) (k : ℕ) :
    HasExactFDT N k ↔ ∀ Cset : Finset (SCSubgraph N.digraph),
      ∃ x w pi beta, SatisfiesExactRepairedModPT N k Cset x w pi beta := by
  classical
  have hst : N.source ≠ N.sink := N.source_ne_sink_of_nonempty_edge hedge
  constructor
  · rintro ⟨D, hD⟩ Cset
    obtain ⟨x, w, pi, beta, hsat, hwa⟩ := satisfiesRepairedModPT_of_decomp N le_rfl D hD Cset
    refine ⟨x, w, pi, beta, ?_, hsat.2⟩
    rw [satisfiesExactTrailCons_iff_excessAt_ite N hst]
    refine ⟨((satisfiesTrailCons_iff N x).mp hsat.1).1, fun i v ↦ ?_⟩
    obtain ⟨hsrc, hdst, _⟩ := hD i
    rcases hwi : D.walks i with ⟨a₀, b₀, p₀⟩
    rw [hwi] at hsrc hdst; dsimp only at hsrc hdst; subst hsrc hdst
    have hxi := hwa i i.isLt
    rw [show (⟨(i : ℕ), i.isLt⟩ : Fin k) = i from rfl, hwi] at hxi
    rw [hxi, excessAt_walkAssignment]; split_ifs <;> omega
  · intro hall
    obtain ⟨x, w, pi, beta, hsat⟩ := hall (fullSCSubgraphSet N.digraph)
    exact flowDecomposition_of_active_trails N id Function.injective_id x w pi hsat.1.1 hsat.2.1
      hsat.2.2.2.1
      (fun i u v e ↦ eq_mul_of_satisfiesProdLin (hsat.2.2.1 i u v e) (hsat.2.2.2.2.1 i u v e))
      (fun i hi ↦ absurd rfl (hi i)) fun i ↦ by
        have hne : x i ≠ 0 := fun hx0 ↦ by
          have hs := (hsat.1.2 i).1; rw [hx0, excessAt_zero] at hs; omega
        by_contra hnot
        obtain ⟨C, hC⟩ := exists_violating_scSubgraph_of_not_trail N (x i)
          ((satisfiesTrailCons_iff_forall_single N x).mp hsat.1.toTrailCons i) hne hnot
        exact not_mem_Cset_of_isViolating N k _ hsat.toRepairedModPT hC
          (mem_fullSCSubgraphSet N.digraph C)

/-- Full-enumeration exact-$k$ equivalence at `fullSCSubgraphSet N.digraph`. -/
theorem hasExactFDT_iff_exists_full_repairedModPT {V : Type*} [Fintype V] (N : FlowNetwork V)
    (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)) (k : ℕ) :
    HasExactFDT N k ↔ ∃ x w pi beta,
      SatisfiesExactRepairedModPT N k (fullSCSubgraphSet N.digraph) x w pi beta := by
  refine ⟨fun h ↦ (hasExactFDT_iff_forall_repairedModPT N hedge k).mp h _, fun h ↦ ?_⟩
  refine (hasExactFDT_iff_forall_repairedModPT N hedge k).mpr fun Cset ↦ ?_
  obtain ⟨x, w, pi, beta, hsat⟩ := h
  exact ⟨x, w, pi, beta, hsat.1, hsat.2.1, hsat.2.2.1, hsat.2.2.2.1, hsat.2.2.2.2.1,
    fun C _ i ↦ hsat.2.2.2.2.2 C (mem_fullSCSubgraphSet N.digraph C) i⟩

/-- Literal Model 2 (, line 838 of `main.tex`) using `M = N.flow e` instead of
`N.maxEdgeFlow` in `SatisfiesProdLin`. -/
def PaperModPT_WithFlowBigM {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (Cset : Finset (SCSubgraph N.digraph)) (x : Fin k → Assignment N.digraph.AdjHom ℤ)
    (w : Fin k → ℤ) (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (beta : SCSubgraph N.digraph → Fin k → ℤ) : Prop :=
  SatisfiesTrailCons N x ∧ (∀ i : Fin k, 0 < w i) ∧
  (∀ i u v (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
  (∀ u v (e : N.digraph.AdjHom u v), N.intFlow e = ∑ i : Fin k, pi i e) ∧
  (∀ i u v (e : N.digraph.AdjHom u v),
    SatisfiesProdLin (N.flow e : ℤ) (x i e) (w i) (pi i e)) ∧
  (∀ C ∈ Cset, ∀ i : Fin k, SatisfiesSubTrail C (C.edges.card : ℤ) (x i) (beta C i))

/-- Definitional equality for `PaperModPT_WithFlowBigM`. -/
theorem paperModPT_WithFlowBigM_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (Cset : Finset (SCSubgraph N.digraph)) (x : Fin k → Assignment N.digraph.AdjHom ℤ)
    (w : Fin k → ℤ) (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (beta : SCSubgraph N.digraph → Fin k → ℤ) :
    PaperModPT_WithFlowBigM N k Cset x w pi beta =
      (SatisfiesTrailCons N x ∧ (∀ i : Fin k, 0 < w i) ∧
        (∀ i u v (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
        (∀ u v (e : N.digraph.AdjHom u v), N.intFlow e = ∑ i : Fin k, pi i e) ∧
        (∀ i u v (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.flow e : ℤ) (x i e) (w i) (pi i e)) ∧
        (∀ C ∈ Cset, ∀ i : Fin k,
          SatisfiesSubTrail C (C.edges.card : ℤ) (x i) (beta C i))) := by rfl

/-- Biconditional characterization for `PaperModPT_WithFlowBigM`. -/
theorem paperModPT_WithFlowBigM_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (Cset : Finset (SCSubgraph N.digraph)) (x : Fin k → Assignment N.digraph.AdjHom ℤ)
    (w : Fin k → ℤ) (pi : Fin k → Assignment N.digraph.AdjHom ℤ)
    (beta : SCSubgraph N.digraph → Fin k → ℤ) :
    PaperModPT_WithFlowBigM N k Cset x w pi beta ↔
      SatisfiesTrailCons N x ∧ (∀ i : Fin k, 0 < w i) ∧
        (∀ i u v (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
        (∀ u v (e : N.digraph.AdjHom u v), N.intFlow e = ∑ i : Fin k, pi i e) ∧
        (∀ i u v (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.flow e : ℤ) (x i e) (w i) (pi i e)) ∧
        (∀ C ∈ Cset, ∀ i : Fin k,
          SatisfiesSubTrail C (C.edges.card : ℤ) (x i) (beta C i)) := by rfl

/-- Every feasible solution to `PaperModPT_WithFlowBigM` is also feasible for the repaired
formulation `SatisfiesRepairedModPT`. -/
theorem PaperModPT_WithFlowBigM.toRepairedModPT {V : Type*} [Fintype V]
    {N : FlowNetwork V} {k : ℕ} {Cset : Finset (SCSubgraph N.digraph)}
    {x : Fin k → Assignment N.digraph.AdjHom ℤ} {w : Fin k → ℤ}
    {pi : Fin k → Assignment N.digraph.AdjHom ℤ} {beta : SCSubgraph N.digraph → Fin k → ℤ}
    (h : PaperModPT_WithFlowBigM N k Cset x w pi beta) :
    SatisfiesRepairedModPT N k Cset x w pi beta := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i u v e ↦ ?_, h.2.2.2.2.2⟩
  have hp := h.2.2.2.2.1 i u v e
  have hle : (N.flow e : ℤ) ≤ (N.maxEdgeFlow : ℤ) := by exact_mod_cast N.le_maxEdgeFlow e
  rw [satisfiesProdLin_iff] at hp ⊢
  rcases hp with ⟨hx, h1, h2, h3⟩
  rcases int_isBinary_iff.mp hx with hx' | hx' <;> rw [hx'] at h1 h3 ⊢ <;>
    simp only [mul_zero, mul_one, sub_self, zero_mul, sub_zero] at h1 h3 ⊢
  · exact ⟨int_isBinary_iff.mpr (.inl rfl), h1, h2, by omega⟩
  · exact ⟨int_isBinary_iff.mpr (.inr rfl), h1.trans hle, h2, h3⟩

end ExactKAndLiteralModel2

end Papers.arxiv_2209_00042
