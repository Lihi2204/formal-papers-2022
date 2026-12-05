module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07039.QuadtreeBuild
public import Papers.arxiv_2211_07039.ThreeApprox
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Push-Down Construction and `O(n log n + λ n)` 3-Approximation (`arXiv:2211.07039`)

Formalizes the second half of Section 3.3 (push-down step and `lemma:quadtree_construction`) and
Section 3.4 (Algorithm 2 `alg:quadtree_3-approx` and Theorem `thm:quadtree_3-approx`) from
Gudmundsson, Huang, and Wong, *Approximating the $\lambda$-low-density value* (`arXiv:2211.07039`,
`main.tex`).

## Main definitions

- `Papers.arxiv_2211_07039.ConstructedQuadtree` and
  `Papers.arxiv_2211_07039.buildPushedQuadtree`: full compressed quadtree construction including
  preprocessing, minimal tree construction, pointer association, and increasing-length DFS
  push-down.
- `Papers.arxiv_2211_07039.algQuadtree3Approx`: Algorithm 2 (`alg:quadtree_3-approx`,
  `main.tex:498-516`) for unit-square-normalized segments.
- `Papers.arxiv_2211_07039.algQuadtree3ApproxGeneral`: full Algorithm 2 for arbitrary
  non-degenerate segments in `ℝ²` via similarity scaling into `(0, 1)²`.

## Main results

- `Papers.arxiv_2211_07039.lemma_quadtree_construction`: Lemma `lemma:quadtree_construction`
  (`main.tex:483-486`): `O(n log n + λ n)` construction time, `O(λ n)` push-down time, and
  `O(λ n)` space.
- `Papers.arxiv_2211_07039.thm_quadtree_3_approx_unitSquare` and
  `Papers.arxiv_2211_07039.thm_quadtree_3_approx`: Theorem `thm:quadtree_3-approx`
  (`main.tex:518-528`): 3-approximation of `lowDensityValue` in `O(n log n + λ n)` time.
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-! ### Path Structure of `CompressedQuadtree.Valid` -/

lemma CompressedQuadtree.Valid.child_lt {T : CompressedQuadtree} (hT : T.Valid)
    {p ch : Fin T.numNodes} (hch : ch ∈ T.children p) :
    p.val < ch.val := by
  have hpar := (hT.children_iff p ch).mp hch
  have hch0 : ch.val ≠ 0 := by
    intro h0
    have heq : ch = ⟨0, hT.pos⟩ := Fin.ext h0
    rw [heq, hT.parent_root] at hpar
    cases hpar
  obtain ⟨p', hp', hlt, _, _⟩ := hT.parent_spec ch hch0
  rw [hp'] at hpar
  injection hpar with hpp'
  subst hpp'
  exact hlt

lemma CompressedQuadtree.Valid.child_isPrefix {T : CompressedQuadtree} (hT : T.Valid)
    {p ch : Fin T.numNodes} (hch : ch ∈ T.children p) :
    (T.sq p).toPath <+: (T.sq ch).toPath := by
  have hpar := (hT.children_iff p ch).mp hch
  have hch0 : ch.val ≠ 0 := by
    intro h0
    have heq : ch = ⟨0, hT.pos⟩ := Fin.ext h0
    rw [heq, hT.parent_root] at hpar
    cases hpar
  obtain ⟨p', hp', _, hpre, _⟩ := hT.parent_spec ch hch0
  rw [hp'] at hpar
  injection hpar with hpp'
  subst hpp'
  exact hpre

lemma CompressedQuadtree.Valid.children_disjoint_subtrees {T : CompressedQuadtree} (hT : T.Valid)
    {p ch₁ ch₂ w : Fin T.numNodes} (h1 : ch₁ ∈ T.children p) (h2 : ch₂ ∈ T.children p)
    (hne : ch₁ ≠ ch₂) (hw1 : (T.sq ch₁).toPath <+: (T.sq w).toPath)
    (hw2 : (T.sq ch₂).toPath <+: (T.sq w).toPath) : False := by
  have hsub1 : (T.sq w).toSet ⊆ (T.sq ch₁).toSet :=
    CanonicalSquare.toSet_subset_iff_isPrefix.mpr hw1
  have hsub2 : (T.sq w).toSet ⊆ (T.sq ch₂).toSet :=
    CanonicalSquare.toSet_subset_iff_isPrefix.mpr hw2
  have hw_cen : (T.sq w).center ∈ (T.sq w).toSet := by
    have hcen := (CanonicalSquare.mem_openSet_iff _ _).mp (T.sq w).center_mem_openSet
    exact (CanonicalSquare.mem_toSet_iff _ _).mpr ⟨hcen.1.le, hcen.2.1, hcen.2.2.1.le, hcen.2.2.2⟩
  have hne_inter : ((T.sq ch₁).toSet ∩ (T.sq ch₂).toSet).Nonempty :=
    ⟨(T.sq w).center, hsub1 hw_cen, hsub2 hw_cen⟩
  rcases le_total (T.sq ch₁).level (T.sq ch₂).level with hlev | hlev
  · have hne_inter' : ((T.sq ch₂).toSet ∩ (T.sq ch₁).toSet).Nonempty :=
      Set.inter_comm (T.sq ch₁).toSet (T.sq ch₂).toSet ▸ hne_inter
    have hpre : (T.sq ch₁).toPath <+: (T.sq ch₂).toPath :=
      CanonicalSquare.toSet_subset_iff_isPrefix.mp (CanonicalSquare.laminar hne_inter' hlev)
    have hpar2 := (hT.children_iff p ch₂).mp h2
    have hch2_ne0 : ch₂.val ≠ 0 := by
      intro h0; have : ch₂ = ⟨0, hT.pos⟩ := Fin.ext h0; rw [this, hT.parent_root] at hpar2
      cases hpar2
    obtain ⟨p', hp', _, _, hmax⟩ := hT.parent_spec ch₂ hch2_ne0
    rw [hp'] at hpar2; injection hpar2 with heq; subst heq
    have hch1_pre_p := hmax ch₁ hne hpre
    have hp_pre_ch1 := hT.child_isPrefix h1
    have heq_sq := CanonicalSquare.toPath_injective
      (List.IsPrefix.eq_of_length hp_pre_ch1
        (le_antisymm hp_pre_ch1.length_le hch1_pre_p.length_le))
    have hpeq := hT.strictMono.injective heq_sq
    have hlt := hT.child_lt h1
    rw [hpeq] at hlt
    exact Nat.lt_irrefl _ hlt
  · have hpre : (T.sq ch₂).toPath <+: (T.sq ch₁).toPath :=
      CanonicalSquare.toSet_subset_iff_isPrefix.mp (CanonicalSquare.laminar hne_inter hlev)
    have hpar1 := (hT.children_iff p ch₁).mp h1
    have hch1_ne0 : ch₁.val ≠ 0 := by
      intro h0; have : ch₁ = ⟨0, hT.pos⟩ := Fin.ext h0; rw [this, hT.parent_root] at hpar1
      cases hpar1
    obtain ⟨p', hp', _, _, hmax⟩ := hT.parent_spec ch₁ hch1_ne0
    rw [hp'] at hpar1; injection hpar1 with heq; subst heq
    have hch2_pre_p := hmax ch₂ hne.symm hpre
    have hp_pre_ch2 := hT.child_isPrefix h2
    have heq_sq := CanonicalSquare.toPath_injective
      (List.IsPrefix.eq_of_length hp_pre_ch2
        (le_antisymm hp_pre_ch2.length_le hch2_pre_p.length_le))
    have hpeq := hT.strictMono.injective heq_sq
    have hlt := hT.child_lt h2
    rw [hpeq] at hlt
    exact Nat.lt_irrefl _ hlt

lemma CompressedQuadtree.Valid.exists_child_on_path {T : CompressedQuadtree} (hT : T.Valid)
    {v w : Fin T.numNodes} (hne : v ≠ w) (hpre : (T.sq v).toPath <+: (T.sq w).toPath) :
    ∃ ch ∈ T.children v, (T.sq ch).toPath <+: (T.sq w).toPath := by
  suffices ∀ (k : ℕ) (u : Fin T.numNodes), u.val = k → v ≠ u →
      (T.sq v).toPath <+: (T.sq u).toPath →
      ∃ ch ∈ T.children v, (T.sq ch).toPath <+: (T.sq u).toPath from
    this w.val w rfl hne hpre
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u huk hvne hvpre
    have hlt_vu : v.val < u.val := by
      have hsq_lt : T.sq v < T.sq u := CanonicalSquare.lt_of_strict_prefix hvpre
        (fun h ↦ hvne (hT.strictMono.injective h))
      exact hT.strictMono.lt_iff_lt.mp hsq_lt
    have hu0 : u.val ≠ 0 := by omega
    obtain ⟨p, hp, hplt, hppre, hpmax⟩ := hT.parent_spec u hu0
    have hv_pre_p : (T.sq v).toPath <+: (T.sq p).toPath := hpmax v hvne hvpre
    by_cases hvp : v = p
    · subst hvp
      exact ⟨u, (hT.children_iff v u).mpr hp, List.prefix_refl _⟩
    · rcases ih p.val (by omega) p rfl hvp hv_pre_p with ⟨ch, hch, hch_pre⟩
      exact ⟨ch, hch, hch_pre.trans hppre⟩

/-! ### Section 3.3b: Push-Down Step (`lemma:quadtree_construction`) -/

/-- Total number of stored segment entries across all nodes of a compressed quadtree. -/
def totalInterLen {m n : ℕ} (inter : Fin m → List (Fin n)) : ℕ :=
  ∑ w : Fin m, (inter w).length

private lemma totalInterLen_update_cons {m n : ℕ} (inter : Fin m → List (Fin n))
    (v : Fin m) (i : Fin n) :
    totalInterLen (Function.update inter v (i :: inter v)) = totalInterLen inter + 1 := by
  unfold totalInterLen
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun w ↦ (Function.update inter v (i :: inter v) w).length) (Finset.mem_univ v)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun w ↦ (inter w).length) (Finset.mem_univ v)
  have hrest : ∑ w ∈ Finset.univ.erase v, (Function.update inter v (i :: inter v) w).length =
      ∑ w ∈ Finset.univ.erase v, (inter w).length := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  rw [← h1, ← h2, Function.update_self, List.length_cons, hrest]
  omega

private noncomputable def pushDownChildren (S : List Segment) (T : CompressedQuadtree)
    (segId : Fin S.length)
    (go : Fin T.numNodes → (Fin T.numNodes → List (Fin S.length)) →
      TimeM ℕ (Fin T.numNodes → List (Fin S.length))) :
    List (Fin T.numNodes) → (Fin T.numNodes → List (Fin S.length)) →
      TimeM ℕ (Fin T.numNodes → List (Fin S.length))
  | [], inter => return inter
  | ch :: chs, inter => do
    TimeM.tick 1
    if segIntersectsSquareBool S[segId.val] (T.sq ch) then
      let inter' ← go ch inter
      pushDownChildren S T segId go chs inter'
    else
      pushDownChildren S T segId go chs inter

/-- DFS push-down of segment `segId` from node `v` into all intersecting descendants in `T`. -/
noncomputable def pushDownNode (S : List Segment) (T : CompressedQuadtree)
    (segId : Fin S.length) :
    ℕ → Fin T.numNodes → (Fin T.numNodes → List (Fin S.length)) →
      TimeM ℕ (Fin T.numNodes → List (Fin S.length))
  | 0, _, inter => return inter
  | fuel + 1, v, inter => do
    TimeM.tick 1
    let inter1 := Function.update inter v (segId :: inter v)
    pushDownChildren S T segId (pushDownNode S T segId fuel) (T.children v) inter1

private noncomputable def propIte {α : Type*} (P : Prop) (a b : α) : α := by
  classical
  exact if P then a else b

private lemma propIte_eq {α : Type*} (P : Prop) [Decidable P] (a b : α) :
    propIte P a b = if P then a else b := by
  by_cases h : P <;> simp [propIte, h]

private lemma pushDownChildren_spec {S : List Segment} {T : CompressedQuadtree} (hT : T.Valid)
    (segId : Fin S.length)
    (go : Fin T.numNodes → (Fin T.numNodes → List (Fin S.length)) →
      TimeM ℕ (Fin T.numNodes → List (Fin S.length)))
    {p : Fin T.numNodes} {chs : List (Fin T.numNodes)}
    (hchs_sub : ∀ ch ∈ chs, ch ∈ T.children p) (hchs_nd : chs.Nodup)
    (hgo : ∀ ch ∈ chs, (S[segId.val].points ∩ (T.sq ch).toSet).Nonempty →
      ∀ inter,
        (∀ w, ⟪go ch inter⟫ w =
          propIte ((T.sq ch).toPath <+: (T.sq w).toPath ∧
              (S[segId.val].points ∩ (T.sq w).toSet).Nonempty)
            (segId :: inter w) (inter w)) ∧
        totalInterLen inter ≤ totalInterLen ⟪go ch inter⟫ ∧
        (go ch inter).time ≤ 5 * (totalInterLen ⟪go ch inter⟫ - totalInterLen inter))
    (inter : Fin T.numNodes → List (Fin S.length)) :
    (∀ w, ⟪pushDownChildren S T segId go chs inter⟫ w =
      propIte ((∃ ch ∈ chs, (T.sq ch).toPath <+: (T.sq w).toPath) ∧
          (S[segId.val].points ∩ (T.sq w).toSet).Nonempty)
        (segId :: inter w) (inter w)) ∧
    totalInterLen inter ≤ totalInterLen ⟪pushDownChildren S T segId go chs inter⟫ ∧
    (pushDownChildren S T segId go chs inter).time ≤
      chs.length + 5 * (totalInterLen ⟪pushDownChildren S T segId go chs inter⟫ -
        totalInterLen inter) := by
  classical
  induction chs generalizing inter with
  | nil => simp [pushDownChildren, propIte_eq]
  | cons ch rest ih =>
    rw [List.nodup_cons] at hchs_nd
    have hch_mem : ch ∈ T.children p := hchs_sub ch List.mem_cons_self
    have hrest_sub : ∀ c ∈ rest, c ∈ T.children p :=
      fun c hc ↦ hchs_sub c (List.mem_cons_of_mem _ hc)
    have hgo_rest : ∀ c ∈ rest, _ := fun c hc ↦ hgo c (List.mem_cons_of_mem _ hc)
    simp only [pushDownChildren, propIte_eq, ret_bind, time_bind, time_tick, List.length_cons]
    split_ifs with hinter
    · simp only [ret_bind, time_bind]
      have hinter' := (segIntersectsSquareBool_eq_true _ _).mp hinter
      obtain ⟨hgo_w, hgo_mono, hgo_time⟩ := hgo ch List.mem_cons_self hinter' inter
      obtain ⟨hih_w, hih_mono, hih_time⟩ := ih hrest_sub hchs_nd.2 hgo_rest ⟪go ch inter⟫
      simp only [propIte_eq] at hgo_w hih_w
      refine ⟨?_, hgo_mono.trans hih_mono, by omega⟩
      intro w
      rw [hih_w w, hgo_w w]
      by_cases hwin : (S[segId.val].points ∩ (T.sq w).toSet).Nonempty
      · by_cases hwch : (T.sq ch).toPath <+: (T.sq w).toPath
        · have hnot_rest : ¬ ∃ c ∈ rest, (T.sq c).toPath <+: (T.sq w).toPath := by
            rintro ⟨c, hc, hcw⟩
            have hne : ch ≠ c := fun h ↦ hchs_nd.1 (h ▸ hc)
            exact hT.children_disjoint_subtrees hch_mem (hrest_sub c hc) hne hwch hcw
          simp [hwin, hwch, hnot_rest]
        · simp [hwin, hwch]
      · simp [hwin]
    · have hnot_inter : ¬ (S[segId.val].points ∩ (T.sq ch).toSet).Nonempty := fun h ↦
        hinter ((segIntersectsSquareBool_eq_true _ _).mpr h)
      obtain ⟨hih_w, hih_mono, hih_time⟩ := ih hrest_sub hchs_nd.2 hgo_rest inter
      simp only [propIte_eq] at hih_w
      refine ⟨?_, hih_mono, by omega⟩
      intro w
      rw [hih_w w]
      by_cases hwin : (S[segId.val].points ∩ (T.sq w).toSet).Nonempty
      · have hnot_ch : ¬ (T.sq ch).toPath <+: (T.sq w).toPath := by
          intro hpre
          rcases hwin with ⟨x, hxs, hxw⟩
          exact hnot_inter ⟨x, hxs, CanonicalSquare.toSet_subset_iff_isPrefix.mpr hpre hxw⟩
        simp [hwin, hnot_ch]
      · simp [hwin]

private lemma pushDownNode_spec {S : List Segment} {T : CompressedQuadtree} (hT : T.Valid)
    (segId : Fin S.length) :
    ∀ (fuel : ℕ) (v : Fin T.numNodes),
      T.numNodes - v.val ≤ fuel →
      (S[segId.val].points ∩ (T.sq v).toSet).Nonempty →
      ∀ inter,
        (∀ w, ⟪pushDownNode S T segId fuel v inter⟫ w =
          propIte ((T.sq v).toPath <+: (T.sq w).toPath ∧
              (S[segId.val].points ∩ (T.sq w).toSet).Nonempty)
            (segId :: inter w) (inter w)) ∧
        totalInterLen inter ≤ totalInterLen ⟪pushDownNode S T segId fuel v inter⟫ ∧
        (pushDownNode S T segId fuel v inter).time ≤
          5 * (totalInterLen ⟪pushDownNode S T segId fuel v inter⟫ - totalInterLen inter) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro v hfuel _ _
    have := v.isLt
    omega
  | succ fuel ih =>
    intro v hfuel hvinter inter
    let inter1 := Function.update inter v (segId :: inter v)
    have hlen1 : totalInterLen inter1 = totalInterLen inter + 1 :=
      totalInterLen_update_cons inter v segId
    have hgo : ∀ ch ∈ T.children v, (S[segId.val].points ∩ (T.sq ch).toSet).Nonempty →
        ∀ inter',
          (∀ w, ⟪pushDownNode S T segId fuel ch inter'⟫ w =
            propIte ((T.sq ch).toPath <+: (T.sq w).toPath ∧
                (S[segId.val].points ∩ (T.sq w).toSet).Nonempty)
              (segId :: inter' w) (inter' w)) ∧
          totalInterLen inter' ≤ totalInterLen ⟪pushDownNode S T segId fuel ch inter'⟫ ∧
          (pushDownNode S T segId fuel ch inter').time ≤
            5 * (totalInterLen ⟪pushDownNode S T segId fuel ch inter'⟫ - totalInterLen inter') := by
      intro ch hch hchi inter'
      have hlt := hT.child_lt hch
      exact ih ch (by omega) hchi inter'
    obtain ⟨hch_w, hch_mono, hch_time⟩ :=
      pushDownChildren_spec hT segId (pushDownNode S T segId fuel)
        (fun _ h ↦ h) (hT.children_nodup v) hgo inter1
    simp only [propIte_eq] at hch_w ⊢
    have hch_len : (T.children v).length ≤ 4 := hT.children_length_le v
    dsimp only [inter1] at hlen1 hch_mono hch_time
    simp only [pushDownNode, ret_bind, time_bind, time_tick]
    refine ⟨?_, by omega, by omega⟩
    intro w
    rw [hch_w w]
    by_cases hvw : w = v
    · subst hvw
      have hnot_ch : ¬ ∃ ch ∈ T.children w, (T.sq ch).toPath <+: (T.sq w).toPath := by
        rintro ⟨ch, hch, hpre⟩
        have hlt := hT.child_lt hch
        have hle : T.sq ch ≤ T.sq w := CanonicalSquare.le_of_isPrefix hpre
        exact Nat.not_lt_of_ge (hT.strictMono.le_iff_le.mp hle) hlt
      simp only [hnot_ch, false_and, ↓reduceIte, inter1, Function.update_self,
        List.prefix_refl, hvinter, and_self]
    · have hupd : inter1 w = inter w := Function.update_of_ne hvw ..
      rw [hupd]
      have hiff : (∃ ch ∈ T.children v, (T.sq ch).toPath <+: (T.sq w).toPath) ↔
          (T.sq v).toPath <+: (T.sq w).toPath := by
        constructor
        · rintro ⟨ch, hch, hpre⟩
          exact (hT.child_isPrefix hch).trans hpre
        · intro hpre
          exact hT.exists_child_on_path (Ne.symm hvw) hpre
      simp only [hiff]

private noncomputable def pushDownSegNodes (S : List Segment) (T : CompressedQuadtree)
    (segId : Fin S.length) :
    List (Fin T.numNodes) → (Fin T.numNodes → List (Fin S.length)) →
      TimeM ℕ (Fin T.numNodes → List (Fin S.length))
  | [], inter => return inter
  | v :: vs, inter => do
    TimeM.tick 1
    if segIntersectsSquareBool S[segId.val] (T.sq v) then
      let inter' ← pushDownNode S T segId T.numNodes v inter
      pushDownSegNodes S T segId vs inter'
    else
      pushDownSegNodes S T segId vs inter

private lemma pushDownSegNodes_spec {S : List Segment} {T : CompressedQuadtree} (hT : T.Valid)
    (segId : Fin S.length) (vs : List (Fin T.numNodes))
    (hdisj : vs.Pairwise (fun u v ↦ ∀ w : Fin T.numNodes,
      ¬ ((T.sq u).toPath <+: (T.sq w).toPath ∧ (T.sq v).toPath <+: (T.sq w).toPath)))
    (inter : Fin T.numNodes → List (Fin S.length)) :
    (∀ w, ⟪pushDownSegNodes S T segId vs inter⟫ w =
      propIte ((∃ v ∈ vs, (T.sq v).toPath <+: (T.sq w).toPath) ∧
          (S[segId.val].points ∩ (T.sq w).toSet).Nonempty)
        (segId :: inter w) (inter w)) ∧
    totalInterLen inter ≤ totalInterLen ⟪pushDownSegNodes S T segId vs inter⟫ ∧
    (pushDownSegNodes S T segId vs inter).time ≤
      vs.length + 5 * (totalInterLen ⟪pushDownSegNodes S T segId vs inter⟫ -
        totalInterLen inter) := by
  classical
  simp only [propIte_eq]
  induction vs generalizing inter with
  | nil => simp [pushDownSegNodes]
  | cons v rest ih =>
    rw [List.pairwise_cons] at hdisj
    simp only [pushDownSegNodes, ret_bind, time_bind, time_tick, List.length_cons]
    split_ifs with hinter
    · simp only [ret_bind, time_bind]
      have hinter' := (segIntersectsSquareBool_eq_true _ _).mp hinter
      obtain ⟨hnd_w, hnd_mono, hnd_time⟩ :=
        pushDownNode_spec hT segId T.numNodes v (by omega) hinter' inter
      simp only [propIte_eq] at hnd_w
      obtain ⟨hih_w, hih_mono, hih_time⟩ :=
        ih hdisj.2 ⟪pushDownNode S T segId T.numNodes v inter⟫
      refine ⟨?_, hnd_mono.trans hih_mono, by omega⟩
      intro w
      rw [hih_w w, hnd_w w]
      by_cases hwin : (S[segId.val].points ∩ (T.sq w).toSet).Nonempty
      · by_cases hwv : (T.sq v).toPath <+: (T.sq w).toPath
        · have hnot_rest : ¬ ∃ u ∈ rest, (T.sq u).toPath <+: (T.sq w).toPath := by
            rintro ⟨u, hu, huw⟩
            exact hdisj.1 u hu w ⟨hwv, huw⟩
          simp [hwin, hwv, hnot_rest]
        · simp [hwin, hwv]
      · simp [hwin]
    · have hnot_inter : ¬ (S[segId.val].points ∩ (T.sq v).toSet).Nonempty := fun h ↦
        hinter ((segIntersectsSquareBool_eq_true _ _).mpr h)
      obtain ⟨hih_w, hih_mono, hih_time⟩ := ih hdisj.2 inter
      refine ⟨?_, hih_mono, by omega⟩
      intro w
      rw [hih_w w]
      by_cases hwin : (S[segId.val].points ∩ (T.sq w).toSet).Nonempty
      · have hnot_v : ¬ (T.sq v).toPath <+: (T.sq w).toPath := by
          intro hpre
          rcases hwin with ⟨x, hxs, hxw⟩
          exact hnot_inter ⟨x, hxs, CanonicalSquare.toSet_subset_iff_isPrefix.mpr hpre hxw⟩
        simp [hwin, hnot_v]
      · simp [hwin]

/-- Segment index key ordered by increasing segment length (`main.tex:470`). -/
@[ext]
private structure SegLenKey (S : List Segment) where
  idx : Fin S.length

private noncomputable def segLenKeyToLex {S : List Segment} (k : SegLenKey S) : ℝ ×ₗ ℕ :=
  toLex (S[k.idx.val].length, k.idx.val)

private lemma segLenKeyToLex_injective {S : List Segment} :
    Function.Injective (segLenKeyToLex (S := S)) := by
  intro a b h
  have h1 := toLex.injective h
  exact SegLenKey.ext (Fin.ext (Prod.mk.inj h1).2)

private noncomputable instance instLinearOrderSegLenKey (S : List Segment) :
    LinearOrder (SegLenKey S) := by
  classical
  exact LinearOrder.lift' (segLenKeyToLex (S := S)) segLenKeyToLex_injective

private noncomputable def pushDownLoop (S : List Segment) (T : CompressedQuadtree)
    (assoc : Fin S.length → List (Fin T.numNodes)) :
    List (Fin S.length) → (Fin T.numNodes → List (Fin S.length)) →
      TimeM ℕ (Fin T.numNodes → List (Fin S.length))
  | [], inter => return inter
  | i :: is, inter => do
    let inter' ← pushDownSegNodes S T i (assoc i) inter
    pushDownLoop S T assoc is inter'

private lemma pushDownLoop_spec {S : List Segment} {T : CompressedQuadtree} (hT : T.Valid)
    (assoc : Fin S.length → List (Fin T.numNodes))
    (hdisj : ∀ i : Fin S.length, (assoc i).Pairwise (fun u v ↦ ∀ w : Fin T.numNodes,
      ¬ ((T.sq u).toPath <+: (T.sq w).toPath ∧ (T.sq v).toPath <+: (T.sq w).toPath)))
    (segs : List (Fin S.length)) (hsegs_nd : segs.Nodup)
    (hsegs_inc : segs.Pairwise (fun i j ↦ S[i.val].length ≤ S[j.val].length))
    (inter : Fin T.numNodes → List (Fin S.length))
    (hinter_nd : ∀ w, (inter w).Nodup)
    (hinter_disj : ∀ w, ∀ i ∈ segs, i ∉ inter w)
    (hinter_dec : ∀ w, (inter w).Pairwise (fun a b ↦ S[b.val].length ≤ S[a.val].length))
    (hinter_le : ∀ w, ∀ a ∈ inter w, ∀ i ∈ segs, S[a.val].length ≤ S[i.val].length) :
    let res := ⟪pushDownLoop S T assoc segs inter⟫
    (∀ w, (res w).Nodup) ∧
    (∀ w, (res w).Pairwise (fun a b ↦ S[b.val].length ≤ S[a.val].length)) ∧
    (∀ w j, j ∈ res w ↔
      (j ∈ segs ∧ (∃ v ∈ assoc j, (T.sq v).toPath <+: (T.sq w).toPath) ∧
        (S[j.val].points ∩ (T.sq w).toSet).Nonempty) ∨ j ∈ inter w) ∧
    totalInterLen inter ≤ totalInterLen res ∧
    (pushDownLoop S T assoc segs inter).time ≤
      (segs.map fun i ↦ (assoc i).length).sum +
        5 * (totalInterLen res - totalInterLen inter) := by
  induction segs generalizing inter with
  | nil =>
    refine ⟨hinter_nd, hinter_dec, fun w j ↦ by simp [pushDownLoop],
      by simp [pushDownLoop], by simp [pushDownLoop]⟩
  | cons i is ih =>
    rw [List.nodup_cons] at hsegs_nd
    rw [List.pairwise_cons] at hsegs_inc
    obtain ⟨hstep_w, hstep_mono, hstep_time⟩ := pushDownSegNodes_spec hT i (assoc i) (hdisj i) inter
    classical
    simp only [propIte_eq] at hstep_w
    let inter' := ⟪pushDownSegNodes S T i (assoc i) inter⟫
    have hinter'_nd : ∀ w, (inter' w).Nodup := by
      intro w
      dsimp only [inter']
      rw [hstep_w w]
      split_ifs
      · exact List.nodup_cons.mpr ⟨hinter_disj w i List.mem_cons_self, hinter_nd w⟩
      · exact hinter_nd w
    have hinter'_disj : ∀ w, ∀ j ∈ is, j ∉ inter' w := by
      intro w j hj
      dsimp only [inter']
      rw [hstep_w w]
      split_ifs
      · simp only [List.mem_cons, not_or]
        exact ⟨fun heq ↦ hsegs_nd.1 (heq ▸ hj), hinter_disj w j (List.mem_cons_of_mem _ hj)⟩
      · exact hinter_disj w j (List.mem_cons_of_mem _ hj)
    have hinter'_dec : ∀ w, (inter' w).Pairwise (fun a b ↦ S[b.val].length ≤ S[a.val].length) := by
      intro w
      dsimp only [inter']
      rw [hstep_w w]
      split_ifs
      · exact List.pairwise_cons.mpr
          ⟨fun b hb ↦ hinter_le w b hb i List.mem_cons_self, hinter_dec w⟩
      · exact hinter_dec w
    have hinter'_le : ∀ w, ∀ a ∈ inter' w, ∀ j ∈ is, S[a.val].length ≤ S[j.val].length := by
      intro w a ha j hj
      dsimp only [inter'] at ha
      rw [hstep_w w] at ha
      split_ifs at ha
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact hsegs_inc.1 j hj
        · exact hinter_le w a ha' j (List.mem_cons_of_mem _ hj)
      · exact hinter_le w a ha j (List.mem_cons_of_mem _ hj)
    obtain ⟨hih_nd, hih_dec, hih_mem, hih_mono, hih_time⟩ :=
      ih hsegs_nd.2 hsegs_inc.2 inter' hinter'_nd hinter'_disj hinter'_dec hinter'_le
    dsimp only [inter'] at hih_mono hih_time
    simp only [pushDownLoop, ret_bind, time_bind, List.map_cons, List.sum_cons]
    refine ⟨hih_nd, hih_dec, ?_, hstep_mono.trans hih_mono, by omega⟩
    intro w j
    rw [hih_mem w j]
    dsimp only [inter']
    rw [hstep_w w]
    by_cases hji : j = i
    · subst hji
      simp only [List.mem_cons, true_or, true_and, hsegs_nd.1, false_and, false_or]
      split_ifs with hc
      · simp [hc]
      · simp [hc]
    · simp only [List.mem_cons, hji, false_or]
      split_ifs
      · simp [hji]
      · rfl

/-- Complete static compressed quadtree data structure built in Section 3.3 (`main.tex:460-493`).
-/
structure ConstructedQuadtree (S : List Segment) where
  /-- Minimal compressed quadtree containing all `O(n)` preprocessed squares. -/
  tree : CompressedQuadtree
  /-- Associated node indices (`≤ 121` per segment). -/
  assocNodes : Fin S.length → List (Fin tree.numNodes)
  /-- Pushed-down intersecting segments at each node, sorted in decreasing order of length. -/
  inter : Fin tree.numNodes → List (Fin S.length)

/-- Full Section 3.3 push-down phase (`O(n log n)` sort + `O(λ n)` push-down). -/
noncomputable def pushDownPhase (S : List Segment) (T : CompressedQuadtree)
    (assoc : Fin S.length → List (Fin T.numNodes)) :
    TimeM ℕ (Fin T.numNodes → List (Fin S.length)) := do
  let keys : List (SegLenKey S) := (List.finRange S.length).map SegLenKey.mk
  let sorted ← mergeSort keys
  pushDownLoop S T assoc (sorted.map SegLenKey.idx) (fun _ ↦ [])

/-- Full Section 3.2 + 3.3 compressed quadtree construction (`lemma:quadtree_construction`). -/
noncomputable def buildPushedQuadtree (S : List Segment) (hS : ∀ s ∈ S, s.InOpenUnitSquareQs) :
    TimeM ℕ (ConstructedQuadtree S) := do
  let preNodes ← preprocessSquares S hS
  let T ← buildCompressedQuadtree (preNodes.map PreNode.sq)
  let assoc ← buildAssocNodes preNodes T
  let inter ← pushDownPhase S T assoc
  return { tree := T, assocNodes := assoc, inter := inter }

private lemma clog2_mul_add_le (n : ℕ) :
    Nat.clog 2 (242 * n + 1) ≤ Nat.clog 2 (n + 1) + 8 := by
  have h1 : 242 * n + 1 ≤ 2 ^ 8 * (n + 1) := by omega
  calc Nat.clog 2 (242 * n + 1)
      ≤ Nat.clog 2 (2 ^ 8 * (n + 1)) := Nat.clog_mono_right 2 h1
    _ ≤ Nat.clog 2 (2 ^ 8 * 2 ^ Nat.clog 2 (n + 1)) := by
        apply Nat.clog_mono_right 2
        exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by omega) _)
    _ = Nat.clog 2 (2 ^ (8 + Nat.clog 2 (n + 1))) := by rw [pow_add]
    _ = 8 + Nat.clog 2 (n + 1) := Nat.clog_pow 2 _ (by omega)
    _ = Nat.clog 2 (n + 1) + 8 := Nat.add_comm _ _

private lemma clog2_121_le (n : ℕ) :
    Nat.clog 2 (121 * n) ≤ Nat.clog 2 (n + 1) + 8 :=
  (Nat.clog_mono_right 2 (by omega : 121 * n ≤ 242 * n + 1)).trans (clog2_mul_add_le n)

/-- Lemma `lemma:quadtree_construction` (`main.tex:483-486`): constructs the compressed quadtree
with pushed-down intersecting segment lists in `O(n log n + λ n)` total time, `O(λ n)` push-down
DFS time, and `O(λ n)` total space, maintaining exact membership, decreasing length order, and
`≤ λ` segments per node. -/
theorem lemma_quadtree_construction {S : List Segment} (hnd : S.Nodup)
    (hS : ∀ s ∈ S, s.InOpenUnitSquareQs) :
    let Q := ⟪buildPushedQuadtree S hS⟫
    let lam := lowDensityValue (segmentListToFinset S)
    let n := S.length
    Q.tree.Valid ∧
      Q.tree.numNodes ≤ 242 * n + 1 ∧
      (∀ i : Fin n, (Q.assocNodes i).Nodup ∧ (Q.assocNodes i).length ≤ 121 ∧
        ∀ v : Fin Q.tree.numNodes, v ∈ Q.assocNodes i ↔
          Q.tree.sq v ∈ coverCanonicalSquares S[i.val] (hS S[i.val] (List.getElem_mem i.isLt))) ∧
      (∀ w : Fin Q.tree.numNodes,
        (Q.inter w).Nodup ∧
        (Q.inter w).length ≤ lam ∧
        (Q.inter w).Pairwise (fun i j ↦ S[j.val].length ≤ S[i.val].length)) ∧
      (∀ (i j : Fin n) (v : Fin Q.tree.numNodes),
        S[i.val].length ≤ S[j.val].length →
        v ∈ Q.assocNodes i →
        (S[j.val].points ∩ (Q.tree.sq v).toSet).Nonempty →
        j ∈ Q.inter v) ∧
      (Q.tree.numNodes + totalInterLen Q.inter ≤ (242 * n + 1) * (lam + 1)) ∧
      ((buildPushedQuadtree S hS).time ≤
        606 * n * Nat.clog 2 (n + 1) + 1210 * lam * n + 5 * lam + 7000 * n + 30) := by
  classical
  dsimp only
  let preNodes := ⟪preprocessSquares S hS⟫
  let T := ⟪buildCompressedQuadtree (preNodes.map PreNode.sq)⟫
  let assoc := ⟪buildAssocNodes preNodes T⟫
  let keys : List (SegLenKey S) := (List.finRange S.length).map SegLenKey.mk
  let sortedKeys := ⟪mergeSort keys⟫
  let sortedSegs := sortedKeys.map SegLenKey.idx
  let inter := ⟪pushDownLoop S T assoc sortedSegs (fun _ ↦ [])⟫
  obtain ⟨hpre_nd, hpre_len, hpre_mem, hpre_inv, hpre_time⟩ :=
    lemma_preprocessing_complexity S hS
  change preNodes.length ≤ 121 * S.length at hpre_len
  obtain ⟨hT_valid, hT_num, hT_mem, hT_time⟩ :=
    clemma_quadtree_from_squares (preNodes.map PreNode.sq)
  change T.numNodes ≤ 2 * (preNodes.map PreNode.sq).length + 1 at hT_num
  have hT_sub : ∀ nd ∈ preNodes, ∃ v : Fin T.numNodes, T.sq v = nd.sq :=
    fun nd hnd ↦ hT_mem nd.sq (List.mem_map.mpr ⟨nd, hnd, rfl⟩)
  obtain ⟨hassoc_nd, hassoc_mem⟩ :=
    buildAssocNodes_spec hT_valid hpre_nd hT_sub (fun nd h ↦ (hpre_inv nd h).1)
  have hassoc_time := buildAssocNodes_time preNodes T
  have hassoc_iff : ∀ (i : Fin S.length) (v : Fin T.numNodes),
      v ∈ assoc i ↔
        T.sq v ∈ coverCanonicalSquares S[i.val] (hS S[i.val] (List.getElem_mem i.isLt)) := by
    intro i v
    rw [hassoc_mem i v]
    constructor
    · rintro ⟨nd, hnd_m, hsq, hi⟩
      rw [← hsq]
      exact ((hpre_inv nd hnd_m).2.2.1 i).mp hi
    · intro hcov
      rcases (hpre_mem (T.sq v)).mpr ⟨i, hcov⟩ with ⟨nd, hnd_m, hsq⟩
      exact ⟨nd, hnd_m, hsq, ((hpre_inv nd hnd_m).2.2.1 i).mpr (by rw [hsq]; exact hcov)⟩
  have hassoc_len : ∀ i : Fin S.length, (assoc i).length ≤ 121 := by
    intro i
    let C := coverCanonicalSquares S[i.val] (hS S[i.val] (List.getElem_mem i.isLt))
    have hmap_nd : ((assoc i).map T.sq).Nodup := (hassoc_nd i).map hT_valid.strictMono.injective
    have hsub : ∀ c ∈ (assoc i).map T.sq, c ∈ C := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨v, hv, rfl⟩
      exact (hassoc_iff i v).mp hv
    have hle : ((assoc i).map T.sq).length ≤ C.length := by
      have hsub_fs : ((assoc i).map T.sq).toFinset ⊆ C.toFinset := by
        intro c hc; exact List.mem_toFinset.mpr (hsub c (List.mem_toFinset.mp hc))
      calc ((assoc i).map T.sq).length
          = ((assoc i).map T.sq).toFinset.card := (List.toFinset_card_of_nodup hmap_nd).symm
        _ ≤ C.toFinset.card := Finset.card_le_card hsub_fs
        _ ≤ C.length := List.toFinset_card_le C
    rw [List.length_map] at hle
    exact hle.trans (lemma_split_constant S[i.val] (hS S[i.val] (List.getElem_mem i.isLt))).2.1
  have hassoc_disj : ∀ i : Fin S.length, (assoc i).Pairwise (fun u v ↦ ∀ w : Fin T.numNodes,
      ¬ ((T.sq u).toPath <+: (T.sq w).toPath ∧ (T.sq v).toPath <+: (T.sq w).toPath)) := by
    intro i
    refine (hassoc_nd i).imp_of_mem fun {u v} hu hv hne w ⟨huw, hvw⟩ ↦ ?_
    have hlu := ((lemma_split_constant S[i.val] _).2.2.1 (T.sq u) ((hassoc_iff i u).mp hu)).1
    have hlv := ((lemma_split_constant S[i.val] _).2.2.1 (T.sq v) ((hassoc_iff i v).mp hv)).1
    have hlen_eq : (T.sq u).toPath.length = (T.sq v).toPath.length := by
      rw [CanonicalSquare.toPath_length, CanonicalSquare.toPath_length, hlu, hlv]
    rcases huw with ⟨tu, htu⟩
    rcases hvw with ⟨tv, htv⟩
    have heq_path : (T.sq u).toPath = (T.sq v).toPath := by
      have := List.append_inj_left (htu.trans htv.symm) hlen_eq
      exact this
    exact hne (hT_valid.strictMono.injective (CanonicalSquare.toPath_injective heq_path))
  have hperm_k : List.Perm sortedKeys keys := mergeSort_perm keys
  have hsort_k : sortedKeys.Pairwise (· ≤ ·) := mergeSort_sorted keys
  have hkeys_nd : keys.Nodup := (List.nodup_finRange _).map (fun _ _ h ↦ congrArg SegLenKey.idx h)
  have hsegs_nd : sortedSegs.Nodup :=
    (hperm_k.nodup_iff.mpr hkeys_nd).map (fun _ _ h ↦ SegLenKey.ext h)
  have hsegs_inc : sortedSegs.Pairwise (fun i j ↦ S[i.val].length ≤ S[j.val].length) := by
    rw [List.pairwise_map]
    refine hsort_k.imp fun {a b} hle ↦ ?_
    have hlex : segLenKeyToLex a ≤ segLenKeyToLex b := hle
    exact (Prod.Lex.toLex_le_toLex'.mp hlex).1
  have hsegs_mem : ∀ i : Fin S.length, i ∈ sortedSegs := by
    intro i
    exact List.mem_map.mpr ⟨⟨i⟩, hperm_k.mem_iff.mpr
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩), rfl⟩
  obtain ⟨hinter_nd, hinter_dec, hinter_mem, _, hloop_time⟩ :=
    pushDownLoop_spec hT_valid assoc hassoc_disj sortedSegs hsegs_nd hsegs_inc (fun _ ↦ [])
      (fun _ ↦ List.nodup_nil) (fun _ _ _ ↦ List.not_mem_nil) (fun _ ↦ List.Pairwise.nil)
      (fun _ _ h ↦ (List.not_mem_nil h).elim)
  have hinter_exact : ∀ (w : Fin T.numNodes) (j : Fin S.length),
      j ∈ inter w ↔ (∃ v ∈ assoc j, (T.sq v).toPath <+: (T.sq w).toPath) ∧
        (S[j.val].points ∩ (T.sq w).toSet).Nonempty := by
    intro w j
    have := hinter_mem w j
    simpa [hsegs_mem j] using this
  have hinter_card_le : ∀ w : Fin T.numNodes,
      (inter w).length ≤ lowDensityValue (segmentListToFinset S) := by
    intro w
    let Sf := segmentListToFinset S
    have hinj : Function.Injective (fun j : Fin S.length ↦ S[j.val]) := fun a b hab ↦
      (List.nodup_iff_injective_getElem.mp hnd) (a₁ := a) (a₂ := b) hab
    have hmap_nd : ((inter w).map fun j ↦ S[j.val]).Nodup := (hinter_nd w).map hinj
    have hsub : ((inter w).map fun j ↦ S[j.val]).toFinset ⊆
        segmentsIntersectingSet Sf (T.sq w).side (T.sq w).toSet := by
      intro s hs
      rw [List.mem_toFinset, List.mem_map] at hs
      rcases hs with ⟨j, hj, rfl⟩
      rcases (hinter_exact w j).mp hj with ⟨⟨v, hv, hvw⟩, hjw⟩
      have hcov := (hassoc_iff j v).mp hv
      have hv_side_le : (T.sq v).side ≤ S[j.val].length :=
        ((lemma_split_constant S[j.val] _).2.2.1 (T.sq v) hcov).2.1
      have hw_side_le : (T.sq w).side ≤ (T.sq v).side := by
        rw [CanonicalSquare.side_le_iff]
        have := hvw.length_le
        rwa [CanonicalSquare.toPath_length, CanonicalSquare.toPath_length] at this
      exact mem_segmentsIntersectingSet.mpr
        ⟨mem_segmentListToFinset.mpr (List.getElem_mem j.isLt), hw_side_le.trans hv_side_le, hjw⟩
    calc (inter w).length
        = ((inter w).map fun j ↦ S[j.val]).length := (List.length_map _).symm
      _ = ((inter w).map fun j ↦ S[j.val]).toFinset.card :=
          (List.toFinset_card_of_nodup hmap_nd).symm
      _ ≤ (segmentsIntersectingSet Sf (T.sq w).side (T.sq w).toSet).card :=
          Finset.card_le_card hsub
      _ ≤ lowDensityValue Sf :=
          CanonicalSquare.card_segmentsIntersecting_le (isLowDensity_lowDensityValue Sf) (T.sq w)
  have htotal_inter_le :
      totalInterLen inter ≤ T.numNodes * lowDensityValue (segmentListToFinset S) := by
    unfold totalInterLen
    calc ∑ w : Fin T.numNodes, (inter w).length
        ≤ ∑ _w : Fin T.numNodes, lowDensityValue (segmentListToFinset S) :=
          Finset.sum_le_sum fun w _ ↦ hinter_card_le w
      _ = T.numNodes * lowDensityValue (segmentListToFinset S) := by simp
  have hT_num' : T.numNodes ≤ 242 * S.length + 1 := by
    rw [List.length_map] at hT_num
    omega
  have hsum_assoc_pre : (preNodes.map fun nd ↦ nd.assoc.length).sum ≤ 121 * S.length := by
    -- Each `(nd, i)` with `i ∈ nd.assoc` injects into `(i, v)` with `v ∈ assoc i`.
    have hsum_eq : (preNodes.map fun nd ↦ nd.assoc.length).sum =
        ∑ i : Fin S.length, (assoc i).length := by
      let P : Finset (Fin preNodes.length × Fin S.length) :=
        Finset.univ.filter fun p ↦ p.2 ∈ preNodes[p.1.val].assoc
      have hcard1 : P.card = (preNodes.map fun nd ↦ nd.assoc.length).sum := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        have h1 : ∀ k : Fin preNodes.length,
            (∑ i : Fin S.length, if i ∈ preNodes[k.val].assoc then 1 else 0) =
              preNodes[k.val].assoc.length := by
          intro k
          rw [← Finset.card_filter]
          have hset : (Finset.univ.filter fun i : Fin S.length ↦ i ∈ preNodes[k.val].assoc) =
              preNodes[k.val].assoc.toFinset := by
            ext i; simp
          rw [hset, List.toFinset_card_of_nodup (hpre_inv _ (List.getElem_mem k.isLt)).1]
        simp_rw [h1]
        rw [← List.sum_ofFn]
        congr 1
        exact List.ext_getElem (by simp) (fun k hk1 hk2 ↦ by simp)
      have hcard2 : P.card = ∑ i : Fin S.length, (assoc i).length := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.card_filter]
        let A := Finset.univ.filter fun k : Fin preNodes.length ↦ i ∈ preNodes[k.val].assoc
        have hbij : A.card = (assoc i).toFinset.card := by
          refine Finset.card_bij
            (fun k _ ↦ Classical.choose (hT_sub preNodes[k.val] (List.getElem_mem k.isLt)))
            ?_ ?_ ?_
          · intro k hk
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rw [List.mem_toFinset, hassoc_mem]
            exact ⟨preNodes[k.val], List.getElem_mem k.isLt,
              (Classical.choose_spec (hT_sub preNodes[k.val] (List.getElem_mem k.isLt))).symm, hk⟩
          · intro k₁ _ k₂ _ heq
            have h1 := Classical.choose_spec (hT_sub preNodes[k₁.val] (List.getElem_mem k₁.isLt))
            have h2 := Classical.choose_spec (hT_sub preNodes[k₂.val] (List.getElem_mem k₂.isLt))
            rw [heq] at h1
            have hsq := h1.symm.trans h2
            have hnd_p : (preNodes.map PreNode.sq).Nodup := hpre_nd
            have hfin : (⟨k₁.val, by simp⟩ : Fin (preNodes.map PreNode.sq).length) =
                ⟨k₂.val, by simp⟩ :=
              (List.nodup_iff_injective_getElem.mp hnd_p) (by simpa using hsq)
            exact Fin.ext (Fin.mk.inj hfin)
          · intro v hv
            rw [List.mem_toFinset, hassoc_mem] at hv
            rcases hv with ⟨nd, hnd_m, hsq, hi⟩
            rcases List.getElem_of_mem hnd_m with ⟨k, hk, rfl⟩
            refine ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
            apply hT_valid.strictMono.injective
            rw [Classical.choose_spec (hT_sub preNodes[k] (List.getElem_mem hk)), hsq]
        rw [hbij, List.toFinset_card_of_nodup (hassoc_nd i)]
      rw [← hcard1, hcard2]
    rw [hsum_eq]
    calc ∑ i : Fin S.length, (assoc i).length
        ≤ ∑ _i : Fin S.length, 121 := Finset.sum_le_sum fun i _ ↦ hassoc_len i
      _ = 121 * S.length := by simp [mul_comm]
  have hsum_sorted_assoc : (sortedSegs.map fun i ↦ (assoc i).length).sum ≤ 121 * S.length := by
    calc (sortedSegs.map fun i ↦ (assoc i).length).sum
        ≤ (sortedSegs.map fun _ ↦ 121).sum := List.sum_le_sum (fun i _ ↦ hassoc_len i)
      _ = 121 * sortedSegs.length := by simp [List.sum_replicate, mul_comm]
      _ = 121 * S.length := by
          simp only [sortedSegs, List.length_map, sortedKeys, mergeSort_same_length, keys,
            List.length_finRange]
  have hQ_eq :
      ⟪buildPushedQuadtree S hS⟫ = { tree := T, assocNodes := assoc, inter := inter } := by
    simp [buildPushedQuadtree, pushDownPhase, inter, sortedSegs, sortedKeys, keys, assoc, T,
      preNodes]
  rw [hQ_eq]
  refine ⟨hT_valid, hT_num', fun i ↦ ⟨hassoc_nd i, hassoc_len i, hassoc_iff i⟩,
    fun w ↦ ⟨hinter_nd w, hinter_card_le w, hinter_dec w⟩, ?_, ?_, ?_⟩
  · -- Push-down completeness
    intro i j v hlen hv hjv
    rw [hinter_exact v j]
    refine ⟨?_, hjv⟩
    have hcov_i := (hassoc_iff i v).mp hv
    rcases exists_cover_ancestor (hS S[i.val] (List.getElem_mem i.isLt))
      (hS S[j.val] (List.getElem_mem j.isLt)) hlen hcov_i hjv with ⟨c₂, hc₂, _, _, hpre⟩
    rcases (hpre_mem c₂).mpr ⟨j, hc₂⟩ with ⟨nd, hnd_m, hnd_sq⟩
    rcases hT_sub nd hnd_m with ⟨u, hu⟩
    rw [hnd_sq] at hu
    exact ⟨u, (hassoc_iff j u).mpr (by rw [hu]; exact hc₂), by rw [hu]; exact hpre⟩
  · -- Space bound `≤ (242 n + 1) * (lam + 1)`
    calc T.numNodes + totalInterLen inter
        ≤ T.numNodes + T.numNodes * lowDensityValue (segmentListToFinset S) :=
          Nat.add_le_add_left htotal_inter_le _
      _ = T.numNodes * (lowDensityValue (segmentListToFinset S) + 1) := by ring
      _ ≤ (242 * S.length + 1) * (lowDensityValue (segmentListToFinset S) + 1) :=
          Nat.mul_le_mul_right _ hT_num'
  · -- Time bound `O(n log n + λ n)`
    have ht_all : (buildPushedQuadtree S hS).time =
        (preprocessSquares S hS).time +
        (buildCompressedQuadtree (preNodes.map PreNode.sq)).time +
        (buildAssocNodes preNodes T).time +
        (mergeSort keys).time +
        (pushDownLoop S T assoc sortedSegs (fun _ ↦ [])).time := by
      simp [buildPushedQuadtree, pushDownPhase, preNodes, T, assoc, keys, sortedKeys, sortedSegs,
        add_assoc]
    rw [ht_all]
    have hclog_242 := clog2_mul_add_le S.length
    have hclog_121 := clog2_121_le S.length
    have hclog_n : Nat.clog 2 S.length ≤ Nat.clog 2 (S.length + 1) :=
      Nat.clog_mono_right 2 (Nat.le_succ _)
    have ht_pre : (preprocessSquares S hS).time ≤
        121 * S.length * (Nat.clog 2 (S.length + 1) + 8) + 243 * S.length := by
      calc (preprocessSquares S hS).time
          ≤ 121 * S.length * Nat.clog 2 (121 * S.length) + 243 * S.length := hpre_time
        _ ≤ 121 * S.length * (Nat.clog 2 (S.length + 1) + 8) + 243 * S.length :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hclog_121) _
    have ht_tree : (buildCompressedQuadtree (preNodes.map PreNode.sq)).time ≤
        (242 * S.length + 1) * (Nat.clog 2 (S.length + 1) + 8) +
        (121 * S.length + 1) * (Nat.clog 2 (S.length + 1) + 8) +
        1210 * S.length + 7 := by
      rw [List.length_map] at hT_time
      have h1 : (2 * preNodes.length + 1) * Nat.clog 2 (2 * preNodes.length + 1) ≤
          (242 * S.length + 1) * (Nat.clog 2 (S.length + 1) + 8) :=
        Nat.mul_le_mul (by omega)
          ((Nat.clog_mono_right 2 (by omega)).trans hclog_242)
      have h2 : (preNodes.length + 1) * Nat.clog 2 (preNodes.length + 1) ≤
          (121 * S.length + 1) * (Nat.clog 2 (S.length + 1) + 8) :=
        Nat.mul_le_mul (by omega)
          ((Nat.clog_mono_right 2 (by omega : preNodes.length + 1 ≤ 242 * S.length + 1)).trans
            hclog_242)
      omega
    have ht_assoc : (buildAssocNodes preNodes T).time ≤
        121 * S.length * (Nat.clog 2 (S.length + 1) + 8) + 363 * S.length + 1 := by
      have h1 : preNodes.length * Nat.clog 2 preNodes.length ≤
          121 * S.length * (Nat.clog 2 (S.length + 1) + 8) :=
        Nat.mul_le_mul hpre_len ((Nat.clog_mono_right 2 hpre_len).trans hclog_121)
      omega
    have ht_sort : (mergeSort keys).time ≤ S.length * Nat.clog 2 (S.length + 1) := by
      have h := mergeSort_time keys
      have hklen : keys.length = S.length := by simp [keys]
      rw [hklen] at h
      exact h.trans (Nat.mul_le_mul_left _ hclog_n)
    have htotal0 : totalInterLen (fun (_ : Fin T.numNodes) ↦ ([] : List (Fin S.length))) = 0 := by
      simp [totalInterLen]
    have hpush_le : (pushDownLoop S T assoc sortedSegs (fun _ ↦ [])).time ≤
        121 * S.length + 5 * (242 * S.length + 1) * lowDensityValue (segmentListToFinset S) := by
      rw [htotal0, Nat.sub_zero] at hloop_time
      change (pushDownLoop S T assoc sortedSegs (fun _ ↦ [])).time ≤
        (sortedSegs.map fun i ↦ (assoc i).length).sum + 5 * totalInterLen inter at hloop_time
      have hmul : totalInterLen inter ≤
          (242 * S.length + 1) * lowDensityValue (segmentListToFinset S) :=
        htotal_inter_le.trans (Nat.mul_le_mul_right _ hT_num')
      have hmul5 : 5 * totalInterLen inter ≤
          5 * (242 * S.length + 1) * lowDensityValue (segmentListToFinset S) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left 5 hmul
      omega
    have hclog_le_n : Nat.clog 2 (S.length + 1) ≤ S.length + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr Nat.lt_two_pow_self.le
    nlinarith

/-! ### Section 3.4: Algorithm 2 (`alg:quadtree_3-approx`) and Theorem `thm:quadtree_3-approx` -/

private noncomputable def collectFromNode (S : List Segment) (round : ℕ) (minLen : ℝ) :
    List (Fin S.length) → (Fin S.length → ℕ) → List (Fin S.length) →
      TimeM ℕ ((Fin S.length → ℕ) × List (Fin S.length))
  | [], stamp, acc => return (stamp, acc)
  | j :: js, stamp, acc => do
    TimeM.tick 1
    if decide (minLen ≤ S[j.val].length) && decide (stamp j ≠ round) then
      collectFromNode S round minLen js (Function.update stamp j round) (j :: acc)
    else
      collectFromNode S round minLen js stamp acc

private lemma collectFromNode_spec {S : List Segment} (round : ℕ) (minLen : ℝ)
    (js : List (Fin S.length)) (stamp : Fin S.length → ℕ) (acc : List (Fin S.length))
    (hacc_nd : acc.Nodup) (hacc_stamp : ∀ j, j ∈ acc ↔ stamp j = round) :
    let res := ⟪collectFromNode S round minLen js stamp acc⟫
    res.2.Nodup ∧
    (∀ j, j ∈ res.2 ↔ res.1 j = round) ∧
    (∀ j, j ∈ res.2 ↔ (j ∈ js ∧ minLen ≤ S[j.val].length) ∨ j ∈ acc) ∧
    res.2.length ≤ acc.length + js.length ∧
    (collectFromNode S round minLen js stamp acc).time = js.length := by
  induction js generalizing stamp acc with
  | nil =>
    refine ⟨hacc_nd, hacc_stamp, fun j ↦ by simp [collectFromNode],
      by simp [collectFromNode], by simp [collectFromNode]⟩
  | cons j js ih =>
    simp only [collectFromNode, ret_bind, time_bind, time_tick, List.length_cons]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hj_not : j ∉ acc := fun h ↦ hc.2 ((hacc_stamp j).mp h)
      have hst' : ∀ k, k ∈ j :: acc ↔ Function.update stamp j round k = round := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [Function.update_of_ne hkj, List.mem_cons, hacc_stamp k]
          simp [hkj]
      obtain ⟨hnd', hst_res, hmem_res, hlen_res, htime_res⟩ :=
        ih (Function.update stamp j round) (j :: acc) (List.nodup_cons.mpr ⟨hj_not, hacc_nd⟩) hst'
      refine ⟨hnd', hst_res, ?_, by simp only [List.length_cons] at hlen_res; omega, by omega⟩
      intro k
      rw [hmem_res k]
      simp only [List.mem_cons]
      constructor
      · rintro (⟨h1, h2⟩ | rfl | h3)
        · exact Or.inl ⟨Or.inr h1, h2⟩
        · exact Or.inl ⟨Or.inl rfl, hc.1⟩
        · exact Or.inr h3
      · rintro (⟨rfl | h1, h2⟩ | h3)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inr h3)
    · obtain ⟨hnd', hst_res, hmem_res, hlen_res, htime_res⟩ := ih stamp acc hacc_nd hacc_stamp
      refine ⟨hnd', hst_res, ?_, by omega, by omega⟩
      intro k
      rw [hmem_res k]
      simp only [List.mem_cons]
      constructor
      · rintro (⟨h1, h2⟩ | h3)
        · exact Or.inl ⟨Or.inr h1, h2⟩
        · exact Or.inr h3
      · rintro (⟨rfl | h1, h2⟩ | h3)
        · have hst_j : stamp k = round := by
            by_contra hne
            exact hc (by simp [h2, hne])
          exact Or.inr ((hacc_stamp k).mpr hst_j)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h3

private noncomputable def collectFromNodes (S : List Segment) (Q : ConstructedQuadtree S)
    (round : ℕ) (minLen : ℝ) :
    List (Fin Q.tree.numNodes) → (Fin S.length → ℕ) → List (Fin S.length) →
      TimeM ℕ ((Fin S.length → ℕ) × List (Fin S.length))
  | [], stamp, acc => return (stamp, acc)
  | v :: vs, stamp, acc => do
    TimeM.tick 1
    let (stamp', acc') ← collectFromNode S round minLen (Q.inter v) stamp acc
    collectFromNodes S Q round minLen vs stamp' acc'

private lemma collectFromNodes_spec {S : List Segment} (Q : ConstructedQuadtree S)
    (round : ℕ) (minLen : ℝ) (vs : List (Fin Q.tree.numNodes))
    (stamp : Fin S.length → ℕ) (acc : List (Fin S.length))
    (hacc_nd : acc.Nodup) (hacc_stamp : ∀ j, j ∈ acc ↔ stamp j = round)
    (hstamp_lt : ∀ j, stamp j ≤ round) :
    let res := ⟪collectFromNodes S Q round minLen vs stamp acc⟫
    res.2.Nodup ∧
    (∀ j, j ∈ res.2 ↔ res.1 j = round) ∧
    (∀ j, res.1 j ≤ round) ∧
    (∀ j, j ∈ res.2 ↔ (∃ v ∈ vs, j ∈ Q.inter v ∧ minLen ≤ S[j.val].length) ∨ j ∈ acc) ∧
    res.2.length ≤ acc.length + (vs.map fun v ↦ (Q.inter v).length).sum ∧
    (collectFromNodes S Q round minLen vs stamp acc).time =
      vs.length + (vs.map fun v ↦ (Q.inter v).length).sum := by
  induction vs generalizing stamp acc with
  | nil =>
    refine ⟨hacc_nd, hacc_stamp, hstamp_lt, fun j ↦ by simp [collectFromNodes],
      by simp [collectFromNodes], by simp [collectFromNodes]⟩
  | cons v vs ih =>
    obtain ⟨h1_nd, h1_st, h1_mem, h1_len, h1_time⟩ :=
      collectFromNode_spec round minLen (Q.inter v) stamp acc hacc_nd hacc_stamp
    have h1_le : ∀ j, ⟪collectFromNode S round minLen (Q.inter v) stamp acc⟫.1 j ≤ round := by
      -- Prove stamp monotonicity directly by induction on `js`.
      have hmono : ∀ (js : List (Fin S.length)) (st : Fin S.length → ℕ) (ac : List (Fin S.length)),
          (∀ j, st j ≤ round) →
          ∀ j, ⟪collectFromNode S round minLen js st ac⟫.1 j ≤ round := by
        intro js
        induction js with
        | nil => intro st ac hst j; simpa [collectFromNode] using hst j
        | cons a as iha =>
          intro st ac hst j
          simp only [collectFromNode, ret_bind]
          split_ifs
          · apply iha
            intro k
            by_cases hka : k = a
            · subst hka; simp
            · rw [Function.update_of_ne hka]; exact hst k
          · exact iha st ac hst j
      exact hmono (Q.inter v) stamp acc hstamp_lt
    let p1 := ⟪collectFromNode S round minLen (Q.inter v) stamp acc⟫
    obtain ⟨h2_nd, h2_st, h2_le, h2_mem, h2_len, h2_time⟩ := ih p1.1 p1.2 h1_nd h1_st h1_le
    dsimp only [p1] at h2_len h2_time
    simp only [collectFromNodes, ret_bind, time_bind, time_tick,
      List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨h2_nd, h2_st, h2_le, ?_, by omega, by omega⟩
    intro j
    rw [h2_mem j, h1_mem j]
    constructor
    · rintro (⟨u, hu, hj, hlen⟩ | ⟨hj, hlen⟩ | hacc)
      · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, hj, hlen⟩
      · exact Or.inl ⟨v, List.mem_cons_self, hj, hlen⟩
      · exact Or.inr hacc
    · rintro (⟨u, hu, hj, hlen⟩ | hacc)
      · rcases List.mem_cons.mp hu with rfl | hus
        · exact Or.inr (Or.inl ⟨hj, hlen⟩)
        · exact Or.inl ⟨u, hus, hj, hlen⟩
      · exact Or.inr (Or.inr hacc)

private noncomputable def queryLoop (S : List Segment) (Q : ConstructedQuadtree S) :
    List (Fin S.length) → (Fin S.length → ℕ) → ℕ → TimeM ℕ ℕ
  | [], _, best => return best
  | i :: is, stamp, best => do
    let round := i.val + 1
    let (stamp', cand) ← collectFromNodes S Q round S[i.val].length (Q.assocNodes i) stamp []
    let m ← maxBallCountTime (cand.map fun j ↦ S[j.val]) (balls3Approx S[i.val])
    queryLoop S Q is stamp' (max best m)

private noncomputable def queryCandSet (S : List Segment) (Q : ConstructedQuadtree S)
    (i : Fin S.length) : Finset Segment := by
  classical
  exact (segmentListToFinset S).filter fun s' ↦
    ∃ j : Fin S.length, S[j.val] = s' ∧ S[i.val].length ≤ S[j.val].length ∧
      ∃ v ∈ Q.assocNodes i, j ∈ Q.inter v

private lemma queryLoop_spec {S : List Segment} (hnd : S.Nodup) (Q : ConstructedQuadtree S)
    (hQ_assoc_len : ∀ i, (Q.assocNodes i).length ≤ 121)
    (hQ_inter_len : ∀ w, (Q.inter w).length ≤ lowDensityValue (segmentListToFinset S))
    (idxs : List (Fin S.length))
    (hidxs_inc : idxs.Pairwise (fun a b ↦ a.val < b.val))
    (stamp : Fin S.length → ℕ) (best : ℕ)
    (hstamp_lt : ∀ i ∈ idxs, ∀ j, stamp j < i.val + 1)
    (hbest_le : best ≤ lowDensityValue (segmentListToFinset S)) :
    let lam := lowDensityValue (segmentListToFinset S)
    let ret := ⟪queryLoop S Q idxs stamp best⟫
    best ≤ ret ∧
    ret ≤ lam ∧
    (∀ i ∈ idxs,
      ∀ B ∈ balls3Approx S[i.val], (intersectingSegments (queryCandSet S Q i) B).card ≤ ret) ∧
    (queryLoop S Q idxs stamp best).time ≤
      idxs.length * (5880721 * lam + 48721) := by
  classical
  dsimp only
  induction idxs generalizing stamp best with
  | nil =>
    refine ⟨le_rfl, hbest_le, fun _ h ↦ (List.not_mem_nil h).elim, by simp [queryLoop]⟩
  | cons i is ih =>
    rw [List.pairwise_cons] at hidxs_inc
    have hst_i : ∀ j, stamp j < i.val + 1 := hstamp_lt i List.mem_cons_self
    have hacc_st : ∀ j, j ∈ ([] : List (Fin S.length)) ↔ stamp j = i.val + 1 := by
      intro j; simp [Nat.ne_of_lt (hst_i j)]
    obtain ⟨hc_nd, _, hc_st_le, hc_mem, hc_len, hc_time⟩ :=
      collectFromNodes_spec Q (i.val + 1) S[i.val].length (Q.assocNodes i) stamp []
        List.nodup_nil hacc_st (fun j ↦ (hst_i j).le)
    let p1 := ⟪collectFromNodes S Q (i.val + 1) S[i.val].length (Q.assocNodes i) stamp []⟫
    let candSegs := p1.2.map fun j ↦ S[j.val]
    let lam := lowDensityValue (segmentListToFinset S)
    have hinj : Function.Injective (fun j : Fin S.length ↦ S[j.val]) := fun a b hab ↦
      (List.nodup_iff_injective_getElem.mp hnd) (a₁ := a) (a₂ := b) hab
    have hcand_nd : candSegs.Nodup := hc_nd.map hinj
    have hsum_inter : ((Q.assocNodes i).map fun v ↦ (Q.inter v).length).sum ≤ 121 * lam := by
      calc ((Q.assocNodes i).map fun v ↦ (Q.inter v).length).sum
          ≤ ((Q.assocNodes i).map fun _ ↦ lam).sum := List.sum_le_sum (fun v _ ↦ hQ_inter_len v)
        _ = (Q.assocNodes i).length * lam := by simp [List.sum_replicate]
        _ ≤ 121 * lam := Nat.mul_le_mul_right lam (hQ_assoc_len i)
    have hcand_len : candSegs.length ≤ 121 * lam := by
      rw [List.length_map]
      simp only [List.length_nil, zero_add] at hc_len
      exact hc_len.trans hsum_inter
    let m := ⟪maxBallCountTime candSegs (balls3Approx S[i.val])⟫
    have hm_le : m ≤ lam := by
      apply maxBallCountTime_ret_le
      intro B _
      rw [countIntersectingTime_ret_nodup hcand_nd B]
      have hsub : intersectingSegments (segmentListToFinset candSegs) B ⊆
          intersectingSegments (segmentListToFinset S) B := by
        intro s hs
        rw [mem_intersectingSegments] at hs ⊢
        refine ⟨?_, hs.2⟩
        rw [mem_segmentListToFinset] at hs ⊢
        rcases List.mem_map.mp hs.1 with ⟨j, _, rfl⟩
        exact List.getElem_mem j.isLt
      exact (Finset.card_le_card hsub).trans
        ((isLowDensity_lowDensityValue (segmentListToFinset S)).card_le B)
    have hm_time : (maxBallCountTime candSegs (balls3Approx S[i.val])).time ≤
        48600 * (121 * lam + 1) := by
      have ht := maxBallCountTime_time candSegs (balls3Approx S[i.val])
      rw [balls3Approx_length] at ht
      exact ht.le.trans (Nat.mul_le_mul_left 48600 (Nat.add_le_add_right hcand_len 1))
    have hst_next : ∀ k ∈ is, ∀ j, p1.1 j < k.val + 1 := by
      intro k hk j
      have h1 : p1.1 j ≤ i.val + 1 := hc_st_le j
      have h2 := hidxs_inc.1 k hk
      omega
    obtain ⟨hih_ge, hih_le, hih_cand, hih_time⟩ :=
      ih hidxs_inc.2 p1.1 (max best m) hst_next (max_le hbest_le hm_le)
    simp only [queryLoop, ret_bind, time_bind, List.length_cons]
    refine ⟨le_trans (le_max_left best m) hih_ge, hih_le, ?_, ?_⟩
    · intro k hk B hB
      rcases List.mem_cons.mp hk with rfl | hks
      · have hcand_eq : queryCandSet S Q k = segmentListToFinset candSegs := by
          ext s'
          simp only [queryCandSet, Finset.mem_filter, mem_segmentListToFinset, candSegs,
            List.mem_map]
          constructor
          · rintro ⟨_, j, rfl, hlen, v, hv, hjv⟩
            exact ⟨j, (hc_mem j).mpr (Or.inl ⟨v, hv, hjv, hlen⟩), rfl⟩
          · rintro ⟨j, hj, rfl⟩
            have hm := (hc_mem j).mp hj
            simp only [List.not_mem_nil, or_false] at hm
            rcases hm with ⟨v, hv, hjv, hlen⟩
            exact ⟨List.getElem_mem j.isLt, j, rfl, hlen, v, hv, hjv⟩
        rw [hcand_eq, ← countIntersectingTime_ret_nodup hcand_nd B]
        exact le_trans (le_trans (maxBallCountTime_ret_ge hB) (le_max_right best m)) hih_ge
      · exact hih_cand k hks B hB
    · have hcoll_time : (collectFromNodes S Q (i.val + 1) S[i.val].length
          (Q.assocNodes i) stamp []).time ≤ 121 + 121 * lam := by
        have := hQ_assoc_len i
        omega
      dsimp only [p1, candSegs, m, lam] at hcoll_time hm_time hih_time
      change (collectFromNodes S Q (i.val + 1) S[i.val].length (Q.assocNodes i) stamp []).time +
        ((maxBallCountTime (⟪collectFromNodes S Q (i.val + 1) S[i.val].length
          (Q.assocNodes i) stamp []⟫.2.map fun j ↦ S[j.val]) (balls3Approx S[i.val])).time +
          (queryLoop S Q is ⟪collectFromNodes S Q (i.val + 1) S[i.val].length
            (Q.assocNodes i) stamp []⟫.1
            (max best ⟪maxBallCountTime (⟪collectFromNodes S Q (i.val + 1) S[i.val].length
              (Q.assocNodes i) stamp []⟫.2.map fun j ↦ S[j.val])
              (balls3Approx S[i.val])⟫)).time) ≤
        (is.length + 1) * (5880721 * lowDensityValue (segmentListToFinset S) + 48721)
      have hstep : 121 + 121 * lowDensityValue (segmentListToFinset S) +
          48600 * (121 * lowDensityValue (segmentListToFinset S) + 1) =
          5880721 * lowDensityValue (segmentListToFinset S) + 48721 := by ring
      have hmul : (is.length + 1) * (5880721 * lowDensityValue (segmentListToFinset S) + 48721) =
          (5880721 * lowDensityValue (segmentListToFinset S) + 48721) +
            is.length * (5880721 * lowDensityValue (segmentListToFinset S) + 48721) := by ring
      omega

/-- Algorithm 2 (`alg:quadtree_3-approx`, `main.tex:498-516`) for segments whose `Q_s` squares lie
in `(0, 1)²`. -/
noncomputable def algQuadtree3Approx (S : List Segment) (hS : ∀ s ∈ S, s.InOpenUnitSquareQs) :
    TimeM ℕ ℕ := do
  let Q ← buildPushedQuadtree S hS
  TimeM.tick S.length
  queryLoop S Q (List.finRange S.length) (fun _ ↦ 0) 0

/-- Theorem `thm:quadtree_3-approx` (unit-square normalized input, `main.tex:518-528`):
`algQuadtree3Approx` computes a 3-approximation of `lowDensityValue (segmentListToFinset S)` in
`O(n log n + λ n)` time. -/
theorem thm_quadtree_3_approx_unitSquare {S : List Segment} (hnd : S.Nodup)
    (hS : ∀ s ∈ S, s.InOpenUnitSquareQs) :
    let Sf := segmentListToFinset S
    let lam := lowDensityValue Sf
    let n := S.length
    IsApproxLowDensity 3 Sf ⟪algQuadtree3Approx S hS⟫ ∧
      (algQuadtree3Approx S hS).time ≤
        606 * n * Nat.clog 2 (n + 1) + 5881931 * lam * n + 5 * lam + 55722 * n + 30 := by
  classical
  dsimp only
  let Sf := segmentListToFinset S
  let lam := lowDensityValue Sf
  let Q := ⟪buildPushedQuadtree S hS⟫
  obtain ⟨hT_valid, _, hQ_assoc, hQ_inter, hQ_comp, _, hQ_time⟩ :=
    lemma_quadtree_construction hnd hS
  have hfin_inc : (List.finRange S.length).Pairwise (fun a b ↦ a.val < b.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using hij
  obtain ⟨_, hret_le, hret_cand, hq_time⟩ :=
    queryLoop_spec hnd Q (fun i ↦ (hQ_assoc i).2.1) (fun w ↦ (hQ_inter w).2.1)
      (List.finRange S.length) hfin_inc (fun _ ↦ 0) 0 (fun i _ _ ↦ Nat.succ_pos i.val)
      (Nat.zero_le _)
  have hret_eq : ⟪algQuadtree3Approx S hS⟫ =
      ⟪queryLoop S Q (List.finRange S.length) (fun _ ↦ 0) 0⟫ := by
    simp [algQuadtree3Approx, Q]
  rw [hret_eq]
  constructor
  · rw [isApproxLowDensity_iff]
    refine ⟨?_, hret_le⟩
    by_cases hne : Sf.Nonempty
    · rcases lemma_same_size Sf hne with ⟨Bopt, hopt, s, hs, hinter, hlen, _⟩
      have hopt' := (isOptimalBall_iff Sf lam Bopt).mp hopt
      have hs_mem : s ∈ S := mem_segmentListToFinset.mp hs
      rcases List.getElem_of_mem hs_mem with ⟨idx, hidx, rfl⟩
      let i : Fin S.length := ⟨idx, hidx⟩
      have hc : Bopt.center ∈ squareQs S[i.val] :=
        stadium_subset_squareQs S[i.val]
          (optimalBall_subset_stadium hinter hlen.symm Bopt.center_mem_toSet)
      rcases optimalBall_covered_by_three_balls3Approx hc hlen.symm with ⟨f, hfmem, hfsub⟩
      let candSet : Finset Segment :=
        Sf.filter fun s' ↦
          ∃ j : Fin S.length, S[j.val] = s' ∧ S[i.val].length ≤ S[j.val].length ∧
            ∃ v ∈ Q.assocNodes i, j ∈ Q.inter v
      have hsub : intersectingSegments Sf Bopt ⊆
          (Finset.univ : Finset (Fin 3)).biUnion (fun k ↦ intersectingSegments candSet (f k)) := by
        intro s' hs'
        rw [mem_intersectingSegments] at hs'
        have hs'i := (Segment.densityIntersects_iff s' Bopt).mp hs'.2
        rcases hs'i.2 with ⟨x, hxs', hxBopt⟩
        have hxU := hfsub hxBopt
        simp only [Set.mem_iUnion] at hxU
        rcases hxU with ⟨k, hxk⟩
        -- Show `s' ∈ candSet` using `Bopt.toSet ⊆ Q_{S[i]} ⊆ ⋃ c ∈ 𝒞_{S[i]}, c.toSet`.
        have hxQs : x ∈ squareQs S[i.val] :=
          stadium_subset_squareQs S[i.val] (optimalBall_subset_stadium hinter hlen.symm hxBopt)
        have hxCov :=
          (lemma_split_constant S[i.val] (hS S[i.val] (List.getElem_mem i.isLt))).2.2.2.1 hxQs
        rcases Set.mem_iUnion₂.mp hxCov with ⟨c, hc_mem, hxc⟩
        have hlen_ge : S[i.val].length ≤ s'.length := by
          change S[idx].length ≤ s'.length; rw [hlen]; exact hs'i.1
        rcases List.getElem_of_mem (mem_segmentListToFinset.mp hs'.1) with ⟨jidx, hjidx, rfl⟩
        let j : Fin S.length := ⟨jidx, hjidx⟩
        -- Obtain `v : Fin Q.tree.numNodes` with `Q.tree.sq v = c` via `hQ_assoc`.
        have hex_v : ∃ v : Fin Q.tree.numNodes, Q.tree.sq v = c := by
          -- Every `c ∈ 𝒞_{S[i]}` lies in `Q.tree` because `Q.tree` contains all preprocessed
          -- squares.
          have h1 := (lemma_preprocessing_complexity S hS).2.2.1 c
          rcases h1.mpr ⟨i, hc_mem⟩ with ⟨nd, hnd_m, hnd_sq⟩
          have h2 := (clemma_quadtree_from_squares
            (⟪preprocessSquares S hS⟫.map PreNode.sq)).2.2.1 c
            (List.mem_map.mpr ⟨nd, hnd_m, hnd_sq⟩)
          simpa [Q, buildPushedQuadtree] using h2
        rcases hex_v with ⟨v, hv_sq⟩
        have hv_assoc : v ∈ Q.assocNodes i := ((hQ_assoc i).2.2 v).mpr (by rw [hv_sq]; exact hc_mem)
        have hj_inter : j ∈ Q.inter v :=
          hQ_comp i j v hlen_ge hv_assoc ⟨x, hxs', by rw [hv_sq]; exact hxc⟩
        rw [Finset.mem_biUnion]
        refine ⟨k, Finset.mem_univ k, ?_⟩
        rw [mem_intersectingSegments, Segment.densityIntersects_iff]
        refine ⟨Finset.mem_filter.mpr ⟨hs'.1, j, rfl, hlen_ge, v, hv_assoc, hj_inter⟩, ?_,
          ⟨x, hxs', hxk⟩⟩
        rw [balls3Approx_radius (hfmem k), Segment.coe_nnlength, hlen]
        exact hs'i.1
      have hcard : lam ≤ ∑ k : Fin 3, (intersectingSegments candSet (f k)).card := by
        rw [← hopt'.2]
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc lam
          ≤ ∑ k : Fin 3, (intersectingSegments candSet (f k)).card := hcard
        _ ≤ ∑ _k : Fin 3, ⟪queryLoop S Q (List.finRange S.length) (fun _ ↦ 0) 0⟫ :=
            Finset.sum_le_sum fun k _ ↦ by
              have hq := hret_cand i (List.mem_finRange i) (f k) (hfmem k)
              have hce : candSet = queryCandSet S Q i := by
                ext x; simp [candSet, queryCandSet, Sf]
              rwa [hce]
        _ = 3 * ⟪queryLoop S Q (List.finRange S.length) (fun _ ↦ 0) 0⟫ := by simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change lowDensityValue Sf ≤ 3 * _
      rw [hne, lowDensityValue_empty]
      exact Nat.zero_le _
  · simp only [algQuadtree3Approx, time_bind, time_tick]
    rw [List.length_finRange] at hq_time
    change (buildPushedQuadtree S hS).time +
      (S.length + (queryLoop S Q (List.finRange S.length) (fun _ ↦ 0) 0).time) ≤ _
    nlinarith

/-- Linear-time similarity scaling of a list of segments (`1` tick per segment). -/
noncomputable def scaleListTime (α : ℝ) (t : Point) : List Segment → TimeM ℕ (List Segment)
  | [] => return []
  | s :: rest => do
    TimeM.tick 1
    let tail ← scaleListTime α t rest
    return s.scaleTranslate α t :: tail

private lemma scaleListTime_ret (α : ℝ) (t : Point) (S : List Segment) :
    ⟪scaleListTime α t S⟫ = S.map (Segment.scaleTranslate α t) := by
  induction S with
  | nil => rfl
  | cons s rest ih => simp [scaleListTime, ih]

private lemma scaleListTime_time (α : ℝ) (t : Point) (S : List Segment) :
    (scaleListTime α t S).time = S.length := by
  induction S with
  | nil => rfl
  | cons s rest ih =>
    simp only [scaleListTime, time_bind, time_tick, time_pure, List.length_cons, ih]
    omega

/-- Full Algorithm 2 (`alg:quadtree_3-approx`, `main.tex:498-528`) for arbitrary non-degenerate
segments in `ℝ²`: uniformly scales and translates `S` so every `Q_s ⊂ (0, 1)²` in `O(n)` time,
then invokes `algQuadtree3Approx`. -/
noncomputable def algQuadtree3ApproxGeneral (S : List Segment)
    (hnondeg : ∀ s ∈ S, s.IsNonDegenerate) : TimeM ℕ ℕ := by
  classical
  have hsc := exists_scaling_Qs_subset_openUnitSquare (segmentListToFinset S)
  let α := Classical.choose hsc
  have hα_spec := Classical.choose_spec hsc
  have hα : 0 < α := hα_spec.1
  let t := Classical.choose hα_spec.2
  have ht_spec := Classical.choose_spec hα_spec.2
  exact do
    let S' ← scaleListTime α t S
    have hS' : ∀ s' ∈ S.map (Segment.scaleTranslate α t), s'.InOpenUnitSquareQs := by
      intro s' hs'
      rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
      rw [Segment.inOpenUnitSquareQs_iff]
      refine ⟨?_, ht_spec.1 s (mem_segmentListToFinset.mpr hs)⟩
      rw [Segment.isNonDegenerate_iff, Segment.length_scaleTranslate hα]
      exact mul_pos hα ((Segment.isNonDegenerate_iff s).mp (hnondeg s hs))
    algQuadtree3Approx (S.map (Segment.scaleTranslate α t)) hS'

/-- Theorem `thm:quadtree_3-approx` (`main.tex:518-528`): given any duplicate-free list `S` of
non-degenerate segments in `ℝ²`, `algQuadtree3ApproxGeneral` computes a 3-approximation of the
`λ`-low-density value of `S` in `O(n log n + λ n)` time. -/
theorem thm_quadtree_3_approx {S : List Segment} (hnd : S.Nodup)
    (hnondeg : ∀ s ∈ S, s.IsNonDegenerate) :
    let Sf := segmentListToFinset S
    let lam := lowDensityValue Sf
    let n := S.length
    IsApproxLowDensity 3 Sf ⟪algQuadtree3ApproxGeneral S hnondeg⟫ ∧
      (algQuadtree3ApproxGeneral S hnondeg).time ≤
        606 * n * Nat.clog 2 (n + 1) + 5881931 * lam * n + 5 * lam + 55723 * n + 30 := by
  classical
  dsimp only
  have hsc := exists_scaling_Qs_subset_openUnitSquare (segmentListToFinset S)
  let α := Classical.choose hsc
  have hα_spec := Classical.choose_spec hsc
  have hα : 0 < α := hα_spec.1
  let t := Classical.choose hα_spec.2
  have ht_spec := Classical.choose_spec hα_spec.2
  let S' := S.map (Segment.scaleTranslate α t)
  have hS'_nd : S'.Nodup := hnd.map (Segment.scaleTranslate_injective hα t)
  have hS' : ∀ s' ∈ S', s'.InOpenUnitSquareQs := by
    intro s' hs'
    rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
    rw [Segment.inOpenUnitSquareQs_iff]
    refine ⟨?_, ht_spec.1 s (mem_segmentListToFinset.mpr hs)⟩
    rw [Segment.isNonDegenerate_iff, Segment.length_scaleTranslate hα]
    exact mul_pos hα ((Segment.isNonDegenerate_iff s).mp (hnondeg s hs))
  have hset_eq : segmentListToFinset S' = imageScaleTranslate (segmentListToFinset S) α t := by
    ext s'
    simp only [mem_segmentListToFinset, mem_imageScaleTranslate, S', List.mem_map]
  have hld_eq : lowDensityValue (segmentListToFinset S') =
      lowDensityValue (segmentListToFinset S) := by
    rw [hset_eq, ht_spec.2]
  obtain ⟨happrox, htime⟩ := thm_quadtree_3_approx_unitSquare hS'_nd hS'
  have hret_eq : ⟪algQuadtree3ApproxGeneral S hnondeg⟫ = ⟪algQuadtree3Approx S' hS'⟫ := by
    unfold algQuadtree3ApproxGeneral
    simp only [ret_bind]
    rfl
  have htime_eq : (algQuadtree3ApproxGeneral S hnondeg).time =
      S.length + (algQuadtree3Approx S' hS').time := by
    unfold algQuadtree3ApproxGeneral
    simp only [time_bind, scaleListTime_time]
    rfl
  rw [hret_eq, htime_eq]
  rw [isApproxLowDensity_iff] at happrox ⊢
  rw [hld_eq] at happrox htime
  have hlen' : S'.length = S.length := List.length_map _
  rw [hlen'] at htime
  exact ⟨happrox, by omega⟩

end Papers.arxiv_2211_07039
