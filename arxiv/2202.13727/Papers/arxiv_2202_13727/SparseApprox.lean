module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eiichiro Sato, "Improved Combinatorial
   Approximation Algorithms for MAX CUT in Sparse Graphs", arXiv:2202.13727,
   https://arxiv.org/abs/2202.13727. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13727.SparseApproxThm3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# General-Graph Approximation Algorithm (Theorem 2, Corollary 1) and Non-Vacuity Witnesses

This module implements and verifies the `O(nm)`-time combinatorial Max-Cut approximation algorithm
from Section 4 of `arXiv:2202.13727`, derives Corollary 1 for bounded-degree graphs, and provides
concrete non-degenerate joint non-vacuity witnesses for all main results in the paper.

## Main definitions

* `maxCutThm2`: `O(nm)`-time combinatorial Max-Cut approximation algorithm (Theorem 2).
* `pawGraph`: the 4-vertex paw graph (`K₃` plus one pendant edge) witnessing Lemma 4.

## Main results

* `theorem_2_approx`: **Theorem 2** (`thm2`), achieving ratio `1/2 + n / (2m)` in
  `≤ 1600 * n * m` ticks on connected graphs with `n ≤ m`.
* `theorem_2_approx_unified`: unified version achieving `min 1 (1/2 + n / (2m))` on all connected
  graphs with `1 ≤ m` (including trees).
* `corollary_1_max_degree`: **Corollary 1** (`col1`), achieving ratio `1/2 + 1 / Δ` in
  `≤ 1600 * n * m` ticks on connected graphs with `1 ≤ m` and maximum degree at most `Δ ≥ 2`.
* `corollary_1_max_degree_unified`: unified version achieving `min 1 (1/2 + 1 / Δ)` for `Δ ≥ 1`.
* `nonvacuity_main_theorems_K4`: concrete joint witness on `K₄` satisfying all hypotheses of
  Lemmas 1–3, Theorems 1–3, and Corollaries 1–3.
* `nonvacuity_lemma_4_paw`: concrete joint witness on `pawGraph` satisfying all hypotheses of
  Lemma 4 with non-empty disjoint fixed sets.
-/

public section

namespace Papers.arxiv_2202_13727

open Cslib.Algorithms.Lean

section Theorem2AndCorollary1

/-- `O(nm)`-time combinatorial Max-Cut approximation algorithm from Theorem 2
(`arXiv:2202.13727`, Section 4). -/
def maxCutThm2 {n : ℕ} (adj : Vector (List (Fin n)) n) : TimeM ℕ (Vector Bool n) := do
  let comps ← buildTBD adj
  let compId ← buildCompId comps
  let lastTree ← isLastCompTree adj compId comps
  if !lastTree then
    solveLastCB adj comps compId
  else
    let k₀ ← findMaxEvenCycleFreeSuffix adj compId comps
    if k₀ == 0 then
      solveWholeECF adj
    else
      let opt ← getCompAt comps (k₀ - 1)
      match opt with
      | none => do
        let init0 ← vinit n false
        extendFromSuffixCut adj comps comps.length init0
      | some cPrev =>
        if cPrev.isIOC then
          solveMergeIOCThm2 adj comps compId k₀ cPrev.verts
        else
          solveMergeCB adj comps compId k₀ cPrev.verts

private theorem comps_sum_and_len_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (comps : List (TBDComp n)) (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps))
    (hnd : ∀ c ∈ comps, c.verts.Nodup ∧ c.verts ≠ []) :
    (comps.map fun c => c.verts.length).sum = n ∧ comps.length ≤ n := by
  have hlenH : (tbdFinsets comps).length = comps.length := tbdFinsets_length comps
  have hsum : (comps.map fun c => c.verts.length).sum =
      ((tbdFinsets comps).map Finset.card).sum := by
    have hmap : comps.map (fun c => c.verts.length) = (tbdFinsets comps).map Finset.card := by
      refine List.ext_getElem (by simp [hlenH]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map]
      have hi_c : i < comps.length := by simpa using hi1
      have hi_H : i < (tbdFinsets comps).length := by omega
      rw [tbdFinsets_getElem comps i hi_H,
        List.toFinset_card_of_nodup (hnd (comps[i]'hi_c) (List.getElem_mem hi_c)).1]
    rw [hmap]
  have hfold_mem : ∀ (L : List (Finset (Fin n))) (x : Fin n),
      x ∈ L.foldr (· ∪ ·) (∅ : Finset (Fin n)) ↔ ∃ s ∈ L, x ∈ s := by
    intro L x
    induction L with
    | nil => simp
    | cons s ss ih => simp [ih]
  have hfold_card : ∀ (L : List (Finset (Fin n))), L.Pairwise Disjoint →
      (L.map Finset.card).sum = (L.foldr (· ∪ ·) (∅ : Finset (Fin n))).card := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons s ss ih =>
      intro hpw
      obtain ⟨hdisj, hpw'⟩ := List.pairwise_cons.mp hpw
      have hd : Disjoint s (ss.foldr (· ∪ ·) (∅ : Finset (Fin n))) := by
        rw [Finset.disjoint_left]
        intro x hxs hxss
        obtain ⟨t, ht, hxt⟩ := (hfold_mem ss x).mp hxss
        exact Finset.disjoint_left.mp (hdisj t ht) hxs hxt
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [Finset.card_union_of_disjoint hd, ih hpw']
  have huniv : (tbdFinsets comps).foldr (· ∪ ·) (∅ : Finset (Fin n)) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, hfold_mem]
    exact htbd.cover x
  have hcov : ((tbdFinsets comps).map Finset.card).sum = n := by
    rw [hfold_card _ htbd.pairwise_disjoint, huniv, Finset.card_univ, Fintype.card_fin]
  have hle_gen : ∀ L : List (TBDComp n), (∀ c ∈ L, 1 ≤ c.verts.length) →
      L.length ≤ (L.map fun c => c.verts.length).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons c cs ih =>
      intro hge1
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := hge1 c List.mem_cons_self
      have h2 := ih fun x hx => hge1 x (List.mem_cons_of_mem c hx)
      omega
  have hle := hle_gen comps fun c hc => List.length_pos_of_ne_nil (hnd c hc).2
  omega

private theorem comps_disjoint {n : ℕ} {G : SimpleGraph (Fin n)}
    (comps : List (TBDComp n)) (htbd : IsTreeBipartiteDecomp G (tbdFinsets comps)) :
    comps.Pairwise fun c₁ c₂ => Disjoint c₁.verts.toFinset c₂.verts.toFinset := by
  have hlenH : (tbdFinsets comps).length = comps.length := tbdFinsets_length comps
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h1 := tbdFinsets_getElem comps i (by omega)
  have h2 := tbdFinsets_getElem comps j (by omega)
  rw [← h1, ← h2]
  exact htbd.disjoint_getElem (by omega) (by omega) (Nat.ne_of_lt hij)

private theorem mul_le_nm {c m n : ℕ} (hn1 : 1 ≤ n) : c * m ≤ c * (n * m) := by
  have := Nat.mul_le_mul_right m (Nat.mul_le_mul_left c hn1)
  simpa [Nat.mul_assoc] using this

private theorem combine_thm2_linear_time {t1 t2 t3 t4 t5 t6 adjSz n m : ℕ}
    (h1 : t1 ≤ 17 * adjSz + 85 * n + 35)
    (h2 : t2 ≤ 5 * n + 3)
    (h3 : t3 ≤ 2 * adjSz + 4 * n + 5)
    (h4 : t4 ≤ 2 * adjSz + 6 * n + 3)
    (h5 : t5 ≤ n)
    (h6 : t6 ≤ 800 * m)
    (hadj : adjSz = 2 * m) (hn : n ≤ m + 1) (hm : 1 ≤ m) (hn1 : 1 ≤ n) :
    t1 + (t2 + (t3 + (t4 + (t5 + t6)))) ≤ 1600 * n * m := by
  have hlin : t1 + (t2 + (t3 + (t4 + (t5 + t6)))) ≤ 1600 * m := by omega
  have hnm : 1600 * m ≤ 1600 * (n * m) := mul_le_nm hn1
  have hassoc : 1600 * n * m = 1600 * (n * m) := by ring
  omega

private theorem combine_thm2_ioc_time {t1 t2 t3 t4 t5 t6 adjSz n m : ℕ}
    (h1 : t1 ≤ 17 * adjSz + 85 * n + 35)
    (h2 : t2 ≤ 5 * n + 3)
    (h3 : t3 ≤ 2 * adjSz + 4 * n + 5)
    (h4 : t4 ≤ 2 * adjSz + 6 * n + 3)
    (h5 : t5 ≤ n)
    (h6 : t6 ≤ 1100 * n * m)
    (hadj : adjSz = 2 * m) (hn : n ≤ m + 1) (hm : 1 ≤ m) (hn1 : 1 ≤ n) :
    t1 + (t2 + (t3 + (t4 + (t5 + t6)))) ≤ 1600 * n * m := by
  have hpre : t1 + t2 + t3 + t4 + t5 ≤ 500 * m := by omega
  have hpre_nm : 500 * m ≤ 500 * (n * m) := mul_le_nm hn1
  have h1 : 1100 * n * m = 1100 * (n * m) := by ring
  have h2 : 1600 * n * m = 1600 * (n * m) := by ring
  omega

private theorem min_ratio_of_ge {n m mc cut : ℕ}
    (h : ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ) ≤ (cut : ℝ)) :
    min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ) ≤ (cut : ℝ) :=
  (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg mc)).trans h

private theorem min_ratio_of_exact {n m mc cut : ℕ} (h : cut = mc) :
    min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ) ≤ (cut : ℝ) := by
  rw [h]
  calc min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (m : ℝ))) * (mc : ℝ)
      ≤ 1 * (mc : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg mc)
    _ = (mc : ℝ) := one_mul _

/-- Unified **Theorem 2** (`thm2`, Section 4 of `arXiv:2202.13727`): on any connected graph with
`m ≥ 1` edges (including trees), `maxCutThm2` computes a cut achieving approximation ratio
`min 1 (1/2 + n / (2m))` in `O(nm)` time (`≤ 1600 * n * m` ticks). -/
theorem theorem_2_approx_unified {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card) :
    let col := (maxCutThm2 A.adj).ret
    min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
      (maxCut G : ℝ) ≤ (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (maxCutThm2 A.adj).time ≤ 1600 * n * G.edgeFinset.card := by
  have hn1 : 1 ≤ n := Fin.pos hconn.nonempty.some
  have hn_le : n ≤ G.edgeFinset.card + 1 := by
    simpa [Fintype.card_fin] using card_le_card_edgeFinset_add_one_of_connected hconn
  have hadj : adjListSize A.adj = 2 * G.edgeFinset.card :=
    A.adjListSize_eq_two_mul_card_edgeFinset
  obtain ⟨htbd, hnd, hioc_iff, _, htbd_t⟩ := buildTBD_spec A hconn
  set comps := (buildTBD A.adj).ret
  set H := tbdFinsets comps
  have hlenH : H.length = comps.length := tbdFinsets_length comps
  obtain ⟨hsum_len, hlen_le_n⟩ := comps_sum_and_len_le comps htbd hnd
  have hioc_iff' : ∀ (i : ℕ) (hi : i < comps.length),
      (comps[i]'hi).isIOC = true ↔
        IsIOCTree G (tbdFinsets comps) i (by rw [tbdFinsets_length]; exact hi) := hioc_iff
  have hdisj := comps_disjoint comps htbd
  have hcid := buildCompId_spec comps hdisj
  have hcid_t : (buildCompId comps).time ≤ 5 * n + 3 := by
    have := buildCompId_time_le comps; omega
  set compId := (buildCompId comps).ret
  obtain ⟨hlast_t_iff, hlast_f_iff, hlast_t⟩ :=
    isLastCompTree_spec A comps compId htbd hnd hcid
  cases hlt_b : (isLastCompTree A.adj compId comps).ret with
  | false =>
    have hcb := hlast_f_iff.mp hlt_b
    obtain ⟨happrox, hcb_t, _⟩ := solveLastCB_spec A hconn hm comps compId htbd hnd hcid hcb
    have hlt_raw : (isLastCompTree A.adj (buildCompId (buildTBD A.adj).ret).ret
        (buildTBD A.adj).ret).ret = false := hlt_b
    have hret_eq : (maxCutThm2 A.adj).ret = (solveLastCB A.adj comps compId).ret := by
      unfold maxCutThm2; simp only [TimeM.ret_bind, hlt_raw, Bool.not_false, ↓reduceIte]; rfl
    have htm_eq : (maxCutThm2 A.adj).time =
        (buildTBD A.adj).time + ((buildCompId comps).time +
          ((isLastCompTree A.adj compId comps).time + (solveLastCB A.adj comps compId).time)) := by
      unfold maxCutThm2; simp only [TimeM.time_bind, hlt_raw, Bool.not_false, ↓reduceIte]; rfl
    have htm_bd := combine_thm2_linear_time htbd_t hcid_t hlast_t (Nat.zero_le _) (Nat.zero_le _)
      (hcb_t.trans (by omega : 340 * G.edgeFinset.card ≤ 800 * G.edgeFinset.card))
      hadj hn_le hm hn1
    dsimp only; rw [hret_eq, htm_eq]
    exact ⟨min_ratio_of_ge happrox, by omega⟩
  | true =>
    have hlast_tree := hlast_t_iff.mp hlt_b
    have hlt_raw : (isLastCompTree A.adj (buildCompId (buildTBD A.adj).ret).ret
        (buildTBD A.adj).ret).ret = true := hlt_b
    obtain ⟨hk₀_lt, hno_tail, heven_prev, hfind_t⟩ :=
      findMaxEvenCycleFreeSuffix_spec A comps compId htbd hnd hioc_iff' hcid hlast_tree
    set k₀ := (findMaxEvenCycleFreeSuffix A.adj compId comps).ret
    by_cases hk0 : k₀ = 0
    · have hno_G : ¬ HasEvenCycle G := by
        rw [hk0, htbd.suffixVerts_zero] at hno_tail
        intro hev
        obtain ⟨u, p, hp, hev_l⟩ := hasEvenCycle_iff.mp hev
        apply hno_tail
        rw [hasEvenCycle_iff]
        let φ : G ≃g G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
          { toFun := fun v => ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
            invFun := fun z => z.1
            left_inv := fun _ => rfl
            right_inv := fun _ => Subtype.ext rfl
            map_rel_iff' := Iff.rfl }
        exact ⟨φ u, p.map φ.toHom, hp.map φ.injective, by simpa using hev_l⟩
      obtain ⟨hcut_eq, hecf_t⟩ := solveWholeECF_spec A hconn hno_G
      have hbeq0_raw : ((findMaxEvenCycleFreeSuffix A.adj
          (buildCompId (buildTBD A.adj).ret).ret (buildTBD A.adj).ret).ret == 0) = true :=
        beq_iff_eq.mpr hk0
      have hret_eq : (maxCutThm2 A.adj).ret = (solveWholeECF A.adj).ret := by
        unfold maxCutThm2
        simp only [TimeM.ret_bind, hlt_raw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hbeq0_raw]
      have htm_eq : (maxCutThm2 A.adj).time =
          (buildTBD A.adj).time + ((buildCompId comps).time +
            ((isLastCompTree A.adj compId comps).time +
              ((findMaxEvenCycleFreeSuffix A.adj compId comps).time +
                (solveWholeECF A.adj).time))) := by
        unfold maxCutThm2
        simp only [TimeM.time_bind, hlt_raw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hbeq0_raw]; rfl
      have hecf_m : (solveWholeECF A.adj).time ≤ 800 * G.edgeFinset.card := by omega
      have htm_bd := combine_thm2_linear_time htbd_t hcid_t hlast_t hfind_t (Nat.zero_le _)
        hecf_m hadj hn_le hm hn1
      dsimp only; rw [hret_eq, htm_eq]
      exact ⟨min_ratio_of_exact hcut_eq, by omega⟩
    · have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero hk0
      have hk_lt : k₀ - 1 < comps.length := by omega
      have hev := heven_prev hk₀_pos
      have hbeq0_raw : ((findMaxEvenCycleFreeSuffix A.adj
          (buildCompId (buildTBD A.adj).ret).ret (buildTBD A.adj).ret).ret == 0) = false :=
        beq_false_of_ne hk0
      obtain ⟨hget_ret, hget_t⟩ := getCompAt_spec comps hk_lt
      have hget_raw : (getCompAt (buildTBD A.adj).ret
          ((findMaxEvenCycleFreeSuffix A.adj (buildCompId (buildTBD A.adj).ret).ret
            (buildTBD A.adj).ret).ret - 1)).ret = some (comps[k₀ - 1]'hk_lt) := hget_ret
      have hget_le : (getCompAt comps (k₀ - 1)).time ≤ n := by omega
      cases hioc_b : (comps[k₀ - 1]'hk_lt).isIOC with
      | true =>
        have hioc_p : IsIOCTree G (tbdFinsets comps) (k₀ - 1)
            (by rw [tbdFinsets_length]; omega) := (hioc_iff' (k₀ - 1) hk_lt).mp hioc_b
        obtain ⟨happrox, hbr_t⟩ := solveMergeIOCThm2_spec A hconn hm comps compId htbd hnd hcid
          hk₀_pos hk₀_lt hno_tail hev hioc_p
        have hret_eq : (maxCutThm2 A.adj).ret =
            (solveMergeIOCThm2 A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).ret := by
          unfold maxCutThm2
          simp only [TimeM.ret_bind, hlt_raw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hbeq0_raw, hget_raw, hioc_b]; rfl
        have htm_eq : (maxCutThm2 A.adj).time =
            (buildTBD A.adj).time + ((buildCompId comps).time +
              ((isLastCompTree A.adj compId comps).time +
                ((findMaxEvenCycleFreeSuffix A.adj compId comps).time +
                  ((getCompAt comps (k₀ - 1)).time +
                    (solveMergeIOCThm2 A.adj comps compId k₀
                      (comps[k₀ - 1]'hk_lt).verts).time)))) := by
          unfold maxCutThm2
          simp only [TimeM.time_bind, hlt_raw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hbeq0_raw, hget_raw, hioc_b]; rfl
        have htm_bd := combine_thm2_ioc_time htbd_t hcid_t hlast_t hfind_t hget_le hbr_t
          hadj hn_le hm hn1
        dsimp only; rw [hret_eq, htm_eq]
        exact ⟨min_ratio_of_ge happrox, htm_bd⟩
      | false =>
        have hnot_ioc : ¬ IsIOCTree G (tbdFinsets comps) (k₀ - 1)
            (by rw [tbdFinsets_length]; omega) := fun h => by
          have := (hioc_iff' (k₀ - 1) hk_lt).mpr h
          rw [hioc_b] at this; cases this
        obtain ⟨happrox, hbr_t, _⟩ := solveMergeCB_spec A hconn hm comps compId htbd hnd hcid
          hk₀_pos hk₀_lt hno_tail hev hnot_ioc
        have hret_eq : (maxCutThm2 A.adj).ret =
            (solveMergeCB A.adj comps compId k₀ (comps[k₀ - 1]'hk_lt).verts).ret := by
          unfold maxCutThm2
          simp only [TimeM.ret_bind, hlt_raw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hbeq0_raw, hget_raw, hioc_b]; rfl
        have htm_eq : (maxCutThm2 A.adj).time =
            (buildTBD A.adj).time + ((buildCompId comps).time +
              ((isLastCompTree A.adj compId comps).time +
                ((findMaxEvenCycleFreeSuffix A.adj compId comps).time +
                  ((getCompAt comps (k₀ - 1)).time +
                    (solveMergeCB A.adj comps compId k₀
                      (comps[k₀ - 1]'hk_lt).verts).time)))) := by
          unfold maxCutThm2
          simp only [TimeM.time_bind, hlt_raw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hbeq0_raw, hget_raw, hioc_b]; rfl
        have htm_bd := combine_thm2_linear_time htbd_t hcid_t hlast_t hfind_t hget_le hbr_t
          hadj hn_le hm hn1
        dsimp only; rw [hret_eq, htm_eq]
        exact ⟨min_ratio_of_ge happrox, htm_bd⟩

/-- **Theorem 2** (`thm2`, Section 4 of `arXiv:2202.13727`): on any connected non-tree graph
(`n ≤ m`), `maxCutThm2` computes a `(1/2 + n / (2m))`-approximate maximum cut in `O(nm)` time
(`≤ 1600 * n * m` ticks). (Trees have `m = n - 1` where `1/2 + n / (2m) > 1`; see
`counterexample_thm2_thm3_K2` and `theorem_2_approx_unified`.) -/
theorem theorem_2_approx {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hnm : n ≤ G.edgeFinset.card) :
    let col := (maxCutThm2 A.adj).ret
    ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (maxCutThm2 A.adj).time ≤ 1600 * n * G.edgeFinset.card := by
  have hn1 : 1 ≤ n := Fin.pos hconn.nonempty.some
  have hm : 1 ≤ G.edgeFinset.card := by omega
  obtain ⟨happrox, htm⟩ := theorem_2_approx_unified A hconn hm
  have hle1 : (1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ)) ≤ 1 := by
    have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by positivity
    have hnmR : (n : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hnm
    have hdiv : (n : ℝ) / (2 * (G.edgeFinset.card : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  rw [min_eq_right hle1] at happrox
  exact ⟨happrox, htm⟩

/-- Unified **Corollary 1** (`col1`, Section 4 of `arXiv:2202.13727`): on any connected graph with
`m ≥ 1` edges and maximum degree at most `Δ ≥ 1`, `maxCutThm2` computes a cut achieving ratio
`min 1 (1/2 + 1 / Δ)` in `O(nm)` time (`≤ 1600 * n * m` ticks). -/
theorem corollary_1_max_degree_unified {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) :
    let col := (maxCutThm2 A.adj).ret
    min (1 : ℝ) ((1 : ℝ) / 2 + 1 / (Δ : ℝ)) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (maxCutThm2 A.adj).time ≤ 1600 * n * G.edgeFinset.card := by
  obtain ⟨happrox, htm⟩ := theorem_2_approx_unified A hconn hm
  have h2m : 2 * G.edgeFinset.card ≤ n * Δ := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
    calc ∑ v : Fin n, G.degree v
        ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum fun v _ => hdeg v
      _ = n * Δ := by simp [Fintype.card_fin]
  have hdiv : (1 : ℝ) / (Δ : ℝ) ≤ (n : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
    have h2m_pos : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by positivity
    have h2mR : 2 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * (Δ : ℝ) := by exact_mod_cast h2m
    rw [div_le_div_iff₀ hΔ_pos h2m_pos]
    linarith
  have hmin : min (1 : ℝ) ((1 : ℝ) / 2 + 1 / (Δ : ℝ)) ≤
      min (1 : ℝ) ((1 : ℝ) / 2 + (n : ℝ) / (2 * (G.edgeFinset.card : ℝ))) :=
    min_le_min le_rfl (by linarith)
  exact ⟨(mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg (maxCut G))).trans happrox, htm⟩

/-- **Corollary 1** (`col1`, Section 4 of `arXiv:2202.13727`): on any connected graph with
`m ≥ 1` edges and maximum degree at most `Δ ≥ 2`, `maxCutThm2` computes a `(1/2 + 1 / Δ)`-
approximate maximum cut in `O(nm)` time (`≤ 1600 * n * m` ticks). (For `Δ = 1`, `1/2 + 1 / Δ`
equals `3/2 > 1`; see `counterexample_cor1_K2` and `corollary_1_max_degree_unified`.) -/
theorem corollary_1_max_degree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjList G) (hconn : G.Connected) (hm : 1 ≤ G.edgeFinset.card)
    {Δ : ℕ} (hΔ : 2 ≤ Δ) (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) :
    let col := (maxCutThm2 A.adj).ret
    ((1 : ℝ) / 2 + 1 / (Δ : ℝ)) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => col[v]) : ℝ) ∧
    (maxCutThm2 A.adj).time ≤ 1600 * n * G.edgeFinset.card := by
  obtain ⟨happrox, htm⟩ := corollary_1_max_degree_unified A hconn hm (by omega) hdeg
  have hle1 : (1 : ℝ) / 2 + 1 / (Δ : ℝ) ≤ 1 := by
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
    have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hdiv : (1 : ℝ) / (Δ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hΔ_pos]
      linarith
    linarith
  rw [min_eq_right hle1] at happrox
  exact ⟨happrox, htm⟩

end Theorem2AndCorollary1

section NonVacuityWitnesses

/-- Concrete joint non-vacuity witness on the complete graph `K₄ = (⊤ : SimpleGraph (Fin 4))`
(`n = 4`, `m = 6`, `Δ = 3`, `n ≤ m ≤ 2n`, `maxCut K₄ = 4`): simultaneously satisfies all
hypotheses of Lemmas 1–3, Theorems 1–3, and Corollaries 1–3 on a non-bipartite cyclic graph. -/
theorem nonvacuity_main_theorems_K4 :
    let G : SimpleGraph (Fin 4) := ⊤
    let A : AdjList G := AdjList.ofGraph G
    let H : List (Finset (Fin 4)) := [{0, 1}, {2, 3}]
    G.Connected ∧
    4 ≤ G.edgeFinset.card ∧
    G.edgeFinset.card ≤ 2 * 4 ∧
    (∀ v : Fin 4, G.degree v ≤ 3) ∧
    IsTreeBipartiteDecomp G H ∧
    HasEvenCycle (G.induce (suffixVerts H 0 : Set (Fin 4))) ∧
    maxCut (G.induce (suffixVerts H 0 : Set (Fin 4))) + iocCountFrom G H 0 <
      (G.induce (suffixVerts H 0 : Set (Fin 4))).edgeFinset.card ∧
    ((1 : ℝ) / 2 + (4 : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => (maxCutThm2 A.adj).ret[v]) : ℝ) ∧
    ((5 : ℝ) / 6) * (maxCut G : ℝ) ≤
      (cutSizeBool G (fun v => (maxCutThm3 A.adj).ret[v]) : ℝ) := by
  classical
  let G : SimpleGraph (Fin 4) := ⊤
  let A : AdjList G := AdjList.ofGraph G
  let H : List (Finset (Fin 4)) := [{0, 1}, {2, 3}]
  have hconn : G.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable h
  have hedge : G.edgeFinset.card = 6 := by decide
  have hdeg : ∀ v : Fin 4, G.degree v ≤ 3 := by decide
  have htree01 : (G.induce (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).IsTree := by
    have hconn01 : (G.induce (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).Connected := by
      refine ⟨fun u v => ?_⟩
      by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable (Subtype.coe_ne_coe.mpr h)
    refine ⟨hconn01, fun u p hp => ?_⟩
    have hcard : Fintype.card (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) = 2 := by decide
    have hle : p.length ≤ 2 := by
      have h1 := hp.support_nodup.length_le_card
      rw [List.length_tail, SimpleGraph.Walk.length_support] at h1
      omega
    have hge := hp.three_le_length
    omega
  have htree23 : (G.induce (({2, 3} : Finset (Fin 4)) : Set (Fin 4))).IsTree := by
    have hconn23 : (G.induce (({2, 3} : Finset (Fin 4)) : Set (Fin 4))).Connected := by
      refine ⟨fun u v => ?_⟩
      by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable (Subtype.coe_ne_coe.mpr h)
    refine ⟨hconn23, fun u p hp => ?_⟩
    have hcard : Fintype.card (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) = 2 := by decide
    have hle : p.length ≤ 2 := by
      have h1 := hp.support_nodup.length_le_card
      rw [List.length_tail, SimpleGraph.Walk.length_support] at h1
      omega
    have hge := hp.three_le_length
    omega
  have hodd012 : HasOddCycle (G.induce
      (insert (2 : Fin 4) (({0, 1} : Finset (Fin 4)) : Set (Fin 4)))) := by
    rw [hasOddCycle_iff]
    let S012 : Set (Fin 4) := insert (2 : Fin 4) (({0, 1} : Finset (Fin 4)) : Set (Fin 4))
    let v0 : S012 := ⟨0, by simp [S012]⟩
    let v1 : S012 := ⟨1, by simp [S012]⟩
    let v2 : S012 := ⟨2, by simp [S012]⟩
    let p : (G.induce S012).Walk v0 v0 :=
      SimpleGraph.Walk.cons (show (G.induce S012).Adj v0 v1 by decide)
        (SimpleGraph.Walk.cons (show (G.induce S012).Adj v1 v2 by decide)
          (SimpleGraph.Walk.cons (show (G.induce S012).Adj v2 v0 by decide)
            SimpleGraph.Walk.nil))
    refine ⟨v0, p, ⟨⟨⟨by decide⟩, by simp [p]⟩, by decide⟩, by decide⟩
  have hioc0 : IsIOCTree G H 0 (by decide) := by
    rw [isIOCTree_iff]
    refine ⟨by decide, htree01, 2, ?_, hodd012⟩
    rw [mem_strictSuffixVerts]
    exact ⟨1, by decide, by decide, by simp [H]⟩
  have htbd : IsTreeBipartiteDecomp G H :=
    { nonempty_parts := fun S hS => by
        simp only [H, List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl <;> decide
      pairwise_disjoint := by simp [H]
      cover := fun v => by
        fin_cases v
        · exact ⟨{0, 1}, by simp [H], by decide⟩
        · exact ⟨{0, 1}, by simp [H], by decide⟩
        · exact ⟨{2, 3}, by simp [H], by decide⟩
        · exact ⟨{2, 3}, by simp [H], by decide⟩
      ne_nil := by simp [H]
      init_ioc_or_cb := fun i hi => by
        have hi0 : i = 0 := by simp [H] at hi; omega
        subst hi0
        exact Or.inl hioc0
      last_cb_or_tree := Or.inr htree23
      has_forward_edge := fun i hi => by
        have hi0 : i = 0 := by simp [H] at hi; omega
        subst hi0
        exact ⟨1, by decide, by decide, 0, by simp [H], 2, by simp [H], by decide⟩ }
  have hsuf0 : suffixVerts H 0 = Finset.univ := htbd.suffixVerts_zero
  have hev0 : HasEvenCycle (G.induce (suffixVerts H 0 : Set (Fin 4))) := by
    rw [hsuf0, hasEvenCycle_iff]
    let Sall : Set (Fin 4) := ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))
    let v0 : Sall := ⟨0, by simp [Sall]⟩
    let v1 : Sall := ⟨1, by simp [Sall]⟩
    let v2 : Sall := ⟨2, by simp [Sall]⟩
    let v3 : Sall := ⟨3, by simp [Sall]⟩
    let p : (G.induce Sall).Walk v0 v0 :=
      SimpleGraph.Walk.cons (show (G.induce Sall).Adj v0 v1 by decide)
        (SimpleGraph.Walk.cons (show (G.induce Sall).Adj v1 v2 by decide)
          (SimpleGraph.Walk.cons (show (G.induce Sall).Adj v2 v3 by decide)
            (SimpleGraph.Walk.cons (show (G.induce Sall).Adj v3 v0 by decide)
              SimpleGraph.Walk.nil)))
    refine ⟨v0, p, ⟨⟨⟨by decide⟩, by simp [p]⟩, by decide⟩, by decide⟩
  have hmc_K4_le : maxCut G ≤ 4 := by
    obtain ⟨c, hc⟩ := exists_cutSizeBool_eq_maxCut G
    rw [← hc]
    have hall : ∀ f : Fin 4 → Bool, cutSizeBool G f ≤ 4 := by
      intro f
      rw [cutSizeBool_eq_card_filter]
      revert f
      decide
    exact hall c
  have hstrict0 : maxCut (G.induce (suffixVerts H 0 : Set (Fin 4))) + iocCountFrom G H 0 <
      (G.induce (suffixVerts H 0 : Set (Fin 4))).edgeFinset.card := by
    let φ : G ≃g G.induce (suffixVerts H 0 : Set (Fin 4)) :=
      { toFun := fun v => ⟨v, by rw [hsuf0]; exact Finset.mem_coe.mpr (Finset.mem_univ v)⟩
        invFun := fun z => z.1
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    have hcut_iso : ∀ c : (suffixVerts H 0 : Set (Fin 4)) → Bool,
        cutSizeBool (G.induce (suffixVerts H 0 : Set (Fin 4))) c =
          cutSizeBool G (fun v => c (φ v)) := fun c => by
      rw [cutSizeBool_eq_card_filter, cutSizeBool_eq_card_filter]
      refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        refine Sym2.ind (fun a b hab hc => ?_) e he.1 he.2
        refine ⟨SimpleGraph.mem_edgeFinset.mpr
            (show G.Adj a.1 b.1 from SimpleGraph.mem_edgeFinset.mp hab), ?_⟩
        simpa [φ] using hc
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        rw [Finset.mem_filter] at he
        refine Sym2.ind (fun u v huv hc => ?_) e he.1 he.2
        refine ⟨s(φ u, φ v), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨SimpleGraph.mem_edgeFinset.mpr
            (show G.Adj u v from SimpleGraph.mem_edgeFinset.mp huv),
          by simpa [φ] using hc⟩
    have hmc_ind : maxCut (G.induce (suffixVerts H 0 : Set (Fin 4))) ≤ maxCut G := by
      obtain ⟨c, hc⟩ := exists_cutSizeBool_eq_maxCut (G.induce (suffixVerts H 0 : Set (Fin 4)))
      rw [← hc, hcut_iso c]
      exact cutSizeBool_le_maxCut G _
    have hed_ind : (G.induce (suffixVerts H 0 : Set (Fin 4))).edgeFinset.card = 6 := by
      rw [← hedge]
      refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        refine Sym2.ind (fun a b hab => ?_) e he
        exact SimpleGraph.mem_edgeFinset.mpr
          (show G.Adj a.1 b.1 from SimpleGraph.mem_edgeFinset.mp hab)
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        refine Sym2.ind (fun u v huv => ?_) e he
        exact ⟨s(φ u, φ v),
          SimpleGraph.mem_edgeFinset.mpr (show G.Adj u v from SimpleGraph.mem_edgeFinset.mp huv),
          rfl⟩
    have hioc_eq : iocCountFrom G H 0 = 1 := by
      rw [iocCountFrom_eq_card_filter]
      have hsub : (Finset.univ.filter fun j : Fin H.length =>
          0 ≤ j.val ∧ IsIOCTree G H j.val j.isLt) = {⟨0, by decide⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le,
          Finset.mem_singleton, Fin.ext_iff]
        constructor
        · intro h
          have hlt := (isIOCTree_iff.mp h).1
          simp [H] at hlt; omega
        · rintro rfl; exact hioc0
      rw [hsub, Finset.card_singleton]
    omega
  have h4 : 4 ≤ G.edgeFinset.card := by omega
  have h8 : G.edgeFinset.card ≤ 2 * 4 := by omega
  have hthm2 := (theorem_2_approx A hconn h4).1
  have hcor3 := (corollary_3_subcubic A hconn hdeg).1
  exact ⟨hconn, h4, h8, hdeg, htbd, hev0, hstrict0, hthm2, hcor3⟩

/-- The 4-vertex paw graph: triangle `{0, 1, 2}` plus pendant edge `{2, 3}`. -/
@[expose] def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u ≠ v) ∧ ((u ≠ 3 ∧ v ≠ 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, h1 | h2 | h3⟩
    · exact ⟨hne.symm, Or.inl ⟨h1.2, h1.1⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨h2.2, h2.1⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨h3.2, h3.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj := fun u v => by
  unfold pawGraph
  infer_instance

/-- Concrete joint non-vacuity witness for **Lemma 4** (`lemma_4_even_cycle_free_cut`) on the
4-vertex paw graph (`m = 4`, `oddCycleCount = 1`, connected, even-cycle-free) with non-empty
disjoint fixed sets `A_set = {0}` and `B_set = {1}`. -/
theorem nonvacuity_lemma_4_paw :
    let A : AdjList pawGraph := AdjList.ofGraph pawGraph
    let A_set : Finset (Fin 4) := {0}
    let B_set : Finset (Fin 4) := {1}
    pawGraph.Connected ∧
    1 ≤ pawGraph.edgeFinset.card ∧
    ¬ HasEvenCycle pawGraph ∧
    Disjoint A_set B_set ∧
    A_set.Nonempty ∧
    B_set.Nonempty ∧
    ∃ col : Vector Bool 4,
      (solveEvenCycleFreeCut A.adj (buildFixedVec A_set B_set).ret).ret = some col ∧
      cutSizeBool pawGraph (fun v => col[v]) =
        pawGraph.edgeFinset.card - oddCycleCount pawGraph ∧
      (∀ v ∈ A_set, col[v] = true) ∧
      (∀ v ∈ B_set, col[v] = false) := by
  let A : AdjList pawGraph := AdjList.ofGraph pawGraph
  let A_set : Finset (Fin 4) := {0}
  let B_set : Finset (Fin 4) := {1}
  have hconn : pawGraph.Connected := by
    have h02 : pawGraph.Reachable 0 2 := SimpleGraph.Adj.reachable (by decide)
    have h12 : pawGraph.Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
    have h32 : pawGraph.Reachable 3 2 := SimpleGraph.Adj.reachable (by decide)
    have h2 : ∀ v : Fin 4, pawGraph.Reachable v 2 := fun v => by
      fin_cases v
      · exact h02
      · exact h12
      · exact SimpleGraph.Reachable.refl 2
      · exact h32
    exact ⟨fun u v => (h2 u).trans (h2 v).symm⟩
  have hedge : pawGraph.edgeFinset.card = 4 := by decide
  have hno_even : ¬ HasEvenCycle pawGraph := by
    intro hev
    obtain ⟨u, p, hp_cyc, hp_even⟩ := hasEvenCycle_iff.mp hev
    have h3_not_mem : (3 : Fin 4) ∉ p.support.tail := by
      intro h3
      have h3_sup : (3 : Fin 4) ∈ p.support := List.mem_of_mem_tail h3
      have h2_uniq : ∀ w : Fin 4, pawGraph.Adj 3 w → w = 2 := by
        intro w hw
        fin_cases w <;> simp_all [pawGraph]
      let q := p.rotate 3 h3_sup
      have hq_cyc : q.IsCycle := hp_cyc.rotate h3_sup
      have hq_len : 3 ≤ q.length := hq_cyc.three_le_length
      cases hq1 : q with
      | nil => simp [hq1] at hq_len
      | @cons _ b _ hab q' =>
        have hb2 : b = 2 := h2_uniq b hab
        subst hb2
        cases hq2 : q' with
        | @cons _ d _ hbd q'' =>
          cases hqr : q.reverse with
          | nil =>
            have hrl : q.reverse.length = q.length := SimpleGraph.Walk.length_reverse q
            rw [hqr] at hrl; simp at hrl; omega
          | @cons _ y _ hay qr' =>
            have hy2 : y = 2 := h2_uniq y hay
            subst hy2
            have hnd := hq_cyc.edges_nodup
            have heq_edges : q.edges = s(3, 2) :: (SimpleGraph.Walk.cons hbd q'').edges := by
              rw [hq1, hq2]; simp
            have hrev_eq : q.reverse.edges = q.edges.reverse := SimpleGraph.Walk.edges_reverse q
            have hrev_cons : q.reverse.edges = s(3, 2) :: qr'.edges := by rw [hqr]; simp
            have hrev_app : (SimpleGraph.Walk.cons hbd q'').edges.reverse ++ [s(3, 2)] =
                s(3, 2) :: qr'.edges := by
              rw [← List.reverse_cons, ← heq_edges, ← hrev_eq, hrev_cons]
            cases htr : (SimpleGraph.Walk.cons hbd q'').edges.reverse with
            | nil => simp at htr
            | cons e0 es0 =>
              rw [htr, List.cons_append] at hrev_app
              have he0 : e0 = s(3, 2) := (List.cons.inj hrev_app).1
              have hmem_rev : s((3 : Fin 4), 2) ∈
                  (SimpleGraph.Walk.cons hbd q'').edges.reverse := by
                rw [htr, he0]; exact List.mem_cons_self
              rw [heq_edges, List.nodup_cons] at hnd
              exact hnd.1 (List.mem_reverse.mp hmem_rev)
    have hlen_le3 : p.length ≤ 3 := by
      have hsub : p.support.tail.toFinset ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
        intro x hx
        have hx' := List.mem_toFinset.mp hx
        have hxne : x ≠ 3 := fun h => h3_not_mem (h ▸ hx')
        fin_cases x <;> simp_all
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hp_cyc.support_nodup, List.length_tail,
        SimpleGraph.Walk.length_support] at hcard
      have h3 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
      omega
    have hge3 := hp_cyc.three_le_length
    have hlen3 : p.length = 3 := by omega
    rw [hlen3] at hp_even
    exact absurd hp_even (by decide)
  have hdisj : Disjoint A_set B_set := by decide
  have hneA : A_set.Nonempty := ⟨0, by simp [A_set]⟩
  have hneB : B_set.Nonempty := ⟨1, by simp [B_set]⟩
  obtain ⟨H_paw, hH_paw⟩ := exists_treeBipartiteDecomp hconn
  have hmc_paw : maxCut pawGraph = pawGraph.edgeFinset.card - oddCycleCount pawGraph :=
    (hH_paw.maxCut_eq_of_not_hasEvenCycle hconn hno_even).2.2.2.1
  have hodd_paw : oddCycleCount pawGraph = 1 := by
    have hge1 : 1 ≤ oddCycleCount pawGraph := by
      have hnot_bip : ¬ pawGraph.IsBipartite := by
        rintro ⟨col⟩
        have h01 : col 0 ≠ col 1 := col.map_rel (by decide)
        have h12 : col 1 ≠ col 2 := col.map_rel (by decide)
        have h20 : col 2 ≠ col 0 := col.map_rel (by decide)
        have := col 0; have := col 1; have := col 2
        omega
      by_contra h0
      have hz : oddCycleCount pawGraph = 0 := by omega
      rw [hz, Nat.sub_zero] at hmc_paw
      exact hnot_bip ((maxCut_eq_card_edgeFinset_iff_isBipartite pawGraph).mp hmc_paw)
    have hle1 : oddCycleCount pawGraph ≤ 1 := by
      have heq := (hH_paw.maxCut_eq_of_not_hasEvenCycle hconn hno_even).2.2.1
      rw [hedge, Fintype.card_fin] at heq
      omega
    omega
  have hex_cut : ∃ c : Fin 4 → Bool,
      cutSizeBool pawGraph c = maxCut pawGraph ∧
      (∀ v ∈ A_set, c v = true) ∧ (∀ v ∈ B_set, c v = false) := by
    let c : Fin 4 → Bool :=
      fun v => match v with | 0 => true | 1 => false | 2 => true | 3 => false
    refine ⟨c, ?_, by simp [A_set, c], by simp [B_set, c]⟩
    rw [hmc_paw, hedge, hodd_paw, cutSizeBool_eq_card_filter]
    decide
  obtain ⟨hiff, hsome, _⟩ :=
    lemma_4_even_cycle_free_cut A hconn hno_even (by omega) A_set B_set hdisj
  have hfound : (solveEvenCycleFreeCut A.adj (buildFixedVec A_set B_set).ret).ret.isSome = true :=
    hiff.mpr hex_cut
  obtain ⟨col, hcol_eq⟩ := Option.isSome_iff_exists.mp hfound
  obtain ⟨hcut, hA, hB⟩ := hsome col hcol_eq
  exact ⟨hconn, by omega, hno_even, hdisj, hneA, hneB, col, hcol_eq, hcut.trans hmc_paw, hA, hB⟩

end NonVacuityWitnesses

end Papers.arxiv_2202_13727
