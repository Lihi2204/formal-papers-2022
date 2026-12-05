module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, Samir Ahmad Wagay, "Some
   invariants related to threshold and chain graphs", arXiv:2211.12309,
   https://arxiv.org/abs/2211.12309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12309.Defs
public import Papers.arxiv_2211_12309.MetricDimCodes
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension
public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
import Mathlib.Tactic.FinCases

/-!
# Restricted Threshold Dimension of Threshold Graphs for `arxiv-2211.12309`

Formalization of `§3.1` (`Prop \ref{rt}`, `Thm@439`, `Rem \ref{rs}`, and `Exm@452`) from Rameez
Raja & Samir Ahmad Wagay, *Some invariants related to threshold and chain graphs*
(`arXiv:2211.12309`, 2022-11-22), using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_12309.half_card_le_metricDim_of_isThresholdGraph`,
  `Papers.arxiv_2211_12309.half_card_le_restrictedThresholdDim`: general lower bound
  `Fintype.card V / 2 ≤ H.metricDim` for finite connected threshold graphs and hence
  `Fintype.card V / 2 ≤ G.restrictedThresholdDim` for all finite connected graphs.
* `Papers.arxiv_2211_12309.restrictedThresholdDim_creationThresholdGraph_one_block`: exact
  restricted threshold dimension `(s + 1) / 2 + (t - 1)` of `0^s 1^t` for `4 ≤ s, 1 ≤ t`
  (`Prop \ref{rt}`).
* `Papers.arxiv_2211_12309.thm_439_refuted`, `Papers.arxiv_2211_12309.thm_439_nonvacuity`:
  Case 2 refutation of `Thm@439` at `0^5 1^2 0^5 1^2` (`τ_r = 7 < 8`) and non-vacuity witness.
* `Papers.arxiv_2211_12309.rem_rs_refuted`, `Papers.arxiv_2211_12309.rem_rs_nonvacuity`:
  Case 2 refutation of all three closed-form formulas in `Rem \ref{rs}` and non-vacuity witnesses.
* `Papers.arxiv_2211_12309.exm_452_part1`, `Papers.arxiv_2211_12309.exm_452_part2`:
  formalization of `Exm@452` including the Case 1 erratum (`β(G₁) = 31 ≠ 29`), the paper's
  `H_paper` (`β = 22`), and the true optimal `τ_r(G₁) = 20 < 22`, plus `τ_r(G₂) = 12`.

## Source correspondence

* `main.tex`:
  * `§3.1` (`main.tex:421-425`): `half_card_le_metricDim_of_isThresholdGraph`,
    `half_card_le_restrictedThresholdDim`.
  * `§3.1` (`main.tex:426-437`, `Prop \ref{rt}`):
    `restrictedThresholdDim_creationThresholdGraph_one_block`.
  * `§3.1` (`main.tex:439-441`, `Thm@439`): `thm_439_refuted`, `thm_439_nonvacuity`.
  * `§3.1` (`main.tex:445-450`, `Rem \ref{rs}`): `rem_rs_refuted`, `rem_rs_nonvacuity`.
  * `§3.1` (`main.tex:452-455`, `Exm@452`): `exm_452_part1`, `exm_452_part2`.

## Formalization Notes

* `Thm@439` (`main.tex:439-441`, Case 2): irreparably false at `k = 2, s = ![5, 5], t = ![2, 2]`,
  where `τ_r(G) = 7 < 8`.
* `Rem \ref{rs}` (`main.tex:445-450`, Case 2): all three closed-form formulas are irreparably false,
  refuted at `(3, 2, 3, 2)`, `(4, 1, 5, 1)` (and `(4, 1, 5, 1, 5, 1)`), and `(2, 1, 2, 1)`.
* `Exm@452` (`main.tex:452-455`, Case 1): prints `β(G₁) = 29` instead of `31`, and reports
  `τ_r(G₁) = 22` from block-wise substitution instead of the true minimum `τ_r(G₁) = 20`.
-/

public section

namespace Papers.arxiv_2211_12309

open SimpleGraph

/-! ### 1. General Connected-Threshold Half-Order Lower Bound -/

section HalfOrderBound

private lemma dist_eq_one_or_two_of_ediam_le_two {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (hdiam : H.ediam ≤ 2) {x y : V} (hxy : x ≠ y) :
    (H.Adj x y → H.dist x y = 1) ∧ (¬ H.Adj x y → H.dist x y = 2) := by
  refine ⟨dist_eq_one_iff_adj.mpr, fun hnadj ↦ ?_⟩
  have h1 : 1 < H.dist x y := hconn.one_lt_dist_of_ne_of_not_adj hxy hnadj
  have hle : (H.dist x y : ℕ∞) ≤ 2 := by
    rw [(hconn x y).coe_dist_eq_edist]
    exact edist_le_ediam.trans hdiam
  have h2 : H.dist x y ≤ 2 := ENat.natCast_le_natCast.mp hle
  omega

private lemma neighborFinset_inter_subset_of_weight_le {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → ℝ} {θ : ℝ} [DecidableRel (weightedThresholdGraph w θ).Adj] {S : Finset V}
    {u v : V} (hw : w u ≤ w v) (hv : v ∉ S) :
    (weightedThresholdGraph w θ).neighborFinset u ∩ S ⊆
      (weightedThresholdGraph w θ).neighborFinset v ∩ S := by
  intro z hz
  rw [Finset.mem_inter, mem_neighborFinset] at hz ⊢
  exact ⟨weightedThresholdGraph_neighbor_mono hz.1 hw fun h ↦ hv (h ▸ hz.2), hz.2⟩

private lemma injOn_card_neighborFinset_inter_of_weightedThreshold {V : Type*} [Fintype V]
    [DecidableEq V] {w : V → ℝ} {θ : ℝ} [DecidableRel (weightedThresholdGraph w θ).Adj]
    (hconn : (weightedThresholdGraph w θ).Connected) {S : Finset V}
    (hS : (weightedThresholdGraph w θ).IsMetricGenerator (S : Set V)) :
    ∀ ⦃u v : V⦄, u ∉ S → v ∉ S →
      ((weightedThresholdGraph w θ).neighborFinset u ∩ S).card =
        ((weightedThresholdGraph w θ).neighborFinset v ∩ S).card →
      u = v := by
  let H := weightedThresholdGraph w θ
  have hdiam : H.ediam ≤ 2 :=
    (isThresholdGraph_weightedThresholdGraph w θ).ediam_le_two hconn
  intro u v hu hv hcard
  have hset : H.neighborFinset u ∩ S = H.neighborFinset v ∩ S := by
    rcases le_total (w u) (w v) with hw | hw
    · exact Finset.eq_of_subset_of_card_le
        (neighborFinset_inter_subset_of_weight_le hw hv) hcard.ge
    · exact (Finset.eq_of_subset_of_card_le
        (neighborFinset_inter_subset_of_weight_le hw hu) hcard.le).symm
  by_contra huv
  obtain ⟨z, hzS, hdiff⟩ := (hconn.isMetricGenerator_iff_dist (S : Set V)).mp hS huv
  have hzu : z ≠ u := fun h ↦ hu (h ▸ hzS)
  have hzv : z ≠ v := fun h ↦ hv (h ▸ hzS)
  have hadj : H.Adj z u ↔ H.Adj z v := by
    have hzmem := Finset.ext_iff.mp hset z
    simp only [Finset.mem_inter, mem_neighborFinset] at hzmem
    exact (adj_comm H z u).trans
      ⟨fun h ↦ (hzmem.mp ⟨h, hzS⟩).1.symm, fun h ↦ (hzmem.mpr ⟨h.symm, hzS⟩).1⟩
  obtain ⟨hu1, hu2⟩ := dist_eq_one_or_two_of_ediam_le_two hconn hdiam hzu
  obtain ⟨hv1, hv2⟩ := dist_eq_one_or_two_of_ediam_le_two hconn hdiam hzv
  by_cases hzu_adj : H.Adj z u
  · exact hdiff ((hu1 hzu_adj).trans (hv1 (hadj.mp hzu_adj)).symm)
  · exact hdiff ((hu2 hzu_adj).trans (hv2 (mt hadj.mpr hzu_adj)).symm)

/-- Every finite connected threshold graph `H` satisfies `Fintype.card V / 2 ≤ H.metricDim`. -/
theorem half_card_le_metricDim_of_isThresholdGraph {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hH : H.IsThresholdGraph) (hconn : H.Connected) :
    Fintype.card V / 2 ≤ H.metricDim := by
  classical
  obtain ⟨w, θ, rfl⟩ := isThresholdGraph_iff.mp hH
  obtain ⟨S, hScard, hS⟩ := (weightedThresholdGraph w θ).exists_finset_card_eq_metricDim
  let f : {u : V // u ∈ Finset.univ \ S} → Fin (S.card + 1) := fun u ↦
    ⟨((weightedThresholdGraph w θ).neighborFinset u.1 ∩ S).card,
      Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)⟩
  have hf_inj : Function.Injective f := fun u v h ↦ by
    have hu : u.1 ∉ S := (Finset.mem_sdiff.mp u.2).2
    have hv : v.1 ∉ S := (Finset.mem_sdiff.mp v.2).2
    exact Subtype.ext <|
      injOn_card_neighborFinset_inter_of_weightedThreshold hconn hS hu hv (Fin.ext_iff.mp h)
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, Fintype.card_fin] at hle
  have hsum : (Finset.univ \ S).card + S.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  rw [← hScard]
  omega

/-- Every finite connected simple graph `G` satisfies
`Fintype.card V / 2 ≤ G.restrictedThresholdDim`. -/
theorem half_card_le_restrictedThresholdDim {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    Fintype.card V / 2 ≤ G.restrictedThresholdDim := by
  obtain ⟨H, hGH, hHt, hH⟩ := exists_threshold_supergraph_metricDim_eq_restrictedThresholdDim G
  have hHconn : H.Connected :=
    { preconnected := fun x y ↦ (hconn x y).mono hGH
      nonempty := hconn.nonempty }
  exact hH ▸ half_card_le_metricDim_of_isThresholdGraph hHt hHconn

end HalfOrderBound

/-! ### 2. Exact Restricted Threshold Dimension of `0^s 1^t` (`Prop \ref{rt}`) -/

section OneBlock

private lemma sum_fin_ite_eq_add {m c a : ℕ} (hc : c < m) :
    (∑ i : Fin m, if i.1 = c then a else 1) = m - 1 + a := by
  classical
  let i₀ : Fin m := ⟨c, hc⟩
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ if i.1 = c then a else 1)
    (Finset.mem_univ i₀)]
  have hhead : (if i₀.1 = c then a else 1) = a := by simp [i₀]
  have htail : ∀ i ∈ Finset.univ.erase i₀, (if i.1 = c then a else 1) = 1 := fun i hi ↦ by
    have hne : i.1 ≠ c := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp [hne]
  rw [hhead, Finset.sum_congr rfl htail, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  omega

private lemma algAThreshAux_replicate_one_one_snoc (n c acc : ℕ) :
    algAThreshAux (List.replicate n (1, 1) ++ [(1, c)]) true acc = acc + n + c := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, algAThreshAux_cons]
    simp only [lt_self_iff_false, ↓reduceIte, decide_true, Bool.and_self]
    rw [ih (acc + 1)]
    omega

private lemma oneBlock_target_list_eq {s t : ℕ} (hs : 4 ≤ s) :
    let m := s / 2
    let s' : Fin m → ℕ := fun i ↦ if i.1 = 0 then 2 else 1
    let t' : Fin m → ℕ := fun i ↦ if i.1 = m - 1 then t + s % 2 else 1
    (List.ofFn fun i : Fin m ↦ (s' i, t' i)) =
      (2, 1) :: (List.replicate (m - 2) (1, 1) ++ [(1, t + s % 2)]) := by
  intro m s' t'
  have hm : 2 ≤ m := by omega
  apply List.ext_getElem
  · simp [m]; omega
  · intro i hi₁ hi₂
    have hi_lt : i < m := by simpa using hi₁
    rw [List.getElem_ofFn]
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · have hm1 : 0 ≠ m - 1 := by omega
      simp [s', t', hm1]
    · have hi0 : i ≠ 0 := by omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [List.getElem_cons_succ]
      rcases lt_or_eq_of_le (show j + 1 ≤ m - 1 by omega) with hlt | heq
      · have hne : j + 1 ≠ m - 1 := by omega
        have hj_lt : j < (List.replicate (m - 2) (1, 1)).length := by simp; omega
        rw [List.getElem_append_left hj_lt, List.getElem_replicate]
        simp [s', t', hne]
      · have hj_ge : (List.replicate (m - 2) (1, 1)).length ≤ j := by simp; omega
        rw [List.getElem_append_right hj_ge, List.getElem_singleton]
        have hm_ne0 : m - 1 ≠ 0 := by omega
        simp [s', t', heq, hm_ne0]

private lemma oneBlock_target_length {s t : ℕ} (hs : 4 ≤ s) :
    let m := s / 2
    let s' : Fin m → ℕ := fun i ↦ if i.1 = 0 then 2 else 1
    let t' : Fin m → ℕ := fun i ↦ if i.1 = m - 1 then t + s % 2 else 1
    (blockBinaryString s' t').length = (blockBinaryString ![s] ![t]).length := by
  intro m s' t'
  have hm : 2 ≤ m := by omega
  rw [length_blockBinaryString, length_blockBinaryString, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Finset.sum_add_distrib]
  have hs' : (∑ i : Fin m, s' i) = m - 1 + 2 := sum_fin_ite_eq_add (by omega)
  have ht' : (∑ i : Fin m, t' i) = m - 1 + (t + s % 2) := sum_fin_ite_eq_add (by omega)
  rw [hs', ht']
  omega

private lemma oneBlock_target_tail_true {s t : ℕ} (hs : 4 ≤ s) :
    let m := s / 2
    let s' : Fin m → ℕ := fun i ↦ if i.1 = 0 then 2 else 1
    let t' : Fin m → ℕ := fun i ↦ if i.1 = m - 1 then t + s % 2 else 1
    ∀ j : ℕ, (hj : j < (blockBinaryString s' t').length) → s ≤ j →
      (blockBinaryString s' t')[j]'hj = true := by
  intro m s' t' j hj hjs
  let f : ℕ × ℕ → List Bool := fun p ↦ List.replicate p.1 false ++ List.replicate p.2 true
  have hb'_list : blockBinaryString s' t' =
      (List.ofFn fun i : Fin m ↦ (s' i, t' i)).flatMap f := by
    rw [blockBinaryString_def, List.ofFn_eq_map, List.flatMap_map]
  rw [oneBlock_target_list_eq hs, List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at hb'_list
  let q : List Bool :=
    f (2, 1) ++ (List.replicate (m - 2) (1, 1)).flatMap f ++ List.replicate 1 false
  have hb'_eq : blockBinaryString s' t' = q ++ List.replicate (t + s % 2) true := by
    rw [hb'_list]
    dsimp only [q, f, m]
    simp only [List.append_assoc]
  have hlen_b : (blockBinaryString s' t').length = s + t := by
    rw [oneBlock_target_length hs, length_blockBinaryString, Fin.sum_univ_one]
    rfl
  have hlen_q : q.length ≤ s := by
    have hlen_sum := congrArg List.length hb'_eq
    rw [hlen_b, List.length_append, List.length_replicate] at hlen_sum
    omega
  have hqj : q.length ≤ j := hlen_q.trans hjs
  have hget : (blockBinaryString s' t')[j]'hj =
      (q ++ List.replicate (t + s % 2) true)[j]'(by rw [← hb'_eq]; exact hj) := by
    congr 1
  rw [hget, List.getElem_append_right hqj, List.getElem_replicate]

private lemma restrictedThresholdDim_one_block_le {s t : ℕ} (hs : 4 ≤ s) (ht : 1 ≤ t) :
    (creationThresholdGraph (blockBinaryString ![s] ![t])).restrictedThresholdDim ≤
      (s + 1) / 2 + (t - 1) := by
  let m := s / 2
  let s' : Fin m → ℕ := fun i ↦ if i.1 = 0 then 2 else 1
  let t' : Fin m → ℕ := fun i ↦ if i.1 = m - 1 then t + s % 2 else 1
  have hm : 1 ≤ m := by omega
  have hs'_pos : ∀ i, 1 ≤ s' i := fun i ↦ by dsimp [s']; split_ifs <;> omega
  have ht'_pos : ∀ i, 1 ≤ t' i := fun i ↦ by dsimp [t']; split_ifs <;> omega
  let b := blockBinaryString ![s] ![t]
  let b' := blockBinaryString s' t'
  have hlen : b.length = b'.length := (oneBlock_target_length hs).symm
  let eqv : Fin b.length ≃ Fin b'.length := finCongr hlen
  let H : SimpleGraph (Fin b.length) := (creationThresholdGraph b').comap eqv
  let eIso : H ≃g creationThresholdGraph b' := ⟨eqv, Iff.rfl⟩
  have hGH : creationThresholdGraph b ≤ H := by
    intro u v huv
    rw [creationThresholdGraph_adj] at huv
    change (creationThresholdGraph b').Adj (eqv u) (eqv v)
    rw [creationThresholdGraph_adj]
    refine ⟨eqv.injective.ne huv.1, ?_⟩
    have hmax_lt : max u.1 v.1 < b.length := max_lt u.isLt v.isLt
    have hb_eq : b = List.replicate s false ++ List.replicate t true := by
      simp [b, blockBinaryString_succ]
    have hge_s : s ≤ max u.1 v.1 := by
      by_contra hlt
      have hlt' : max u.1 v.1 < s := Nat.lt_of_not_ge hlt
      have hget : b[max u.1 v.1]'hmax_lt =
          (List.replicate s false ++ List.replicate t true)[max u.1 v.1]'
            (by rw [← hb_eq]; exact hmax_lt) := by
        congr 1
      rw [hget, List.getElem_append_left (by simpa using hlt'), List.getElem_replicate] at huv
      exact Bool.false_ne_true huv.2
    have hget' : b'[max (eqv u).1 (eqv v).1]'(max_lt (eqv u).isLt (eqv v).isLt) =
        b'[max u.1 v.1]'(hlen ▸ hmax_lt) := by
      congr 1
    rw [hget']
    exact oneBlock_target_tail_true hs (max u.1 v.1) (hlen ▸ hmax_lt) hge_s
  have hHt : H.IsThresholdGraph :=
    eIso.isThresholdGraph_iff.mpr (isThresholdGraph_creationThresholdGraph b')
  have hHdim : H.metricDim = (s + 1) / 2 + (t - 1) := by
    rw [eIso.metricDim_eq,
      metricDim_creationThresholdGraph_blockBinaryString hm hs'_pos ht'_pos,
      algAThresh_def, oneBlock_target_list_eq hs, algAThreshAux_cons,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 1 < 2) h),
      ite_eq_right_iff.mpr (fun h ↦ by cases h),
      show decide (1 = 1) = true from rfl, algAThreshAux_replicate_one_one_snoc]
    omega
  exact (restrictedThresholdDim_le_of_le hGH hHt).trans_eq hHdim

private lemma le_restrictedThresholdDim_one_block {s t : ℕ} (ht : 1 ≤ t) :
    (s + 1) / 2 + (t - 1) ≤
      (creationThresholdGraph (blockBinaryString ![s] ![t])).restrictedThresholdDim := by
  classical
  rw [(creationThresholdGraphBlockIso ![s] ![t]).restrictedThresholdDim_eq,
    le_restrictedThresholdDim_iff]
  intro H hGH hHt
  obtain ⟨w, θ, rfl⟩ := isThresholdGraph_iff.mp hHt
  obtain ⟨S, hScard, hS⟩ := (weightedThresholdGraph w θ).exists_finset_card_eq_metricDim
  let I₀ : Finset (DoubleNestedVert ![s] ![t]) := Finset.univ.filter (fun x ↦ x.isLeft)
  let J₀ : Finset (DoubleNestedVert ![s] ![t]) := Finset.univ.filter (fun x ↦ x.isRight)
  have hI_card : I₀.card = s := by
    have hmap : I₀ = (Finset.univ : Finset (Fin s)).map
        ⟨fun a ↦ .inl ⟨0, a⟩, fun _ _ h ↦
          eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj h)).2⟩ := by
      ext x
      rcases x with ⟨i, a⟩ | ⟨j, b⟩
      · have hi : i = 0 := Fin.eq_zero i
        subst hi
        simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isLeft_inl,
          Finset.mem_map]
        exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ trivial⟩
      · simp [I₀]
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hJ_card : J₀.card = t := by
    have hmap : J₀ = (Finset.univ : Finset (Fin t)).map
        ⟨fun b ↦ .inr ⟨0, b⟩, fun _ _ h ↦
          eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2⟩ := by
      ext x
      rcases x with ⟨i, a⟩ | ⟨j, b⟩
      · simp [J₀]
      · have hj : j = 0 := Fin.eq_zero j
        subst hj
        simp only [J₀, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isRight_inr,
          Finset.mem_map]
        exact ⟨fun _ ↦ ⟨b, rfl⟩, fun _ ↦ trivial⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hJ_univ : ∀ y ∈ J₀, (weightedThresholdGraph w θ).IsUniversal y := fun y hy z hzy ↦ by
    rcases y with _ | ⟨j, b⟩
    · simp [J₀] at hy
    · apply hGH
      rcases z with ⟨i, a⟩ | ⟨j', b'⟩
      · exact blockThresholdGraph_adj_inr_inl.mpr (Fin.le_of_eq (by simp [Fin.eq_zero i,
          Fin.eq_zero j]))
      · exact blockThresholdGraph_adj_inr_inr.mpr fun h ↦ hzy (by rw [h])
  have hJ_ne : J₀.Nonempty := Finset.card_pos.mp (by rw [hJ_card]; exact ht)
  have hconn : (weightedThresholdGraph w θ).Connected :=
    let ⟨y₀, hy₀⟩ := hJ_ne; Connected.of_isUniversal (hJ_univ y₀ hy₀)
  have hJ_notS_le : (J₀ \ S).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    rw [Finset.mem_sdiff] at hy₁ hy₂
    have htwin : (weightedThresholdGraph w θ).IsTwin y₁ y₂ :=
      (isTwin_iff_forall_adj_of_ne _ y₁ y₂).mpr ⟨hne, fun z hz1 hz2 ↦
        ⟨fun _ ↦ hJ_univ y₂ hy₂.1 (Ne.symm hz2), fun _ ↦ hJ_univ y₁ hy₁.1 (Ne.symm hz1)⟩⟩
    obtain ⟨z, hzS, rfl | rfl⟩ := hS.inter_pair_nonempty_of_isTwin htwin
    · exact hy₁.2 hzS
    · exact hy₂.2 hzS
  let S_I := S ∩ I₀
  let S_J := S ∩ J₀
  have hdisj_IJ : Disjoint I₀ J₀ :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by rcases x with _ | _ <;> simp at h1 h2
  have hunion_IJ : I₀ ∪ J₀ = Finset.univ := by
    ext x; rcases x with _ | _ <;> simp [I₀, J₀]
  have hS_split : S.card = S_I.card + S_J.card := by
    have hdisj : Disjoint S_I S_J :=
      hdisj_IJ.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion : S_I ∪ S_J = S := by
      rw [← Finset.inter_union_distrib_left, hunion_IJ, Finset.inter_univ]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hI_split : S_I.card + (I₀ \ S).card = s := by
    have h := Finset.card_inter_add_card_sdiff I₀ S
    rwa [hI_card, Finset.inter_comm] at h
  have hJ_split : S_J.card + (J₀ \ S).card = t := by
    have h := Finset.card_inter_add_card_sdiff J₀ S
    rwa [hJ_card, Finset.inter_comm] at h
  have hSJ_sub : ∀ u ∈ I₀ \ S, S_J ⊆ (weightedThresholdGraph w θ).neighborFinset u ∩ S :=
    fun u hu y hy ↦ by
      rw [Finset.mem_inter] at hy ⊢
      have huJ : u ≠ y := fun h ↦
        Finset.disjoint_left.mp hdisj_IJ (Finset.mem_sdiff.mp hu).1 (h ▸ hy.2)
      exact ⟨(mem_neighborFinset _ _ _).mpr ((hJ_univ y hy.2 huJ.symm).symm), hy.1⟩
  have hcard_ge :
      ∀ u ∈ I₀ \ S, S_J.card ≤ ((weightedThresholdGraph w θ).neighborFinset u ∩ S).card :=
    fun u hu ↦ Finset.card_le_card (hSJ_sub u hu)
  have hcard_le : ∀ u ∈ I₀ \ S, ((weightedThresholdGraph w θ).neighborFinset u ∩ S).card ≤ S.card :=
    fun _ _ ↦ Finset.card_le_card Finset.inter_subset_right
  have hinj : ∀ ⦃u v : DoubleNestedVert ![s] ![t]⦄, u ∈ I₀ \ S → v ∈ I₀ \ S →
      ((weightedThresholdGraph w θ).neighborFinset u ∩ S).card - S_J.card =
        ((weightedThresholdGraph w θ).neighborFinset v ∩ S).card - S_J.card →
      u = v := fun u v hu hv hdiff ↦ by
    have hge_u := hcard_ge u hu
    have hge_v := hcard_ge v hv
    exact injOn_card_neighborFinset_inter_of_weightedThreshold hconn hS
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).2 (by omega)
  rw [← hScard]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hJ_notS_le with hJ0 | hJ1
  · let f : {u : DoubleNestedVert ![s] ![t] // u ∈ I₀ \ S} → Fin (S_I.card + 1) := fun u ↦
      ⟨((weightedThresholdGraph w θ).neighborFinset u.1 ∩ S).card - S_J.card, by
        have h := hcard_le u.1 u.2
        omega⟩
    have hf : Function.Injective f := fun u v h ↦
      Subtype.ext (hinj u.2 v.2 (Fin.ext_iff.mp h))
    have hle := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    omega
  · obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hJ1
    have hy₀_mem : y₀ ∈ J₀ \ S := hy₀ ▸ Finset.mem_singleton_self y₀
    rw [Finset.mem_sdiff] at hy₀_mem
    have hy₀_full : (weightedThresholdGraph w θ).neighborFinset y₀ ∩ S = S := by
      refine Finset.eq_of_subset_of_card_le Finset.inter_subset_right (Finset.card_le_card ?_)
      intro z hzS
      have hzy : y₀ ≠ z := fun h ↦ hy₀_mem.2 (h ▸ hzS)
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hJ_univ y₀ hy₀_mem.1 hzy), hzS⟩
    have hcard_lt :
        ∀ u ∈ I₀ \ S, ((weightedThresholdGraph w θ).neighborFinset u ∩ S).card < S.card :=
      fun u hu ↦ by
        have hne_u : u ≠ y₀ := fun h ↦
          Finset.disjoint_left.mp hdisj_IJ (Finset.mem_sdiff.mp hu).1 (h ▸ hy₀_mem.1)
        have hne_card : ((weightedThresholdGraph w θ).neighborFinset u ∩ S).card ≠ S.card :=
          fun h ↦ hne_u <|
            injOn_card_neighborFinset_inter_of_weightedThreshold hconn hS
              (Finset.mem_sdiff.mp hu).2 hy₀_mem.2 (h.trans (congrArg Finset.card hy₀_full).symm)
        have hle := hcard_le u hu
        omega
    let f : {u : DoubleNestedVert ![s] ![t] // u ∈ I₀ \ S} → Fin S_I.card := fun u ↦
      ⟨((weightedThresholdGraph w θ).neighborFinset u.1 ∩ S).card - S_J.card, by
        have h := hcard_lt u.1 u.2
        have hge := hcard_ge u.1 u.2
        omega⟩
    have hf : Function.Injective f := fun u v h ↦
      Subtype.ext (hinj u.2 v.2 (Fin.ext_iff.mp h))
    have hle := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    omega

/-- `Prop \ref{rt}` (`main.tex:426-437`): for `4 ≤ s` and `1 ≤ t`, the restricted threshold
dimension of the 1-block threshold graph `0^s 1^t` equals `(s + 1) / 2 + (t - 1)`. -/
theorem restrictedThresholdDim_creationThresholdGraph_one_block {s t : ℕ}
    (hs : 4 ≤ s) (ht : 1 ≤ t) :
    (creationThresholdGraph (blockBinaryString ![s] ![t])).restrictedThresholdDim =
      (s + 1) / 2 + (t - 1) :=
  le_antisymm (restrictedThresholdDim_one_block_le hs ht)
    (le_restrictedThresholdDim_one_block ht)

end OneBlock

/-! ### 3. Case 2 Disproofs of `Thm@439` and `Rem \ref{rs}` (`main.tex:439-450`) -/

section Disproofs

private lemma algAThreshAux_replicate_one_one_false (n acc : ℕ) (l : List (ℕ × ℕ)) :
    algAThreshAux (List.replicate n (1, 1) ++ l) false acc = algAThreshAux l false (acc + n) := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, algAThreshAux_cons]
    simp only [lt_self_iff_false, ↓reduceIte, Bool.false_and]
    rw [ih (acc + 1), Nat.add_assoc, Nat.add_comm 1 n]

private lemma algAThreshAux_cons_gt_one {s t : ℕ} (hs : 1 < s) (rest : List (ℕ × ℕ))
    (sr : Bool) (acc : ℕ) :
    algAThreshAux ((s, t) :: rest) sr acc =
      algAThreshAux rest (decide (t = 1)) (acc + s + t - if sr then 1 else 2) := by
  rw [algAThreshAux_cons]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

private lemma algAThreshAux_cons_le_one {s t : ℕ} (hs : s ≤ 1) (rest : List (ℕ × ℕ))
    (sr : Bool) (acc : ℕ) :
    algAThreshAux ((s, t) :: rest) sr acc =
      algAThreshAux rest (sr && decide (t = 1)) (acc + t) := by
  rw [algAThreshAux_cons]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hs (Nat.not_le_of_lt h)

private lemma restrictedThresholdDim_le_of_perm_adj {b₁ b₂ : List Bool} {n : ℕ}
    (hb₁ : b₁.length = n) (hb₂ : b₂.length = n) (e₀ : Equiv.Perm (Fin n))
    (hmap : ∀ u v : Fin n,
      (creationThresholdGraph b₁).Adj (Fin.cast hb₁.symm u) (Fin.cast hb₁.symm v) →
        (creationThresholdGraph b₂).Adj (Fin.cast hb₂.symm (e₀ u)) (Fin.cast hb₂.symm (e₀ v))) :
    (creationThresholdGraph b₁).restrictedThresholdDim ≤ (creationThresholdGraph b₂).metricDim := by
  let e : Fin b₁.length ≃ Fin b₂.length :=
    (finCongr hb₁).trans (e₀.trans (finCongr hb₂).symm)
  let H : SimpleGraph (Fin b₁.length) := (creationThresholdGraph b₂).comap e
  let iso : H ≃g creationThresholdGraph b₂ := ⟨e, Iff.rfl⟩
  have hGH : creationThresholdGraph b₁ ≤ H := fun u v huv ↦ by
    have huv' := hmap (Fin.cast hb₁ u) (Fin.cast hb₁ v) (by simpa using huv)
    simpa [H, e] using huv'
  have hHt : H.IsThresholdGraph :=
    iso.isThresholdGraph_iff.mpr (isThresholdGraph_creationThresholdGraph b₂)
  exact (restrictedThresholdDim_le_of_le hGH hHt).trans_eq iso.metricDim_eq

private lemma restrictedThresholdDim_le_of_perm_bits {b₁ b₂ l₁ l₂ : List Bool} {n : ℕ}
    (hl₁ : b₁ = l₁) (hl₂ : b₂ = l₂)
    (hl₁_len : l₁.length = n) (hl₂_len : l₂.length = n) (e₀ : Equiv.Perm (Fin n))
    (h1 : ∀ i : Fin n, l₁[i.1]'(hl₁_len ▸ i.isLt) = true →
      l₂[(e₀ i).1]'(hl₂_len ▸ (e₀ i).isLt) = true)
    (h2 : ∀ i j : Fin n, i.1 < j.1 → l₁[j.1]'(hl₁_len ▸ j.isLt) = true →
      (e₀ i).1 < (e₀ j).1) :
    (creationThresholdGraph b₁).restrictedThresholdDim ≤ (creationThresholdGraph b₂).metricDim := by
  rcases hl₁ with rfl
  rcases hl₂ with rfl
  refine restrictedThresholdDim_le_of_perm_adj hl₁_len hl₂_len e₀ fun u v huv ↦ ?_
  rw [creationThresholdGraph_adj] at huv ⊢
  refine ⟨(Fin.cast_injective _).ne (e₀.injective.ne fun h ↦ huv.1 (by subst h; rfl)), ?_⟩
  have huv_ne : u.1 ≠ v.1 := fun h ↦ huv.1 (Fin.ext h)
  rcases lt_or_gt_of_ne huv_ne with hlt | hgt
  · have hbit : b₁[v.1]'(hl₁_len ▸ v.isLt) = true := by
      have hget : b₁[max (Fin.cast hl₁_len.symm u).1 (Fin.cast hl₁_len.symm v).1]'
            (max_lt (Fin.cast hl₁_len.symm u).isLt (Fin.cast hl₁_len.symm v).isLt) =
          b₁[v.1]'(hl₁_len ▸ v.isLt) := by
        congr 1; exact max_eq_right hlt.le
      exact hget ▸ huv.2
    have hlt' : (e₀ u).1 < (e₀ v).1 := h2 u v hlt hbit
    have hget : b₂[max (Fin.cast hl₂_len.symm (e₀ u)).1 (Fin.cast hl₂_len.symm (e₀ v)).1]'
          (max_lt (Fin.cast hl₂_len.symm (e₀ u)).isLt
            (Fin.cast hl₂_len.symm (e₀ v)).isLt) =
        b₂[(e₀ v).1]'(hl₂_len ▸ (e₀ v).isLt) := by
      congr 1; exact max_eq_right hlt'.le
    exact hget ▸ h1 v hbit
  · have hbit : b₁[u.1]'(hl₁_len ▸ u.isLt) = true := by
      have hget : b₁[max (Fin.cast hl₁_len.symm u).1 (Fin.cast hl₁_len.symm v).1]'
            (max_lt (Fin.cast hl₁_len.symm u).isLt (Fin.cast hl₁_len.symm v).isLt) =
          b₁[u.1]'(hl₁_len ▸ u.isLt) := by
        congr 1; exact max_eq_left hgt.le
      exact hget ▸ huv.2
    have hlt' : (e₀ v).1 < (e₀ u).1 := h2 v u hgt hbit
    have hget : b₂[max (Fin.cast hl₂_len.symm (e₀ u)).1 (Fin.cast hl₂_len.symm (e₀ v)).1]'
          (max_lt (Fin.cast hl₂_len.symm (e₀ u)).isLt
            (Fin.cast hl₂_len.symm (e₀ v)).isLt) =
        b₂[(e₀ u).1]'(hl₂_len ▸ (e₀ u).isLt) := by
      congr 1; exact max_eq_left hlt'.le
    exact hget ▸ h1 u hbit

private lemma half_le_restrictedThresholdDim_of_length {k n : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (hlen : (blockBinaryString s t).length = n) :
    n / 2 ≤ (creationThresholdGraph (blockBinaryString s t)).restrictedThresholdDim := by
  have h := half_card_le_restrictedThresholdDim
    (connected_creationThresholdGraph_blockBinaryString hk hs ht)
  rw [Fintype.card_fin] at h
  exact (Nat.div_le_div_right hlen.ge).trans h

private lemma restrictedThresholdDim_eq_of_perm_bits_snoc {k k' n m c : ℕ}
    (hk : 1 ≤ k) (hk' : 1 ≤ k') {s t : Fin k → ℕ} {s' t' : Fin k' → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i)
    (hs' : ∀ i, 1 ≤ s' i) (ht' : ∀ i, 1 ≤ t' i)
    {l₁ l₂ : List Bool} (hb1 : blockBinaryString s t = l₁)
    (hb2 : blockBinaryString s' t' = l₂)
    (hl₁_len : l₁.length = n) (hl₂_len : l₂.length = n) (e₀ : Equiv.Perm (Fin n))
    (h1 : ∀ i : Fin n, l₁[i.1]'(hl₁_len ▸ i.isLt) = true →
      l₂[(e₀ i).1]'(hl₂_len ▸ (e₀ i).isLt) = true)
    (h2 : ∀ i j : Fin n, i.1 < j.1 → l₁[j.1]'(hl₁_len ▸ j.isLt) = true →
      (e₀ i).1 < (e₀ j).1)
    (hl' : (List.ofFn fun i : Fin k' ↦ (s' i, t' i)) = List.replicate m (1, 1) ++ [(2, c)])
    (hmc : m + c = n / 2) :
    (creationThresholdGraph (blockBinaryString s t)).restrictedThresholdDim = n / 2 := by
  have hlo := half_le_restrictedThresholdDim_of_length hk hs ht (by rw [hb1, hl₁_len])
  have hle := restrictedThresholdDim_le_of_perm_bits hb1 hb2 hl₁_len hl₂_len e₀ h1 h2
  have hdim : (creationThresholdGraph (blockBinaryString s' t')).metricDim = n / 2 := by
    rw [metricDim_creationThresholdGraph_blockBinaryString hk' hs' ht', algAThresh_def, hl',
      algAThreshAux_replicate_one_one_false, algAThreshAux_cons_gt_one (by decide),
      algAThreshAux_nil]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  exact le_antisymm (hle.trans_eq hdim) hlo

private lemma restrictedThresholdDim_5252 :
    (creationThresholdGraph (blockBinaryString ![5, 5] ![2, 2])).restrictedThresholdDim = 7 :=
  restrictedThresholdDim_eq_of_perm_bits_snoc (n := 14) (m := 5) (c := 2) (by decide) (by decide)
    (s' := ![1, 1, 1, 1, 1, 2]) (t' := ![1, 1, 1, 1, 1, 2])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (l₁ := [false, false, false, false, false, true, true,
            false, false, false, false, false, true, true])
    (l₂ := [false, true, false, true, false, true, false, true, false, true,
            false, false, true, true])
    (by decide) (by decide) rfl rfl
    ((Equiv.swap (5 : Fin 14) 7) * (Equiv.swap 6 9 * Equiv.swap 8 9))
    (by decide) (by decide) (by decide) (by decide)

/-- **Case 2 Disproof of `Thm@439` (`main.tex:439-441`)**: under standard Lean axioms only,
`0^5 1^2 0^5 1^2` (`k = 2, s = ![5, 5], t = ![2, 2]`) satisfies `1 ≤ k` and `4 ≤ s i ∧ 2 ≤ t i`,
yet `τ_r(G) = 7 < 8 = ∑ i, ((s i + 1) / 2 + (t i - 1))`. -/
theorem thm_439_refuted :
    (creationThresholdGraph (blockBinaryString ![5, 5] ![2, 2])).restrictedThresholdDim = 7 ∧
      (∑ i : Fin 2, (((![5, 5] : Fin 2 → ℕ) i + 1) / 2 + ((![2, 2] : Fin 2 → ℕ) i - 1))) = 8 ∧
      (¬ ∀ (k : ℕ) (_ : 1 ≤ k) (s t : Fin k → ℕ), (∀ i, 4 ≤ s i ∧ 2 ≤ t i) →
        (creationThresholdGraph (blockBinaryString s t)).restrictedThresholdDim =
          ∑ i : Fin k, ((s i + 1) / 2 + (t i - 1))) := by
  have h7 := restrictedThresholdDim_5252
  refine ⟨h7, by decide, fun hall ↦ ?_⟩
  have heq := hall 2 (by decide) ![5, 5] ![2, 2] (fun i ↦ by fin_cases i <;> decide)
  rw [h7] at heq
  revert heq
  decide

/-- Non-vacuity witness for `Thm@439` (`main.tex:439-441`): `(k = 2, s = ![5, 5], t = ![2, 2])`
satisfies all standing hypotheses (`1 ≤ k`, `4 ≤ s i`, `2 ≤ t i`, `IsThresholdGraph`,
`Connected`). -/
theorem thm_439_nonvacuity :
    ∃ (k : ℕ) (s t : Fin k → ℕ), 1 ≤ k ∧ (∀ i, 4 ≤ s i ∧ 2 ≤ t i) ∧
      (creationThresholdGraph (blockBinaryString s t)).IsThresholdGraph ∧
      (creationThresholdGraph (blockBinaryString s t)).Connected :=
  ⟨2, ![5, 5], ![2, 2], by decide, fun i ↦ by fin_cases i <;> decide,
    isThresholdGraph_creationThresholdGraph _,
    connected_creationThresholdGraph_blockBinaryString (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)⟩

private lemma restrictedThresholdDim_3232 :
    (creationThresholdGraph (blockBinaryString ![3, 3] ![2, 2])).restrictedThresholdDim = 5 :=
  restrictedThresholdDim_eq_of_perm_bits_snoc (n := 10) (m := 3) (c := 2) (by decide) (by decide)
    (s' := ![1, 1, 1, 2]) (t' := ![1, 1, 1, 2])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (l₁ := [false, false, false, true, true, false, false, false, true, true])
    (l₂ := [false, true, false, true, false, true, false, false, true, true])
    (by decide) (by decide) rfl rfl (Equiv.swap 4 5) (by decide) (by decide) (by decide) (by decide)

private lemma restrictedThresholdDim_4151 :
    (creationThresholdGraph (blockBinaryString ![4, 5] ![1, 1])).restrictedThresholdDim = 5 :=
  restrictedThresholdDim_eq_of_perm_bits_snoc (n := 11) (m := 4) (c := 1) (by decide) (by decide)
    (s' := ![1, 1, 1, 1, 2]) (t' := ![1, 1, 1, 1, 1])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (l₁ := [false, false, false, false, true, false, false, false, false, false, true])
    (l₂ := [false, true, false, true, false, true, false, true, false, false, true])
    (by decide) (by decide) rfl rfl (Equiv.swap 4 5) (by decide) (by decide) (by decide) (by decide)

private lemma restrictedThresholdDim_415151 :
    (creationThresholdGraph
      (blockBinaryString ![4, 5, 5] ![1, 1, 1])).restrictedThresholdDim = 8 :=
  restrictedThresholdDim_eq_of_perm_bits_snoc (n := 17) (m := 7) (c := 1) (by decide) (by decide)
    (s' := ![1, 1, 1, 1, 1, 1, 1, 2]) (t' := ![1, 1, 1, 1, 1, 1, 1, 1])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (l₁ := [false, false, false, false, true,
            false, false, false, false, false, true,
            false, false, false, false, false, true])
    (l₂ := [false, true, false, true, false, true, false, true,
            false, true, false, true, false, true, false, false, true])
    (by decide) (by decide) rfl rfl
    (Equiv.swap 4 5 * (Equiv.swap 10 13 * (Equiv.swap 12 13 * Equiv.swap 11 12)))
    (by decide) (by decide) (by decide) (by decide)

/-- **Case 2 Disproof of `Rem \ref{rs}` (`main.tex:445-450`)**: under standard Lean axioms only,
all three closed-form formulas in `Rem \ref{rs}` are refuted:
1. `(3, 2, 3, 2)`: `τ_r(G) = 5 < 6 = β(G)` (refuting `β(G) = τ_r(G)` for `s_i ≤ 3, t_i ≥ 2`);
2. `(4, 1, 5, 1)` (`τ_r = 5 < 6`) and `(4, 1, 5, 1, 5, 1)` (`τ_r = 8 < 9, 10`) (refuting the
   alternating `⌈s_i/2⌉ (+ 1)` formula for `s_i ≥ 4, t_i = 1` in both endpoint conventions);
3. `(2, 1, 2, 1)`: `3 ≤ τ_r(G)` via `half_card_le_restrictedThresholdDim`, refuting
   `τ_r(G) = ∑ i, ⌈s_i / 2⌉ = 2` for `s_i ≤ 3, t_i = 1`. -/
theorem rem_rs_refuted :
    ((creationThresholdGraph (blockBinaryString ![3, 3] ![2, 2])).restrictedThresholdDim = 5 ∧
      (creationThresholdGraph (blockBinaryString ![3, 3] ![2, 2])).metricDim = 6 ∧
      (¬ ∀ (k : ℕ) (_ : 1 ≤ k) (s t : Fin k → ℕ), (∀ i, 1 ≤ s i ∧ s i ≤ 3 ∧ 2 ≤ t i) →
        (creationThresholdGraph (blockBinaryString s t)).metricDim =
          (creationThresholdGraph (blockBinaryString s t)).restrictedThresholdDim)) ∧
    ((creationThresholdGraph (blockBinaryString ![4, 5] ![1, 1])).restrictedThresholdDim = 5 ∧
      (creationThresholdGraph (blockBinaryString ![4, 5, 5] ![1, 1, 1])).restrictedThresholdDim =
        8 ∧
      (¬ ∀ (k : ℕ) (_ : 1 ≤ k) (s t : Fin k → ℕ), (∀ i, 4 ≤ s i ∧ t i = 1) →
        (creationThresholdGraph (blockBinaryString s t)).restrictedThresholdDim =
          ∑ i : Fin k, ((s i + 1) / 2 + if i.1 % 2 = 1 then 1 else 0)) ∧
      (¬ ∀ (k : ℕ) (_ : 1 ≤ k) (s t : Fin k → ℕ), (∀ i, 4 ≤ s i ∧ t i = 1) →
        (creationThresholdGraph (blockBinaryString s t)).restrictedThresholdDim =
          ∑ i : Fin k, ((s i + 1) / 2 +
            if i.1 % 2 = 1 ∨ i.1 + 1 = k then 1 else 0))) ∧
    (3 ≤ (creationThresholdGraph (blockBinaryString ![2, 2] ![1, 1])).restrictedThresholdDim ∧
      (∑ i : Fin 2, ((![2, 2] : Fin 2 → ℕ) i + 1) / 2) = 2 ∧
      (¬ ∀ (k : ℕ) (_ : 1 ≤ k) (s t : Fin k → ℕ), (∀ i, 1 ≤ s i ∧ s i ≤ 3 ∧ t i = 1) →
        (creationThresholdGraph (blockBinaryString s t)).restrictedThresholdDim =
          ∑ i : Fin k, (s i + 1) / 2)) := by
  have h1 := restrictedThresholdDim_3232
  have hl1 : (List.ofFn fun i : Fin 2 ↦
      ((![3, 3] : Fin 2 → ℕ) i, (![2, 2] : Fin 2 → ℕ) i)) = [(3, 2), (3, 2)] := by decide
  have hb1 : (creationThresholdGraph (blockBinaryString ![3, 3] ![2, 2])).metricDim = 6 := by
    rw [metricDim_creationThresholdGraph_blockBinaryString (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide),
      algAThresh_def, hl1]
    repeat rw [algAThreshAux_cons_gt_one (by decide)]
    rw [algAThreshAux_nil]
    decide
  have h2a := restrictedThresholdDim_4151
  have h2b := restrictedThresholdDim_415151
  have hlen3 : (blockBinaryString ![2, 2] ![1, 1]).length = 6 := by decide
  have h3 : 3 ≤
      (creationThresholdGraph (blockBinaryString ![2, 2] ![1, 1])).restrictedThresholdDim :=
    half_le_restrictedThresholdDim_of_length (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) hlen3
  refine ⟨⟨h1, hb1, fun hall ↦ ?_⟩, ⟨h2a, h2b, fun hall ↦ ?_, fun hall ↦ ?_⟩,
    ⟨h3, by decide, fun hall ↦ ?_⟩⟩
  · have heq := hall 2 (by decide) ![3, 3] ![2, 2] (fun i ↦ by fin_cases i <;> decide)
    omega
  · have heq := hall 2 (by decide) ![4, 5] ![1, 1] (fun i ↦ by fin_cases i <;> decide)
    rw [h2a] at heq
    revert heq; decide
  · have heq := hall 3 (by decide) ![4, 5, 5] ![1, 1, 1] (fun i ↦ by fin_cases i <;> decide)
    rw [h2b] at heq
    revert heq; decide
  · have heq := hall 2 (by decide) ![2, 2] ![1, 1] (fun i ↦ by fin_cases i <;> decide)
    rw [heq] at h3
    revert h3; decide

/-- Non-vacuity witnesses for all three clauses of `Rem \ref{rs}` (`main.tex:445-450`). -/
theorem rem_rs_nonvacuity :
    (∃ (k : ℕ) (s t : Fin k → ℕ), 1 ≤ k ∧ (∀ i, 1 ≤ s i ∧ s i ≤ 3 ∧ 2 ≤ t i) ∧
      (creationThresholdGraph (blockBinaryString s t)).IsThresholdGraph ∧
      (creationThresholdGraph (blockBinaryString s t)).Connected) ∧
    (∃ (k : ℕ) (s t : Fin k → ℕ), 1 ≤ k ∧ (∀ i, 4 ≤ s i ∧ t i = 1) ∧
      (creationThresholdGraph (blockBinaryString s t)).IsThresholdGraph ∧
      (creationThresholdGraph (blockBinaryString s t)).Connected) ∧
    (∃ (k : ℕ) (s t : Fin k → ℕ), 1 ≤ k ∧ (∀ i, 1 ≤ s i ∧ s i ≤ 3 ∧ t i = 1) ∧
      (creationThresholdGraph (blockBinaryString s t)).IsThresholdGraph ∧
      (creationThresholdGraph (blockBinaryString s t)).Connected) :=
  ⟨⟨2, ![3, 3], ![2, 2], by decide, fun i ↦ by fin_cases i <;> decide,
      isThresholdGraph_creationThresholdGraph _,
      connected_creationThresholdGraph_blockBinaryString (by decide)
        (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)⟩,
   ⟨2, ![4, 5], ![1, 1], by decide, fun i ↦ by fin_cases i <;> decide,
      isThresholdGraph_creationThresholdGraph _,
      connected_creationThresholdGraph_blockBinaryString (by decide)
        (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)⟩,
   ⟨2, ![2, 2], ![1, 1], by decide, fun i ↦ by fin_cases i <;> decide,
      isThresholdGraph_creationThresholdGraph _,
      connected_creationThresholdGraph_blockBinaryString (by decide)
        (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)⟩⟩

end Disproofs

/-! ### 4. Worked Example `Exm@452` (`main.tex:452-455`) -/

section Examples

private lemma creationThresholdGraph_le_comap_sameOrder {b₁ b₂ l₁ l₂ : List Bool}
    (hl₁ : b₁ = l₁) (hl₂ : b₂ = l₂) (hlen : l₁.length = l₂.length)
    (himp : ∀ i : Fin l₁.length, l₁[i.1] = true → l₂[i.1]'(hlen ▸ i.isLt) = true) :
    creationThresholdGraph b₁ ≤
      (creationThresholdGraph b₂).comap (finCongr (by rw [hl₁, hl₂, hlen])) := by
  subst hl₁ hl₂
  intro u v huv
  rw [creationThresholdGraph_adj] at huv
  change (creationThresholdGraph b₂).Adj (finCongr hlen u) (finCongr hlen v)
  rw [creationThresholdGraph_adj]
  refine ⟨(finCongr hlen).injective.ne huv.1, ?_⟩
  have hget : b₂[max (finCongr hlen u).1 (finCongr hlen v).1]'
        (max_lt (finCongr hlen u).isLt (finCongr hlen v).isLt) =
      b₂[max u.1 v.1]'(hlen ▸ max_lt u.isLt v.isLt) := by
    congr 1
  rw [hget]
  exact himp ⟨max u.1 v.1, max_lt u.isLt v.isLt⟩ huv.2

/-- `Exm@452` part 1 (`main.tex:452-453`, Case 1 erratum): for
`G₁ = 0^3 1^2 0^8 1^2 0^5 1 0^6 1^4 0^7 1^2`, `G₁.metricDim = 31` (correcting the printed `29`),
`G₁` embeds into the paper's `H_paper` (`β(H_paper) = 22`), and the true restricted threshold
dimension is `G₁.restrictedThresholdDim = 20 < 22`. -/
theorem exm_452_part1 :
    let s₁ : Fin 5 → ℕ := ![3, 8, 5, 6, 7]
    let t₁ : Fin 5 → ℕ := ![2, 2, 1, 4, 2]
    let sPaper : Fin 14 → ℕ := ![1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1]
    let tPaper : Fin 14 → ℕ := ![1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 4, 1, 1, 3]
    let G₁ := creationThresholdGraph (blockBinaryString s₁ t₁)
    let H_paper := creationThresholdGraph (blockBinaryString sPaper tPaper)
    G₁.metricDim = 31 ∧ G₁.metricDim ≠ 29 ∧
      (∃ H : SimpleGraph (Fin (blockBinaryString s₁ t₁).length),
        G₁ ≤ H ∧ Nonempty (H ≃g H_paper) ∧ H.IsThresholdGraph ∧ H.metricDim = 22) ∧
      G₁.restrictedThresholdDim = 20 ∧ G₁.restrictedThresholdDim < H_paper.metricDim := by
  intro s₁ t₁ sPaper tPaper G₁ H_paper
  have hs₁ : ∀ i, 1 ≤ s₁ i := fun i ↦ by fin_cases i <;> decide
  have ht₁ : ∀ i, 1 ≤ t₁ i := fun i ↦ by fin_cases i <;> decide
  have hsP : ∀ i, 1 ≤ sPaper i := fun i ↦ by fin_cases i <;> decide
  have htP : ∀ i, 1 ≤ tPaper i := fun i ↦ by fin_cases i <;> decide
  have hl₁ : (List.ofFn fun i : Fin 5 ↦ (s₁ i, t₁ i)) =
      [(3, 2), (8, 2), (5, 1), (6, 4), (7, 2)] := by decide
  have hlP : (List.ofFn fun i : Fin 14 ↦ (sPaper i, tPaper i)) =
      [(1, 1), (1, 2), (2, 1), (1, 1), (1, 1), (1, 2), (2, 1),
       (1, 2), (2, 1), (1, 1), (1, 4), (2, 1), (1, 1), (1, 3)] := by decide
  have hG₁_dim : G₁.metricDim = 31 := by
    dsimp only [G₁]
    rw [metricDim_creationThresholdGraph_blockBinaryString (by decide) hs₁ ht₁,
      algAThresh_def, hl₁]
    repeat rw [algAThreshAux_cons_gt_one (by decide)]
    rw [algAThreshAux_nil]
    decide
  have hHP_dim : H_paper.metricDim = 22 := by
    dsimp only [H_paper]
    rw [metricDim_creationThresholdGraph_blockBinaryString (by decide) hsP htP,
      algAThresh_def, hlP]
    repeat (first
      | rw [algAThreshAux_cons_gt_one (by decide)]
      | rw [algAThreshAux_cons_le_one (by decide)])
    rw [algAThreshAux_nil]
    decide
  have hb₁ : blockBinaryString s₁ t₁ =
      [false, false, false, true, true,
       false, false, false, false, false, false, false, false, true, true,
       false, false, false, false, false, true,
       false, false, false, false, false, false, true, true, true, true,
       false, false, false, false, false, false, false, true, true] := by decide
  have hbP : blockBinaryString sPaper tPaper =
      [false, true, false, true, true,
       false, false, true, false, true, false, true, false, true, true,
       false, false, true, false, true, true,
       false, false, true, false, true, false, true, true, true, true,
       false, false, true, false, true, false, true, true, true] := by decide
  have hlenP : (blockBinaryString s₁ t₁).length = (blockBinaryString sPaper tPaper).length := by
    rw [hb₁, hbP]; rfl
  let HP : SimpleGraph (Fin (blockBinaryString s₁ t₁).length) :=
    H_paper.comap (finCongr hlenP)
  let isoP : HP ≃g H_paper := ⟨finCongr hlenP, Iff.rfl⟩
  have hleP : G₁ ≤ HP :=
    creationThresholdGraph_le_comap_sameOrder hb₁ hbP rfl (by decide)
  have hHP_thresh : HP.IsThresholdGraph :=
    isoP.isThresholdGraph_iff.mpr (isThresholdGraph_creationThresholdGraph _)
  have hHP_dim' : HP.metricDim = 22 := isoP.metricDim_eq.trans hHP_dim
  have hlo : 20 ≤ G₁.restrictedThresholdDim :=
    half_le_restrictedThresholdDim_of_length (by decide) hs₁ ht₁ (by rw [hb₁])
  let s₂₀ : Fin 19 → ℕ := fun i ↦ if i.1 = 18 then 2 else 1
  let t₂₀ : Fin 19 → ℕ := fun i ↦ if i.1 = 18 then 2 else 1
  have hs₂₀ : ∀ i, 1 ≤ s₂₀ i := fun i ↦ by dsimp [s₂₀]; split_ifs <;> omega
  have ht₂₀ : ∀ i, 1 ≤ t₂₀ i := fun i ↦ by dsimp [t₂₀]; split_ifs <;> omega
  have hb₂₀ : blockBinaryString s₂₀ t₂₀ =
      [false, true, false, true, false, true, false, true, false, true,
       false, true, false, true, false, true, false, true, false, true,
       false, true, false, true, false, true, false, true, false, true,
       false, true, false, true, false, true, false, false, true, true] := by decide
  let e₀ : Equiv.Perm (Fin 40) :=
    Equiv.swap 4 5 * Equiv.swap 14 15 * Equiv.swap 20 21 *
      (Equiv.swap 28 29 * Equiv.swap 29 31) *
      (Equiv.swap 30 33 * Equiv.swap 33 32)
  have hle20 : G₁.restrictedThresholdDim ≤
      (creationThresholdGraph (blockBinaryString s₂₀ t₂₀)).metricDim :=
    restrictedThresholdDim_le_of_perm_bits hb₁ hb₂₀ rfl rfl e₀ (by decide) (by decide)
  have hl₂₀ : (List.ofFn fun i : Fin 19 ↦ (s₂₀ i, t₂₀ i)) =
      List.replicate 18 (1, 1) ++ [(2, 2)] := by decide
  have hdim20 : (creationThresholdGraph (blockBinaryString s₂₀ t₂₀)).metricDim = 20 := by
    rw [metricDim_creationThresholdGraph_blockBinaryString (by decide) hs₂₀ ht₂₀,
      algAThresh_def, hl₂₀, algAThreshAux_replicate_one_one_false,
      algAThreshAux_cons_gt_one (by decide), algAThreshAux_nil]
    decide
  have htau20 : G₁.restrictedThresholdDim = 20 :=
    le_antisymm (hle20.trans_eq hdim20) hlo
  refine ⟨hG₁_dim, by rw [hG₁_dim]; decide, ⟨HP, hleP, ⟨isoP⟩, hHP_thresh, hHP_dim'⟩,
    htau20, by rw [htau20, hHP_dim]; decide⟩

/-- `Exm@452` part 2 (`main.tex:454-455`): for `G₂ = 0^2 1 0^4 1 0^6 1 0^8 1`,
`G₂.metricDim = 19`, `G₂` embeds into the paper's `H_paper'` (`β(H_paper') = 12`), and
`G₂.restrictedThresholdDim = 12`. -/
theorem exm_452_part2 :
    let s₂ : Fin 4 → ℕ := ![2, 4, 6, 8]
    let t₂ : Fin 4 → ℕ := ![1, 1, 1, 1]
    let sPaper' : Fin 10 → ℕ := ![2, 1, 1, 2, 1, 1, 1, 1, 1, 1]
    let tPaper' : Fin 10 → ℕ := ![1, 2, 1, 1, 1, 1, 2, 1, 1, 1]
    let G₂ := creationThresholdGraph (blockBinaryString s₂ t₂)
    let H_paper' := creationThresholdGraph (blockBinaryString sPaper' tPaper')
    G₂.metricDim = 19 ∧
      (∃ H : SimpleGraph (Fin (blockBinaryString s₂ t₂).length),
        G₂ ≤ H ∧ Nonempty (H ≃g H_paper') ∧ H.IsThresholdGraph ∧ H.metricDim = 12) ∧
      G₂.restrictedThresholdDim = 12 := by
  intro s₂ t₂ sPaper' tPaper' G₂ H_paper'
  have hs₂ : ∀ i, 1 ≤ s₂ i := fun i ↦ by fin_cases i <;> decide
  have ht₂ : ∀ i, 1 ≤ t₂ i := fun i ↦ by fin_cases i <;> decide
  have hsP' : ∀ i, 1 ≤ sPaper' i := fun i ↦ by fin_cases i <;> decide
  have htP' : ∀ i, 1 ≤ tPaper' i := fun i ↦ by fin_cases i <;> decide
  have hl₂ : (List.ofFn fun i : Fin 4 ↦ (s₂ i, t₂ i)) =
      [(2, 1), (4, 1), (6, 1), (8, 1)] := by decide
  have hlP' : (List.ofFn fun i : Fin 10 ↦ (sPaper' i, tPaper' i)) =
      [(2, 1), (1, 2), (1, 1), (2, 1), (1, 1), (1, 1), (1, 2), (1, 1), (1, 1), (1, 1)] := by
    decide
  have hG₂_dim : G₂.metricDim = 19 := by
    dsimp only [G₂]
    rw [metricDim_creationThresholdGraph_blockBinaryString (by decide) hs₂ ht₂,
      algAThresh_def, hl₂]
    repeat rw [algAThreshAux_cons_gt_one (by decide)]
    rw [algAThreshAux_nil]
    decide
  have hHP'_dim : H_paper'.metricDim = 12 := by
    dsimp only [H_paper']
    rw [metricDim_creationThresholdGraph_blockBinaryString (by decide) hsP' htP',
      algAThresh_def, hlP']
    repeat (first
      | rw [algAThreshAux_cons_gt_one (by decide)]
      | rw [algAThreshAux_cons_le_one (by decide)])
    rw [algAThreshAux_nil]
    decide
  have hb₂ : blockBinaryString s₂ t₂ =
      [false, false, true,
       false, false, false, false, true,
       false, false, false, false, false, false, true,
       false, false, false, false, false, false, false, false, true] := by decide
  have hbP' : blockBinaryString sPaper' tPaper' =
      [false, false, true,
       false, true, true, false, true,
       false, false, true, false, true, false, true,
       false, true, true, false, true, false, true, false, true] := by decide
  have hlenP' : (blockBinaryString s₂ t₂).length = (blockBinaryString sPaper' tPaper').length := by
    rw [hb₂, hbP']; rfl
  let HP' : SimpleGraph (Fin (blockBinaryString s₂ t₂).length) :=
    H_paper'.comap (finCongr hlenP')
  let isoP' : HP' ≃g H_paper' := ⟨finCongr hlenP', Iff.rfl⟩
  have hleP' : G₂ ≤ HP' :=
    creationThresholdGraph_le_comap_sameOrder hb₂ hbP' rfl (by decide)
  have hHP'_thresh : HP'.IsThresholdGraph :=
    isoP'.isThresholdGraph_iff.mpr (isThresholdGraph_creationThresholdGraph _)
  have hHP'_dim' : HP'.metricDim = 12 := isoP'.metricDim_eq.trans hHP'_dim
  have hlo : 12 ≤ G₂.restrictedThresholdDim :=
    half_le_restrictedThresholdDim_of_length (by decide) hs₂ ht₂ (by rw [hb₂])
  have hhi : G₂.restrictedThresholdDim ≤ 12 :=
    (restrictedThresholdDim_le_of_le hleP' hHP'_thresh).trans_eq hHP'_dim'
  exact ⟨hG₂_dim, ⟨HP', hleP', ⟨isoP'⟩, hHP'_thresh, hHP'_dim'⟩, le_antisymm hhi hlo⟩

end Examples

end Papers.arxiv_2211_12309

