module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Michael Krivelevich, Benny
   Sudakov, "Complete minors and average degree: A short proof", arXiv:2202.08530,
   https://arxiv.org/abs/2202.08530, DOI: https://doi.org/10.1002/jgt.22937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.Domination.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2202_08530.MinimalMinor
import Papers.arxiv_2202_08530.ProbabilisticLemma

/-!
# Complete Minors and Average Degree (Main Theorem)

Formalization of the main theorem of Noga Alon, Michael Krivelevich, and Benny Sudakov,
*"Complete minors and average degree: A short proof"*, `arXiv:2202.08530`
(`https://arxiv.org/abs/2202.08530`): every finite simple graph with average degree at least $d$
(for sufficiently large $d$) contains a complete minor $K_k$ with
$k \ge \frac{d}{10 \sqrt{\ln d}}$.

## Main declarations

* `Papers.arxiv_2202_08530.exists_cliqueMinor_of_avgDegree_ge`: existence of a threshold $D$ such
  that for all $d \ge D$, any finite simple graph $G$ with $|E(G)| / |V(G)| \ge d$ contains a
  $K_k$-minor with $k \ge d / (10 \sqrt{\ln d})$.
* `Papers.arxiv_2202_08530.exists_completeGraph_avgDegree_ge`: intended-domain non-vacuity check
  exhibiting, for every integer $d \ge 1$, a nonempty finite simple graph satisfying
  $|E(G)| / |V(G)| \ge d$.

## Source correspondence

* `main.tex`, Theorem 1 (, lines 109--112 and proof on
  lines 150--172): `Papers.arxiv_2202_08530.exists_cliqueMinor_of_avgDegree_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_08530

open SimpleGraph

section Helpers

private lemma sqrt_log_two_mul_le {d : ℕ} (hd : 2 ≤ d) :
    Real.sqrt (Real.log (2 * (d : ℝ))) ≤ Real.sqrt (Real.log d) + 1 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogd_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hsq_nn : 0 ≤ Real.sqrt (Real.log d) := Real.sqrt_nonneg _
  have hle : Real.log (2 * (d : ℝ)) ≤ (Real.sqrt (Real.log d) + 1) ^ 2 := by
    rw [Real.log_mul (by norm_num) hd_pos.ne']
    have hsq : Real.sqrt (Real.log d) ^ 2 = Real.log d := Real.sq_sqrt hlogd_nn
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩

private lemma exp_neg_sqrt_log_div_three_le {d : ℕ} (hd : 2 ≤ d)
    (hy : 60000 ≤ Real.sqrt (Real.log d)) :
    Real.exp (-Real.sqrt (Real.log (2 * (d : ℝ))) / 3) ≤ 1 / 6 := by
  have hd_ge : (d : ℝ) ≤ 2 * (d : ℝ) := by linarith
  have hlog_le : Real.log d ≤ Real.log (2 * (d : ℝ)) :=
    Real.log_le_log (by positivity) hd_ge
  have hsqrt_le : Real.sqrt (Real.log d) ≤ Real.sqrt (Real.log (2 * (d : ℝ))) :=
    Real.sqrt_le_sqrt hlog_le
  set z : ℝ := Real.sqrt (Real.log (2 * (d : ℝ))) / 3
  have hz : 6 ≤ z := by dsimp only [z]; linarith
  have hexp : (6 : ℝ) ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  rw [show -Real.sqrt (Real.log (2 * (d : ℝ))) / 3 = -z by ring, Real.exp_neg,
    inv_le_comm₀ (Real.exp_pos z) (by norm_num)]
  norm_num at hexp ⊢
  exact hexp

private lemma iteration_bound_div_sqrt_log {d : ℕ} (hd : 2 ≤ d)
    (hy : 60000 ≤ Real.sqrt (Real.log d)) {r : ℕ}
    (hr : r < Nat.ceil ((d : ℝ) / (10 * Real.sqrt (Real.log d)))) :
    (r : ℝ) ≤ (2 * (d : ℝ)) / Real.sqrt (Real.log (2 * (d : ℝ))) := by
  set y : ℝ := Real.sqrt (Real.log d)
  have hy_pos : 0 < y := by linarith
  have hlt : (r : ℝ) < (d : ℝ) / (10 * y) := Nat.lt_ceil.mp hr
  have hz_pos : 0 < Real.sqrt (Real.log (2 * (d : ℝ))) := by
    have h1 : (2 : ℝ) < 2 * (d : ℝ) := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  have hz_le : Real.sqrt (Real.log (2 * (d : ℝ))) ≤ y + 1 := sqrt_log_two_mul_le hd
  have hy1 : y + 1 ≤ 20 * y := by linarith
  have hdiv : (d : ℝ) / (10 * y) ≤ (2 * (d : ℝ)) / Real.sqrt (Real.log (2 * (d : ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) hz_pos]
    have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    calc
      (d : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ))) ≤ (d : ℝ) * (y + 1) :=
        mul_le_mul_of_nonneg_left hz_le hd_nn
      _ ≤ (d : ℝ) * (20 * y) := mul_le_mul_of_nonneg_left hy1 hd_nn
      _ = 2 * (d : ℝ) * (10 * y) := by ring
  exact hlt.le.trans hdiv

private lemma three_mul_k_mul_M_lt {d : ℕ} (hd : 2 ≤ d)
    (hy : 60000 ≤ Real.sqrt (Real.log d))
    (hd_exp : Real.exp (Real.sqrt (Real.log d) ^ 2) ≤ d) :
    3 * (Nat.ceil ((d : ℝ) / (10 * Real.sqrt (Real.log d))) *
      (Nat.floor (3.1 * Real.sqrt (Real.log (2 * (d : ℝ)))) + 65)) < d := by
  set y : ℝ := Real.sqrt (Real.log d)
  have hy_pos : 0 < y := by linarith
  set k : ℕ := Nat.ceil ((d : ℝ) / (10 * y))
  set M : ℕ := Nat.floor (3.1 * Real.sqrt (Real.log (2 * (d : ℝ)))) + 65
  have hk_lt : (k : ℝ) < (d : ℝ) / (10 * y) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hz_le : Real.sqrt (Real.log (2 * (d : ℝ))) ≤ y + 1 := sqrt_log_two_mul_le hd
  have hfloor_le : (Nat.floor (3.1 * Real.sqrt (Real.log (2 * (d : ℝ)))) : ℝ) ≤
      3.1 * Real.sqrt (Real.log (2 * (d : ℝ))) := Nat.floor_le (by positivity)
  have hM_le : (M : ℝ) ≤ 3.2 * y := by
    have hcast : (M : ℝ) =
        (Nat.floor (3.1 * Real.sqrt (Real.log (2 * (d : ℝ)))) : ℝ) + 65 := by
      dsimp only [M]; push_cast; rfl
    linarith
  have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hprod : (k : ℝ) * (M : ℝ) ≤ 0.32 * (d : ℝ) + 3.2 * y := by
    calc
      (k : ℝ) * (M : ℝ) ≤ ((d : ℝ) / (10 * y) + 1) * (3.2 * y) :=
        mul_le_mul hk_lt.le hM_le hM_nn (by positivity)
      _ = 0.32 * (d : ℝ) + 3.2 * y := by field_simp [hy_pos.ne']; ring
  have hexp4 : y ^ 4 / 2 ≤ Real.exp (y ^ 2) := by
    have h := Real.sum_le_exp_of_nonneg (sq_nonneg y) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    have h0 : 0 ≤ (y ^ 2) ^ 0 / Nat.factorial 0 := by positivity
    have h1 : 0 ≤ (y ^ 2) ^ 1 / Nat.factorial 1 := by positivity
    have h2 : (y ^ 2) ^ 2 / Nat.factorial 2 = y ^ 4 / 2 := by ring
    linarith
  have hy3 : (250 : ℝ) < y ^ 3 / 2 := by nlinarith
  have hy4 : 250 * y < (d : ℝ) := by
    have hmul : 250 * y < (y ^ 3 / 2) * y := mul_lt_mul_of_pos_right hy3 hy_pos
    have hmul' : (y ^ 3 / 2) * y = y ^ 4 / 2 := by ring
    linarith
  have hreal : 3 * ((k : ℝ) * (M : ℝ)) < (d : ℝ) := by linarith
  exact_mod_cast hreal

private noncomputable def nonNbr {V : Type*} (H : SimpleGraph V) (S : Set V) : Set V :=
  {v : V | ¬ ∃ u ∈ S, H.Adj u v}

private lemma mem_nonNbr_iff {V : Type*} (H : SimpleGraph V) (S : Set V) (v : V) :
    v ∈ nonNbr H S ↔ ¬ ∃ u ∈ S, H.Adj u v := Iff.rfl

private lemma connected_induce_image_subtype {V : Type*} (G : SimpleGraph V) (U : Set V)
    (B : Set U) (hB : ((G.induce U).induce B).Connected) :
    (G.induce ((Subtype.val : U → V) '' B)).Connected := by
  let e : (G.induce ((Subtype.val : U → V) '' B)) ≃g ((G.induce U).induce B) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.2.choose, x.2.choose_spec.1⟩
          invFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun x ↦ Subtype.ext x.2.choose_spec.2
          right_inv := fun y ↦ Subtype.ext (Subtype.ext
            (⟨y.1, y.2, rfl⟩ : ∃ u ∈ B, u.1 = y.1.1).choose_spec.2) }
      map_rel_iff' := by
        intro x₁ x₂
        change G.Adj (x₁.2.choose).1 (x₂.2.choose).1 ↔ G.Adj x₁.1 x₂.1
        rw [x₁.2.choose_spec.2, x₂.2.choose_spec.2] }
  exact (Iso.connected_iff e).mpr hB

private lemma degree_induce_compl_add_ncard {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Set V) [DecidablePred (· ∈ Uᶜ)] (v : ↥Uᶜ) :
    G.degree v.1 ≤ (G.induce Uᶜ).degree v + U.ncard := by
  classical
  have hsub : G.neighborSet v.1 ⊆ (Subtype.val '' (G.induce Uᶜ).neighborSet v) ∪ U := by
    intro w hw
    by_cases hwU : w ∈ U
    · exact Or.inr hwU
    · exact Or.inl ⟨⟨w, hwU⟩, hw, rfl⟩
  have hnc1 : (G.neighborSet v.1).ncard ≤
      ((Subtype.val '' (G.induce Uᶜ).neighborSet v) ∪ U).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hnc2 : ((Subtype.val '' (G.induce Uᶜ).neighborSet v) ∪ U).ncard ≤
      (Subtype.val '' (G.induce Uᶜ).neighborSet v).ncard + U.ncard :=
    Set.ncard_union_le _ _
  have himg : (Subtype.val '' (G.induce Uᶜ).neighborSet v).ncard =
      ((G.induce Uᶜ).neighborSet v).ncard :=
    Set.InjOn.ncard_image (fun a _ b _ h ↦ Subtype.ext h)
  rw [← G.card_neighborSet_eq_degree, ← (G.induce Uᶜ).card_neighborSet_eq_degree,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  omega

private lemma exists_branchSets_prefix {m₁ : ℕ} (H₁ : SimpleGraph (Fin m₁))
    {d : ℕ} (hm₁_le : m₁ ≤ 2 * d)
    (hconn₁ : H₁.IsVertexConnected ((d + 2) / 3 : ℕ))
    (hdeg₁ : ∀ [DecidableRel H₁.Adj], 2 * d ≤ 3 * H₁.minDegree)
    {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, ∀ {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      Fintype.card V ≤ n →
      (n : ℝ) / 6 ≤ (H.minDegree : ℝ) →
      ∀ (t : ℕ), (t : ℝ) ≤ (n : ℝ) / Real.sqrt (Real.log n) →
      ∀ (A : Fin t → Set V),
      (∀ j : Fin t, ((A j).ncard : ℝ) ≤ (n : ℝ) * Real.exp (-Real.sqrt (Real.log n) / 3)) →
      ∃ B : Set V,
        (B.ncard : ℝ) ≤ 3.1 * Real.sqrt (Real.log n) ∧
        (((H.setClosedNeighborSet B)ᶜ).ncard : ℝ) ≤
          (n : ℝ) * Real.exp (-Real.sqrt (Real.log n) / 3) ∧
        (∀ j : Fin t, (B \ A j).Nonempty) ∧
        Nat.card (H.induce B).ConnectedComponent ≤ 6)
    (hdN₀ : N₀ ≤ 2 * d) (hd2 : 2 ≤ d)
    (hy : 60000 ≤ Real.sqrt (Real.log d))
    (hd_exp : Real.exp (Real.sqrt (Real.log d) ^ 2) ≤ d) :
    ∀ r ≤ Nat.ceil ((d : ℝ) / (10 * Real.sqrt (Real.log d))),
      ∃ B : Fin r → Set (Fin m₁),
        (∀ j : Fin r, (B j).Nonempty) ∧
        (∀ j : Fin r, (H₁.induce (B j)).Connected) ∧
        Pairwise (fun j₁ j₂ : Fin r ↦ Disjoint (B j₁) (B j₂)) ∧
        (∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → ∃ x ∈ B j₁, ∃ y ∈ B j₂, H₁.Adj x y) ∧
        (∀ j : Fin r, (B j).ncard ≤ Nat.floor (3.1 * Real.sqrt (Real.log (2 * d))) + 65) ∧
        (∀ j : Fin r, ((nonNbr H₁ (B j) ∩ (⋃ l : Fin r, B l)ᶜ).ncard : ℝ) ≤
          (2 * d : ℝ) * Real.exp (-Real.sqrt (Real.log (2 * d)) / 3)) := by
  classical
  set k : ℕ := Nat.ceil ((d : ℝ) / (10 * Real.sqrt (Real.log d)))
  set M : ℕ := Nat.floor (3.1 * Real.sqrt (Real.log (2 * d))) + 65
  set boundA : ℝ := (2 * d : ℝ) * Real.exp (-Real.sqrt (Real.log (2 * d)) / 3)
  intro r hr
  induction r with
  | zero =>
    exact ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ r ih =>
    obtain ⟨B, hB_ne, hB_conn, hB_disj, hB_adj, hB_card, hB_nonNbr⟩ := ih (Nat.le_of_succ_le hr)
    let U : Set (Fin m₁) := ⋃ l : Fin r, B l
    have hU_card : U.ncard ≤ r * M := by
      have hfin : U = ((Finset.univ : Finset (Fin r)).biUnion
          fun l ↦ (Set.toFinite (B l)).toFinset : Set (Fin m₁)) := by
        ext x
        simp [U]
      rw [hfin, Set.ncard_coe_finset]
      calc
        ((Finset.univ : Finset (Fin r)).biUnion fun l ↦ (Set.toFinite (B l)).toFinset).card
          ≤ ∑ l : Fin r, ((Set.toFinite (B l)).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _l : Fin r, M := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
            exact hB_card l
        _ = r * M := by simp
    have h3kM : 3 * (k * M) < d := three_mul_k_mul_M_lt hd2 hy hd_exp
    have hrk : r < k := hr
    have hr_le_k : r * M ≤ k * M := Nat.mul_le_mul_right M hrk.le
    have h3U : 3 * U.ncard < d := by omega
    have hU_lt_ceil : U.ncard < (d + 2) / 3 := by omega
    have hU_encard : U.encard < (((d + 2) / 3 : ℕ) : ℕ∞) := by
      rw [← (Set.toFinite U).cast_ncard_eq]
      exact Nat.cast_lt.mpr hU_lt_ceil
    have hpre_rem : (H₁.induce Uᶜ).Preconnected :=
      (isVertexConnected_iff.mp hconn₁).2 hU_encard
    have hm₁_ge : (d + 2) / 3 + 1 ≤ m₁ := by
      have hcard1 := hconn₁.add_one_le_natCard
      rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard1
    have hcompl_card : U.ncard + Uᶜ.ncard = m₁ := by
      have h := Set.ncard_add_ncard_compl U
      rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    have hcompl_pos : Uᶜ.ncard ≠ 0 := by omega
    obtain ⟨v_rem, hv_rem⟩ := Set.nonempty_of_ncard_ne_zero hcompl_pos
    have hne_rem : Nonempty ↥Uᶜ := ⟨⟨v_rem, hv_rem⟩⟩
    let H_rem : SimpleGraph ↥Uᶜ := H₁.induce Uᶜ
    have hconn_rem : H_rem.Connected := ⟨hpre_rem⟩
    have hcard_rem : Fintype.card ↥Uᶜ ≤ 2 * d := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      omega
    have hdeg_rem_nat : d < 3 * H_rem.minDegree := by
      obtain ⟨v, hv⟩ := H_rem.exists_minimal_degree_vertex
      have h1 : 2 * d ≤ 3 * H₁.degree v.1 :=
        hdeg₁.trans (Nat.mul_le_mul_left 3 (H₁.minDegree_le_degree v.1))
      have h2 : H₁.degree v.1 ≤ H_rem.degree v + U.ncard := degree_induce_compl_add_ncard H₁ U v
      omega
    have hdeg_rem_real : ((2 * d : ℕ) : ℝ) / 6 ≤ (H_rem.minDegree : ℝ) := by
      have hlt_r : (d : ℝ) < 3 * (H_rem.minDegree : ℝ) := by exact_mod_cast hdeg_rem_nat
      push_cast
      linarith
    have hdiam_rem : ∀ u v : ↥Uᶜ, H_rem.dist u v ≤ 14 :=
      dist_le_fourteen_of_minDegree H_rem hconn_rem hcard_rem hdeg_rem_nat
    have ht_le : (r : ℝ) ≤ ((2 * d : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * d : ℕ) : ℝ)) := by
      push_cast
      exact iteration_bound_div_sqrt_log hd2 hy hrk
    let A' : Fin r → Set ↥Uᶜ := fun j ↦ {v : ↥Uᶜ | v.1 ∈ nonNbr H₁ (B j)}
    have hA'_card : ∀ j : Fin r,
        ((A' j).ncard : ℝ) ≤ ((2 * d : ℕ) : ℝ) *
          Real.exp (-Real.sqrt (Real.log ((2 * d : ℕ) : ℝ)) / 3) := by
      intro j
      have himg_eq : (Subtype.val '' A' j).ncard = (A' j).ncard :=
        Set.InjOn.ncard_image (fun a _ b _ h ↦ Subtype.ext h)
      have hsub : Subtype.val '' A' j ⊆ nonNbr H₁ (B j) ∩ Uᶜ := by
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨hv, v.2⟩
      have hle : (A' j).ncard ≤ (nonNbr H₁ (B j) ∩ Uᶜ).ncard := by
        rw [← himg_eq]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      push_cast
      exact (Nat.cast_le.mpr hle).trans (hB_nonNbr j)
    obtain ⟨B₀, hB₀_card, hB₀_dom, hB₀_trans, hB₀_comp⟩ :=
      hN₀ (2 * d) hdN₀ H_rem hcard_rem hdeg_rem_real r ht_le A' hA'_card
    have hB₀_ne : B₀.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hB₀_emp
      have hdom_univ : (H_rem.setClosedNeighborSet B₀)ᶜ = Set.univ := by
        rw [hB₀_emp, SimpleGraph.setClosedNeighborSet_empty, Set.compl_empty]
      have hnc_univ : ((H_rem.setClosedNeighborSet B₀)ᶜ).ncard = Fintype.card ↥Uᶜ := by
        rw [hdom_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
      obtain ⟨v₀⟩ := hne_rem
      have hcard_gt : d < 3 * Fintype.card ↥Uᶜ := by
        have hlt := lt_of_le_of_lt (H_rem.minDegree_le_degree v₀) (H_rem.degree_lt_card_verts v₀)
        omega
      have hexp_le : Real.exp (-Real.sqrt (Real.log (2 * (d : ℝ))) / 3) ≤ 1 / 6 :=
        exp_neg_sqrt_log_div_three_le hd2 hy
      have hbound_le : boundA ≤ (d : ℝ) / 3 := by
        dsimp only [boundA]
        have hd_nn : 0 ≤ 2 * (d : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hexp_le hd_nn
        linarith
      rw [hnc_univ] at hB₀_dom
      push_cast at hB₀_dom
      have hcard_gt_r : (d : ℝ) < 3 * (Fintype.card ↥Uᶜ : ℝ) := by exact_mod_cast hcard_gt
      linarith
    obtain ⟨B', hB₀_sub_B', hB'_conn, hB'_card⟩ :=
      exists_connected_superset_of_components_le_six H_rem hconn_rem hdiam_rem hB₀_ne hB₀_comp
    let newB : Set (Fin m₁) := (Subtype.val : ↥Uᶜ → Fin m₁) '' B'
    let B_next : Fin (r + 1) → Set (Fin m₁) :=
      fun j ↦ if h : j.1 < r then B ⟨j.1, h⟩ else newB
    have hB_next_cast : ∀ j₀ : Fin r, B_next (Fin.castSucc j₀) = B j₀ := by
      intro j₀
      dsimp only [B_next]
      split_ifs with h
      · rfl
      · exact absurd j₀.2 h
    have hB_next_last : B_next (Fin.last r) = newB := by
      dsimp only [B_next]
      split_ifs with h
      · exact absurd h (lt_irrefl r)
      · rfl
    refine ⟨B_next, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last =>
        rw [hB_next_last]
        exact (hB₀_ne.mono hB₀_sub_B').image _
      | cast j₀ =>
        rw [hB_next_cast j₀]
        exact hB_ne j₀
    · intro j
      induction j using Fin.lastCases with
      | last =>
        rw [hB_next_last]
        exact connected_induce_image_subtype H₁ Uᶜ B' hB'_conn
      | cast j₀ =>
        rw [hB_next_cast j₀]
        exact hB_conn j₀
    · intro j₁ j₂ hne
      have hnew_disj : ∀ j₀ : Fin r, Disjoint (B j₀) newB := by
        intro j₀
        rw [Set.disjoint_left]
        rintro x hxB ⟨v, _, rfl⟩
        exact v.2 (Set.mem_iUnion.mpr ⟨j₀, hxB⟩)
      induction j₁ using Fin.lastCases with
      | last =>
        induction j₂ using Fin.lastCases with
        | last => exact (hne rfl).elim
        | cast j₂₀ =>
          rw [hB_next_last, hB_next_cast j₂₀]
          exact (hnew_disj j₂₀).symm
      | cast j₁₀ =>
        induction j₂ using Fin.lastCases with
        | last =>
          rw [hB_next_cast j₁₀, hB_next_last]
          exact hnew_disj j₁₀
        | cast j₂₀ =>
          rw [hB_next_cast j₁₀, hB_next_cast j₂₀]
          exact hB_disj (fun h ↦ hne (congrArg Fin.castSucc h))
    · intro j₁ j₂ hne
      have hnew_adj : ∀ j₀ : Fin r, ∃ x ∈ B j₀, ∃ y ∈ newB, H₁.Adj x y := by
        intro j₀
        obtain ⟨w, hwB₀, hwA'⟩ := hB₀_trans j₀
        have hw_not_nonNbr : w.1 ∉ nonNbr H₁ (B j₀) := hwA'
        rw [mem_nonNbr_iff, not_not] at hw_not_nonNbr
        obtain ⟨x, hxB, hadj⟩ := hw_not_nonNbr
        exact ⟨x, hxB, w.1, ⟨w, hB₀_sub_B' hwB₀, rfl⟩, hadj⟩
      induction j₁ using Fin.lastCases with
      | last =>
        induction j₂ using Fin.lastCases with
        | last => exact (hne rfl).elim
        | cast j₂₀ =>
          rw [hB_next_last, hB_next_cast j₂₀]
          obtain ⟨x, hxB, y, hynew, hadj⟩ := hnew_adj j₂₀
          exact ⟨y, hynew, x, hxB, hadj.symm⟩
      | cast j₁₀ =>
        induction j₂ using Fin.lastCases with
        | last =>
          rw [hB_next_cast j₁₀, hB_next_last]
          exact hnew_adj j₁₀
        | cast j₂₀ =>
          rw [hB_next_cast j₁₀, hB_next_cast j₂₀]
          exact hB_adj j₁₀ j₂₀ (fun h ↦ hne (congrArg Fin.castSucc h))
    · intro j
      induction j using Fin.lastCases with
      | last =>
        rw [hB_next_last]
        have himg_card : ((Subtype.val : ↥Uᶜ → Fin m₁) '' B').ncard = B'.ncard :=
          Set.InjOn.ncard_image (fun a _ b _ h ↦ Subtype.ext h)
        have hfloor_B₀ : B₀.ncard ≤ Nat.floor (3.1 * Real.sqrt (Real.log (2 * d))) := by
          rw [Nat.le_floor_iff (by positivity)]
          simpa using hB₀_card
        dsimp only [newB]
        omega
      | cast j₀ =>
        rw [hB_next_cast j₀]
        exact hB_card j₀
    · intro j
      let U_next : Set (Fin m₁) := ⋃ l : Fin (r + 1), B_next l
      have hU_sub : U ⊆ U_next := by
        intro x hx
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨Fin.castSucc l, by rwa [hB_next_cast l]⟩
      have hnew_sub : newB ⊆ U_next := by
        intro x hx
        exact Set.mem_iUnion.mpr ⟨Fin.last r, by rwa [hB_next_last]⟩
      induction j using Fin.lastCases with
      | last =>
        rw [hB_next_last]
        have hsub : nonNbr H₁ newB ∩ U_nextᶜ ⊆
            (Subtype.val : ↥Uᶜ → Fin m₁) '' (H_rem.setClosedNeighborSet B₀)ᶜ := by
          intro x ⟨hx_non, hx_notU⟩
          have hx_not_old : x ∈ Uᶜ := fun hxU ↦ hx_notU (hU_sub hxU)
          have hx_not_new : x ∉ newB := fun hxnew ↦ hx_notU (hnew_sub hxnew)
          refine ⟨⟨x, hx_not_old⟩, ?_, rfl⟩
          intro hmem
          rw [SimpleGraph.mem_setClosedNeighborSet] at hmem
          rcases hmem with hxB₀ | ⟨u, huB₀, hadj⟩
          · exact hx_not_new ⟨⟨x, hx_not_old⟩, hB₀_sub_B' hxB₀, rfl⟩
          · exact hx_non ⟨u.1, ⟨u, hB₀_sub_B' huB₀, rfl⟩, hadj⟩
        have himg_card :
            ((Subtype.val : ↥Uᶜ → Fin m₁) '' (H_rem.setClosedNeighborSet B₀)ᶜ).ncard =
              ((H_rem.setClosedNeighborSet B₀)ᶜ).ncard :=
          Set.InjOn.ncard_image (fun a _ b _ h ↦ Subtype.ext h)
        have hle : (nonNbr H₁ newB ∩ U_nextᶜ).ncard ≤
            ((H_rem.setClosedNeighborSet B₀)ᶜ).ncard := by
          rw [← himg_card]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        push_cast at hB₀_dom ⊢
        exact (Nat.cast_le.mpr hle).trans hB₀_dom
      | cast j₀ =>
        rw [hB_next_cast j₀]
        have hsub : nonNbr H₁ (B j₀) ∩ U_nextᶜ ⊆ nonNbr H₁ (B j₀) ∩ Uᶜ :=
          Set.inter_subset_inter_right _ (Set.compl_subset_compl.mpr hU_sub)
        have hle : (nonNbr H₁ (B j₀) ∩ U_nextᶜ).ncard ≤
            (nonNbr H₁ (B j₀) ∩ Uᶜ).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
        exact (Nat.cast_le.mpr hle).trans (hB_nonNbr j₀)

end Helpers

/-- **Kostochka--Thomason complete minor theorem (Alon--Krivelevich--Sudakov proof)**: there exists
a threshold `D : ℕ` such that for every integer `d ≥ D`, any finite simple graph `G` with average
degree condition `|E(G)| / |V(G)| ≥ d` contains a minor of the complete graph `K_k` with
`k ≥ d / (10 * sqrt (log d))`. -/
theorem exists_cliqueMinor_of_avgDegree_ge :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      (d : ℝ) ≤ (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) →
      ∃ k : ℕ, (d : ℝ) / (10 * Real.sqrt (Real.log d)) ≤ (k : ℝ) ∧ G.HasCliqueMinor k := by
  obtain ⟨N₀, hN₀⟩ := exists_dominating_transversal_subset.{0}
  refine ⟨max N₀ (Nat.ceil (Real.exp ((60000 : ℝ) ^ 2)) + 100), ?_⟩
  intro d hd V _ G havg
  have hdN₀ : N₀ ≤ 2 * d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hexp_le : Real.exp ((60000 : ℝ) ^ 2) ≤ d := by
    have hceil : Nat.ceil (Real.exp ((60000 : ℝ) ^ 2)) ≤ d := by omega
    exact (Nat.le_of_ceil_le hceil).trans (by exact_mod_cast le_rfl)
  have hy_sq_ge : (60000 : ℝ) ^ 2 ≤ Real.log d := by
    rw [← Real.log_exp ((60000 : ℝ) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hy : 60000 ≤ Real.sqrt (Real.log d) := Real.le_sqrt_of_sq_le hy_sq_ge
  have hd_exp : Real.exp (Real.sqrt (Real.log d) ^ 2) ≤ d := by
    rw [Real.sq_sqrt (by nlinarith), Real.exp_log (by positivity)]
  obtain ⟨m, H, hm_pos, hm_le, hHG, hH_deg⟩ :=
    exists_minor_subgraph_minDegree G hd1 havg
  obtain ⟨m₁, H₁, _, hm₁_le, hH₁H, hconn₁, hdeg₁⟩ :=
    exists_vertexConnected_inducedSubgraph H hd1
      (by simpa using hm_pos) (by simpa using hm_le) hH_deg
  set k : ℕ := Nat.ceil ((d : ℝ) / (10 * Real.sqrt (Real.log d)))
  obtain ⟨B, hB_ne, hB_conn, hB_disj, hB_adj, _, _⟩ :=
    exists_branchSets_prefix H₁ hm₁_le hconn₁ hdeg₁ hN₀ hdN₀ hd2 hy hd_exp k le_rfl
  have hmodel : IsMinorModel (completeGraph (Fin k)) H₁ B :=
    (isMinorModel_iff (completeGraph (Fin k)) H₁ B).mpr
      ⟨hB_ne, hB_conn, hB_disj, fun {u v} huv ↦ hB_adj u v huv⟩
  have hk_H₁ : (completeGraph (Fin k)).IsMinor H₁ := ⟨B, hmodel⟩
  exact ⟨k, Nat.le_ceil _, hk_H₁.trans (hH₁H.trans hHG)⟩

/-- Intended-domain non-vacuity witness: for every integer `d ≥ 1`, the complete graph on
`2 * d + 1` vertices is nonempty and satisfies `|E(G)| / |V(G)| ≥ d`. -/
theorem exists_completeGraph_avgDegree_ge {d : ℕ} (hd : 1 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Nonempty V ∧ (d : ℝ) ≤ (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) := by
  classical
  refine ⟨Fin (2 * d + 1), inferInstance, ⊤, ⟨⟨0, by omega⟩⟩, ?_⟩
  have hdeg : ∑ v : Fin (2 * d + 1), (⊤ : SimpleGraph (Fin (2 * d + 1))).degree v =
      2 * (⊤ : SimpleGraph (Fin (2 * d + 1))).edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges ⊤
  have htop : ∀ v : Fin (2 * d + 1),
      (⊤ : SimpleGraph (Fin (2 * d + 1))).degree v = 2 * d := by
    intro v
    have hnbr : (⊤ : SimpleGraph (Fin (2 * d + 1))).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    omega
  have hsum : ∑ v : Fin (2 * d + 1), (⊤ : SimpleGraph (Fin (2 * d + 1))).degree v =
      (2 * d + 1) * (2 * d) := by
    simp [htop]
  have hedge : (⊤ : SimpleGraph (Fin (2 * d + 1))).edgeSet.ncard = (2 * d + 1) * d := by
    have hcard_eq : (⊤ : SimpleGraph (Fin (2 * d + 1))).edgeSet.ncard =
        (⊤ : SimpleGraph (Fin (2 * d + 1))).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    have h2 : 2 * (⊤ : SimpleGraph (Fin (2 * d + 1))).edgeSet.ncard = 2 * ((2 * d + 1) * d) := by
      calc
        2 * (⊤ : SimpleGraph (Fin (2 * d + 1))).edgeSet.ncard
          = 2 * (⊤ : SimpleGraph (Fin (2 * d + 1))).edgeFinset.card := by rw [hcard_eq]
        _ = (2 * d + 1) * (2 * d) := hdeg.symm.trans hsum
        _ = 2 * ((2 * d + 1) * d) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2
  rw [hedge, Fintype.card_fin]
  have hpos : (0 : ℝ) < (2 * d + 1 : ℕ) := by positivity
  rw [le_div_iff₀ hpos]
  push_cast
  nlinarith

end Papers.arxiv_2202_08530
