/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanting Zhang, Zhenzhen Lou, "Maxima of the
   Q-index: Graphs with no K1,t-minor", arXiv:2202.09569, https://arxiv.org/abs/2202.09569, DOI:
   https://doi.org/10.1016/j.laa.2022.08.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09569.SmallOrder
public import Papers.arxiv_2202_09569.LargeOrderCaseTwo
public import Papers.arxiv_2202_09569.LargeOrderCaseA11Two
public import Papers.arxiv_2202_09569.LargeOrderCaseA11LeOne

/-!
# Theorem 1.5, Joint Non-Vacuity Witnesses, and Statement-Discrepancy Counterexamples

This module assembles the large-order (`n ≥ t + 2`) and small-order (`n = t + 1`) branches into
the complete repaired **Theorem 1.5** (`thm::1.5`) of Yanting Zhang and Zhenzhen Lou, *"Maxima of
the Q-index: Graphs with no $K_{1,t}$-minor"* (`arXiv:2202.09569`), proves existence and strict
extremal characterization of the canonical maximizers, verifies joint non-vacuity on concrete
witnesses for all three regimes, and formalizes counterexamples for the two statement
discrepancies in Theorem 1.5 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_09569.exists_iso_subdividedCompleteGraph_of_extremal`
- `Papers.arxiv_2202_09569.exists_iso_extremal_of_starMinorFree` (**Theorem 1.5**, repaired)
- `Papers.arxiv_2202_09569.signlessLapSpectralRadius_le_extremal_and_eq_iff`
- `Papers.arxiv_2202_09569.completeMinusMatching_isExtremal`
- `Papers.arxiv_2202_09569.completeMinusStarAndMatching_isExtremal`
- `Papers.arxiv_2202_09569.subdividedCompleteGraph_isExtremal`
- `Papers.arxiv_2202_09569.nonvacuity_even_small`
- `Papers.arxiv_2202_09569.nonvacuity_odd_small`
- `Papers.arxiv_2202_09569.nonvacuity_large_order`
- `Papers.arxiv_2202_09569.erratum_odd_small_completeMinusMatching_not_starMinorFree`
- `Papers.arxiv_2202_09569.erratum_connectedness_required_for_theorem15`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.09569`):
- `thm::1.5` (`main.tex:124-133`, `n = t + 1` at `main.tex:290-344`, `n ≥ t + 2` at
  `main.tex:643-760`): `exists_iso_subdividedCompleteGraph_of_extremal`,
  `exists_iso_extremal_of_starMinorFree`, `signlessLapSpectralRadius_le_extremal_and_eq_iff`.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2202_09569

open SimpleGraph

/-! ### 1. Large-Order Extremal Theorem and Repaired Theorem 1.5 -/

section MainTheorem

/-- **Theorem 1.5 (`n ≥ t + 2`)** (`thm::1.5`, `main.tex:130, 643-760`): every connected `n`-vertex
(`t ≥ 3`, `n ≥ t + 2`) `K_{1,t}`-minor-free graph `G` maximizing the signless Laplacian spectral
radius is isomorphic to `S^{n-t}(K_t)` (`subdividedCompleteGraph t n`). -/
theorem exists_iso_subdividedCompleteGraph_of_extremal {V : Type*} [Fintype V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    Nonempty (G ≃g subdividedCompleteGraph t n) := by
  classical
  obtain ⟨x, hx_pos, hx_eig, u, hu_max⟩ := exists_pos_eigenvector_max_vertex hconn
  obtain ⟨_, h2_A1⟩ :=
    two_le_card_secondNbrs ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max
  by_cases hA1_eq2 : (nearApexA1 G t u).card = 2
  · exact exists_iso_subdividedCompleteGraph_of_card_nearApexA1_eq_two ht hn hcard hconn hfree
      hmax hx_pos hx_eig hu_max hA1_eq2
  · have hA1_ge3 : 3 ≤ (nearApexA1 G t u).card := by omega
    have hA11_le2 := card_nearApexA11_le_two ht hn hcard hconn hfree hmax hx_pos hx_eig hu_max
    by_cases hA11_eq2 : (nearApexA11 G t u).card = 2
    · exact False.elim (false_of_card_nearApexA11_eq_two ht hn hcard hconn hfree hmax
        hx_pos hx_eig hu_max hA1_ge3 hA11_eq2)
    · exact False.elim (false_of_card_nearApexA11_le_one ht hn hcard hconn hfree hmax
        hx_pos hx_eig hu_max hA1_ge3 (by omega))

/-- **Theorem 1.5 (repaired)** (`thm::1.5`, `main.tex:124-133, 290-344, 643-760`): for `t ≥ 3` and
`n ≥ t + 1`, any connected `n`-vertex `K_{1,t}`-minor-free graph `G` maximizing the signless
Laplacian spectral radius is isomorphic to `completeMinusMatching n` (`n = t + 1` even),
`completeMinusStarAndMatching n` (`n = t + 1` odd, repaired), or `subdividedCompleteGraph t n`
(`n ≥ t + 2`). -/
theorem exists_iso_extremal_of_starMinorFree {V : Type*} [Fintype V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 1 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    (n = t + 1 → Even n → Nonempty (G ≃g completeMinusMatching n)) ∧
      (n = t + 1 → Odd n → Nonempty (G ≃g completeMinusStarAndMatching n)) ∧
      (t + 2 ≤ n → Nonempty (G ≃g subdividedCompleteGraph t n)) := by
  refine ⟨fun hnt heven ↦ ?_, fun hnt hodd ↦ ?_, fun hn2 ↦ ?_⟩
  · have ht_eq : t = n - 1 := by omega
    subst ht_eq
    exact exists_iso_completeMinusMatching_of_extremal_even (by omega) heven hcard hconn hfree hmax
  · have hn5 : 5 ≤ n := by
      obtain ⟨m, rfl⟩ := hodd
      omega
    have ht_eq : t = n - 1 := by omega
    subst ht_eq
    exact exists_iso_completeMinusStarAndMatching_of_extremal_odd hn5 hodd hcard hconn
      hfree hmax
  · exact exists_iso_subdividedCompleteGraph_of_extremal ht hn2 hcard hconn hfree hmax

private lemma exists_max_connected_starMinorFree {V : Type*} [Fintype V] {t n : ℕ}
    (ht : 3 ≤ t) (hn : t + 1 ≤ n) (hcard : Fintype.card V = n) :
    ∃ (G : SimpleGraph V) (d : DecidableRel G.Adj),
      let _ := d
      G.Connected ∧ IsStarMinorFree t G ∧
        ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
          H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
  classical
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H : SimpleGraph V ↦ H.Connected ∧ IsStarMinorFree t H
  have hS_ne : S.Nonempty := by
    obtain ⟨H₀, ⟨e⟩⟩ := exists_iso_subdividedCompleteGraph (V := V) (t := t) (n := n) hcard
      (by omega)
    have hH₀_conn : H₀.Connected :=
      e.symm.connected_iff.mp (connected_subdividedCompleteGraph ht)
    have hH₀_free : IsStarMinorFree t H₀ :=
      (Iso.isStarMinorFree_iff e t).mpr (isStarMinorFree_subdividedCompleteGraph ht hn)
    exact ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₀_conn, hH₀_free⟩⟩
  obtain ⟨M, hMS, hM_max⟩ :=
    Finset.exists_max_image S (fun H ↦ H.signlessLapSpectralRadius) hS_ne
  obtain ⟨hM_conn, hM_free⟩ := (Finset.mem_filter.mp hMS).2
  refine ⟨M, Classical.decRel M.Adj, hM_conn, hM_free, fun H dH hH_conn hH_free ↦ ?_⟩
  have hH_mem : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_conn, hH_free⟩
  have hle := hM_max H hH_mem
  have hcongr : @SimpleGraph.signlessLapSpectralRadius V _ H dH =
      @SimpleGraph.signlessLapSpectralRadius V _ H (Classical.decRel H.Adj) :=
    signlessLapSpectralRadius_congr dH _
  exact hcongr.symm ▸ hle

private lemma signlessLapSpectralRadius_le_canonical_and_eq_iff {V W : Type*} [Fintype V]
    [Fintype W] {t n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {G₀ : SimpleGraph W} [DecidableRel G₀.Adj] (ht : 3 ≤ t) (hn : t + 1 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax_iso : ∀ (M : SimpleGraph V) [DecidableRel M.Adj], M.Connected → IsStarMinorFree t M →
      (∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
        H.signlessLapSpectralRadius ≤ M.signlessLapSpectralRadius) → Nonempty (M ≃g G₀)) :
    G.signlessLapSpectralRadius ≤ G₀.signlessLapSpectralRadius ∧
      (G.signlessLapSpectralRadius = G₀.signlessLapSpectralRadius ↔ Nonempty (G ≃g G₀)) := by
  obtain ⟨M, dM, hM_conn, hM_free, hM_max⟩ :=
    exists_max_connected_starMinorFree (V := V) ht hn hcard
  let _ := dM
  obtain ⟨eM⟩ := hmax_iso M hM_conn hM_free hM_max
  have hqM : M.signlessLapSpectralRadius = G₀.signlessLapSpectralRadius :=
    eM.signlessLapSpectralRadius_eq
  have hG_le : G.signlessLapSpectralRadius ≤ G₀.signlessLapSpectralRadius :=
    (hM_max G hconn hfree).trans_eq hqM
  refine ⟨hG_le, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.signlessLapSpectralRadius_eq⟩⟩
  refine hmax_iso G hconn hfree fun H _ hH_conn hH_free ↦ ?_
  calc H.signlessLapSpectralRadius
      ≤ M.signlessLapSpectralRadius := hM_max H hH_conn hH_free
    _ = G.signlessLapSpectralRadius := hqM.trans heq.symm

/-- Sharp Q-index upper bound and uniqueness characterization for all connected `n`-vertex
`K_{1,t}`-minor-free graphs (`t ≥ 3`, `n ≥ t + 1`). -/
theorem signlessLapSpectralRadius_le_extremal_and_eq_iff {V : Type*} [Fintype V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 1 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G) :
    (n = t + 1 → Even n →
      G.signlessLapSpectralRadius ≤ (completeMinusMatching n).signlessLapSpectralRadius ∧
        (G.signlessLapSpectralRadius = (completeMinusMatching n).signlessLapSpectralRadius ↔
          Nonempty (G ≃g completeMinusMatching n))) ∧
    (n = t + 1 → Odd n →
      G.signlessLapSpectralRadius ≤ (completeMinusStarAndMatching n).signlessLapSpectralRadius ∧
        (G.signlessLapSpectralRadius =
          (completeMinusStarAndMatching n).signlessLapSpectralRadius ↔
            Nonempty (G ≃g completeMinusStarAndMatching n))) ∧
    (t + 2 ≤ n →
      G.signlessLapSpectralRadius ≤ (subdividedCompleteGraph t n).signlessLapSpectralRadius ∧
        (G.signlessLapSpectralRadius = (subdividedCompleteGraph t n).signlessLapSpectralRadius ↔
          Nonempty (G ≃g subdividedCompleteGraph t n))) := by
  refine ⟨fun hnt heven ↦ ?_, fun hnt hodd ↦ ?_, fun hn2 ↦ ?_⟩
  · exact signlessLapSpectralRadius_le_canonical_and_eq_iff ht hn hcard hconn hfree
      fun M _ hM_conn hM_free hM_max ↦
        (exists_iso_extremal_of_starMinorFree ht hn hcard hM_conn hM_free hM_max).1 hnt heven
  · exact signlessLapSpectralRadius_le_canonical_and_eq_iff ht hn hcard hconn hfree
      fun M _ hM_conn hM_free hM_max ↦
        (exists_iso_extremal_of_starMinorFree ht hn hcard hM_conn hM_free hM_max).2.1 hnt hodd
  · exact signlessLapSpectralRadius_le_canonical_and_eq_iff ht hn hcard hconn hfree
      fun M _ hM_conn hM_free hM_max ↦
        (exists_iso_extremal_of_starMinorFree ht hn hcard hM_conn hM_free hM_max).2.2 hn2

/-- For even `n ≥ 4`, `completeMinusMatching n` is connected, `K_{1,n-1}`-minor free, and
maximizes `q₁` among all connected `K_{1,n-1}`-minor-free graphs on `Fin n`. -/
theorem completeMinusMatching_isExtremal {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (completeMinusMatching n).Connected ∧
      IsStarMinorFree (n - 1) (completeMinusMatching n) ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.Connected →
        IsStarMinorFree (n - 1) H →
        H.signlessLapSpectralRadius ≤ (completeMinusMatching n).signlessLapSpectralRadius := by
  refine ⟨connected_completeMinusMatching hn,
    isStarMinorFree_completeMinusMatching_even hn heven, fun H _ hH_conn hH_free ↦ ?_⟩
  exact ((signlessLapSpectralRadius_le_extremal_and_eq_iff (t := n - 1) (n := n)
    (by omega) (by omega) (Fintype.card_fin n) hH_conn hH_free).1 (by omega) heven).1

/-- For odd `n ≥ 5`, `completeMinusStarAndMatching n` is connected, `K_{1,n-1}`-minor free, and
maximizes `q₁` among all connected `K_{1,n-1}`-minor-free graphs on `Fin n`. -/
theorem completeMinusStarAndMatching_isExtremal {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    (completeMinusStarAndMatching n).Connected ∧
      IsStarMinorFree (n - 1) (completeMinusStarAndMatching n) ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.Connected →
        IsStarMinorFree (n - 1) H →
        H.signlessLapSpectralRadius ≤
          (completeMinusStarAndMatching n).signlessLapSpectralRadius := by
  refine ⟨(connected_completeMinusStarAndMatching hn hodd).1,
    isStarMinorFree_completeMinusStarAndMatching hn hodd, fun H _ hH_conn hH_free ↦ ?_⟩
  exact ((signlessLapSpectralRadius_le_extremal_and_eq_iff (t := n - 1) (n := n)
    (by omega) (by omega) (Fintype.card_fin n) hH_conn hH_free).2.1 (by omega) hodd).1

/-- For `t ≥ 3` and `n ≥ t + 2`, `subdividedCompleteGraph t n` is connected, `K_{1,t}`-minor free,
and maximizes `q₁` among all connected `K_{1,t}`-minor-free graphs on `Fin t ⊕ Fin (n - t)`. -/
theorem subdividedCompleteGraph_isExtremal {t n : ℕ} (ht : 3 ≤ t) (hn : t + 2 ≤ n) :
    (subdividedCompleteGraph t n).Connected ∧
      IsStarMinorFree t (subdividedCompleteGraph t n) ∧
      ∀ (H : SimpleGraph (Fin t ⊕ Fin (n - t))) [DecidableRel H.Adj], H.Connected →
        IsStarMinorFree t H →
        H.signlessLapSpectralRadius ≤
          (subdividedCompleteGraph t n).signlessLapSpectralRadius := by
  refine ⟨connected_subdividedCompleteGraph ht,
    isStarMinorFree_subdividedCompleteGraph ht (by omega), fun H _ hH_conn hH_free ↦ ?_⟩
  have hcard : Fintype.card (Fin t ⊕ Fin (n - t)) = n := by
    simp [Fintype.card_sum, Nat.add_sub_cancel' (by omega : t ≤ n)]
  exact ((signlessLapSpectralRadius_le_extremal_and_eq_iff ht (by omega) hcard hH_conn hH_free).2.2
    hn).1

end MainTheorem

/-! ### 2. Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity witness for the even small-order regime (`n = 4, t = 3`). -/
theorem nonvacuity_even_small :
    Fintype.card (Fin 4) = 4 ∧
      (completeMinusMatching 4).Connected ∧
      IsStarMinorFree 3 (completeMinusMatching 4) ∧
      ∀ (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj], H.Connected → IsStarMinorFree 3 H →
        H.signlessLapSpectralRadius ≤ (completeMinusMatching 4).signlessLapSpectralRadius :=
  ⟨Fintype.card_fin 4, completeMinusMatching_isExtremal (by omega) (by decide)⟩

/-- Joint non-vacuity witness for the odd small-order regime (`n = 5, t = 4`). -/
theorem nonvacuity_odd_small :
    Fintype.card (Fin 5) = 5 ∧
      (completeMinusStarAndMatching 5).Connected ∧
      IsStarMinorFree 4 (completeMinusStarAndMatching 5) ∧
      ∀ (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj], H.Connected → IsStarMinorFree 4 H →
        H.signlessLapSpectralRadius ≤
          (completeMinusStarAndMatching 5).signlessLapSpectralRadius :=
  ⟨Fintype.card_fin 5, completeMinusStarAndMatching_isExtremal (by omega) (by decide)⟩

/-- Joint non-vacuity witness for the large-order regime (`n = 5, t = 3`). -/
theorem nonvacuity_large_order :
    Fintype.card (Fin 3 ⊕ Fin 2) = 5 ∧
      (subdividedCompleteGraph 3 5).Connected ∧
      IsStarMinorFree 3 (subdividedCompleteGraph 3 5) ∧
      ∀ (H : SimpleGraph (Fin 3 ⊕ Fin 2)) [DecidableRel H.Adj],
        H.Connected → IsStarMinorFree 3 H →
        H.signlessLapSpectralRadius ≤ (subdividedCompleteGraph 3 5).signlessLapSpectralRadius :=
  ⟨by simp, subdividedCompleteGraph_isExtremal (by omega) (by omega)⟩

end NonVacuity

/-! ### 3. Statement-Discrepancy Counterexamples -/

section ErrataCounterexamples

private lemma connected_completeMinusStarAndMatching_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (completeMinusStarAndMatching n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [connected_iff]
  refine ⟨fun i j ↦ ?_, inferInstance⟩
  let w : Fin n := ⟨n - 1, by omega⟩
  let v0 : Fin n := ⟨0, by omega⟩
  have hv0_adj_w : (completeMinusStarAndMatching n).Adj v0 w := by
    simp only [completeMinusStarAndMatching_adj, ne_eq, Fin.ext_iff, v0, w]
    omega
  have hto_v0 : ∀ x : Fin n, (completeMinusStarAndMatching n).Reachable x v0 := fun x ↦ by
    by_cases hxw : x.val = n - 1
    · have hx : x = w := Fin.ext hxw
      rw [hx]
      exact hv0_adj_w.symm.reachable
    · by_cases hx1 : x.val = 1
      · let u2 : Fin n := ⟨n - 2, by omega⟩
        have hx_u2 : (completeMinusStarAndMatching n).Adj x u2 := by
          simp only [completeMinusStarAndMatching_adj, ne_eq, Fin.ext_iff, u2]
          omega
        have hu2_v0 : (completeMinusStarAndMatching n).Adj u2 v0 := by
          simp only [completeMinusStarAndMatching_adj, ne_eq, Fin.ext_iff, u2, v0]
          omega
        exact hx_u2.reachable.trans hu2_v0.reachable
      · by_cases hx0 : x.val = 0
        · have hx : x = v0 := Fin.ext hx0
          rw [hx]
        · have hx_v0 : (completeMinusStarAndMatching n).Adj x v0 := by
            simp only [completeMinusStarAndMatching_adj, ne_eq, Fin.ext_iff, v0]
            omega
          exact hx_v0.reachable
  exact (hto_v0 i).trans (hto_v0 j).symm

/-- **Erratum 1 counterexample (`main.tex:129, 342`)**: for every odd `n = t + 1 ≥ 5`,
`completeMinusMatching n` (`K_n \ ⌊n/2⌋ K_{1,1}`) is connected yet NOT `K_{1,n-1}`-minor free,
no connected `K_{1,n-1}`-minor-free Q-index maximizer can be isomorphic to it, and the sharp
unique maximizer is `completeMinusStarAndMatching n`. -/
theorem erratum_odd_small_completeMinusMatching_not_starMinorFree {n : ℕ}
    (hn : 5 ≤ n) (hodd : Odd n) :
    (completeMinusMatching n).Connected ∧
      ¬ IsStarMinorFree (n - 1) (completeMinusMatching n) ∧
      (completeMinusStarAndMatching n).Connected ∧
      IsStarMinorFree (n - 1) (completeMinusStarAndMatching n) ∧
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
        Fintype.card V = n → G.Connected → IsStarMinorFree (n - 1) G →
        (∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree (n - 1) H →
          H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) →
        IsEmpty (G ≃g completeMinusMatching n) ∧
          Nonempty (G ≃g completeMinusStarAndMatching n) := by
  refine ⟨connected_completeMinusMatching (by omega),
    not_isStarMinorFree_completeMinusMatching_odd (by omega) hodd,
    (connected_completeMinusStarAndMatching hn hodd).1,
    isStarMinorFree_completeMinusStarAndMatching hn hodd,
    fun hcard hconn hfree hmax ↦ ?_⟩
  refine ⟨⟨fun e ↦ not_isStarMinorFree_completeMinusMatching_odd (by omega) hodd
    ((Iso.isStarMinorFree_iff e (n - 1)).mp hfree)⟩,
    exists_iso_completeMinusStarAndMatching_of_extremal_odd hn hodd hcard hconn hfree hmax⟩

/-- **Erratum 2 counterexample (`main.tex:124-133` vs `main.tex:190`)**: for every `t ≥ 3` and
`n ≥ t + 1`, the disconnected graph `K_t ⊔ \overline{K}_{n-t}` on `Fin t ⊕ Fin (n - t)` has order
`n`, is `K_{1,t}`-minor free, attains the global maximum Q-index `2 * t - 2` over all `n`-vertex
`K_{1,t}`-minor-free graphs (connected or not), yet is disconnected and non-isomorphic to
`completeMinusMatching n`, `completeMinusStarAndMatching n`, and `subdividedCompleteGraph t n`. -/
theorem erratum_connectedness_required_for_theorem15 {t n : ℕ} (ht : 3 ≤ t) (hn : t + 1 ≤ n) :
    let H : SimpleGraph (Fin t ⊕ Fin (n - t)) :=
      completeGraph (Fin t) ⊕g (⊥ : SimpleGraph (Fin (n - t)))
    Fintype.card (Fin t ⊕ Fin (n - t)) = n ∧
      IsStarMinorFree t H ∧ ¬ H.Connected ∧
      (∀ [DecidableRel H.Adj],
        H.signlessLapSpectralRadius = 2 * (t : ℝ) - 2 ∧
        ∀ (G' : SimpleGraph (Fin t ⊕ Fin (n - t))) [DecidableRel G'.Adj],
          IsStarMinorFree t G' → G'.signlessLapSpectralRadius ≤ H.signlessLapSpectralRadius) ∧
      IsEmpty (H ≃g completeMinusMatching n) ∧
      IsEmpty (H ≃g completeMinusStarAndMatching n) ∧
      IsEmpty (H ≃g subdividedCompleteGraph t n) := by
  let H : SimpleGraph (Fin t ⊕ Fin (n - t)) :=
    completeGraph (Fin t) ⊕g (⊥ : SimpleGraph (Fin (n - t)))
  have hcard : Fintype.card (Fin t ⊕ Fin (n - t)) = n := by
    simp [Fintype.card_sum, Nat.add_sub_cancel' (by omega : t ≤ n)]
  have hwalk_inl : ∀ {x y : Fin t ⊕ Fin (n - t)}, H.Walk x y →
      (∃ i : Fin t, x = .inl i) → ∃ j : Fin t, y = .inl j := by
    intro x y p hx
    induction p with
    | nil => exact hx
    | @cons a b _ hab _ ih =>
      obtain ⟨i, rfl⟩ := hx
      rcases b with j | k
      · exact ih ⟨j, rfl⟩
      · exact absurd hab (not_adj_sum_inl_inr i k)
  have hwalk_inr : ∀ {x y : Fin t ⊕ Fin (n - t)}, H.Walk x y →
      (∃ a : Fin (n - t), x = .inr a) → y = x := by
    intro x y p hx
    induction p with
    | nil => rfl
    | @cons a b _ hab _ _ =>
      obtain ⟨a₀, rfl⟩ := hx
      rcases b with j | k
      · exact absurd hab.symm (not_adj_sum_inl_inr j a₀)
      · exact absurd (sum_adj_inr.mp hab) (by simp)
  have hH_free : IsStarMinorFree t H := by
    rw [isStarMinorFree_iff_forall_connected_ncard_neighborBoundary_lt]
    intro C hCne hCconn
    obtain ⟨x₀, hx₀C⟩ := hCne
    rcases x₀ with i₀ | a₀
    · have hC_inl : C ⊆ Set.range (Sum.inl : Fin t → Fin t ⊕ Fin (n - t)) := by
        intro y hyC
        obtain ⟨p⟩ := hCconn.preconnected ⟨.inl i₀, hx₀C⟩ ⟨y, hyC⟩
        obtain ⟨j, hj⟩ := hwalk_inl (p.map ⟨Subtype.val, fun h ↦ h⟩) ⟨i₀, rfl⟩
        exact ⟨j, hj.symm⟩
      have hB_sub : neighborBoundary H C ⊆
          Set.range (Sum.inl : Fin t → Fin t ⊕ Fin (n - t)) \ {.inl i₀} := by
        intro z hz
        obtain ⟨hzC, c, hcC, hcz⟩ := mem_neighborBoundary_iff.mp hz
        obtain ⟨j, hj⟩ := hC_inl hcC
        rw [← hj] at hcz
        refine ⟨?_, fun h ↦ hzC (by rwa [Set.mem_singleton_iff.mp h])⟩
        rcases z with k | b
        · exact ⟨k, rfl⟩
        · exact absurd hcz (not_adj_sum_inl_inr j b)
      have hcard_rng : (Set.range (Sum.inl : Fin t → Fin t ⊕ Fin (n - t))).ncard = t := by
        rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      have hi₀_in : (Sum.inl i₀ : Fin t ⊕ Fin (n - t)) ∈
          Set.range (Sum.inl : Fin t → Fin t ⊕ Fin (n - t)) := ⟨i₀, rfl⟩
      have hssub : (Set.range (Sum.inl : Fin t → Fin t ⊕ Fin (n - t)) \ {.inl i₀}) ⊂
          Set.range (Sum.inl : Fin t → Fin t ⊕ Fin (n - t)) :=
        Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun heq ↦ by
          have : (Sum.inl i₀ : Fin t ⊕ Fin (n - t)) ∈
              Set.range (Sum.inl : Fin t → Fin t ⊕ Fin (n - t)) \ {.inl i₀} := heq.symm ▸ hi₀_in
          exact this.2 rfl⟩
      have hlt := (Set.ncard_le_ncard hB_sub (Set.toFinite _)).trans_lt
        (Set.ncard_lt_ncard hssub (Set.toFinite _))
      omega
    · have hB_emp : neighborBoundary H C = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨_, c, hcC, hcz⟩ := mem_neighborBoundary_iff.mp hz
        obtain ⟨p⟩ := hCconn.preconnected ⟨.inr a₀, hx₀C⟩ ⟨c, hcC⟩
        have hc_eq : c = Sum.inr a₀ := hwalk_inr (p.map ⟨Subtype.val, fun h ↦ h⟩) ⟨a₀, rfl⟩
        rw [hc_eq] at hcz
        rcases z with k | b
        · exact absurd hcz.symm (not_adj_sum_inl_inr k a₀)
        · exact absurd (sum_adj_inr.mp hcz) (by simp)
      rw [hB_emp, Set.ncard_empty]
      omega
  have hH_nconn : ¬ H.Connected := fun hconn ↦ by
    obtain ⟨p⟩ := hconn (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩)
    obtain ⟨j, hj⟩ := hwalk_inl p ⟨⟨0, by omega⟩, rfl⟩
    cases hj
  have hK_q : (completeGraph (Fin t)).signlessLapSpectralRadius = 2 * (t : ℝ) - 2 := by
    classical
    have hreg : (completeGraph (Fin t)).IsRegularOfDegree (t - 1) := fun i ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hset : (completeGraph (Fin t)).neighborFinset i = Finset.univ.erase i := by
        ext j
        simp [ne_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
    rw [hreg.signlessLapSpectralRadius_eq, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    ring
  refine ⟨hcard, hH_free, hH_nconn, ?_,
    ⟨fun e ↦ hH_nconn (e.symm.connected_iff.mp (connected_completeMinusMatching (by omega)))⟩,
    ⟨fun e ↦ hH_nconn (e.symm.connected_iff.mp
      (connected_completeMinusStarAndMatching_of_four_le (by omega)))⟩,
    ⟨fun e ↦ hH_nconn (e.symm.connected_iff.mp (connected_subdividedCompleteGraph ht))⟩⟩
  intro dH
  have : Nonempty (Fin t ⊕ Fin (n - t)) := ⟨.inl ⟨0, by omega⟩⟩
  have hH_le : H.signlessLapSpectralRadius ≤ 2 * (t : ℝ) - 2 :=
    signlessLapSpectralRadius_le_two_mul_sub_two (by omega) hH_free
  let incl : completeGraph (Fin t) →g H :=
    ⟨Sum.inl, fun {a b} hab ↦ sum_adj_inl.mpr hab⟩
  have hH_ge : 2 * (t : ℝ) - 2 ≤ H.signlessLapSpectralRadius :=
    hK_q ▸ incl.signlessLapSpectralRadius_le_of_injective Sum.inl_injective
  have hH_eq : H.signlessLapSpectralRadius = 2 * (t : ℝ) - 2 := le_antisymm hH_le hH_ge
  refine ⟨hH_eq, fun G' _ hG'_free ↦ ?_⟩
  exact (signlessLapSpectralRadius_le_two_mul_sub_two (by omega) hG'_free).trans_eq hH_eq.symm

end ErrataCounterexamples

end Papers.arxiv_2202_09569
