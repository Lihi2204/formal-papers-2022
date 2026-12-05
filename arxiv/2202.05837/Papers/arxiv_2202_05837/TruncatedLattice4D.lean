module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shangyou Zhang, "The nodal basis of
   $C^m$-$P_{k}^{(3)}$ and $C^m$-$P_{k}^{(4)}$ finite elements on tetrahedral and 4D simplicial
   grids", arXiv:2202.05837, https://arxiv.org/abs/2202.05837. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_05837.TruncatedLattice3D

/-!
# Truncated 4D Simplicial Lattice and 4D Hermite–Lagrange Kernel Unisolvency

Vertex- and edge-wedge-truncated 4D simplicial lattice `TruncSet4D`, exact combinatorial
complementarity with `SimplexJetIdx 4 d c w`, $S_5$-equivariant strictly interior barycentric
weights `truncWeights4D` transported from `t = 0` via `polyDetParam`, unisolvency on
`LinearMap.ker (simplexJetLM 4 _ d c w)` under standard Lean axioms for
`main.tex`.

## Main declarations

* `Papers.arxiv_2202_05837.truncFinset4D`, `TruncSet4D`, `card_truncSet4D_add_jetIdx`:
  4D vertex- and edge-wedge-truncated barycentric index set and exact combinatorial partition.
* `Papers.arxiv_2202_05837.truncWeights4D`, `truncWeights4D_perm`, `truncWeights4D_pos`,
  `sum_truncWeights4D`: strictly interior $S_5$-equivariant 4D barycentric weights.
* `Papers.arxiv_2202_05837.isUnisolvent_ker4D_truncWeights4D`: unisolvency of point evaluations
  at `truncWeights4D d c w` on `LinearMap.ker (simplexJetLM 4 _ d c w)`.

## Source correspondence

* `main.tex`: Section 3 (-- and 4D
  unisolvency theorem, lines 410–568).

## Formalization Notes
None in this module (see `Papers/arxiv_2202_05837/PolyDimFormulas.lean` for ).
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function Metric Set
open scoped ContDiff Topology

/-! ### 1. Truncated 4D Simplicial Lattice and Combinatorial Partition -/

/-- Finset of vertex- and edge-wedge-truncated 4D barycentric indices of degree `d` with corner
order `c` and edge-normal order `w`. -/
def truncFinset4D (d c w : ℕ) : Finset (Fin 5 → ℕ) :=
  (simplexBaryIndexFinset 4 d).filter fun b ↦
    (∀ v : Fin 5, c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
    (∀ e : Finset (Fin 5), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u)

theorem truncFinset4D_def (d c w : ℕ) :
    truncFinset4D d c w = (simplexBaryIndexFinset 4 d).filter fun b ↦
      (∀ v : Fin 5, c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
      (∀ e : Finset (Fin 5), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u) := by rfl

/-- Membership characterization for `truncFinset4D d c w`. -/
@[simp]
theorem mem_truncFinset4D_iff {d c w : ℕ} {b : Fin 5 → ℕ} :
    b ∈ truncFinset4D d c w ↔
      ∑ u : Fin 5, b u = d ∧
      (∀ v : Fin 5, c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
      (∀ e : Finset (Fin 5), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u) := by
  simp [truncFinset4D, mem_simplexBaryIndexFinset_iff]

/-- Carrier type of vertex- and edge-wedge-truncated 4D barycentric indices. -/
abbrev TruncSet4D (d c w : ℕ) : Type :=
  {b : Fin 5 → ℕ // ∑ u : Fin 5, b u = d ∧
    (∀ v : Fin 5, c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
    (∀ e : Finset (Fin 5), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u)}

/-- Canonical `Fintype` instance on `TruncSet4D d c w` backed by `truncFinset4D d c w`. -/
instance instFintypeTruncSet4D (d c w : ℕ) : Fintype (TruncSet4D d c w) :=
  Fintype.ofFinset
    (p := {b : Fin 5 → ℕ | ∑ u : Fin 5, b u = d ∧
      (∀ v : Fin 5, c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
      (∀ e : Finset (Fin 5), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u)})
    (truncFinset4D d c w) fun _ ↦ mem_truncFinset4D_iff

/-- Exact combinatorial identity `|TruncSet4D d c w| + |SimplexJetIdx 4 d c w| = dimPoly 4 d`
whenever `2 * c ≤ d + 1` and `2 * w ≤ c + 1`. -/
theorem card_truncSet4D_add_jetIdx {d c w : ℕ} (hcd : 2 * c ≤ d + 1) (hcw : 2 * w ≤ c + 1) :
    Fintype.card (TruncSet4D d c w) + Fintype.card (SimplexJetIdx 4 d c w) = dimPoly 4 d := by
  have hcard : Fintype.card (TruncSet4D d c w) = (truncFinset4D d c w).card :=
    Fintype.card_ofFinset (truncFinset4D d c w) fun _ ↦ mem_truncFinset4D_iff
  rw [hcard]
  exact card_truncFinset_add_jetIdx (by decide) hcd hcw

/-! ### 2. Support-Card Combinatorics and Recursive $S_5$-Equivariant Interior 4D Weights -/

private lemma supp_ge_two_of_mem_trunc4D {d c w : ℕ} (hc0 : c ≠ 0) (b : TruncSet4D d c w) :
    2 ≤ (barySupport b.1).card := by
  by_contra hlt
  rcases Nat.eq_zero_or_pos (barySupport b.1).card with h0 | _
  · have hall0 : ∀ u : Fin 5, b.1 u = 0 := fun u ↦ by
      by_contra hu
      have : u ∈ barySupport b.1 := mem_barySupport_iff.mpr hu
      rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty u this
    have hc_le := b.2.2.1 0
    simp only [hall0, Finset.sum_const_zero] at hc_le; omega
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : (barySupport b.1).card = 1)
    have herase : ∑ u ∈ Finset.univ.erase v, b.1 u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        by_contra hne
        have : u ∈ barySupport b.1 := mem_barySupport_iff.mpr hne
        rw [hv, Finset.mem_singleton] at this
        exact (Finset.mem_erase.mp hu).1 this
    have hc_le := b.2.2.1 v; rw [herase] at hc_le; omega

private lemma supp_card_two_props_4D {d c w : ℕ} (b : TruncSet4D d c w)
    (h2 : (barySupport b.1).card = 2) :
    w = 0 ∧ (∀ v ∈ barySupport b.1, c ≤ b.1 v) ∧ 2 * c ≤ d := by
  have hb0 : ∀ x ∉ barySupport b.1, b.1 x = 0 := fun x hx ↦
    not_not.mp (mt mem_barySupport_iff.mpr hx)
  have hw0 : w = 0 := by
    have hle := b.2.2.2 (barySupport b.1) h2
    have hsum0 : ∑ u ∈ (barySupport b.1)ᶜ, b.1 u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ hb0 u (Finset.mem_compl.mp hu)
    rw [hsum0] at hle; omega
  obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp h2
  have hsum_uv : b.1 u + b.1 v = d := by
    calc b.1 u + b.1 v = ∑ x ∈ barySupport b.1, b.1 x := by rw [heq, Finset.sum_pair huv]
      _ = ∑ x : Fin 5, b.1 x :=
          Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ hb0 x hx
      _ = d := b.2.1
  have hge : ∀ z ∈ barySupport b.1, c ≤ b.1 z := fun z hz ↦ by
    rw [heq] at hz
    rcases Finset.mem_insert.mp hz with rfl | hzv
    · have hcv := b.2.2.1 v
      have hsub : ∑ x ∈ Finset.univ.erase v, b.1 x = b.1 z := by
        calc ∑ x ∈ Finset.univ.erase v, b.1 x = ∑ x ∈ ({z} : Finset (Fin 5)), b.1 x := by
              symm; refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
              · rw [Finset.mem_singleton.mp hx]
                exact Finset.mem_erase.mpr ⟨huv, Finset.mem_univ z⟩
              · exact hb0 x (by simp [heq, Finset.mem_singleton.not.mp hnot,
                  (Finset.mem_erase.mp hx).1])
          _ = b.1 z := Finset.sum_singleton b.1 z
      rwa [hsub] at hcv
    · rw [Finset.mem_singleton.mp hzv]
      have hcu := b.2.2.1 u
      have hsub : ∑ x ∈ Finset.univ.erase u, b.1 x = b.1 v := by
        calc ∑ x ∈ Finset.univ.erase u, b.1 x = ∑ x ∈ ({v} : Finset (Fin 5)), b.1 x := by
              symm; refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
              · rw [Finset.mem_singleton.mp hx]
                exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
              · exact hb0 x (by simp [heq, Finset.mem_singleton.not.mp hnot,
                  (Finset.mem_erase.mp hx).1])
          _ = b.1 v := Finset.sum_singleton b.1 v
      rwa [hsub] at hcu
  exact ⟨hw0, hge, by
    have := hge u (by simp [heq]); have := hge v (by simp [heq]); omega⟩

private lemma supp_card_three_props_4D {d c w : ℕ} (hcd : 2 * c ≤ d + 1)
    (b : TruncSet4D d c w) (h3 : (barySupport b.1).card = 3) :
    3 * max 1 w ≤ d ∧ 2 * (c - 2 * max 1 w) ≤ (d - 3 * max 1 w) + 1 ∧
      (∑ j : Fin 3, (b.1 ((barySupport b.1).orderEmbOfFin h3 j) - max 1 w) =
          d - 3 * max 1 w ∧
        ∀ j : Fin 3, c - 2 * max 1 w ≤
          ∑ k ∈ Finset.univ.erase j, (b.1 ((barySupport b.1).orderEmbOfFin h3 k) - max 1 w)) := by
  let m₀ := max 1 w
  let F := barySupport b.1
  have hb0 : ∀ x ∉ F, b.1 x = 0 := fun x hx ↦ not_not.mp (mt mem_barySupport_iff.mpr hx)
  have hge_m₀ : ∀ u ∈ F, m₀ ≤ b.1 u := fun u hu ↦ by
    have h1 : 1 ≤ b.1 u := Nat.pos_of_ne_zero (mem_barySupport_iff.mp hu)
    let e := F.erase u
    have he_card : e.card = 2 := by rw [Finset.card_erase_of_mem hu, h3]
    have hw_le := b.2.2.2 e he_card
    have hsum_ec : ∑ z ∈ eᶜ, b.1 z = b.1 u := by
      calc ∑ z ∈ eᶜ, b.1 z = ∑ z ∈ ({u} : Finset (Fin 5)), b.1 z := by
            symm; refine Finset.sum_subset (fun z hz ↦ ?_) (fun z hz hnot ↦ ?_)
            · rw [Finset.mem_singleton.mp hz]
              exact Finset.mem_compl.mpr (Finset.notMem_erase u F)
            · have hnot_e : z ∉ F.erase u := Finset.mem_compl.mp hz
              have hzu : z ≠ u := Finset.mem_singleton.not.mp hnot
              exact hb0 z (fun hF ↦ hnot_e (Finset.mem_erase.mpr ⟨hzu, hF⟩))
        _ = b.1 u := Finset.sum_singleton b.1 u
    rw [hsum_ec] at hw_le
    exact max_le h1 hw_le
  let a : Fin 3 → ℕ := fun j ↦ b.1 (F.orderEmbOfFin h3 j)
  have ha_ge : ∀ j : Fin 3, m₀ ≤ a j := fun j ↦ hge_m₀ _ (Finset.orderEmbOfFin_mem F h3 j)
  have ha_sum : ∑ j : Fin 3, a j = d := by
    calc ∑ j : Fin 3, a j = ∑ u ∈ F, b.1 u :=
          Finset.sum_bij (fun j _ ↦ F.orderEmbOfFin h3 j)
            (fun j _ ↦ Finset.orderEmbOfFin_mem F h3 j)
            (fun _ _ _ _ h ↦ (F.orderEmbOfFin h3).injective h)
            (fun u hu ↦ ⟨(F.orderIsoOfFin h3).symm ⟨u, hu⟩, Finset.mem_univ _,
              congrArg Subtype.val ((F.orderIsoOfFin h3).apply_symm_apply ⟨u, hu⟩)⟩)
            (fun _ _ ↦ rfl)
      _ = ∑ u : Fin 5, b.1 u :=
          Finset.sum_subset (Finset.subset_univ F) fun x _ hx ↦ hb0 x hx
      _ = d := b.2.1
  have h3m_le : 3 * m₀ ≤ d := by
    have h0 := ha_ge 0; have h1 := ha_ge 1; have h2 := ha_ge 2
    rw [Fin.sum_univ_three] at ha_sum; omega
  refine ⟨h3m_le, by dsimp [m₀] at h3m_le ⊢; omega, ?_, fun j ↦ ?_⟩
  · have h0 := ha_ge 0; have h1 := ha_ge 1; have h2 := ha_ge 2
    rw [Fin.sum_univ_three] at ha_sum ⊢
    change (a 0 - m₀) + (a 1 - m₀) + (a 2 - m₀) = d - 3 * m₀; omega
  · let v := F.orderEmbOfFin h3 j
    have hcv := b.2.2.1 v
    have herase_eq : ∑ u ∈ Finset.univ.erase v, b.1 u = ∑ k ∈ Finset.univ.erase j, a k := by
      calc ∑ u ∈ Finset.univ.erase v, b.1 u
          = ∑ u ∈ F.erase v, b.1 u := by
            symm; refine Finset.sum_subset
              (Finset.erase_subset_erase v (Finset.subset_univ F)) fun u hu hnot ↦ ?_
            have huv : u ≠ v := (Finset.mem_erase.mp hu).1
            exact hb0 u (fun hF ↦ hnot (Finset.mem_erase.mpr ⟨huv, hF⟩))
        _ = ∑ k ∈ Finset.univ.erase j, a k :=
            (Finset.sum_bij (fun k _ ↦ F.orderEmbOfFin h3 k)
              (fun k hk ↦ Finset.mem_erase.mpr
                ⟨fun h ↦ (Finset.mem_erase.mp hk).1 ((F.orderEmbOfFin h3).injective h),
                  Finset.orderEmbOfFin_mem F h3 k⟩)
              (fun _ _ _ _ h ↦ (F.orderEmbOfFin h3).injective h)
              (fun u hu ↦ ⟨(F.orderIsoOfFin h3).symm ⟨u, (Finset.mem_erase.mp hu).2⟩,
                Finset.mem_erase.mpr ⟨fun hj ↦ (Finset.mem_erase.mp hu).1 <| by
                  have := congrArg (fun t ↦ (F.orderIsoOfFin h3 t).1) hj
                  simpa [v] using this, Finset.mem_univ _⟩,
                congrArg Subtype.val ((F.orderIsoOfFin h3).apply_symm_apply _)⟩)
              (fun _ _ ↦ rfl)).symm
    have hadd : (∑ k ∈ Finset.univ.erase j, (a k - m₀)) + 2 * m₀ =
        ∑ k ∈ Finset.univ.erase j, a k := by
      have hconst : ∑ _k ∈ Finset.univ.erase j, m₀ = 2 * m₀ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc (∑ k ∈ Finset.univ.erase j, (a k - m₀)) + 2 * m₀
          = (∑ k ∈ Finset.univ.erase j, (a k - m₀)) + ∑ _k ∈ Finset.univ.erase j, m₀ := by
              rw [hconst]
        _ = ∑ k ∈ Finset.univ.erase j, a k := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (ha_ge k)
    rw [herase_eq] at hcv
    change c - 2 * m₀ ≤ ∑ k ∈ Finset.univ.erase j, (a k - m₀)
    omega

private lemma supp_card_four_props_4D {d c w : ℕ} (hwc : w ≤ c) (hcw : 2 * w ≤ c + 1)
    (hcd : 2 * c ≤ d + 1) (b : TruncSet4D d c w) (h4 : (barySupport b.1).card = 4) :
    4 ≤ d ∧ w - 2 ≤ c - 3 ∧ 2 * (w - 2) ≤ (c - 3) + 1 ∧ 2 * (c - 3) ≤ (d - 4) + 1 ∧
      (∑ j : Fin 4, (b.1 ((barySupport b.1).orderEmbOfFin h4 j) - 1) = d - 4 ∧
        (∀ j : Fin 4, c - 3 ≤
          ∑ k ∈ Finset.univ.erase j, (b.1 ((barySupport b.1).orderEmbOfFin h4 k) - 1)) ∧
        (∀ e : Finset (Fin 4), e.card = 2 →
          w - 2 ≤ ∑ k ∈ eᶜ, (b.1 ((barySupport b.1).orderEmbOfFin h4 k) - 1))) := by
  let T := barySupport b.1
  have hb0 : ∀ x ∉ T, b.1 x = 0 := fun x hx ↦ not_not.mp (mt mem_barySupport_iff.mpr hx)
  let a : Fin 4 → ℕ := fun j ↦ b.1 (T.orderEmbOfFin h4 j)
  have ha_ge : ∀ j : Fin 4, 1 ≤ a j := fun j ↦
    Nat.pos_of_ne_zero ((mem_barySupport_iff (b := b.1)).mp (Finset.orderEmbOfFin_mem T h4 j))
  have ha_sum : ∑ j : Fin 4, a j = d := by
    calc ∑ j : Fin 4, a j = ∑ u ∈ T, b.1 u :=
          Finset.sum_bij (fun j _ ↦ T.orderEmbOfFin h4 j)
            (fun j _ ↦ Finset.orderEmbOfFin_mem T h4 j)
            (fun _ _ _ _ h ↦ (T.orderEmbOfFin h4).injective h)
            (fun u hu ↦ ⟨(T.orderIsoOfFin h4).symm ⟨u, hu⟩, Finset.mem_univ _,
              congrArg Subtype.val ((T.orderIsoOfFin h4).apply_symm_apply ⟨u, hu⟩)⟩)
            (fun _ _ ↦ rfl)
      _ = ∑ u : Fin 5, b.1 u := Finset.sum_subset (Finset.subset_univ T) fun x _ hx ↦ hb0 x hx
      _ = d := b.2.1
  have hd4 : 4 ≤ d := by
    have := ha_ge 0; have := ha_ge 1; have := ha_ge 2; have := ha_ge 3
    rw [Fin.sum_univ_four] at ha_sum; omega
  refine ⟨hd4, by omega, by omega, by omega, ?_, fun j ↦ ?_, fun e he ↦ ?_⟩
  · have := ha_ge 0; have := ha_ge 1; have := ha_ge 2; have := ha_ge 3
    rw [Fin.sum_univ_four] at ha_sum ⊢
    change (a 0 - 1) + (a 1 - 1) + (a 2 - 1) + (a 3 - 1) = d - 4; omega
  · let v := T.orderEmbOfFin h4 j
    have hcv := b.2.2.1 v
    have herase_eq : ∑ u ∈ Finset.univ.erase v, b.1 u = ∑ k ∈ Finset.univ.erase j, a k := by
      calc ∑ u ∈ Finset.univ.erase v, b.1 u = ∑ u ∈ T.erase v, b.1 u := by
            symm; refine Finset.sum_subset
              (Finset.erase_subset_erase v (Finset.subset_univ T)) fun u hu hnot ↦ ?_
            have huv : u ≠ v := (Finset.mem_erase.mp hu).1
            exact hb0 u (fun hT ↦ hnot (Finset.mem_erase.mpr ⟨huv, hT⟩))
        _ = ∑ k ∈ Finset.univ.erase j, a k :=
            (Finset.sum_bij (fun k _ ↦ T.orderEmbOfFin h4 k)
              (fun k hk ↦ Finset.mem_erase.mpr
                ⟨fun h ↦ (Finset.mem_erase.mp hk).1 ((T.orderEmbOfFin h4).injective h),
                  Finset.orderEmbOfFin_mem T h4 k⟩)
              (fun _ _ _ _ h ↦ (T.orderEmbOfFin h4).injective h)
              (fun u hu ↦ ⟨(T.orderIsoOfFin h4).symm ⟨u, (Finset.mem_erase.mp hu).2⟩,
                Finset.mem_erase.mpr ⟨fun hj ↦ (Finset.mem_erase.mp hu).1 <| by
                  have := congrArg (fun t ↦ (T.orderIsoOfFin h4 t).1) hj
                  simpa [v] using this, Finset.mem_univ _⟩,
                congrArg Subtype.val ((T.orderIsoOfFin h4).apply_symm_apply _)⟩)
              (fun _ _ ↦ rfl)).symm
    have hadd : (∑ k ∈ Finset.univ.erase j, (a k - 1)) + 3 = ∑ k ∈ Finset.univ.erase j, a k := by
      have hconst : ∑ _k ∈ Finset.univ.erase j, (1 : ℕ) = 3 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin]; decide
      calc (∑ k ∈ Finset.univ.erase j, (a k - 1)) + 3
          = (∑ k ∈ Finset.univ.erase j, (a k - 1)) + ∑ _k ∈ Finset.univ.erase j, 1 := by
              rw [hconst]
        _ = ∑ k ∈ Finset.univ.erase j, a k := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (ha_ge k)
    rw [herase_eq] at hcv
    change c - 3 ≤ ∑ k ∈ Finset.univ.erase j, (a k - 1); omega
  · let e' : Finset (Fin 5) := e.map (T.orderEmbOfFin h4).toEmbedding
    have he' : e'.card = 2 := by rw [Finset.card_map, he]
    have hew := b.2.2.2 e' he'
    have hcompl_eq : ∑ u ∈ e'ᶜ, b.1 u = ∑ k ∈ eᶜ, a k := by
      calc ∑ u ∈ e'ᶜ, b.1 u = ∑ u ∈ T ∩ e'ᶜ, b.1 u := by
            symm; refine Finset.sum_subset Finset.inter_subset_right fun u hu hnot ↦ ?_
            exact hb0 u fun hT ↦ hnot (Finset.mem_inter.mpr ⟨hT, hu⟩)
        _ = ∑ k ∈ eᶜ, a k :=
            (Finset.sum_bij (fun k _ ↦ T.orderEmbOfFin h4 k)
              (fun k hk ↦ Finset.mem_inter.mpr ⟨Finset.orderEmbOfFin_mem T h4 k,
                Finset.mem_compl.mpr fun hmem ↦ by
                  obtain ⟨k', hk', heq⟩ := Finset.mem_map.mp hmem
                  have := (T.orderEmbOfFin h4).injective heq
                  exact (Finset.mem_compl.mp hk) (this ▸ hk')⟩)
              (fun _ _ _ _ h ↦ (T.orderEmbOfFin h4).injective h)
              (fun u hu ↦ by
                rcases Finset.mem_inter.mp hu with ⟨huT, hue'⟩
                refine ⟨(T.orderIsoOfFin h4).symm ⟨u, huT⟩, Finset.mem_compl.mpr fun hm ↦ ?_,
                  congrArg Subtype.val ((T.orderIsoOfFin h4).apply_symm_apply ⟨u, huT⟩)⟩
                exact (Finset.mem_compl.mp hue') (Finset.mem_map.mpr
                  ⟨_, hm, congrArg Subtype.val
                    ((T.orderIsoOfFin h4).apply_symm_apply ⟨u, huT⟩)⟩))
              (fun _ _ ↦ rfl)).symm
    have hadd : (∑ k ∈ eᶜ, (a k - 1)) + 2 = ∑ k ∈ eᶜ, a k := by
      have hconst : ∑ _k ∈ eᶜ, (1 : ℕ) = 2 := by
        rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, he, smul_eq_mul, mul_one]
      calc (∑ k ∈ eᶜ, (a k - 1)) + 2 = (∑ k ∈ eᶜ, (a k - 1)) + ∑ _k ∈ eᶜ, 1 := by rw [hconst]
        _ = ∑ k ∈ eᶜ, a k := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (ha_ge k)
    rw [hcompl_eq] at hew
    change w - 2 ≤ ∑ k ∈ eᶜ, (a k - 1); omega

private lemma supp_card_five_props_4D {d c w : ℕ} (hc0 : c ≠ 0) (hwc : w ≤ c)
    (hcw : 2 * w ≤ c + 1) (hcd : 2 * c ≤ d + 1) (b : TruncSet4D d c w)
    (hnot2 : (barySupport b.1).card ≠ 2) (hnot3 : (barySupport b.1).card ≠ 3)
    (hnot4 : (barySupport b.1).card ≠ 4) :
    5 ≤ d ∧ w - 3 ≤ c - 4 ∧ 2 * (w - 3) ≤ (c - 4) + 1 ∧ 2 * (c - 4) ≤ (d - 5) + 1 ∧
      (∑ u : Fin 5, (b.1 u - 1) = d - 5 ∧
        (∀ v : Fin 5, c - 4 ≤ ∑ u ∈ Finset.univ.erase v, (b.1 u - 1)) ∧
        (∀ e : Finset (Fin 5), e.card = 2 → w - 3 ≤ ∑ u ∈ eᶜ, (b.1 u - 1))) := by
  have hge2 := supp_ge_two_of_mem_trunc4D hc0 b
  have hle5 : (barySupport b.1).card ≤ 5 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  have hall_pos : ∀ i : Fin 5, 1 ≤ b.1 i := fun i ↦ by
    have hmem : i ∈ barySupport b.1 := by
      have : barySupport b.1 = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp; omega)
      rw [this]; exact Finset.mem_univ i
    exact Nat.pos_of_ne_zero (mem_barySupport_iff.mp hmem)
  have hd5 : 5 ≤ d := by
    have := hall_pos 0; have := hall_pos 1; have := hall_pos 2
    have := hall_pos 3; have := hall_pos 4
    have hs := b.2.1; rw [Fin.sum_univ_five] at hs; omega
  refine ⟨hd5, by omega, by omega, by omega, ?_, fun v ↦ ?_, fun e he ↦ ?_⟩
  · have := hall_pos 0; have := hall_pos 1; have := hall_pos 2
    have := hall_pos 3; have := hall_pos 4
    have hs := b.2.1; rw [Fin.sum_univ_five] at hs ⊢; omega
  · have hcv := b.2.2.1 v
    have hconst : ∑ _u ∈ Finset.univ.erase v, (1 : ℕ) = 4 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]; decide
    have hadd : (∑ u ∈ Finset.univ.erase v, (b.1 u - 1)) + 4 =
        ∑ u ∈ Finset.univ.erase v, b.1 u := by
      calc (∑ u ∈ Finset.univ.erase v, (b.1 u - 1)) + 4
          = (∑ u ∈ Finset.univ.erase v, (b.1 u - 1)) + ∑ _u ∈ Finset.univ.erase v, 1 := by
              rw [hconst]
        _ = _ := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hall_pos u)
    omega
  · have hew := b.2.2.2 e he
    have hconst : ∑ _u ∈ eᶜ, (1 : ℕ) = 3 := by
      rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, he, smul_eq_mul, mul_one]
    have hadd : (∑ u ∈ eᶜ, (b.1 u - 1)) + 3 = ∑ u ∈ eᶜ, b.1 u := by
      calc (∑ u ∈ eᶜ, (b.1 u - 1)) + 3
          = (∑ u ∈ eᶜ, (b.1 u - 1)) + ∑ _u ∈ eᶜ, 1 := by rw [hconst]
        _ = _ := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hall_pos u)
    omega

private lemma simplexParamMap_face_faceOpposite_mem_range {T : Finset (Fin 5)} (hT : T.card = 4)
    (j : Fin 4) {y : Fin 3 → ℝ} (hy : y ∈ ((stdSimplex 3).faceOpposite j).closedInterior) :
    let F : Finset (Fin 5) := ({j}ᶜ : Finset (Fin 4)).map (T.orderEmbOfFin hT).toEmbedding
    let hF : F.card = 3 := by
      rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    ∃ y₂ : Fin 2 → ℝ,
      simplexParamMap ((stdSimplex 4).face hT) y = simplexParamMap ((stdSimplex 4).face hF) y₂ := by
  intro F hF
  let u : Fin 4 → ℝ := fun k ↦ baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) k y
  have hu_sum : ∑ k : Fin 4, u k = 1 := sum_baryCoord (stdSimplex 3) _ y
  have huj : u j = 0 :=
    baryCoord_eq_zero_of_mem_faceOpposite (stdSimplex 3) (Module.finrank_fin_fun ℝ) j hy
  have hy_eq : y = baryPoint (stdSimplex 3) u := by
    rw [baryPoint_def]
    exact (affineCombination_baryCoord_eq_self (stdSimplex 3) (Module.finrank_fin_fun ℝ) y).symm
  let w : Fin 5 → ℝ :=
    fun v ↦ if hv : v ∈ T then u ((T.orderIsoOfFin hT).symm ⟨v, hv⟩) else 0
  have hw_sum : ∑ v : Fin 5, w v = 1 := by
    calc ∑ v : Fin 5, w v = ∑ v ∈ T, w v :=
          (Finset.sum_subset (Finset.subset_univ T) fun v _ hv ↦ by simp [w, hv]).symm
      _ = ∑ k : Fin 4, w (T.orderEmbOfFin hT k) :=
          (Finset.sum_bij (fun k _ ↦ T.orderEmbOfFin hT k)
            (fun k _ ↦ Finset.orderEmbOfFin_mem T hT k)
            (fun _ _ _ _ h ↦ (T.orderEmbOfFin hT).injective h)
            (fun v hv ↦ ⟨(T.orderIsoOfFin hT).symm ⟨v, hv⟩, Finset.mem_univ _,
              congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨v, hv⟩)⟩)
            (fun _ _ ↦ rfl)).symm
      _ = ∑ k : Fin 4, u k := Finset.sum_congr rfl fun k _ ↦ by
          have hk : T.orderEmbOfFin hT k ∈ T := Finset.orderEmbOfFin_mem T hT k
          have hiso : (T.orderIsoOfFin hT).symm ⟨T.orderEmbOfFin hT k, hk⟩ = k :=
            (T.orderIsoOfFin hT).injective (by
              rw [OrderIso.apply_symm_apply]
              exact Subtype.ext (Finset.coe_orderIsoOfFin_apply T hT k).symm)
          simp only [w, hk, ↓reduceDIte, hiso]
      _ = 1 := hu_sum
  have hw_supp : ∀ v ∉ F, w v = 0 := fun v hvF ↦ by
    by_cases hvT : v ∈ T
    · have hk : (T.orderIsoOfFin hT).symm ⟨v, hvT⟩ = j := by
        by_contra hne
        have hmem : v ∈ F := Finset.mem_map.mpr
          ⟨(T.orderIsoOfFin hT).symm ⟨v, hvT⟩, by simpa using hne,
            congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨v, hvT⟩)⟩
        exact hvF hmem
      simp only [w, hvT, ↓reduceDIte, hk, huj]
    · simp [w, hvT]
  refine ⟨baryPoint (stdSimplex 2) (fun l ↦ w (F.orderEmbOfFin hF l)), ?_⟩
  rw [hy_eq, simplexParamMap_baryPoint _ hu_sum, baryPoint_face_eq (stdSimplex 4) hT hu_sum]
  exact baryPoint_stdSimplex_eq_simplexParamMap_of_support hF hw_sum hw_supp

private abbrev Trunc4DRes (d c w : ℕ) : Type :=
  {wt : (Fin 5 → ℕ) → Fin 5 → ℝ //
    (∀ (σ : Equiv.Perm (Fin 5)) (b : Fin 5 → ℕ) (i : Fin 5), wt (b ∘ σ) i = wt b (σ i)) ∧
    (w ≤ c → 2 * w ≤ c + 1 → 2 * c ≤ d + 1 →
      (∀ b : TruncSet4D d c w, (∀ i : Fin 5, 0 < wt b.1 i) ∧ ∑ i : Fin 5, wt b.1 i = 1) ∧
      (LinearMap.ker (simplexJetLM 4 (by decide) d c w)).IsUnisolvent
        (fun b : TruncSet4D d c w ↦
          (LinearMap.proj (baryPoint (stdSimplex 4) (wt b.1))) ∘ₗ
            (Module.polyFunSubmodule (Fin 4 → ℝ) d).subtype))}

private noncomputable def trunc4DCore : (d : ℕ) → (c : ℕ) → (w : ℕ) → Trunc4DRes d c w :=
  WellFounded.fix Nat.lt_wfRel.wf fun d ih c w ↦
    let prev : (Fin 5 → ℕ) → Fin 5 → ℝ :=
      if hd5 : 5 ≤ d then (ih (d - 5) (Nat.sub_lt (by omega) (by decide)) (c - 4) (w - 3)).1
      else fun _ _ ↦ (1 : ℝ) / 5
    let m₀ : ℕ := max 1 w
    let wZero : (Fin 5 → ℕ) → Fin 5 → ℝ := fun b ↦
      if c = 0 then principalBaryWeights 4 d b
      else if h2 : (barySupport b).card = 2 then
        liftFaceWeights (barySupport b) h2
          (fun a ↦ edgeWeights1D (d - 2 * c) (fun j ↦ a j - c)) b
      else if h3 : (barySupport b).card = 3 then
        liftFaceWeights (barySupport b) h3
          (fun a ↦ truncWeights2D (d - 3 * m₀) (c - 2 * m₀) (fun j ↦ a j - m₀)) b
      else if h4 : (barySupport b).card = 4 then
        liftFaceWeights (barySupport b) h4
          (fun a ↦ truncWeights3D (d - 4) (c - 3) (w - 2) (fun j ↦ a j - 1)) b
      else if 5 ≤ d then prev (fun i ↦ b i - 1)
      else fun _ ↦ (1 : ℝ) / 5
    let wParam : ℝ → (Fin 5 → ℕ) → Fin 5 → ℝ := fun t b i ↦
      (1 - t) * wZero b i + t * ((1 : ℝ) / 5)
    have hwZero_perm : ∀ (σ : Equiv.Perm (Fin 5)) (b : Fin 5 → ℕ) (i : Fin 5),
        wZero (b ∘ σ) i = wZero b (σ i) := fun σ b i ↦ by
      dsimp only [wZero]
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte]; exact principalBaryWeights_perm 4 d σ b i
      · simp only [hc0, ↓reduceIte]
        have hmap := barySupport_perm σ b
        have hcard : (barySupport (b ∘ σ)).card = (barySupport b).card := by
          rw [← hmap, Finset.card_map]
        by_cases h2 : (barySupport b).card = 2
        · have h2' : (barySupport (b ∘ σ)).card = 2 := hcard.trans h2
          simp only [h2, h2', ↓reduceDIte]
          exact liftFaceWeights_perm h2 h2'
            (fun a ↦ edgeWeights1D (d - 2 * c) (fun j ↦ a j - c))
            (fun τ a j ↦ edgeWeights1D_perm (d - 2 * c) τ (fun t ↦ a t - c) j) σ hmap b i
        · have h2' : (barySupport (b ∘ σ)).card ≠ 2 := fun h ↦ h2 (hcard.symm.trans h)
          simp only [h2, h2', ↓reduceDIte]
          by_cases h3 : (barySupport b).card = 3
          · have h3' : (barySupport (b ∘ σ)).card = 3 := hcard.trans h3
            simp only [h3, h3', ↓reduceDIte]
            exact liftFaceWeights_perm h3 h3'
              (fun a ↦ truncWeights2D (d - 3 * m₀) (c - 2 * m₀) (fun j ↦ a j - m₀))
              (fun τ a j ↦ truncWeights2D_perm (d - 3 * m₀) (c - 2 * m₀) τ
                (fun t ↦ a t - m₀) j) σ hmap b i
          · have h3' : (barySupport (b ∘ σ)).card ≠ 3 := fun h ↦ h3 (hcard.symm.trans h)
            simp only [h3, h3', ↓reduceDIte]
            by_cases h4 : (barySupport b).card = 4
            · have h4' : (barySupport (b ∘ σ)).card = 4 := hcard.trans h4
              simp only [h4, h4', ↓reduceDIte]
              exact liftFaceWeights_perm h4 h4'
                (fun a ↦ truncWeights3D (d - 4) (c - 3) (w - 2) (fun j ↦ a j - 1))
                (fun τ a j ↦ truncWeights3D_perm (d - 4) (c - 3) (w - 2) τ
                  (fun t ↦ a t - 1) j) σ hmap b i
            · have h4' : (barySupport (b ∘ σ)).card ≠ 4 := fun h ↦ h4 (hcard.symm.trans h)
              simp only [h4, h4', ↓reduceDIte]
              by_cases hd5 : 5 ≤ d
              · simp only [hd5, ↓reduceIte]
                dsimp only [prev]; rw [dite_eq_left hd5]
                exact (ih (d - 5) (Nat.sub_lt (by omega) (by decide)) (c - 4) (w - 3)).2.1
                  σ (fun j ↦ b j - 1) i
              · simp only [hd5, ↓reduceIte]
    have hwParam_perm : ∀ (t : ℝ) (σ : Equiv.Perm (Fin 5)) (b : Fin 5 → ℕ) (i : Fin 5),
        wParam t (b ∘ σ) i = wParam t b (σ i) := fun t σ b i ↦ by
      dsimp only [wParam]; rw [hwZero_perm σ b i]
    if hcond : w ≤ c ∧ 2 * w ≤ c + 1 ∧ 2 * c ≤ d + 1 then
      let hwc := hcond.1
      let hcw := hcond.2.1
      let hcd := hcond.2.2
      let K := LinearMap.ker (simplexJetLM 4 (by decide) d c w)
      let Psub : Submodule ℝ ((Fin 4 → ℝ) → ℝ) :=
        K.map (Module.polyFunSubmodule (Fin 4 → ℝ) d).subtype
      have hPsub_le : Psub ≤ Module.polyFunSubmodule (Fin 4 → ℝ) d := by
        rintro _ ⟨f, _, rfl⟩; exact f.2
      have hwZero_props : ∀ b : TruncSet4D d c w,
          (∀ i : Fin 5, 0 ≤ wZero b.1 i) ∧ ∑ i : Fin 5, wZero b.1 i = 1 := fun b ↦ by
        dsimp only [wZero]
        split_ifs with hc0 h2 h3 h4 hd5
        · exact ⟨principalBaryWeights_nonneg 4 d b.1, sum_principalBaryWeights b.2.1⟩
        · obtain ⟨_, hge_c, _⟩ := supp_card_two_props_4D b h2
          have hb0 : ∀ x ∉ barySupport b.1, b.1 x = 0 := fun x hx ↦
            not_not.mp (mt mem_barySupport_iff.mpr hx)
          have ha_sum : ∑ j : Fin 2, (b.1 ((barySupport b.1).orderEmbOfFin h2 j) - c) =
              d - 2 * c := by
            have := hge_c _ (Finset.orderEmbOfFin_mem (barySupport b.1) h2 0)
            have := hge_c _ (Finset.orderEmbOfFin_mem (barySupport b.1) h2 1)
            have hs : ∑ j : Fin 2, b.1 ((barySupport b.1).orderEmbOfFin h2 j) = d := by
              calc ∑ j : Fin 2, b.1 ((barySupport b.1).orderEmbOfFin h2 j)
                  = ∑ v ∈ barySupport b.1, b.1 v :=
                    Finset.sum_bij (fun j _ ↦ (barySupport b.1).orderEmbOfFin h2 j)
                      (fun j _ ↦ Finset.orderEmbOfFin_mem _ h2 j)
                      (fun _ _ _ _ h ↦ ((barySupport b.1).orderEmbOfFin h2).injective h)
                      (fun v hv ↦ ⟨((barySupport b.1).orderIsoOfFin h2).symm ⟨v, hv⟩,
                        Finset.mem_univ _, congrArg Subtype.val
                          (((barySupport b.1).orderIsoOfFin h2).apply_symm_apply ⟨v, hv⟩)⟩)
                      (fun _ _ ↦ rfl)
                _ = ∑ v : Fin 5, b.1 v :=
                    Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ hb0 x hx
                _ = d := b.2.1
            rw [Fin.sum_univ_two] at hs ⊢; omega
          exact ⟨liftFaceWeights_nonneg h2 _ _ (fun _ ↦ (edgeWeights1D_pos _ _ _).le),
            sum_liftFaceWeights_of_eq_one h2 _ _ (sum_edgeWeights1D ha_sum)⟩
        · obtain ⟨_, h2', ha_mem⟩ := supp_card_three_props_4D hcd b h3
          let aT : TruncSet2D (d - 3 * m₀) (c - 2 * m₀) :=
            ⟨fun j ↦ b.1 ((barySupport b.1).orderEmbOfFin h3 j) - m₀, ha_mem⟩
          exact ⟨liftFaceWeights_nonneg h3 _ _ (fun j ↦ (truncWeights2D_pos h2' aT j).le),
            sum_liftFaceWeights_of_eq_one h3 _ _ (sum_truncWeights2D h2' aT)⟩
        · obtain ⟨_, hwc', hcw', hcd', ha_mem⟩ := supp_card_four_props_4D hwc hcw hcd b h4
          let aT : TruncSet3D (d - 4) (c - 3) (w - 2) :=
            ⟨fun j ↦ b.1 ((barySupport b.1).orderEmbOfFin h4 j) - 1, ha_mem⟩
          exact ⟨liftFaceWeights_nonneg h4 _ _
              (fun j ↦ (truncWeights3D_pos hwc' hcw' hcd' aT j).le),
            sum_liftFaceWeights_of_eq_one h4 _ _ (sum_truncWeights3D hwc' hcw' hcd' aT)⟩
        · obtain ⟨_, hwc', hcw', hcd', hb'⟩ :=
            supp_card_five_props_4D hc0 hwc hcw hcd b h2 h3 h4
          let b' : TruncSet4D (d - 5) (c - 4) (w - 3) := ⟨fun i ↦ b.1 i - 1, hb'⟩
          dsimp only [prev]; rw [dite_eq_left hd5]
          have hp := ((ih (d - 5) (Nat.sub_lt (by omega) (by decide)) (c - 4) (w - 3)).2.2
            hwc' hcw' hcd').1 b'
          exact ⟨fun i ↦ (hp.1 i).le, hp.2⟩
        · exfalso; exact hd5 (supp_card_five_props_4D hc0 hwc hcw hcd b h2 h3 h4).1
      -- Injectivity at `t = 0`:
      have hinj0 : ∀ f : Module.polyFunSubmodule (Fin 4 → ℝ) d,
          f ∈ K → (∀ b : TruncSet4D d c w,
            f.1 (baryPoint (stdSimplex 4) (wZero b.1)) = 0) → f = 0 := by
        intro f hf heval
        by_cases hc0 : c = 0
        · have hw0 : w = 0 := by omega
          subst hc0; subst hw0
          ext x; change f.1 x = 0
          have h0 := eq_zero_of_principalBaryWeights_eq_zero f.2 fun b hb ↦ by
            let bT : TruncSet4D d 0 0 := ⟨b, hb, fun _ ↦ Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩
            have hw_eq : wZero bT.1 = principalBaryWeights 4 d b := by simp [wZero, bT]
            rw [← hw_eq]; exact heval bT
          exact congrFun h0 x
        · have hm₀_le_c : m₀ ≤ c := max_le (Nat.pos_of_ne_zero hc0) hwc
          have h2m₀_c : 2 * m₀ ≤ c + 1 := by dsimp [m₀]; omega
          have hf_m₀ : f ∈ LinearMap.ker (simplexJetLM 4 (by decide) d c m₀) := by
            rcases Nat.eq_zero_or_pos w with rfl | hw_pos
            · refine mem_ker_simplexJetLM_one_of_edge_points (by decide) hcd hf
                fun h2c e a ha_sum ↦ ?_
              let b_fn := liftBaryIdx e.1 e.2 c a
              have hb_supp : barySupport b_fn = e.1 :=
                barySupport_liftBaryIdx e.1 e.2 (Nat.pos_of_ne_zero hc0) a
              have hb_tot : ∑ v : Fin 5, b_fn v = d := by
                rw [sum_liftBaryIdx, Fin.sum_univ_two]; omega
              have hb_v : ∀ z : Fin 5, c ≤ ∑ v ∈ Finset.univ.erase z, b_fn v := fun z ↦ by
                by_cases hz : z ∈ e.1
                · rw [sum_erase_liftBaryIdx_of_mem e.1 e.2 c a hz]; omega
                · have hadd : b_fn z + ∑ v ∈ Finset.univ.erase z, b_fn v = d :=
                    (Finset.add_sum_erase Finset.univ b_fn (Finset.mem_univ z)).trans hb_tot
                  have hbz : b_fn z = 0 := liftBaryIdx_of_notMem e.1 e.2 c a hz
                  omega
              let bT : TruncSet4D d c 0 := ⟨b_fn, hb_tot, hb_v, fun _ _ ↦ Nat.zero_le _⟩
              have h2_bT : (barySupport bT.1).card = 2 := by rw [hb_supp]; exact e.2
              let w_fn : (Fin 2 → ℕ) → Fin 2 → ℝ :=
                fun x ↦ edgeWeights1D (d - 2 * c) (fun j ↦ x j - c)
              have harg : (fun j ↦ bT.1 (e.1.orderEmbOfFin e.2 j) - c) = a := by
                ext j; simp [bT, b_fn]
              have hw_bT : wZero bT.1 = liftFaceWeights e.1 e.2 w_fn bT.1 := by
                dsimp only [wZero]; simp only [hc0, h2_bT, ↓reduceDIte, ↓reduceIte]
                exact liftFaceWeights_congr_set hb_supp h2_bT e.2 w_fn bT.1
              have ha_fin : ∑ j : Fin 2, a j = d - 2 * c := by rw [Fin.sum_univ_two]; exact ha_sum
              have hfn_eq : w_fn (fun j ↦ bT.1 (e.1.orderEmbOfFin e.2 j)) =
                  edgeWeights1D (d - 2 * c) a := by dsimp only [w_fn]; rw [harg]
              have hpt := baryPoint_face_eq_liftFaceWeights (stdSimplex 4) e.2 w_fn bT.1
                (hfn_eq.symm ▸ sum_edgeWeights1D ha_fin)
              rw [← hfn_eq, hpt, ← hw_bT]; exact heval bT
            · rw [show m₀ = w from max_eq_right hw_pos]; exact hf
          -- Every 2-face `F` (`F.card = 3`) vanishes:
          have hface2_van : ∀ (F : Finset (Fin 5)) (hF : F.card = 3) (y : Fin 2 → ℝ),
              f.1 (simplexParamMap ((stdSimplex 4).face hF) y) = 0 := by
            intro F hF
            let f_F : Module.polyFunSubmodule (Fin 2 → ℝ) d :=
              ⟨fun y ↦ f.1 (simplexParamMap ((stdSimplex 4).face hF) y),
                comp_simplexParamMap_mem_polyFunSubmodule ((stdSimplex 4).face hF) f.2⟩
            have hf_F_ker : f_F ∈ LinearMap.ker (simplexJetLM 2 (by decide) d c m₀) :=
              comp_simplexParamMap_mem_ker_simplexJetLM (by decide) (by decide) hF hf_m₀
            have hf_F0 : f_F = 0 := by
              by_cases hdw : 3 * m₀ ≤ d
              · have h2' : 2 * (c - 2 * m₀) ≤ (d - 3 * m₀) + 1 := by omega
                have huni := isUnisolvent_ker2D_edge hm₀_le_c h2m₀_c hcd hdw
                refine (Submodule.isUnisolvent_iff_forall_eq_zero _ huni.finrank_eq).mp huni
                  f_F hf_F_ker fun a ↦ ?_
                let b_fn := liftBaryIdx F hF m₀ a.1
                have hb_supp : barySupport b_fn = F :=
                  barySupport_liftBaryIdx F hF (le_max_left 1 w) a.1
                have hb_tot : ∑ v : Fin 5, b_fn v = d := by
                  rw [sum_liftBaryIdx, a.2.1]; omega
                have hb_v : ∀ z : Fin 5, c ≤ ∑ v ∈ Finset.univ.erase z, b_fn v := fun z ↦ by
                  by_cases hz : z ∈ F
                  · rw [sum_erase_liftBaryIdx_of_mem F hF m₀ a.1 hz]
                    exact Nat.le_add_of_sub_le (a.2.2 ((F.orderIsoOfFin hF).symm ⟨z, hz⟩))
                  · have hadd : b_fn z + ∑ v ∈ Finset.univ.erase z, b_fn v = d :=
                      (Finset.add_sum_erase Finset.univ b_fn (Finset.mem_univ z)).trans hb_tot
                    have hbz : b_fn z = 0 := liftBaryIdx_of_notMem F hF m₀ a.1 hz
                    have hm₀_pos : 1 ≤ m₀ := le_max_left 1 w
                    omega
                have hb_e : ∀ e : Finset (Fin 5), e.card = 2 → w ≤ ∑ v ∈ eᶜ, b_fn v :=
                  fun e he ↦ by
                    have hne : (F \ e).Nonempty := by
                      rw [Finset.nonempty_iff_ne_empty]; intro hem
                      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)
                      omega
                    obtain ⟨u, hu⟩ := hne; rw [Finset.mem_sdiff] at hu
                    have hbu : w ≤ b_fn u := by
                      dsimp only [b_fn]; rw [liftBaryIdx_of_mem F hF m₀ a.1 hu.1]
                      have : w ≤ m₀ := le_max_right 1 w; omega
                    exact hbu.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                      (Finset.mem_compl.mpr hu.2))
                let bT : TruncSet4D d c w := ⟨b_fn, hb_tot, hb_v, hb_e⟩
                have h3_bT : (barySupport bT.1).card = 3 := by rw [hb_supp]; exact hF
                let w_fn : (Fin 3 → ℕ) → Fin 3 → ℝ :=
                  fun x ↦ truncWeights2D (d - 3 * m₀) (c - 2 * m₀) (fun j ↦ x j - m₀)
                have harg : (fun j ↦ bT.1 (F.orderEmbOfFin hF j) - m₀) = a.1 := by
                  ext j; simp [bT, b_fn]
                have hw_bT : wZero bT.1 = liftFaceWeights F hF w_fn bT.1 := by
                  dsimp only [wZero]
                  simp only [hc0, h3_bT, ↓reduceDIte, ↓reduceIte]
                  exact liftFaceWeights_congr_set hb_supp h3_bT hF w_fn bT.1
                have hu_sum := sum_truncWeights2D h2' a
                have hfn_eq : w_fn (fun j ↦ bT.1 (F.orderEmbOfFin hF j)) =
                    truncWeights2D (d - 3 * m₀) (c - 2 * m₀) a.1 := by dsimp only [w_fn]; rw [harg]
                have hpt1 := simplexParamMap_baryPoint ((stdSimplex 4).face hF) hu_sum
                have hpt2 := baryPoint_face_eq_liftFaceWeights (stdSimplex 4) hF w_fn bT.1
                  (hfn_eq.symm ▸ hu_sum)
                change f.1 (simplexParamMap ((stdSimplex 4).face hF)
                  (baryPoint (stdSimplex 2) (truncWeights2D (d - 3 * m₀) (c - 2 * m₀) a.1))) = 0
                rw [hpt1, ← hfn_eq, hpt2, ← hw_bT]; exact heval bT
              · have hbot := ker_simplexJetLM_two_eq_bot_of_lt hm₀_le_c hcd (by omega)
                rw [hbot] at hf_F_ker; exact hf_F_ker
            exact fun y ↦ congrFun (congrArg Subtype.val hf_F0) y
          -- Every 3-face `T = {i}ᶜ` vanishes:
          have hface3_van : ∀ i : Fin 5,
              ∀ x ∈ ((stdSimplex 4).faceOpposite i).closedInterior, f.1 x = 0 := by
            intro i
            let T : Finset (Fin 5) := {i}ᶜ
            have hT : T.card = 4 := by
              rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
            let f_T : Module.polyFunSubmodule (Fin 3 → ℝ) d :=
              ⟨fun y ↦ f.1 (simplexParamMap ((stdSimplex 4).face hT) y),
                comp_simplexParamMap_mem_polyFunSubmodule ((stdSimplex 4).face hT) f.2⟩
            have hf_T_ker : f_T ∈ LinearMap.ker (simplexJetLM 3 (by decide) d c m₀) :=
              comp_simplexParamMap_mem_ker_simplexJetLM (by decide) (by decide) hT hf_m₀
            have hf_T_face2 : ∀ (j : Fin 4) (t : ℕ), t < 1 →
                ∀ y ∈ ((stdSimplex 3).faceOpposite j).closedInterior,
                  TauCeti.iteratedFDerivAlong ℝ
                    (List.replicate t (stdSimplexPts 3 j - stdSimplexPts 3 (j + 1)))
                    f_T.1 y = 0 := by
              intro j t ht y hy
              obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
              obtain ⟨y₂, hy₂⟩ := simplexParamMap_face_faceOpposite_mem_range hT j hy
              rw [List.replicate_zero, TauCeti.iteratedFDerivAlong_nil]
              change f.1 (simplexParamMap ((stdSimplex 4).face hT) y) = 0
              rw [hy₂]; exact hface2_van _ _ y₂
            have hv3 : ∀ j : Fin 4,
                (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) j).linear
                  (stdSimplexPts 3 j - stdSimplexPts 3 (j + 1)) ≠ 0 := fun j ↦ by
              have h := (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) j).linear_apply_vsub
                (stdSimplexPts 3 j) (stdSimplexPts 3 (j + 1))
              rw [vsub_eq_sub] at h; rw [h]
              change baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) j
                  ((stdSimplex 3).points j) -
                baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) j
                  ((stdSimplex 3).points (j + 1)) ≠ 0
              have hne : j ≠ j + 1 := by fin_cases j <;> decide
              simp [hne]
            obtain ⟨⟨g_T, hg_T_mem, hfg_T⟩, hlt4⟩ :=
              exists_polyFunSubmodule_bubble_mul_of_faceOpposite
                (r := 1) (stdSimplex 3) (Module.finrank_fin_fun ℝ) f_T.2
                (fun j ↦ stdSimplexPts 3 j - stdSimplexPts 3 (j + 1)) hv3 hf_T_face2
            have hf_T0 : f_T = 0 := by
              by_cases hd4 : 4 ≤ d
              · have hm₀_sub : m₀ - 2 = w - 2 := by dsimp [m₀]; omega
                have hg_T_ker_m₀ :
                    (⟨g_T, hg_T_mem⟩ : Module.polyFunSubmodule (Fin 3 → ℝ) (d - 4)) ∈
                      LinearMap.ker (simplexJetLM 3 (by decide) (d - 4) (c - 3) (m₀ - 2)) :=
                  bubble_mem_ker_simplexJetLM (r := 1) (by decide) ⟨hm₀_le_c, hcd⟩ hf_T_ker
                    (by simpa using hg_T_mem) (by omega) (by omega) hfg_T
                have hg_T_ker :
                    (⟨g_T, hg_T_mem⟩ : Module.polyFunSubmodule (Fin 3 → ℝ) (d - 4)) ∈
                      LinearMap.ker (simplexJetLM 3 (by decide) (d - 4) (c - 3) (w - 2)) := by
                  rwa [← hm₀_sub]
                have hwc' : w - 2 ≤ c - 3 := by omega
                have hcw' : 2 * (w - 2) ≤ (c - 3) + 1 := by omega
                have hcd' : 2 * (c - 3) ≤ (d - 4) + 1 := by omega
                have huni := isUnisolvent_ker3D_truncWeights3D hwc' hcw' hcd'
                have hg_T0 :
                    (⟨g_T, hg_T_mem⟩ : Module.polyFunSubmodule (Fin 3 → ℝ) (d - 4)) = 0 := by
                  refine (Submodule.isUnisolvent_iff_forall_eq_zero _ huni.finrank_eq).mp huni
                    ⟨g_T, hg_T_mem⟩ hg_T_ker fun b' ↦ ?_
                  let b_fn := liftBaryIdx T hT 1 b'.1
                  have hb_supp : barySupport b_fn = T := barySupport_liftBaryIdx T hT le_rfl b'.1
                  have hb_tot : ∑ v : Fin 5, b_fn v = d := by rw [sum_liftBaryIdx, b'.2.1]; omega
                  have hb_v : ∀ z : Fin 5, c ≤ ∑ v ∈ Finset.univ.erase z, b_fn v := fun z ↦ by
                    by_cases hz : z ∈ T
                    · rw [sum_erase_liftBaryIdx_of_mem T hT 1 b'.1 hz]
                      simpa using Nat.le_add_of_sub_le
                        (b'.2.2.1 ((T.orderIsoOfFin hT).symm ⟨z, hz⟩))
                    · have hadd : b_fn z + ∑ v ∈ Finset.univ.erase z, b_fn v = d :=
                        (Finset.add_sum_erase Finset.univ b_fn (Finset.mem_univ z)).trans hb_tot
                      have hbz : b_fn z = 0 := liftBaryIdx_of_notMem T hT 1 b'.1 hz
                      omega
                  have hb_e : ∀ e : Finset (Fin 5), e.card = 2 → w ≤ ∑ v ∈ eᶜ, b_fn v :=
                    fun e he ↦ by
                      by_cases heT : e ⊆ T
                      · let e_T : Finset (Fin 4) :=
                          Finset.univ.filter fun k ↦ T.orderEmbOfFin hT k ∈ e
                        have he_T_card : e_T.card = 2 := by
                          have hbij : e_T.card = e.card := Finset.card_bij
                            (fun k _ ↦ T.orderEmbOfFin hT k)
                            (fun k hk ↦ (Finset.mem_filter.mp hk).2)
                            (fun _ _ _ _ h ↦ (T.orderEmbOfFin hT).injective h)
                            (fun v hv ↦ ⟨(T.orderIsoOfFin hT).symm ⟨v, heT hv⟩,
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                                rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
                                exact hv⟩,
                              by rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]⟩)
                          omega
                        have hsub_le : ∑ k ∈ e_Tᶜ, (b'.1 k + 1) ≤ ∑ v ∈ eᶜ, b_fn v := by
                          calc ∑ k ∈ e_Tᶜ, (b'.1 k + 1)
                              = ∑ k ∈ e_Tᶜ, b_fn (T.orderEmbOfFin hT k) :=
                                Finset.sum_congr rfl fun k _ ↦ by simp [b_fn]
                            _ = ∑ v ∈ e_Tᶜ.map (T.orderEmbOfFin hT).toEmbedding, b_fn v :=
                                (Finset.sum_map _ _ _).symm
                            _ ≤ ∑ v ∈ eᶜ, b_fn v := Finset.sum_le_sum_of_subset_of_nonneg
                                (fun v hv ↦ by
                                  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hv
                                  exact Finset.mem_compl.mpr fun hve ↦
                                    (Finset.mem_compl.mp hk)
                                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩))
                                fun _ _ _ ↦ Nat.zero_le _
                        have hadd : (∑ k ∈ e_Tᶜ, b'.1 k) + 2 = ∑ k ∈ e_Tᶜ, (b'.1 k + 1) := by
                          have hconst : ∑ _k ∈ e_Tᶜ, (1 : ℕ) = 2 := by
                            rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, he_T_card,
                              smul_eq_mul, mul_one]
                          rw [Finset.sum_add_distrib, hconst]
                        have hbe' := b'.2.2.2 e_T he_T_card
                        omega
                      · rw [Finset.not_subset] at heT
                        obtain ⟨x, hxe, hxT⟩ := heT
                        obtain rfl : x = i := by simpa [T] using hxT
                        have hcard_er : (e.erase x).card = 1 := by
                          rw [Finset.card_erase_of_mem hxe, he]
                        obtain ⟨v, hv_er⟩ := Finset.card_eq_one.mp hcard_er
                        have hve : v ∈ e :=
                          Finset.mem_of_mem_erase (hv_er ▸ Finset.mem_singleton_self v)
                        have hvx : v ≠ x :=
                          Finset.ne_of_mem_erase (hv_er ▸ Finset.mem_singleton_self v)
                        have hvT : v ∈ T := by simpa [T] using hvx
                        let k₀ := (T.orderIsoOfFin hT).symm ⟨v, hvT⟩
                        have hsub_le :
                            ∑ k ∈ Finset.univ.erase k₀, (b'.1 k + 1) ≤ ∑ u ∈ eᶜ, b_fn u := by
                          calc ∑ k ∈ Finset.univ.erase k₀, (b'.1 k + 1)
                              = ∑ k ∈ Finset.univ.erase k₀, b_fn (T.orderEmbOfFin hT k) :=
                                Finset.sum_congr rfl fun k _ ↦ by simp [b_fn]
                            _ = ∑ u ∈ (Finset.univ.erase k₀).map (T.orderEmbOfFin hT).toEmbedding,
                                  b_fn u := (Finset.sum_map _ _ _).symm
                            _ ≤ ∑ u ∈ eᶜ, b_fn u := Finset.sum_le_sum_of_subset_of_nonneg
                                (fun u hu ↦ by
                                  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hu
                                  refine Finset.mem_compl.mpr fun hue ↦ ?_
                                  have hmemT : T.orderEmbOfFin hT k ∈ T :=
                                    Finset.orderEmbOfFin_mem T hT k
                                  have hne_x : T.orderEmbOfFin hT k ≠ x := fun h ↦
                                    Finset.mem_compl.mp hmemT (Finset.mem_singleton.mpr h)
                                  have hmem_er : T.orderEmbOfFin hT k ∈ e.erase x :=
                                    Finset.mem_erase.mpr ⟨hne_x, hue⟩
                                  rw [hv_er, Finset.mem_singleton] at hmem_er
                                  have hk_eq : k = k₀ := by
                                    apply (T.orderIsoOfFin hT).injective
                                    rw [OrderIso.apply_symm_apply]; exact Subtype.ext hmem_er
                                  exact (Finset.mem_erase.mp hk).1 hk_eq)
                                fun _ _ _ ↦ Nat.zero_le _
                        have hadd : (∑ k ∈ Finset.univ.erase k₀, b'.1 k) + 3 =
                            ∑ k ∈ Finset.univ.erase k₀, (b'.1 k + 1) := by
                          have hconst : ∑ _k ∈ Finset.univ.erase k₀, (1 : ℕ) = 3 := by
                            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
                              Finset.card_univ, Fintype.card_fin]; decide
                          rw [Finset.sum_add_distrib, hconst]
                        have hbk₀ := b'.2.2.1 k₀
                        omega
                  let bT : TruncSet4D d c w := ⟨b_fn, hb_tot, hb_v, hb_e⟩
                  have h4_bT : (barySupport bT.1).card = 4 := by rw [hb_supp]; exact hT
                  let w_fn : (Fin 4 → ℕ) → Fin 4 → ℝ :=
                    fun x ↦ truncWeights3D (d - 4) (c - 3) (w - 2) (fun j ↦ x j - 1)
                  have harg : (fun j ↦ bT.1 (T.orderEmbOfFin hT j) - 1) = b'.1 := by
                    ext j; simp [bT, b_fn]
                  have hw_bT : wZero bT.1 = liftFaceWeights T hT w_fn bT.1 := by
                    dsimp only [wZero]
                    simp only [hc0, h4_bT, ↓reduceDIte, ↓reduceIte]
                    exact liftFaceWeights_congr_set hb_supp h4_bT hT w_fn bT.1
                  have hu_sum := sum_truncWeights3D hwc' hcw' hcd' b'
                  have hfn_eq : w_fn (fun j ↦ bT.1 (T.orderEmbOfFin hT j)) =
                      truncWeights3D (d - 4) (c - 3) (w - 2) b'.1 := by dsimp only [w_fn]; rw [harg]
                  have hpt1 := simplexParamMap_baryPoint ((stdSimplex 4).face hT) hu_sum
                  have hpt2 := baryPoint_face_eq_liftFaceWeights (stdSimplex 4) hT w_fn bT.1
                    (hfn_eq.symm ▸ hu_sum)
                  have hf_eval : f_T.1 (baryPoint (stdSimplex 3)
                      (truncWeights3D (d - 4) (c - 3) (w - 2) b'.1)) = 0 := by
                    change f.1 (simplexParamMap ((stdSimplex 4).face hT)
                      (baryPoint (stdSimplex 3) (truncWeights3D (d - 4) (c - 3) (w - 2) b'.1))) = 0
                    rw [hpt1, ← hfn_eq, hpt2, ← hw_bT]; exact heval bT
                  rw [hfg_T] at hf_eval
                  have hpos_b' := truncWeights3D_pos hwc' hcw' hcd' b'
                  have hprod_ne : (∏ j : Fin 4,
                      (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) j
                        (baryPoint (stdSimplex 3)
                          (truncWeights3D (d - 4) (c - 3) (w - 2) b'.1))) ^ 1) ≠ 0 :=
                    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
                      rw [pow_one, baryCoord_baryPoint (stdSimplex 3) (Module.finrank_fin_fun ℝ)
                        hu_sum j]
                      exact (hpos_b' j).ne'
                  exact (mul_eq_zero.mp hf_eval).resolve_left hprod_ne
                have hg_fn0 : g_T = 0 := congrArg Subtype.val hg_T0
                ext y; change f_T.1 y = 0; rw [hfg_T y, hg_fn0]; simp
              · exact Subtype.ext (hlt4 (by omega))
            exact eq_zero_on_faceOpposite_of_comp_simplexParamMap i hT
              (fun y ↦ congrFun (congrArg Subtype.val hf_T0) y)
          -- Full 4D bubble factorization on `stdSimplex 4`:
          have hv_trans : ∀ i : Fin 5,
              (baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) i).linear
                (stdSimplexPts 4 i - stdSimplexPts 4 (i + 1)) ≠ 0 := fun i ↦ by
            have h := (baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) i).linear_apply_vsub
              (stdSimplexPts 4 i) (stdSimplexPts 4 (i + 1))
            rw [vsub_eq_sub] at h; rw [h]
            change baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) i
                ((stdSimplex 4).points i) -
              baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) i
                ((stdSimplex 4).points (i + 1)) ≠ 0
            have hne : i ≠ i + 1 := by fin_cases i <;> decide
            simp [hne]
          obtain ⟨⟨g, hg_mem, hfg⟩, hlt5⟩ := exists_polyFunSubmodule_bubble_mul_of_faceOpposite
            (r := 1) (stdSimplex 4) (Module.finrank_fin_fun ℝ) f.2
            (fun i ↦ stdSimplexPts 4 i - stdSimplexPts 4 (i + 1)) hv_trans
            (fun i j hj x hx ↦ by
              obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
              simpa using hface3_van i x hx)
          by_cases hd5 : 5 ≤ d
          · have hwc' : w - 3 ≤ c - 4 := by omega
            have hcw' : 2 * (w - 3) ≤ (c - 4) + 1 := by omega
            have hcd' : 2 * (c - 4) ≤ (d - 5) + 1 := by omega
            have hg_ker : (⟨g, hg_mem⟩ : Module.polyFunSubmodule (Fin 4 → ℝ) (d - 5)) ∈
                LinearMap.ker (simplexJetLM 4 (by decide) (d - 5) (c - 4) (w - 3)) :=
              bubble_mem_ker_simplexJetLM (r := 1) (by decide) ⟨hwc, hcd⟩ hf
                (by simpa using hg_mem) (by omega) (by omega) hfg
            have hlt_d : d - 5 < d := Nat.sub_lt (by omega) (by decide)
            have hprev_rec := (ih (d - 5) hlt_d (c - 4) (w - 3)).2.2 hwc' hcw' hcd'
            have hg0 : (⟨g, hg_mem⟩ : Module.polyFunSubmodule (Fin 4 → ℝ) (d - 5)) = 0 := by
              refine (Submodule.isUnisolvent_iff_forall_eq_zero _ hprev_rec.2.finrank_eq).mp
                hprev_rec.2 ⟨g, hg_mem⟩ hg_ker fun b' ↦ ?_
              let b_lift : Fin 5 → ℕ := fun i ↦ b'.1 i + 1
              have hb_sum : ∑ u : Fin 5, b_lift u = d := by
                have hs := b'.2.1; rw [Fin.sum_univ_five] at hs ⊢; dsimp [b_lift]; omega
              have hb_v : ∀ v : Fin 5, c ≤ ∑ u ∈ Finset.univ.erase v, b_lift u := fun v ↦ by
                have hv' := b'.2.2.1 v
                have hconst : ∑ _u ∈ Finset.univ.erase v, (1 : ℕ) = 4 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
                    Finset.card_univ, Fintype.card_fin]; decide
                have hadd : ∑ u ∈ Finset.univ.erase v, b_lift u =
                    (∑ u ∈ Finset.univ.erase v, b'.1 u) + 4 := by
                  dsimp [b_lift]; rw [Finset.sum_add_distrib, hconst]
                omega
              have hb_e : ∀ e : Finset (Fin 5), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b_lift u :=
                fun e he ↦ by
                  have he' := b'.2.2.2 e he
                  have hconst : ∑ _u ∈ eᶜ, (1 : ℕ) = 3 := by
                    rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, he, smul_eq_mul,
                      mul_one]
                  have hadd : ∑ u ∈ eᶜ, b_lift u = (∑ u ∈ eᶜ, b'.1 u) + 3 := by
                    dsimp [b_lift]; rw [Finset.sum_add_distrib, hconst]
                  omega
              let bT : TruncSet4D d c w := ⟨b_lift, hb_sum, hb_v, hb_e⟩
              have hb_supp5 : (barySupport bT.1).card = 5 := by
                have h_univ : barySupport bT.1 = Finset.univ := by
                  ext u; rw [mem_barySupport_iff]; simp [bT, b_lift]
                rw [h_univ, Finset.card_univ, Fintype.card_fin]
              have hnot2 : (barySupport bT.1).card ≠ 2 := by omega
              have hnot3 : (barySupport bT.1).card ≠ 3 := by omega
              have hnot4 : (barySupport bT.1).card ≠ 4 := by omega
              have hw_bT : wZero bT.1 = (ih (d - 5) hlt_d (c - 4) (w - 3)).1 b'.1 := by
                dsimp only [wZero, prev]
                simp only [hc0, hnot2, hnot3, hnot4, hd5, ↓reduceDIte, ↓reduceIte]
                congr 1
              have hf0 := heval bT
              rw [hw_bT, hfg] at hf0
              have hpos_b' := (hprev_rec.1 b').1
              have hsum_b' := (hprev_rec.1 b').2
              have hprod_ne : (∏ i : Fin 5,
                  (baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) i
                    (baryPoint (stdSimplex 4)
                      ((ih (d - 5) hlt_d (c - 4) (w - 3)).1 b'.1))) ^ 1) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
                  rw [pow_one, baryCoord_baryPoint (stdSimplex 4) (Module.finrank_fin_fun ℝ)
                    hsum_b' i]
                  exact (hpos_b' i).ne'
              exact (mul_eq_zero.mp hf0).resolve_left hprod_ne
            have hg_fn0 : g = 0 := congrArg Subtype.val hg0
            ext x; change f.1 x = 0
            rw [hfg x, hg_fn0]; simp
          · exact Subtype.ext (hlt5 (by omega))
      -- Dimension equality and polynomial determinant transport:
      have hfin_ge : Fintype.card (TruncSet4D d c w) ≤ Module.finrank ℝ K := by
        have hge := finrank_ker_simplexJetLM_ge 4 (by decide) d c w
        have hcard := card_truncSet4D_add_jetIdx hcd hcw
        dsimp only [K]; omega
      let eval0LM : K →ₗ[ℝ] (TruncSet4D d c w → ℝ) :=
        LinearMap.pi fun b ↦
          (LinearMap.proj (baryPoint (stdSimplex 4) (wZero b.1))) ∘ₗ
            (Module.polyFunSubmodule (Fin 4 → ℝ) d).subtype ∘ₗ K.subtype
      have heval0_inj : Function.Injective eval0LM := fun f₁ f₂ h ↦ by
        have hsub : eval0LM (f₁ - f₂) = 0 := by rw [LinearMap.map_sub, h, sub_self]
        exact sub_eq_zero.mp (Subtype.ext (hinj0 (f₁ - f₂).1 (f₁ - f₂).2
          fun b ↦ congrFun hsub b))
      have hfin_le : Module.finrank ℝ K ≤ Fintype.card (TruncSet4D d c w) := by
        calc Module.finrank ℝ K
            ≤ Module.finrank ℝ (TruncSet4D d c w → ℝ) :=
              LinearMap.finrank_le_finrank_of_injective heval0_inj
          _ = Fintype.card (TruncSet4D d c w) := Module.finrank_pi ℝ
      have hdim_K : Module.finrank ℝ K = Fintype.card (TruncSet4D d c w) :=
        le_antisymm hfin_le hfin_ge
      let σParam : ℝ → TruncSet4D d c w → (((Fin 4 → ℝ) → ℝ) →ₗ[ℝ] ℝ) :=
        fun t b ↦ LinearMap.proj (baryPoint (stdSimplex 4) (wParam t b.1))
      have h0_K : K.IsUnisolvent
          (fun b ↦ σParam 0 b ∘ₗ (Module.polyFunSubmodule (Fin 4 → ℝ) d).subtype) := by
        rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hdim_K]
        intro f hf hf0
        exact hinj0 f hf fun b ↦ by
          have hb0 := hf0 b
          have hw0 : wParam 0 b.1 = wZero b.1 := by ext i; simp [wParam]
          simpa [σParam, hw0] using hb0
      have h0_Psub : Psub.IsUnisolvent (σParam 0) :=
        (isUnisolvent_map_subtype_iff K hdim_K (σParam 0)).mpr h0_K
      have hdim_Psub : Module.finrank ℝ Psub = Fintype.card (TruncSet4D d c w) :=
        h0_Psub.finrank_eq
      have hσ_line : ∀ b : TruncSet4D d c w, (∀ t : ℝ, σParam t b = σParam 0 b) ∨
          (∃ p₀ p₁ : Fin 4 → ℝ,
            ∀ (t : ℝ) (f : (Fin 4 → ℝ) → ℝ), σParam t b f = f ((1 - t) • p₀ + t • p₁)) := by
        intro b; right
        let c_w : Fin 5 → ℝ := fun _ ↦ (1 : ℝ) / 5
        have hc_sum : ∑ i : Fin 5, c_w i = 1 := by
          rw [Finset.sum_const, Finset.card_fin]; norm_num [c_w]
        refine ⟨baryPoint (stdSimplex 4) (wZero b.1), baryPoint (stdSimplex 4) c_w,
          fun t f ↦ ?_⟩
        have hw_t_sum : ∑ i : Fin 5, wParam t b.1 i = 1 := by
          have hs0 := (hwZero_props b).2
          calc ∑ i : Fin 5, ((1 - t) * wZero b.1 i + t * ((1 : ℝ) / 5))
              = (1 - t) * (∑ i : Fin 5, wZero b.1 i) + ∑ _i : Fin 5, t * ((1 : ℝ) / 5) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = 1 := by rw [hs0, Finset.sum_const, Finset.card_fin]; ring
        have hpt : baryPoint (stdSimplex 4) (wParam t b.1) =
            (1 - t) • baryPoint (stdSimplex 4) (wZero b.1) +
              t • baryPoint (stdSimplex 4) c_w := by
          rw [baryPoint_stdSimplex 4 _ hw_t_sum, baryPoint_stdSimplex 4 _ (hwZero_props b).2,
            baryPoint_stdSimplex 4 _ hc_sum]
          ext j; simp [wParam, c_w]
        simp [σParam, hpt]
      have : Module.Finite ℝ Psub := Module.Finite.map K _
      let t_star : ℝ := polyDetParam hPsub_le hdim_Psub σParam hσ_line h0_Psub
      have ht_Ioo : t_star ∈ Set.Ioo (0 : ℝ) 1 :=
        polyDetParam_mem_Ioo hPsub_le hdim_Psub σParam hσ_line h0_Psub
      have ht_Psub : Psub.IsUnisolvent (σParam t_star) :=
        polyDetParam_isUnisolvent hPsub_le hdim_Psub σParam hσ_line h0_Psub
      have ht_K : K.IsUnisolvent
          (fun b ↦ σParam t_star b ∘ₗ (Module.polyFunSubmodule (Fin 4 → ℝ) d).subtype) :=
        (isUnisolvent_map_subtype_iff K hdim_K (σParam t_star)).mp ht_Psub
      ⟨wParam t_star, fun σ b i ↦ hwParam_perm t_star σ b i, fun _ _ _ ↦
        ⟨fun b ↦ ⟨fun i ↦ by
            dsimp only [wParam]
            have h0_nn := (hwZero_props b).1 i
            have ht0 := ht_Ioo.1; have ht1 := ht_Ioo.2
            nlinarith,
          by
            have hs0 := (hwZero_props b).2
            calc ∑ i : Fin 5, wParam t_star b.1 i
                = (1 - t_star) * (∑ i : Fin 5, wZero b.1 i) +
                    ∑ _i : Fin 5, t_star * ((1 : ℝ) / 5) := by
                  dsimp only [wParam]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              _ = 1 := by rw [hs0, Finset.sum_const, Finset.card_fin]; ring⟩,
        ht_K⟩⟩
    else
      ⟨wParam (1 / 2), fun σ b i ↦ hwParam_perm (1 / 2) σ b i,
        fun hwc hcw hcd ↦ absurd ⟨hwc, hcw, hcd⟩ hcond⟩

/-- Strictly interior $S_5$-equivariant barycentric weights for `TruncSet4D d c w`. -/
noncomputable def truncWeights4D (d c w : ℕ) (b : Fin 5 → ℕ) : Fin 5 → ℝ :=
  (trunc4DCore d c w).1 b

/-- $S_5$-equivariance of `truncWeights4D d c w`. -/
theorem truncWeights4D_perm (d c w : ℕ) (σ : Equiv.Perm (Fin 5)) (b : Fin 5 → ℕ) (i : Fin 5) :
    truncWeights4D d c w (b ∘ σ) i = truncWeights4D d c w b (σ i) :=
  (trunc4DCore d c w).2.1 σ b i

/-- Strict positivity of every barycentric coordinate of `truncWeights4D d c w b.1` for
`b : TruncSet4D d c w`. -/
theorem truncWeights4D_pos {d c w : ℕ} (hwc : w ≤ c) (hcw : 2 * w ≤ c + 1)
    (hcd : 2 * c ≤ d + 1) (b : TruncSet4D d c w) (i : Fin 5) :
    0 < truncWeights4D d c w b.1 i :=
  (((trunc4DCore d c w).2.2 hwc hcw hcd).1 b).1 i

/-- Partition-of-unity sum `∑ i, truncWeights4D d c w b.1 i = 1` for `b : TruncSet4D d c w`. -/
theorem sum_truncWeights4D {d c w : ℕ} (hwc : w ≤ c) (hcw : 2 * w ≤ c + 1)
    (hcd : 2 * c ≤ d + 1) (b : TruncSet4D d c w) :
    ∑ i : Fin 5, truncWeights4D d c w b.1 i = 1 :=
  (((trunc4DCore d c w).2.2 hwc hcw hcd).1 b).2

/-- Unisolvency of point evaluations at `truncWeights4D d c w` on
`LinearMap.ker (simplexJetLM 4 _ d c w)` whenever `w ≤ c`, `2 * w ≤ c + 1`, and
`2 * c ≤ d + 1`. -/
theorem isUnisolvent_ker4D_truncWeights4D {d c w : ℕ} (hwc : w ≤ c)
    (hcw : 2 * w ≤ c + 1) (hcd : 2 * c ≤ d + 1) :
    (LinearMap.ker (simplexJetLM 4 (by decide) d c w)).IsUnisolvent
      (fun b : TruncSet4D d c w ↦
        (LinearMap.proj (baryPoint (stdSimplex 4) (truncWeights4D d c w b.1))) ∘ₗ
          (Module.polyFunSubmodule (Fin 4 → ℝ) d).subtype) :=
  ((trunc4DCore d c w).2.2 hwc hcw hcd).2

end Papers.arxiv_2202_05837

end
