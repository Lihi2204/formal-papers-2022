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

public import Papers.arxiv_2202_05837.TruncatedLattice2D

/-!
# Truncated 3D Simplicial Lattice and 3D Hermite–Lagrange Kernel Unisolvency

Vertex- and edge-wedge-truncated 3D simplicial lattice `TruncSet3D`, exact combinatorial
complementarity with `SimplexJetIdx 3 d c w`, $S_4$-equivariant strictly interior barycentric
weights `truncWeights3D` transported from `t = 0` via `polyDetParam`, and unisolvency on
`LinearMap.ker (simplexJetLM 3 _ d c w)` for `main.tex`.

## Main declarations

* `Papers.arxiv_2202_05837.truncFinset3D`, `TruncSet3D`, `card_truncSet3D_add_jetIdx`:
  3D vertex- and edge-wedge-truncated barycentric index set and exact combinatorial partition.
* `Papers.arxiv_2202_05837.truncWeights3D`, `truncWeights3D_perm`, `truncWeights3D_pos`,
  `sum_truncWeights3D`: strictly interior $S_4$-equivariant 3D barycentric weights.
* `Papers.arxiv_2202_05837.isUnisolvent_ker3D_truncWeights3D`: unisolvency of point evaluations
  at `truncWeights3D d c w` on `LinearMap.ker (simplexJetLM 3 _ d c w)`.

## Source correspondence

* `main.tex`: Section 2 (`(2.1)`--`(2.5)`, Lemma 2.1, Theorem 2.1, lines 166–320)
  and Section 3 face-tetrahedra (`(3.4)`, lines 455–465).

## Formalization Notes
See `README.md#formalization-notes` for the concrete strictly interior $S_4$-equivariant
contraction weights `truncWeights3D`.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function Metric Set
open scoped ContDiff Topology

/-! ### 1. General $n$-Dimensional Vertex + Edge-Wedge Combinatorial Partition -/

private lemma card_cornerBad {n d c : ℕ} (hcd : c ≤ d + 1) (v : Fin (n + 1)) :
    ((simplexBaryIndexFinset n d).filter
      (fun b ↦ ∑ u ∈ Finset.univ.erase v, b u < c)).card = dimPoly n ((c : ℤ) - 1) := by
  rcases c with _ | c'
  · rw [dimPoly_of_neg (by decide : ((0 : ℕ) : ℤ) - 1 < 0)]; simp
  · rw [show ((c' + 1 : ℕ) : ℤ) - 1 = (c' : ℤ) by push_cast; ring, dimPoly_natCast,
      ← MvPolynomial.card_principalLattice n c']
    have herase : ∀ b : Fin (n + 1) → ℕ,
        ∑ u ∈ Finset.univ.erase v, b u = ∑ i : Fin n, b (v.succAbove i) := fun b ↦ by
      have h1 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ v)
      have h2 := Fin.sum_univ_succAbove b v
      omega
    refine Finset.card_bij
      (fun b hb ↦ ⟨fun i ↦ b (v.succAbove i), by
        have hlt := (Finset.mem_filter.mp hb).2; rw [herase] at hlt
        change ∑ i : Fin n, b (v.succAbove i) ≤ c'; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun b₁ hb₁ b₂ hb₂ h ↦ funext fun x ↦ by
        by_cases hx : x = v
        · have hs₁ := mem_simplexBaryIndexFinset_iff.mp (Finset.mem_filter.mp hb₁).1
          have hs₂ := mem_simplexBaryIndexFinset_iff.mp (Finset.mem_filter.mp hb₂).1
          rw [Fin.sum_univ_succAbove _ v] at hs₁ hs₂
          have hi : ∀ i, b₁ (v.succAbove i) = b₂ (v.succAbove i) :=
            fun i ↦ congrFun (congrArg Subtype.val h) i
          simp_rw [hi] at hs₁; subst hx; omega
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
          exact congrFun (congrArg Subtype.val h) i)
      (fun α _ ↦ ⟨Fin.insertNth v (d - ∑ i : Fin n, α.1 i) α.1, Finset.mem_filter.mpr ⟨?_, ?_⟩,
        Subtype.ext (funext fun i ↦ by simp [Fin.insertNth_apply_succAbove])⟩)
    · rw [mem_simplexBaryIndexFinset_iff, Fin.sum_univ_succAbove _ v]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have := α.2; omega
    · rw [herase]; simp only [Fin.insertNth_apply_succAbove]; have := α.2; omega

private lemma card_edgeBad_zero_one {n d c w : ℕ} (hn : 2 ≤ n)
    (hcd : 2 * c ≤ d + 1) (hcw : 2 * w ≤ c + 1) :
    ((simplexBaryIndexFinset n d).filter fun b ↦
      (∀ v : Fin (n + 1), c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
      ∑ u ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (n + 1)))ᶜ, b u < w).card =
      ∑ j' ∈ Finset.range w, dimPoly (n - 2) j' * Int.toNat ((d : ℤ) - 2 * c + 1 + j') := by
  let u₀ : Fin (n + 1) := ⟨0, by omega⟩
  let u₁ : Fin (n + 1) := ⟨1, by omega⟩
  let e₀ : Finset (Fin (n + 1)) := {u₀, u₁}
  have hu₀₁ : u₀ ≠ u₁ := by simp [u₀, u₁, Fin.ext_iff]
  let idx : Fin ((n - 2) + 1) → Fin (n + 1) := fun k ↦ ⟨k.1 + 2, by omega⟩
  have hidx_inj : Function.Injective idx := fun a b h ↦ by
    have hv := congrArg Fin.val h; dsimp [idx] at hv; exact Fin.ext (by omega)
  have he₀_compl : e₀ᶜ = Finset.univ.map ⟨idx, hidx_inj⟩ := by
    ext v
    simp only [e₀, u₀, u₁, idx, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Fin.ext_iff]
    exact ⟨fun hv ↦ ⟨⟨v.1 - 2, by omega⟩, by dsimp; omega⟩, by rintro ⟨k, hk⟩; omega⟩
  have hsum_compl : ∀ b : Fin (n + 1) → ℕ,
      ∑ u ∈ e₀ᶜ, b u = ∑ k : Fin ((n - 2) + 1), b (idx k) := fun b ↦ by
    rw [he₀_compl, Finset.sum_map]; rfl
  have hsum_e₀ : ∀ b : Fin (n + 1) → ℕ,
      b u₀ + b u₁ + ∑ k : Fin ((n - 2) + 1), b (idx k) = ∑ u : Fin (n + 1), b u := fun b ↦ by
    rw [← Finset.sum_pair hu₀₁, ← hsum_compl, Finset.sum_add_sum_compl]
  let badE0 := (simplexBaryIndexFinset n d).filter fun b ↦
    (∀ v : Fin (n + 1), c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧ ∑ u ∈ e₀ᶜ, b u < w
  let S := (Finset.range w).sigma fun j' ↦
    simplexBaryIndexFinset (n - 2) j' ×ˢ Finset.Icc (c - j') (d - c)
  have hbij : badE0.card = S.card := by
    refine Finset.card_bij
      (fun b _ ↦ ⟨∑ k : Fin ((n - 2) + 1), b (idx k), (fun k ↦ b (idx k), b u₀)⟩)
      (fun b hb ↦ ?_)
      (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)
      (fun ⟨j', g, b₀⟩ hx ↦ ?_)
    · simp only [badE0, Finset.mem_filter, mem_simplexBaryIndexFinset_iff] at hb
      rcases hb with ⟨hb_tot, hb_v, hb_e⟩
      rw [hsum_compl] at hb_e
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hb_e, ?_⟩
      dsimp only
      refine Finset.mem_product.mpr
        ⟨mem_simplexBaryIndexFinset_iff.mpr rfl, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · have h1 := (Finset.add_sum_erase Finset.univ b (Finset.mem_univ u₁)).trans hb_tot
        have hv1 := hb_v u₁
        have hs := (hsum_e₀ b).trans hb_tot
        omega
      · have h0 := (Finset.add_sum_erase Finset.univ b (Finset.mem_univ u₀)).trans hb_tot
        have hv0 := hb_v u₀
        omega
    · simp only [badE0, Finset.mem_filter, mem_simplexBaryIndexFinset_iff] at hb₁ hb₂
      have hpair : ((fun k ↦ b₁ (idx k), b₁ u₀) : (Fin ((n - 2) + 1) → ℕ) × ℕ) =
          (fun k ↦ b₂ (idx k), b₂ u₀) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hidx : ∀ k, b₁ (idx k) = b₂ (idx k) := congrFun (Prod.mk.inj hpair).1
      have hu0_eq : b₁ u₀ = b₂ u₀ := (Prod.mk.inj hpair).2
      have hsum_k : ∑ k, b₁ (idx k) = ∑ k, b₂ (idx k) :=
        Finset.sum_congr rfl fun k _ ↦ hidx k
      have hs1 := (hsum_e₀ b₁).trans hb₁.1
      have hs2 := (hsum_e₀ b₂).trans hb₂.1
      have hu1_eq : b₁ u₁ = b₂ u₁ := by omega
      ext v
      by_cases hv0 : v.1 = 0
      · rw [show v = u₀ from Fin.ext hv0, hu0_eq]
      · by_cases hv1 : v.1 = 1
        · rw [show v = u₁ from Fin.ext hv1, hu1_eq]
        · rw [show v = idx ⟨v.1 - 2, by omega⟩ from Fin.ext (by dsimp [idx]; omega), hidx]
    · simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
        mem_simplexBaryIndexFinset_iff, Finset.mem_Icc] at hx
      rcases hx with ⟨hj', hg, hb₀_lo, hb₀_hi⟩
      let b : Fin (n + 1) → ℕ := fun v ↦
        if v.1 = 0 then b₀
        else if v.1 = 1 then d - j' - b₀
        else g ⟨v.1 - 2, by omega⟩
      have hb_u0 : b u₀ = b₀ := rfl
      have hb_u1 : b u₁ = d - j' - b₀ := rfl
      have hb_idx : ∀ k : Fin ((n - 2) + 1), b (idx k) = g k := fun k ↦ by
        dsimp [b, idx]
        exact congrArg g (Fin.ext (by dsimp; omega))
      have hb_sum_k : ∑ k : Fin ((n - 2) + 1), b (idx k) = j' := by
        rw [Finset.sum_congr rfl fun k _ ↦ hb_idx k, hg]
      have hb_tot : ∑ u : Fin (n + 1), b u = d := by
        rw [← hsum_e₀ b, hb_u0, hb_u1, hb_sum_k]; omega
      refine ⟨b, Finset.mem_filter.mpr ⟨mem_simplexBaryIndexFinset_iff.mpr hb_tot, ?_, ?_⟩, ?_⟩
      · intro v
        have hadd := (Finset.add_sum_erase Finset.univ b (Finset.mem_univ v)).trans hb_tot
        by_cases hv0 : v.1 = 0
        · have hbv : b v = b₀ := by dsimp [b]; simp [hv0]
          omega
        · by_cases hv1 : v.1 = 1
          · have hbv : b v = d - j' - b₀ := by dsimp [b]; simp [hv1]
            omega
          · have hbv : b v = g ⟨v.1 - 2, by omega⟩ := by dsimp [b]; simp [hv0, hv1]
            have hle_j : b v ≤ j' := by
              rw [hbv, ← hg]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
            omega
      · rw [hsum_compl, hb_sum_k]; exact hj'
      · exact Sigma.ext hb_sum_k (heq_of_eq (Prod.ext (funext hb_idx) hb_u0))
  change badE0.card = _
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun j' hj' ↦ ?_
  rw [Finset.mem_range] at hj'
  rw [Finset.card_product]
  have hc1 : (simplexBaryIndexFinset (n - 2) j').card = dimPoly (n - 2) j' := by
    rw [← card_simplexBaryIndex (n - 2) j']
    exact (Fintype.card_ofFinset _ fun _ ↦ mem_simplexBaryIndexFinset_iff).symm
  have hc2 : (Finset.Icc (c - j') (d - c)).card = Int.toNat ((d : ℤ) - 2 * c + 1 + j') := by
    rw [Nat.card_Icc]; omega
  rw [hc1, hc2]

/-- General $n$-dimensional combinatorial identity partitioning `simplexBaryIndexFinset n d` into
vertex+edge-wedge-truncated indices and `SimplexJetIdx n d c w` (`n ≥ 2`, `2 * c ≤ d + 1`,
`2 * w ≤ c + 1`). -/
theorem card_truncFinset_add_jetIdx {n d c w : ℕ} (hn : 2 ≤ n)
    (hcd : 2 * c ≤ d + 1) (hcw : 2 * w ≤ c + 1) :
    ((simplexBaryIndexFinset n d).filter (fun b ↦
      (∀ v : Fin (n + 1), c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
      (∀ e : Finset (Fin (n + 1)), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u))).card +
      Fintype.card (SimplexJetIdx n d c w) = dimPoly n d := by
  let U := simplexBaryIndexFinset n d
  let good := U.filter fun b ↦
    (∀ v : Fin (n + 1), c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
    (∀ e : Finset (Fin (n + 1)), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u)
  let badV (v : Fin (n + 1)) := U.filter fun b ↦ ∑ u ∈ Finset.univ.erase v, b u < c
  let edges := (Finset.univ : Finset (Fin (n + 1))).powersetCard 2
  let badE (e : Finset (Fin (n + 1))) := U.filter fun b ↦
    (∀ v : Fin (n + 1), c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧ ∑ u ∈ eᶜ, b u < w
  have hdisjV : Set.PairwiseDisjoint (Set.univ : Set (Fin (n + 1))) badV := by
    intro v₁ _ v₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro b h₁ h₂
    simp only [badV, U, Finset.mem_filter, mem_simplexBaryIndexFinset_iff] at h₁ h₂
    have hs₁ := (Finset.add_sum_erase Finset.univ b (Finset.mem_univ v₁)).trans h₁.1
    have hs₂ := (Finset.add_sum_erase Finset.univ b (Finset.mem_univ v₂)).trans h₁.1
    have hpair : b v₁ + b v₂ ≤ d := by
      rw [← h₁.1, ← Finset.sum_pair hne]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hdisjE : Set.PairwiseDisjoint (edges : Set (Finset (Fin (n + 1)))) badE := by
    intro e₁ he₁ e₂ he₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro b h₁ h₂
    have hc₁ : e₁.card = 2 := (Finset.mem_powersetCard.mp he₁).2
    have hc₂ : e₂.card = 2 := (Finset.mem_powersetCard.mp he₂).2
    simp only [badE, U, Finset.mem_filter, mem_simplexBaryIndexFinset_iff] at h₁ h₂
    have hs₁ : (∑ u ∈ e₁, b u) + (∑ u ∈ e₁ᶜ, b u) = d :=
      (Finset.sum_add_sum_compl e₁ b).trans h₁.1
    have hs₂ : (∑ u ∈ e₂, b u) + (∑ u ∈ e₂ᶜ, b u) = d :=
      (Finset.sum_add_sum_compl e₂ b).trans h₁.1
    have hui : (∑ u ∈ e₁ ∪ e₂, b u) + (∑ u ∈ e₁ ∩ e₂, b u) =
        (∑ u ∈ e₁, b u) + (∑ u ∈ e₂, b u) := Finset.sum_union_inter
    have hu_le : ∑ u ∈ e₁ ∪ e₂, b u ≤ d := by
      rw [← h₁.1]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hinter_lt : (e₁ ∩ e₂).card < 2 := by
      have hle : (e₁ ∩ e₂).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hc₁
      by_contra hge
      have h1 : e₁ ∩ e₂ = e₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : e₁ ∩ e₂ = e₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (h1.symm.trans h2)
    rcases Nat.eq_zero_or_pos (e₁ ∩ e₂).card with h0 | _
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hui
      have := h₁.2.2; have := h₂.2.2; omega
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (e₁ ∩ e₂).card = 1)
      rw [hx, Finset.sum_singleton] at hui
      have hsx := (Finset.add_sum_erase Finset.univ b (Finset.mem_univ x)).trans h₁.1
      have := h₁.2.1 x; have := h₁.2.2; have := h₂.2.2; omega
  let BV := Finset.univ.disjiUnion badV (fun u _ v _ h ↦ hdisjV (Set.mem_univ u) (Set.mem_univ v) h)
  let BE := edges.disjiUnion badE (fun e₁ h₁ e₂ h₂ h ↦ hdisjE h₁ h₂ h)
  have hpart : U = good ∪ (BV ∪ BE) := by
    ext b; simp only [U, good, BV, BE, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      by_cases hv : ∀ v : Fin (n + 1), c ≤ ∑ u ∈ Finset.univ.erase v, b u
      · by_cases he : ∀ e : Finset (Fin (n + 1)), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u
        · exact Or.inl ⟨hb, hv, he⟩
        · push Not at he; obtain ⟨e, hec, hlt⟩ := he
          exact Or.inr (Or.inr (Finset.mem_disjiUnion.mpr
            ⟨e, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hec⟩,
              Finset.mem_filter.mpr ⟨hb, hv, hlt⟩⟩))
      · push Not at hv; obtain ⟨v, hlt⟩ := hv
        exact Or.inr (Or.inl (Finset.mem_disjiUnion.mpr
          ⟨v, Finset.mem_univ v, Finset.mem_filter.mpr ⟨hb, hlt⟩⟩))
    · rintro (⟨hb, _⟩ | hV | hE)
      · exact hb
      · obtain ⟨v, _, hbv⟩ := Finset.mem_disjiUnion.mp hV
        exact (Finset.mem_filter.mp hbv).1
      · obtain ⟨e, _, hbe⟩ := Finset.mem_disjiUnion.mp hE
        exact (Finset.mem_filter.mp hbe).1
  have hdisj_VE : Disjoint BV BE := by
    rw [Finset.disjoint_left]; intro b hV hE
    obtain ⟨v, _, hbv⟩ := Finset.mem_disjiUnion.mp hV
    obtain ⟨e, _, hbe⟩ := Finset.mem_disjiUnion.mp hE
    simp only [badV, badE, Finset.mem_filter] at hbv hbe
    exact absurd (hbe.2.1 v) (not_le.mpr hbv.2)
  have hdisj_gVE : Disjoint good (BV ∪ BE) := by
    rw [Finset.disjoint_left]; intro b hg hVE
    simp only [good, Finset.mem_filter] at hg
    rcases Finset.mem_union.mp hVE with hV | hE
    · obtain ⟨v, _, hbv⟩ := Finset.mem_disjiUnion.mp hV
      exact absurd (hg.2.1 v) (not_le.mpr (Finset.mem_filter.mp hbv).2)
    · obtain ⟨e, he, hbe⟩ := Finset.mem_disjiUnion.mp hE
      exact absurd (hg.2.2 e (Finset.mem_powersetCard.mp he).2)
        (not_le.mpr (Finset.mem_filter.mp hbe).2.2)
  have hU_card : U.card = dimPoly n d := by
    rw [← card_simplexBaryIndex n d]
    exact (Fintype.card_ofFinset _ fun _ ↦ mem_simplexBaryIndexFinset_iff).symm
  have hBV_card : BV.card = (n + 1) * dimPoly n ((c : ℤ) - 1) := by
    refine (Finset.card_disjiUnion Finset.univ badV _).trans ?_
    rw [Finset.sum_congr rfl fun v _ ↦ card_cornerBad (by omega) v,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let e₀ : Finset (Fin (n + 1)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have he₀_card : e₀.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
  have hbadE_eq : ∀ e ∈ edges, (badE e).card = (badE e₀).card := fun e he ↦ by
    have hec : e.card = 2 := (Finset.mem_powersetCard.mp he).2
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq_of_card_eq (he₀_card.trans hec.symm)
    have herase_map : ∀ v : Fin (n + 1),
        (Finset.univ.erase v).map σ.toEmbedding = Finset.univ.erase (σ v) := fun v ↦ by
      ext x; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, Equiv.coe_toEmbedding]
      exact ⟨by rintro ⟨u, ⟨hu, _⟩, rfl⟩; exact ⟨σ.injective.ne hu, trivial⟩,
        fun ⟨hx, _⟩ ↦ ⟨σ.symm x, ⟨fun h ↦ hx (by rw [← h, σ.apply_symm_apply]), trivial⟩,
          σ.apply_symm_apply x⟩⟩
    have hcompl_map : (e₀ᶜ).map σ.toEmbedding = eᶜ := by
      ext x; simp only [Finset.mem_map, Finset.mem_compl, Equiv.coe_toEmbedding]
      refine ⟨?_, fun hx ↦ ⟨σ.symm x, fun hu ↦ hx ?_, σ.apply_symm_apply x⟩⟩
      · rintro ⟨u, hu, rfl⟩ hmem
        rw [← hσ, Finset.mem_map] at hmem
        obtain ⟨z, hz, hzx⟩ := hmem
        exact hu ((σ.injective hzx) ▸ hz)
      · rw [← hσ]; exact Finset.mem_map.mpr ⟨σ.symm x, hu, σ.apply_symm_apply x⟩
    refine Finset.card_bij (fun b _ ↦ b ∘ σ) (fun b hb ↦ ?_)
      (fun b₁ _ b₂ _ h ↦ funext fun x ↦ by simpa using congrFun h (σ.symm x))
      (fun b' hb' ↦ ⟨b' ∘ σ.symm, ?_, funext fun u ↦ by simp⟩)
    · simp only [badE, U, Finset.mem_filter, mem_simplexBaryIndexFinset_iff] at hb ⊢
      refine ⟨by rw [Function.comp_def, Equiv.sum_comp σ b]; exact hb.1, fun v ↦ ?_, ?_⟩
      · rw [show ∑ u ∈ Finset.univ.erase v, (b ∘ σ) u =
            ∑ x ∈ Finset.univ.erase (σ v), b x by rw [← herase_map v, Finset.sum_map]; rfl]
        exact hb.2.1 (σ v)
      · rw [show ∑ u ∈ e₀ᶜ, (b ∘ σ) u = ∑ x ∈ eᶜ, b x by rw [← hcompl_map, Finset.sum_map]; rfl]
        exact hb.2.2
    · simp only [badE, U, Finset.mem_filter, mem_simplexBaryIndexFinset_iff] at hb' ⊢
      refine ⟨by rw [Function.comp_def, Equiv.sum_comp σ.symm b']; exact hb'.1, fun v ↦ ?_, ?_⟩
      · have hm := herase_map (σ.symm v); rw [σ.apply_symm_apply] at hm
        rw [show ∑ x ∈ Finset.univ.erase v, (b' ∘ σ.symm) x =
            ∑ u ∈ Finset.univ.erase (σ.symm v), b' u by rw [← hm, Finset.sum_map]; simp]
        exact hb'.2.1 (σ.symm v)
      · rw [show ∑ x ∈ eᶜ, (b' ∘ σ.symm) x = ∑ u ∈ e₀ᶜ, b' u by
            rw [← hcompl_map, Finset.sum_map]; simp]
        exact hb'.2.2
  have hBE_card : BE.card = (n + 1).choose 2 *
      ∑ j' ∈ Finset.range w, dimPoly (n - 2) j' * Int.toNat ((d : ℤ) - 2 * c + 1 + j') := by
    refine (Finset.card_disjiUnion edges badE _).trans ?_
    rw [Finset.sum_congr rfl hbadE_eq, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    exact card_edgeBad_zero_one hn hcd hcw
  have hcard := congrArg Finset.card hpart
  rw [hU_card, Finset.card_union_of_disjoint hdisj_gVE,
    Finset.card_union_of_disjoint hdisj_VE, hBV_card, hBE_card] at hcard
  rw [card_simplexJetIdx]
  change good.card + _ = _
  omega

/-! ### 2. Sub-Simplex Barycentric Index Lifting and Facet-Restriction Helpers -/

/-- Congruence of `liftFaceWeights` along equality of support faces `F₁ = F₂`. -/
theorem liftFaceWeights_congr_set {n m' : ℕ} {F₁ F₂ : Finset (Fin (n + 1))}
    (h : F₁ = F₂) (h₁ : F₁.card = m' + 1) (h₂ : F₂.card = m' + 1)
    (w_fn : (Fin (m' + 1) → ℕ) → Fin (m' + 1) → ℝ) (b : Fin (n + 1) → ℕ) :
    liftFaceWeights F₁ h₁ w_fn b = liftFaceWeights F₂ h₂ w_fn b := by
  subst h; rfl

/-- Lift a sub-simplex multi-index `a : Fin (m' + 1) → ℕ` shifted by `s` onto `F` (`0` off `F`). -/
@[nolint defsWithUnderscore]
noncomputable def liftBaryIdx {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    (s : ℕ) (a : Fin (m' + 1) → ℕ) : Fin (n + 1) → ℕ :=
  fun v ↦ if hv : v ∈ F then a ((F.orderIsoOfFin hF).symm ⟨v, hv⟩) + s else 0

theorem liftBaryIdx_def {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    (s : ℕ) (a : Fin (m' + 1) → ℕ) (v : Fin (n + 1)) :
    liftBaryIdx F hF s a v =
      if hv : v ∈ F then a ((F.orderIsoOfFin hF).symm ⟨v, hv⟩) + s else 0 := by rfl

theorem liftBaryIdx_of_mem {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    (s : ℕ) (a : Fin (m' + 1) → ℕ) {v : Fin (n + 1)} (hv : v ∈ F) :
    liftBaryIdx F hF s a v = a ((F.orderIsoOfFin hF).symm ⟨v, hv⟩) + s :=
  dite_eq_left hv

@[simp]
theorem liftBaryIdx_of_notMem {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    (s : ℕ) (a : Fin (m' + 1) → ℕ) {v : Fin (n + 1)} (hv : v ∉ F) :
    liftBaryIdx F hF s a v = 0 :=
  dite_eq_right hv

@[simp]
theorem liftBaryIdx_orderEmbOfFin {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    (s : ℕ) (a : Fin (m' + 1) → ℕ) (j : Fin (m' + 1)) :
    liftBaryIdx F hF s a (F.orderEmbOfFin hF j) = a j + s := by
  have hj : F.orderEmbOfFin hF j ∈ F := Finset.orderEmbOfFin_mem F hF j
  dsimp only [liftBaryIdx]
  rw [dite_eq_left hj]
  have hiso : (F.orderIsoOfFin hF).symm ⟨F.orderEmbOfFin hF j, hj⟩ = j :=
    (F.orderIsoOfFin hF).symm_apply_apply j
  rw [hiso]

/-- Support of `liftBaryIdx F hF s a` equals `F` whenever `1 ≤ s`. -/
theorem barySupport_liftBaryIdx {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    {s : ℕ} (hs : 1 ≤ s) (a : Fin (m' + 1) → ℕ) :
    barySupport (liftBaryIdx F hF s a) = F := by
  ext v; rw [mem_barySupport_iff]
  by_cases hv : v ∈ F
  · simp only [liftBaryIdx, hv, ↓reduceDIte, iff_true]; omega
  · simp [hv]

/-- Total sum of `liftBaryIdx F hF s a`. -/
theorem sum_liftBaryIdx {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    (s : ℕ) (a : Fin (m' + 1) → ℕ) :
    ∑ v : Fin (n + 1), liftBaryIdx F hF s a v = (∑ j : Fin (m' + 1), a j) + (m' + 1) * s := by
  calc ∑ v : Fin (n + 1), liftBaryIdx F hF s a v
      = ∑ v ∈ F, liftBaryIdx F hF s a v :=
          (Finset.sum_subset (Finset.subset_univ F) fun v _ hv ↦ by simp [hv]).symm
    _ = ∑ j : Fin (m' + 1), liftBaryIdx F hF s a (F.orderEmbOfFin hF j) :=
          (Finset.sum_bij (fun j _ ↦ F.orderEmbOfFin hF j)
            (fun j _ ↦ Finset.orderEmbOfFin_mem F hF j)
            (fun _ _ _ _ h ↦ (F.orderEmbOfFin hF).injective h)
            (fun v hv ↦ ⟨(F.orderIsoOfFin hF).symm ⟨v, hv⟩, Finset.mem_univ _,
              congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply _)⟩)
            (fun _ _ ↦ rfl)).symm
    _ = ∑ j : Fin (m' + 1), (a j + s) := Finset.sum_congr rfl fun j _ ↦ by simp
    _ = (∑ j : Fin (m' + 1), a j) + (m' + 1) * s := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]

/-- Punctured sum `∑ v ∈ univ.erase z, liftBaryIdx F hF s a v` for `z ∈ F`. -/
theorem sum_erase_liftBaryIdx_of_mem {n m' : ℕ} (F : Finset (Fin (n + 1))) (hF : F.card = m' + 1)
    (s : ℕ) (a : Fin (m' + 1) → ℕ) {z : Fin (n + 1)} (hz : z ∈ F) :
    ∑ v ∈ Finset.univ.erase z, liftBaryIdx F hF s a v =
      (∑ k ∈ Finset.univ.erase ((F.orderIsoOfFin hF).symm ⟨z, hz⟩), a k) + m' * s := by
  let j := (F.orderIsoOfFin hF).symm ⟨z, hz⟩
  have hzj : F.orderEmbOfFin hF j = z :=
    congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply ⟨z, hz⟩)
  calc ∑ v ∈ Finset.univ.erase z, liftBaryIdx F hF s a v
      = ∑ v ∈ F.erase z, liftBaryIdx F hF s a v := by
          symm; refine Finset.sum_subset
            (Finset.erase_subset_erase z (Finset.subset_univ F)) fun v hv hnot ↦ ?_
          have hvz : v ≠ z := (Finset.mem_erase.mp hv).1
          have hvF : v ∉ F := fun hF' ↦ hnot (Finset.mem_erase.mpr ⟨hvz, hF'⟩)
          simp [hvF]
    _ = ∑ k ∈ Finset.univ.erase j, liftBaryIdx F hF s a (F.orderEmbOfFin hF k) :=
          (Finset.sum_bij (fun k _ ↦ F.orderEmbOfFin hF k)
            (fun k hk ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hk).1
                ((F.orderEmbOfFin hF).injective (h.trans hzj.symm)),
                Finset.orderEmbOfFin_mem F hF k⟩)
            (fun _ _ _ _ h ↦ (F.orderEmbOfFin hF).injective h)
            (fun v hv ↦ ⟨(F.orderIsoOfFin hF).symm ⟨v, (Finset.mem_erase.mp hv).2⟩,
              Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hv).1 <| by
                have := congrArg (fun t ↦ (F.orderIsoOfFin hF t).1) h
                simpa [j] using this, Finset.mem_univ _⟩,
              congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply _)⟩)
            (fun _ _ ↦ rfl)).symm
    _ = ∑ k ∈ Finset.univ.erase j, (a k + s) := Finset.sum_congr rfl fun k _ ↦ by simp
    _ = (∑ k ∈ Finset.univ.erase j, a k) + m' * s := by
          rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul]

/-- Any `baryPoint (stdSimplex n) w` with `∑ w = 1` supported on `F` (`F.card = m' + 1`) lies in
the image of `simplexParamMap ((stdSimplex n).face hF)`. -/
theorem baryPoint_stdSimplex_eq_simplexParamMap_of_support {n m' : ℕ}
    {F : Finset (Fin (n + 1))} (hF : F.card = m' + 1)
    {w : Fin (n + 1) → ℝ} (hw_sum : ∑ v : Fin (n + 1), w v = 1)
    (hw_supp : ∀ v ∉ F, w v = 0) :
    baryPoint (stdSimplex n) w =
      simplexParamMap ((stdSimplex n).face hF)
        (baryPoint (stdSimplex m') (fun j ↦ w (F.orderEmbOfFin hF j))) := by
  let u : Fin (m' + 1) → ℝ := fun j ↦ w (F.orderEmbOfFin hF j)
  have hu_sum : ∑ j : Fin (m' + 1), u j = 1 := by
    calc ∑ j : Fin (m' + 1), w (F.orderEmbOfFin hF j)
        = ∑ v ∈ F, w v :=
          Finset.sum_bij (fun j _ ↦ F.orderEmbOfFin hF j)
            (fun j _ ↦ Finset.orderEmbOfFin_mem F hF j)
            (fun _ _ _ _ h ↦ (F.orderEmbOfFin hF).injective h)
            (fun v hv ↦ ⟨(F.orderIsoOfFin hF).symm ⟨v, hv⟩, Finset.mem_univ _,
              congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply ⟨v, hv⟩)⟩)
            (fun _ _ ↦ rfl)
      _ = ∑ v : Fin (n + 1), w v :=
          Finset.sum_subset (Finset.subset_univ F) fun v _ hv ↦ hw_supp v hv
      _ = 1 := hw_sum
  rw [simplexParamMap_baryPoint _ hu_sum, baryPoint_face_eq (stdSimplex n) hF hu_sum]
  congr 1; ext v
  by_cases hv : v ∈ F
  · simp only [hv, ↓reduceDIte, u]
    exact (congrArg w (congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply ⟨v, hv⟩))).symm
  · simp [hv, hw_supp v hv]

/-- Vanishing of `f ∘ simplexParamMap ((stdSimplex n).face hF)` on `{i}ᶜ` implies vanishing of `f`
on `((stdSimplex n).faceOpposite i).closedInterior`. -/
theorem eq_zero_on_faceOpposite_of_comp_simplexParamMap {n m' : ℕ} [NeZero n]
    (i : Fin (n + 1)) (hF : ({i}ᶜ : Finset (Fin (n + 1))).card = m' + 1)
    {f : (Fin n → ℝ) → ℝ}
    (hf0 : ∀ y : Fin m' → ℝ, f (simplexParamMap ((stdSimplex n).face hF) y) = 0) :
    ∀ x ∈ ((stdSimplex n).faceOpposite i).closedInterior, f x = 0 := by
  intro x hx
  let w : Fin (n + 1) → ℝ := fun v ↦ baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) v x
  have hw_sum : ∑ v : Fin (n + 1), w v = 1 := sum_baryCoord (stdSimplex n) _ x
  have hw_supp : ∀ v ∉ ({i}ᶜ : Finset (Fin (n + 1))), w v = 0 := fun v hv ↦ by
    obtain rfl : v = i := by simpa using hv
    exact baryCoord_eq_zero_of_mem_faceOpposite (stdSimplex n) (Module.finrank_fin_fun ℝ) v hx
  have hx_eq : x = baryPoint (stdSimplex n) w := by
    rw [baryPoint_def]
    exact (affineCombination_baryCoord_eq_self (stdSimplex n) (Module.finrank_fin_fun ℝ) x).symm
  rw [hx_eq, baryPoint_stdSimplex_eq_simplexParamMap_of_support hF hw_sum hw_supp]
  exact hf0 _

/-- Upgrading `f ∈ ker (simplexJetLM n hn d c 0)` (`2 * c ≤ d + 1`) to
`ker (simplexJetLM n hn d c 1)` once `f` vanishes at all lifted 1D interior edge points. -/
theorem mem_ker_simplexJetLM_one_of_edge_points {n : ℕ} (hn : 2 ≤ n) {d c : ℕ}
    (hcd : 2 * c ≤ d + 1) {f : Module.polyFunSubmodule (Fin n → ℝ) d}
    (hf : f ∈ LinearMap.ker (simplexJetLM n hn d c 0))
    (hedge : 2 * c ≤ d → ∀ (e : SimplexEdge n) (a : Fin 2 → ℕ), a 0 + a 1 = d - 2 * c →
      f.1 (baryPoint ((stdSimplex n).face e.2) (edgeWeights1D (d - 2 * c) a)) = 0) :
    f ∈ LinearMap.ker (simplexJetLM n hn d c 1) := by
  have hker := (mem_ker_simplexJetLM_iff hn).mp hf
  have hline : ∀ (e : SimplexEdge n) (s : ℝ),
      f.1 ((1 - s) • stdSimplexPts n e.endpoints.1 + s • stdSimplexPts n e.endpoints.2) = 0 := by
    intro e
    let u := e.endpoints.1
    let v := e.endpoints.2
    by_cases h2c : 2 * c ≤ d
    · let M : ℕ := d - 2 * c + 1
      refine polyFunSubmodule_segment_eq_zero_of_interior f.2
        (stdSimplexPts n u) (stdSimplexPts n v) c c M (by omega)
        (fun j hj ↦ by
          simpa [stdSimplex_points] using
            (vanishesAtVertices_iff.mp hker.1) u (List.replicate j _) (by simp [hj]))
        (fun j hj ↦ by
          simpa [stdSimplex_points] using
            (vanishesAtVertices_iff.mp hker.1) v (List.replicate j _) (by simp [hj]))
        (fun r ↦ ?_)
      let a : Fin 2 → ℕ := ![d - 2 * c - r.1, r.1]
      have ha_sum : a 0 + a 1 = d - 2 * c := by dsimp [a]; have := r.isLt; omega
      have ha_fin : ∑ j : Fin 2, a j = d - 2 * c := by rw [Fin.sum_univ_two]; exact ha_sum
      have hw_sum := sum_edgeWeights1D ha_fin
      have hw1 : edgeWeights1D (d - 2 * c) a 1 = ((r : ℝ) + 1) / ((M : ℝ) + 1) := by
        rw [edgeWeights1D_def]; dsimp [a, M]; congr 1; push_cast; ring
      have hw0 : edgeWeights1D (d - 2 * c) a 0 = 1 - ((r : ℝ) + 1) / ((M : ℝ) + 1) := by
        rw [Fin.sum_univ_two, hw1] at hw_sum; linarith
      have hpt : baryPoint ((stdSimplex n).face e.2) (edgeWeights1D (d - 2 * c) a) =
          (1 - ((r : ℝ) + 1) / ((M : ℝ) + 1)) • stdSimplexPts n u +
            (((r : ℝ) + 1) / ((M : ℝ) + 1)) • stdSimplexPts n v := by
        rw [baryPoint_eq_sum_smul _ _ hw_sum, Fin.sum_univ_two, hw0, hw1,
          Affine.Simplex.face_points, Affine.Simplex.face_points, stdSimplex_points,
          ← SimplexEdge.endpoints_fst, ← SimplexEdge.endpoints_snd]
      rw [← hpt]; exact hedge h2c e a ha_sum
    · exact polyFunSubmodule_segment_eq_zero_of_interior f.2
        (stdSimplexPts n u) (stdSimplexPts n v) c c 0 (by omega)
        (fun j hj ↦ by
          simpa [stdSimplex_points] using
            (vanishesAtVertices_iff.mp hker.1) u (List.replicate j _) (by simp [hj]))
        (fun j hj ↦ by
          simpa [stdSimplex_points] using
            (vanishesAtVertices_iff.mp hker.1) v (List.replicate j _) (by simp [hj]))
        (fun r ↦ Fin.elim0 r)
  rw [mem_ker_simplexJetLM_iff hn]
  refine ⟨hker.1, fun e j' r ws hwslen _ ↦ ?_⟩
  have hnil : ws = [] := List.eq_nil_of_length_eq_zero (hwslen.trans (Nat.lt_one_iff.mp j'.isLt))
  rw [hnil, TauCeti.iteratedFDerivAlong_nil, edgeNodePoint_def]
  exact hline e _

/-! ### 3. Truncated 3D Simplicial Lattice and Combinatorial Partition -/

/-- Finset of vertex- and edge-wedge-truncated 3D barycentric indices of degree `d` with corner
order `c` and edge-normal order `w`. -/
@[nolint defsWithUnderscore]
def truncFinset3D (d c w : ℕ) : Finset (Fin 4 → ℕ) :=
  (simplexBaryIndexFinset 3 d).filter fun b ↦
    (∀ v : Fin 4, c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
    (∀ e : Finset (Fin 4), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u)

/-- Membership characterization for `truncFinset3D d c w`. -/
theorem mem_truncFinset3D_iff {d c w : ℕ} {b : Fin 4 → ℕ} :
    b ∈ truncFinset3D d c w ↔
      ∑ u : Fin 4, b u = d ∧
      (∀ v : Fin 4, c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
      (∀ e : Finset (Fin 4), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u) := by
  simp [truncFinset3D, mem_simplexBaryIndexFinset_iff]

/-- Carrier type of vertex- and edge-wedge-truncated 3D barycentric indices. -/
@[nolint defsWithUnderscore]
abbrev TruncSet3D (d c w : ℕ) : Type :=
  {b : Fin 4 → ℕ // ∑ u : Fin 4, b u = d ∧
    (∀ v : Fin 4, c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
    (∀ e : Finset (Fin 4), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u)}

/-- Canonical `Fintype` instance on `TruncSet3D d c w` backed by `truncFinset3D d c w`. -/
@[nolint defsWithUnderscore]
instance instFintypeTruncSet3D (d c w : ℕ) : Fintype (TruncSet3D d c w) :=
  Fintype.ofFinset
    (p := {b : Fin 4 → ℕ | ∑ u : Fin 4, b u = d ∧
      (∀ v : Fin 4, c ≤ ∑ u ∈ Finset.univ.erase v, b u) ∧
      (∀ e : Finset (Fin 4), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b u)})
    (truncFinset3D d c w) fun _ ↦ mem_truncFinset3D_iff

/-- Exact combinatorial identity `|TruncSet3D d c w| + |SimplexJetIdx 3 d c w| = dimPoly 3 d`
whenever `2 * c ≤ d + 1` and `2 * w ≤ c + 1`. -/
theorem card_truncSet3D_add_jetIdx {d c w : ℕ} (hcd : 2 * c ≤ d + 1) (hcw : 2 * w ≤ c + 1) :
    Fintype.card (TruncSet3D d c w) + Fintype.card (SimplexJetIdx 3 d c w) = dimPoly 3 d := by
  have hcard : Fintype.card (TruncSet3D d c w) = (truncFinset3D d c w).card :=
    Fintype.card_ofFinset (truncFinset3D d c w) fun _ ↦ mem_truncFinset3D_iff
  rw [hcard]
  exact card_truncFinset_add_jetIdx (by decide) hcd hcw

/-! ### 4. Recursive $S_4$-Equivariant Interior 3D Weights and Kernel Unisolvency -/

private lemma supp_ge_two_of_mem_trunc3D {d c w : ℕ} (hc0 : c ≠ 0) (b : TruncSet3D d c w) :
    2 ≤ (barySupport b.1).card := by
  by_contra hlt
  rcases Nat.eq_zero_or_pos (barySupport b.1).card with h0 | _
  · have hall0 : ∀ u : Fin 4, b.1 u = 0 := fun u ↦ by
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

private lemma supp_card_two_props_3D {d c w : ℕ} (b : TruncSet3D d c w)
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
      _ = ∑ x : Fin 4, b.1 x :=
          Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ hb0 x hx
      _ = d := b.2.1
  have hge : ∀ z ∈ barySupport b.1, c ≤ b.1 z := fun z hz ↦ by
    rw [heq] at hz
    rcases Finset.mem_insert.mp hz with rfl | hzv
    · have hcv := b.2.2.1 v
      have hsub : ∑ x ∈ Finset.univ.erase v, b.1 x = b.1 z := by
        calc ∑ x ∈ Finset.univ.erase v, b.1 x = ∑ x ∈ ({z} : Finset (Fin 4)), b.1 x := by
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
        calc ∑ x ∈ Finset.univ.erase u, b.1 x = ∑ x ∈ ({v} : Finset (Fin 4)), b.1 x := by
              symm; refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
              · rw [Finset.mem_singleton.mp hx]
                exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
              · exact hb0 x (by simp [heq, Finset.mem_singleton.not.mp hnot,
                  (Finset.mem_erase.mp hx).1])
          _ = b.1 v := Finset.sum_singleton b.1 v
      rwa [hsub] at hcu
  exact ⟨hw0, hge, by
    have := hge u (by simp [heq]); have := hge v (by simp [heq]); omega⟩

private lemma supp_card_three_props_3D {d c w : ℕ} (hcd : 2 * c ≤ d + 1)
    (b : TruncSet3D d c w) (h3 : (barySupport b.1).card = 3) :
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
      calc ∑ z ∈ eᶜ, b.1 z = ∑ z ∈ ({u} : Finset (Fin 4)), b.1 z := by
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
      _ = ∑ u : Fin 4, b.1 u :=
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

private lemma supp_card_four_props_3D {d c w : ℕ} (hc0 : c ≠ 0) (hcw : 2 * w ≤ c + 1)
    (hcd : 2 * c ≤ d + 1) (b : TruncSet3D d c w)
    (hnot2 : (barySupport b.1).card ≠ 2) (hnot3 : (barySupport b.1).card ≠ 3) :
    4 ≤ d ∧ w - 2 ≤ c - 3 ∧ 2 * (w - 2) ≤ (c - 3) + 1 ∧ 2 * (c - 3) ≤ (d - 4) + 1 ∧
      (∑ u : Fin 4, (b.1 u - 1) = d - 4 ∧
        (∀ v : Fin 4, c - 3 ≤ ∑ u ∈ Finset.univ.erase v, (b.1 u - 1)) ∧
        (∀ e : Finset (Fin 4), e.card = 2 → w - 2 ≤ ∑ u ∈ eᶜ, (b.1 u - 1))) := by
  have hge2 := supp_ge_two_of_mem_trunc3D hc0 b
  have hle4 : (barySupport b.1).card ≤ 4 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  have hall_pos : ∀ i : Fin 4, 1 ≤ b.1 i := fun i ↦ by
    have hmem : i ∈ barySupport b.1 := by
      have : barySupport b.1 = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp; omega)
      rw [this]; exact Finset.mem_univ i
    exact Nat.pos_of_ne_zero (mem_barySupport_iff.mp hmem)
  have hd4 : 4 ≤ d := by
    have := hall_pos 0; have := hall_pos 1; have := hall_pos 2; have := hall_pos 3
    have hs := b.2.1; rw [Fin.sum_univ_four] at hs; omega
  refine ⟨hd4, by omega, by omega, by omega, ?_, fun v ↦ ?_, fun e he ↦ ?_⟩
  · have := hall_pos 0; have := hall_pos 1; have := hall_pos 2; have := hall_pos 3
    have hs := b.2.1; rw [Fin.sum_univ_four] at hs ⊢; omega
  · have hcv := b.2.2.1 v
    have hconst : ∑ _u ∈ Finset.univ.erase v, (1 : ℕ) = 3 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]; decide
    have hadd : (∑ u ∈ Finset.univ.erase v, (b.1 u - 1)) + 3 =
        ∑ u ∈ Finset.univ.erase v, b.1 u := by
      calc (∑ u ∈ Finset.univ.erase v, (b.1 u - 1)) + 3
          = (∑ u ∈ Finset.univ.erase v, (b.1 u - 1)) + ∑ _u ∈ Finset.univ.erase v, 1 := by
              rw [hconst]
        _ = _ := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hall_pos u)
    omega
  · have hew := b.2.2.2 e he
    have hconst : ∑ _u ∈ eᶜ, (1 : ℕ) = 2 := by
      rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, he, smul_eq_mul, mul_one]
    have hadd : (∑ u ∈ eᶜ, (b.1 u - 1)) + 2 = ∑ u ∈ eᶜ, b.1 u := by
      calc (∑ u ∈ eᶜ, (b.1 u - 1)) + 2
          = (∑ u ∈ eᶜ, (b.1 u - 1)) + ∑ _u ∈ eᶜ, 1 := by rw [hconst]
        _ = _ := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hall_pos u)
    omega

private abbrev Trunc3DRes (d c w : ℕ) : Type :=
  {wt : (Fin 4 → ℕ) → Fin 4 → ℝ //
    (∀ (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → ℕ) (i : Fin 4), wt (b ∘ σ) i = wt b (σ i)) ∧
    (w ≤ c → 2 * w ≤ c + 1 → 2 * c ≤ d + 1 →
      (∀ b : TruncSet3D d c w, (∀ i : Fin 4, 0 < wt b.1 i) ∧ ∑ i : Fin 4, wt b.1 i = 1) ∧
      (LinearMap.ker (simplexJetLM 3 (by decide) d c w)).IsUnisolvent
        (fun b : TruncSet3D d c w ↦
          (LinearMap.proj (baryPoint (stdSimplex 3) (wt b.1))) ∘ₗ
            (Module.polyFunSubmodule (Fin 3 → ℝ) d).subtype))}

private noncomputable def trunc3DCore : (d : ℕ) → (c : ℕ) → (w : ℕ) → Trunc3DRes d c w :=
  WellFounded.fix Nat.lt_wfRel.wf fun d ih c w ↦
    let prev : (Fin 4 → ℕ) → Fin 4 → ℝ :=
      if hd4 : 4 ≤ d then (ih (d - 4) (Nat.sub_lt (by omega) (by decide)) (c - 3) (w - 2)).1
      else fun _ _ ↦ (1 : ℝ) / 4
    let m₀ : ℕ := max 1 w
    let wZero : (Fin 4 → ℕ) → Fin 4 → ℝ := fun b ↦
      if c = 0 then principalBaryWeights 3 d b
      else if h2 : (barySupport b).card = 2 then
        liftFaceWeights (barySupport b) h2
          (fun a ↦ edgeWeights1D (d - 2 * c) (fun j ↦ a j - c)) b
      else if h3 : (barySupport b).card = 3 then
        liftFaceWeights (barySupport b) h3
          (fun a ↦ truncWeights2D (d - 3 * m₀) (c - 2 * m₀) (fun j ↦ a j - m₀)) b
      else if 4 ≤ d then prev (fun i ↦ b i - 1)
      else fun _ ↦ (1 : ℝ) / 4
    let wParam : ℝ → (Fin 4 → ℕ) → Fin 4 → ℝ := fun t b i ↦
      (1 - t) * wZero b i + t * ((1 : ℝ) / 4)
    have hwZero_perm : ∀ (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → ℕ) (i : Fin 4),
        wZero (b ∘ σ) i = wZero b (σ i) := fun σ b i ↦ by
      dsimp only [wZero]
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte]; exact principalBaryWeights_perm 3 d σ b i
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
            by_cases hd4 : 4 ≤ d
            · simp only [hd4, ↓reduceIte]
              dsimp only [prev]; rw [dite_eq_left hd4]
              exact (ih (d - 4) (Nat.sub_lt (by omega) (by decide)) (c - 3) (w - 2)).2.1
                σ (fun j ↦ b j - 1) i
            · simp only [hd4, ↓reduceIte]
    have hwParam_perm : ∀ (t : ℝ) (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → ℕ) (i : Fin 4),
        wParam t (b ∘ σ) i = wParam t b (σ i) := fun t σ b i ↦ by
      dsimp only [wParam]; rw [hwZero_perm σ b i]
    if hcond : w ≤ c ∧ 2 * w ≤ c + 1 ∧ 2 * c ≤ d + 1 then
      let hwc := hcond.1
      let hcw := hcond.2.1
      let hcd := hcond.2.2
      let K := LinearMap.ker (simplexJetLM 3 (by decide) d c w)
      let Psub : Submodule ℝ ((Fin 3 → ℝ) → ℝ) :=
        K.map (Module.polyFunSubmodule (Fin 3 → ℝ) d).subtype
      have hPsub_le : Psub ≤ Module.polyFunSubmodule (Fin 3 → ℝ) d := by
        rintro _ ⟨f, _, rfl⟩; exact f.2
      have hwZero_props : ∀ b : TruncSet3D d c w,
          (∀ i : Fin 4, 0 ≤ wZero b.1 i) ∧ ∑ i : Fin 4, wZero b.1 i = 1 := fun b ↦ by
        dsimp only [wZero]
        split_ifs with hc0 h2 h3 hd4
        · exact ⟨principalBaryWeights_nonneg 3 d b.1, sum_principalBaryWeights b.2.1⟩
        · obtain ⟨_, hge_c, _⟩ := supp_card_two_props_3D b h2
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
                _ = ∑ v : Fin 4, b.1 v :=
                    Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ hb0 x hx
                _ = d := b.2.1
            rw [Fin.sum_univ_two] at hs ⊢; omega
          exact ⟨liftFaceWeights_nonneg h2 _ _ (fun _ ↦ (edgeWeights1D_pos _ _ _).le),
            sum_liftFaceWeights_of_eq_one h2 _ _ (sum_edgeWeights1D ha_sum)⟩
        · obtain ⟨_, h2', ha_mem⟩ := supp_card_three_props_3D hcd b h3
          let aT : TruncSet2D (d - 3 * m₀) (c - 2 * m₀) :=
            ⟨fun j ↦ b.1 ((barySupport b.1).orderEmbOfFin h3 j) - m₀, ha_mem⟩
          exact ⟨liftFaceWeights_nonneg h3 _ _ (fun j ↦ (truncWeights2D_pos h2' aT j).le),
            sum_liftFaceWeights_of_eq_one h3 _ _ (sum_truncWeights2D h2' aT)⟩
        · obtain ⟨_, hwc', hcw', hcd', hb'⟩ := supp_card_four_props_3D hc0 hcw hcd b h2 h3
          let b' : TruncSet3D (d - 4) (c - 3) (w - 2) := ⟨fun i ↦ b.1 i - 1, hb'⟩
          dsimp only [prev]; rw [dite_eq_left hd4]
          have hp := ((ih (d - 4) (Nat.sub_lt (by omega) (by decide)) (c - 3) (w - 2)).2.2
            hwc' hcw' hcd').1 b'
          exact ⟨fun i ↦ (hp.1 i).le, hp.2⟩
        · exfalso; exact hd4 (supp_card_four_props_3D hc0 hcw hcd b h2 h3).1
      -- Injectivity at `t = 0`:
      have hinj0 : ∀ f : Module.polyFunSubmodule (Fin 3 → ℝ) d,
          f ∈ K → (∀ b : TruncSet3D d c w,
            f.1 (baryPoint (stdSimplex 3) (wZero b.1)) = 0) → f = 0 := by
        intro f hf heval
        by_cases hc0 : c = 0
        · have hw0 : w = 0 := by omega
          subst hc0; subst hw0
          ext x; change f.1 x = 0
          have h0 := eq_zero_of_principalBaryWeights_eq_zero f.2 fun b hb ↦ by
            let bT : TruncSet3D d 0 0 := ⟨b, hb, fun _ ↦ Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩
            have hw_eq : wZero bT.1 = principalBaryWeights 3 d b := by simp [wZero, bT]
            rw [← hw_eq]; exact heval bT
          exact congrFun h0 x
        · have hm₀_le_c : m₀ ≤ c := max_le (Nat.pos_of_ne_zero hc0) hwc
          have h2m₀_c : 2 * m₀ ≤ c + 1 := by dsimp [m₀]; omega
          have hf_m₀ : f ∈ LinearMap.ker (simplexJetLM 3 (by decide) d c m₀) := by
            rcases Nat.eq_zero_or_pos w with rfl | hw_pos
            · refine mem_ker_simplexJetLM_one_of_edge_points (by decide) hcd hf
                fun h2c e a ha_sum ↦ ?_
              let b_fn := liftBaryIdx e.1 e.2 c a
              have hb_supp : barySupport b_fn = e.1 :=
                barySupport_liftBaryIdx e.1 e.2 (Nat.pos_of_ne_zero hc0) a
              have hb_tot : ∑ v : Fin 4, b_fn v = d := by
                rw [sum_liftBaryIdx, Fin.sum_univ_two]; omega
              have hb_v : ∀ z : Fin 4, c ≤ ∑ v ∈ Finset.univ.erase z, b_fn v := fun z ↦ by
                by_cases hz : z ∈ e.1
                · rw [sum_erase_liftBaryIdx_of_mem e.1 e.2 c a hz]; omega
                · have hadd : b_fn z + ∑ v ∈ Finset.univ.erase z, b_fn v = d :=
                    (Finset.add_sum_erase Finset.univ b_fn (Finset.mem_univ z)).trans hb_tot
                  have hbz : b_fn z = 0 := liftBaryIdx_of_notMem e.1 e.2 c a hz
                  omega
              let bT : TruncSet3D d c 0 := ⟨b_fn, hb_tot, hb_v, fun _ _ ↦ Nat.zero_le _⟩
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
              have hpt := baryPoint_face_eq_liftFaceWeights (stdSimplex 3) e.2 w_fn bT.1
                (hfn_eq.symm ▸ sum_edgeWeights1D ha_fin)
              rw [← hfn_eq, hpt, ← hw_bT]; exact heval bT
            · rw [show m₀ = w from max_eq_right hw_pos]; exact hf
          -- Every 2-face `F = {i}ᶜ` vanishes:
          have hface_van : ∀ i : Fin 4,
              ∀ x ∈ ((stdSimplex 3).faceOpposite i).closedInterior, f.1 x = 0 := by
            intro i
            let F : Finset (Fin 4) := {i}ᶜ
            have hF : F.card = 3 := by
              rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
            let f_F : Module.polyFunSubmodule (Fin 2 → ℝ) d :=
              ⟨fun y ↦ f.1 (simplexParamMap ((stdSimplex 3).face hF) y),
                comp_simplexParamMap_mem_polyFunSubmodule ((stdSimplex 3).face hF) f.2⟩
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
                have hb_tot : ∑ v : Fin 4, b_fn v = d := by
                  rw [sum_liftBaryIdx, a.2.1]; omega
                have hb_v : ∀ z : Fin 4, c ≤ ∑ v ∈ Finset.univ.erase z, b_fn v := fun z ↦ by
                  by_cases hz : z ∈ F
                  · rw [sum_erase_liftBaryIdx_of_mem F hF m₀ a.1 hz]
                    exact Nat.le_add_of_sub_le (a.2.2 ((F.orderIsoOfFin hF).symm ⟨z, hz⟩))
                  · have hadd : b_fn z + ∑ v ∈ Finset.univ.erase z, b_fn v = d :=
                      (Finset.add_sum_erase Finset.univ b_fn (Finset.mem_univ z)).trans hb_tot
                    have hbz : b_fn z = 0 := liftBaryIdx_of_notMem F hF m₀ a.1 hz
                    omega
                have hb_e : ∀ e : Finset (Fin 4), e.card = 2 → w ≤ ∑ v ∈ eᶜ, b_fn v :=
                  fun e he ↦ by
                    have hne : (F \ e).Nonempty := by
                      rw [Finset.nonempty_iff_ne_empty]; intro hem
                      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)
                      omega
                    obtain ⟨u, hu⟩ := hne
                    rw [Finset.mem_sdiff] at hu
                    have hbu : w ≤ b_fn u := by
                      dsimp only [b_fn, liftBaryIdx]; rw [dite_eq_left hu.1]
                      have : w ≤ m₀ := le_max_right 1 w; omega
                    exact hbu.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                      (Finset.mem_compl.mpr hu.2))
                let bT : TruncSet3D d c w := ⟨b_fn, hb_tot, hb_v, hb_e⟩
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
                have hpt1 := simplexParamMap_baryPoint ((stdSimplex 3).face hF) hu_sum
                have hpt2 := baryPoint_face_eq_liftFaceWeights (stdSimplex 3) hF w_fn bT.1
                  (hfn_eq.symm ▸ hu_sum)
                change f.1 (simplexParamMap ((stdSimplex 3).face hF)
                  (baryPoint (stdSimplex 2) (truncWeights2D (d - 3 * m₀) (c - 2 * m₀) a.1))) = 0
                rw [hpt1, ← hfn_eq, hpt2, ← hw_bT]; exact heval bT
              · have hbot := ker_simplexJetLM_two_eq_bot_of_lt hm₀_le_c hcd (by omega)
                rw [hbot] at hf_F_ker; exact hf_F_ker
            exact eq_zero_on_faceOpposite_of_comp_simplexParamMap i hF
              (fun y ↦ congrFun (congrArg Subtype.val hf_F0) y)
          -- Bubble factorization on `stdSimplex 3`:
          have hv_trans : ∀ i : Fin 4,
              (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) i).linear
                (stdSimplexPts 3 i - stdSimplexPts 3 (i + 1)) ≠ 0 := fun i ↦ by
            have h := (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) i).linear_apply_vsub
              (stdSimplexPts 3 i) (stdSimplexPts 3 (i + 1))
            rw [vsub_eq_sub] at h; rw [h, ← stdSimplex_points 3]
            have hne : i ≠ i + 1 := by fin_cases i <;> decide
            simp [vsub_eq_sub, hne]
          obtain ⟨⟨g, hg_mem, hfg⟩, hlt4⟩ := exists_polyFunSubmodule_bubble_mul_of_faceOpposite
            (r := 1) (stdSimplex 3) (Module.finrank_fin_fun ℝ) f.2
            (fun i ↦ stdSimplexPts 3 i - stdSimplexPts 3 (i + 1)) hv_trans
            (fun i j hj x hx ↦ by
              obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
              simpa using hface_van i x hx)
          by_cases hd4 : 4 ≤ d
          · have hwc' : w - 2 ≤ c - 3 := by omega
            have hcw' : 2 * (w - 2) ≤ (c - 3) + 1 := by omega
            have hcd' : 2 * (c - 3) ≤ (d - 4) + 1 := by omega
            have hg_ker : (⟨g, hg_mem⟩ : Module.polyFunSubmodule (Fin 3 → ℝ) (d - 4)) ∈
                LinearMap.ker (simplexJetLM 3 (by decide) (d - 4) (c - 3) (w - 2)) :=
              bubble_mem_ker_simplexJetLM (r := 1) (by decide) ⟨hwc, hcd⟩ hf
                (by simpa using hg_mem) (by omega) (by omega) hfg
            have hlt_d : d - 4 < d := Nat.sub_lt (by omega) (by decide)
            have hprev_rec := (ih (d - 4) hlt_d (c - 3) (w - 2)).2.2 hwc' hcw' hcd'
            have hg0 : (⟨g, hg_mem⟩ : Module.polyFunSubmodule (Fin 3 → ℝ) (d - 4)) = 0 := by
              refine (Submodule.isUnisolvent_iff_forall_eq_zero _ hprev_rec.2.finrank_eq).mp
                hprev_rec.2 ⟨g, hg_mem⟩ hg_ker fun b' ↦ ?_
              let b_lift : Fin 4 → ℕ := fun i ↦ b'.1 i + 1
              have hb_sum : ∑ u : Fin 4, b_lift u = d := by
                have hs := b'.2.1; rw [Fin.sum_univ_four] at hs ⊢; dsimp [b_lift]; omega
              have hb_v : ∀ v : Fin 4, c ≤ ∑ u ∈ Finset.univ.erase v, b_lift u := fun v ↦ by
                have hv' := b'.2.2.1 v
                have hconst : ∑ _u ∈ Finset.univ.erase v, (1 : ℕ) = 3 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
                    Finset.card_univ, Fintype.card_fin]; decide
                have hadd : ∑ u ∈ Finset.univ.erase v, b_lift u =
                    (∑ u ∈ Finset.univ.erase v, b'.1 u) + 3 := by
                  dsimp [b_lift]; rw [Finset.sum_add_distrib, hconst]
                omega
              have hb_e : ∀ e : Finset (Fin 4), e.card = 2 → w ≤ ∑ u ∈ eᶜ, b_lift u :=
                fun e he ↦ by
                  have he' := b'.2.2.2 e he
                  have hconst : ∑ _u ∈ eᶜ, (1 : ℕ) = 2 := by
                    rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, he, smul_eq_mul,
                      mul_one]
                  have hadd : ∑ u ∈ eᶜ, b_lift u = (∑ u ∈ eᶜ, b'.1 u) + 2 := by
                    dsimp [b_lift]; rw [Finset.sum_add_distrib, hconst]
                  omega
              let bT : TruncSet3D d c w := ⟨b_lift, hb_sum, hb_v, hb_e⟩
              have hb_supp4 : (barySupport bT.1).card = 4 := by
                have h_univ : barySupport bT.1 = Finset.univ := by
                  ext u; rw [mem_barySupport_iff]; simp [bT, b_lift]
                rw [h_univ, Finset.card_univ, Fintype.card_fin]
              have hw_bT : wZero bT.1 = (ih (d - 4) hlt_d (c - 3) (w - 2)).1 b'.1 := by
                dsimp only [wZero, prev]
                simp only [hc0, hb_supp4, hd4, ↓reduceDIte, ↓reduceIte]
                congr 1
              have hf0 := heval bT
              rw [hw_bT, hfg] at hf0
              have hpos_b' := (hprev_rec.1 b').1
              have hsum_b' := (hprev_rec.1 b').2
              have hprod_ne : (∏ i : Fin 4,
                  (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) i
                    (baryPoint (stdSimplex 3)
                      ((ih (d - 4) hlt_d (c - 3) (w - 2)).1 b'.1))) ^ 1) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
                  rw [pow_one, baryCoord_baryPoint (stdSimplex 3) (Module.finrank_fin_fun ℝ)
                    hsum_b' i]
                  exact (hpos_b' i).ne'
              exact (mul_eq_zero.mp hf0).resolve_left hprod_ne
            have hg_fn0 : g = 0 := congrArg Subtype.val hg0
            ext x; change f.1 x = 0
            rw [hfg x, hg_fn0]; simp
          · exact Subtype.ext (hlt4 (by omega))
      -- Dimension equality and polynomial determinant transport:
      have hfin_ge : Fintype.card (TruncSet3D d c w) ≤ Module.finrank ℝ K := by
        have hge := finrank_ker_simplexJetLM_ge 3 (by decide) d c w
        have hcard := card_truncSet3D_add_jetIdx hcd hcw
        dsimp only [K]; omega
      let eval0LM : K →ₗ[ℝ] (TruncSet3D d c w → ℝ) :=
        LinearMap.pi fun b ↦
          (LinearMap.proj (baryPoint (stdSimplex 3) (wZero b.1))) ∘ₗ
            (Module.polyFunSubmodule (Fin 3 → ℝ) d).subtype ∘ₗ K.subtype
      have heval0_inj : Function.Injective eval0LM := fun f₁ f₂ h ↦ by
        have hsub : eval0LM (f₁ - f₂) = 0 := by rw [LinearMap.map_sub, h, sub_self]
        exact sub_eq_zero.mp (Subtype.ext (hinj0 (f₁ - f₂).1 (f₁ - f₂).2
          fun b ↦ congrFun hsub b))
      have hfin_le : Module.finrank ℝ K ≤ Fintype.card (TruncSet3D d c w) := by
        calc Module.finrank ℝ K
            ≤ Module.finrank ℝ (TruncSet3D d c w → ℝ) :=
              LinearMap.finrank_le_finrank_of_injective heval0_inj
          _ = Fintype.card (TruncSet3D d c w) := Module.finrank_pi ℝ
      have hdim_K : Module.finrank ℝ K = Fintype.card (TruncSet3D d c w) :=
        le_antisymm hfin_le hfin_ge
      let σParam : ℝ → TruncSet3D d c w → (((Fin 3 → ℝ) → ℝ) →ₗ[ℝ] ℝ) :=
        fun t b ↦ LinearMap.proj (baryPoint (stdSimplex 3) (wParam t b.1))
      have h0_K : K.IsUnisolvent
          (fun b ↦ σParam 0 b ∘ₗ (Module.polyFunSubmodule (Fin 3 → ℝ) d).subtype) := by
        rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hdim_K]
        intro f hf hf0
        exact hinj0 f hf fun b ↦ by
          have hb0 := hf0 b
          have hw0 : wParam 0 b.1 = wZero b.1 := by ext i; simp [wParam]
          simpa [σParam, hw0] using hb0
      have h0_Psub : Psub.IsUnisolvent (σParam 0) :=
        (isUnisolvent_map_subtype_iff K hdim_K (σParam 0)).mpr h0_K
      have hdim_Psub : Module.finrank ℝ Psub = Fintype.card (TruncSet3D d c w) :=
        h0_Psub.finrank_eq
      have hσ_line : ∀ b : TruncSet3D d c w, (∀ t : ℝ, σParam t b = σParam 0 b) ∨
          (∃ p₀ p₁ : Fin 3 → ℝ,
            ∀ (t : ℝ) (f : (Fin 3 → ℝ) → ℝ), σParam t b f = f ((1 - t) • p₀ + t • p₁)) := by
        intro b; right
        let c_w : Fin 4 → ℝ := fun _ ↦ (1 : ℝ) / 4
        have hc_sum : ∑ i : Fin 4, c_w i = 1 := by
          rw [Finset.sum_const, Finset.card_fin]; norm_num [c_w]
        refine ⟨baryPoint (stdSimplex 3) (wZero b.1), baryPoint (stdSimplex 3) c_w,
          fun t f ↦ ?_⟩
        have hw_t_sum : ∑ i : Fin 4, wParam t b.1 i = 1 := by
          have hs0 := (hwZero_props b).2
          calc ∑ i : Fin 4, ((1 - t) * wZero b.1 i + t * ((1 : ℝ) / 4))
              = (1 - t) * (∑ i : Fin 4, wZero b.1 i) + ∑ _i : Fin 4, t * ((1 : ℝ) / 4) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = 1 := by rw [hs0, Finset.sum_const, Finset.card_fin]; ring
        have hpt : baryPoint (stdSimplex 3) (wParam t b.1) =
            (1 - t) • baryPoint (stdSimplex 3) (wZero b.1) +
              t • baryPoint (stdSimplex 3) c_w := by
          rw [baryPoint_stdSimplex 3 _ hw_t_sum, baryPoint_stdSimplex 3 _ (hwZero_props b).2,
            baryPoint_stdSimplex 3 _ hc_sum]
          ext j; simp [wParam, c_w]
        simp [σParam, hpt]
      have : Module.Finite ℝ Psub := Module.Finite.map K _
      let t_star : ℝ := polyDetParam hPsub_le hdim_Psub σParam hσ_line h0_Psub
      have ht_Ioo : t_star ∈ Set.Ioo (0 : ℝ) 1 :=
        polyDetParam_mem_Ioo hPsub_le hdim_Psub σParam hσ_line h0_Psub
      have ht_Psub : Psub.IsUnisolvent (σParam t_star) :=
        polyDetParam_isUnisolvent hPsub_le hdim_Psub σParam hσ_line h0_Psub
      have ht_K : K.IsUnisolvent
          (fun b ↦ σParam t_star b ∘ₗ (Module.polyFunSubmodule (Fin 3 → ℝ) d).subtype) :=
        (isUnisolvent_map_subtype_iff K hdim_K (σParam t_star)).mp ht_Psub
      ⟨wParam t_star, fun σ b i ↦ hwParam_perm t_star σ b i, fun _ _ _ ↦
        ⟨fun b ↦ ⟨fun i ↦ by
            dsimp only [wParam]
            have h0_nn := (hwZero_props b).1 i
            have ht0 := ht_Ioo.1; have ht1 := ht_Ioo.2
            nlinarith,
          by
            have hs0 := (hwZero_props b).2
            calc ∑ i : Fin 4, wParam t_star b.1 i
                = (1 - t_star) * (∑ i : Fin 4, wZero b.1 i) +
                    ∑ _i : Fin 4, t_star * ((1 : ℝ) / 4) := by
                  dsimp only [wParam]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              _ = 1 := by rw [hs0, Finset.sum_const, Finset.card_fin]; ring⟩,
        ht_K⟩⟩
    else
      ⟨wParam (1 / 2), fun σ b i ↦ hwParam_perm (1 / 2) σ b i,
        fun hwc hcw hcd ↦ absurd ⟨hwc, hcw, hcd⟩ hcond⟩

/-- Strictly interior $S_4$-equivariant barycentric weights for `TruncSet3D d c w`. -/
@[nolint defsWithUnderscore]
noncomputable def truncWeights3D (d c w : ℕ) (b : Fin 4 → ℕ) : Fin 4 → ℝ :=
  (trunc3DCore d c w).1 b

/-- $S_4$-equivariance of `truncWeights3D d c w`. -/
theorem truncWeights3D_perm (d c w : ℕ) (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → ℕ) (i : Fin 4) :
    truncWeights3D d c w (b ∘ σ) i = truncWeights3D d c w b (σ i) :=
  (trunc3DCore d c w).2.1 σ b i

/-- Strict positivity of every barycentric coordinate of `truncWeights3D d c w b.1` for
`b : TruncSet3D d c w`. -/
theorem truncWeights3D_pos {d c w : ℕ} (hwc : w ≤ c) (hcw : 2 * w ≤ c + 1)
    (hcd : 2 * c ≤ d + 1) (b : TruncSet3D d c w) (i : Fin 4) :
    0 < truncWeights3D d c w b.1 i :=
  (((trunc3DCore d c w).2.2 hwc hcw hcd).1 b).1 i

/-- Partition-of-unity sum `∑ i, truncWeights3D d c w b.1 i = 1` for `b : TruncSet3D d c w`. -/
theorem sum_truncWeights3D {d c w : ℕ} (hwc : w ≤ c) (hcw : 2 * w ≤ c + 1)
    (hcd : 2 * c ≤ d + 1) (b : TruncSet3D d c w) :
    ∑ i : Fin 4, truncWeights3D d c w b.1 i = 1 :=
  (((trunc3DCore d c w).2.2 hwc hcw hcd).1 b).2

/-- Unisolvency of point evaluations at `truncWeights3D d c w` on
`LinearMap.ker (simplexJetLM 3 _ d c w)` whenever `w ≤ c`, `2 * w ≤ c + 1`, and
`2 * c ≤ d + 1`. -/
theorem isUnisolvent_ker3D_truncWeights3D {d c w : ℕ} (hwc : w ≤ c)
    (hcw : 2 * w ≤ c + 1) (hcd : 2 * c ≤ d + 1) :
    (LinearMap.ker (simplexJetLM 3 (by decide) d c w)).IsUnisolvent
      (fun b : TruncSet3D d c w ↦
        (LinearMap.proj (baryPoint (stdSimplex 3) (truncWeights3D d c w b.1))) ∘ₗ
          (Module.polyFunSubmodule (Fin 3 → ℝ) d).subtype) :=
  ((trunc3DCore d c w).2.2 hwc hcw hcd).2

end Papers.arxiv_2202_05837

end
