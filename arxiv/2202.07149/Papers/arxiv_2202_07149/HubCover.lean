module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean English, Alexandr Kostochka, Dara
   Zirlin, "Saturation for the 3-uniform loose 3-cycle", arXiv:2202.07149,
   https://arxiv.org/abs/2202.07149, DOI: https://doi.org/10.1016/j.disc.2023.113504. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07149.GarbageChain
public import Papers.arxiv_2202_07149.PairClaims

/-!
# Hub Cover Existence and First Garbage Set Bounds

Proves the existence of a `1`- or `2`-element high-degree hub set `A ⊆ highVertices G l` covering
all but at most `20 * |V| / l` vertices of `singleHighComplement G l`, deduces that the canonical
choice `hubSet G l` is a good hub set, and derives the resulting `O(|V| / l)` cardinality bounds on
`bfR1 G l` and `bfR1' G l`.

## Main declarations

- `Papers.arxiv_2202_07149.exists_isGoodHubSet`: existence of a good hub set `A` in any
  `C_3^{(3)}`-saturated `3`-uniform hypergraph with `#G.edges ≤ 2 * |V|`, `21 ≤ l`, and
  `l ^ 3 ≤ |V|`.
- `Papers.arxiv_2202_07149.isGoodHubSet_hubSet`: `IsGoodHubSet G l (hubSet G l)` under the same
  hypotheses.
- `Papers.arxiv_2202_07149.exists_high_pair_sdiff_le`: existence of `x ∈ highVertices G l` and
  `y : V` with `#(singleHighComplement G l \ openNhbd G {x, y}) ≤ 20 * |V| / l`.
- `Papers.arxiv_2202_07149.card_bfR1_le_real`, `Papers.arxiv_2202_07149.card_bfR1'_le_real`:
  real-valued cardinality bounds `#(bfR1 G l) ≤ 20 * |V| / l` and `#(bfR1' G l) ≤ 340 * |V| / l`.

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

- Lemma 4.1 (, lines 350–385): `exists_isGoodHubSet`,
  `isGoodHubSet_hubSet`, `exists_high_pair_sdiff_le`.
- Remark 4.2 (, lines 389–395): `card_bfR1_le_real`,
  `card_bfR1'_le_real`.

## Formalization Notes

In the introductory outline of the proof of Lemma 4.1 (line 361), the single-hub alternative is
written as `|S \ N({x})| ≤ 8n / l`, whereas the Case 2 argument in line 382 establishes
`|S \ N(x)| ≤ 3 δ n = 12n / l` (for `δ = 4 / l`), which still implies the stated bound `20n / l`.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

section HubCover

variable {V : Type*}

/-! ### 1. Combinatorial Helpers and the No-Three-Partition Lemma -/

/-- Elementary `max`/`min` product inequality `max(a, b, c) * min(a, b, c)² ≤ a * b * c`. -/
private lemma max_mul_min_sq_le (a b c : ℕ) :
    max a (max b c) * (min a (min b c)) ^ 2 ≤ a * b * c := by
  have hma : min a (min b c) ≤ a := min_le_left _ _
  have hmb : min a (min b c) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hmc : min a (min b c) ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  set m := min a (min b c)
  rcases max_choice a (max b c) with h1 | h1
  · rw [h1, sq]
    calc a * (m * m) = a * m * m := by ring
      _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul_left a hmb) hmc
  · rw [h1]
    rcases max_choice b c with h2 | h2
    · rw [h2, sq]
      calc b * (m * m) = m * b * m := by ring
        _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul_right b hma) hmc
    · rw [h2, sq]
      calc c * (m * m) = m * m * c := by ring
        _ ≤ a * b * c := Nat.mul_le_mul_right c (Nat.mul_le_mul hma hmb)

/-- If `{a, b, c} = {a', b', c'}` with `(a, b, c)` and `(a', b', c')` in `S₁ × S₂ × S₃` for
pairwise disjoint `S₁, S₂, S₃`, then `(a, b, c) = (a', b', c')`. -/
private lemma triple_inj_of_disjoint [DecidableEq V] {S₁ S₂ S₃ : Finset V}
    (h12 : Disjoint S₁ S₂) (h13 : Disjoint S₁ S₃) (h23 : Disjoint S₂ S₃)
    {a b c a' b' c' : V} (ha : a ∈ S₁) (hb : b ∈ S₂) (hc : c ∈ S₃)
    (ha' : a' ∈ S₁) (hb' : b' ∈ S₂) (hc' : c' ∈ S₃)
    (heq : ({a, b, c} : Finset V) = {a', b', c'}) :
    a = a' ∧ b = b' ∧ c = c' := by
  have ha_in : a ∈ ({a', b', c'} : Finset V) := heq ▸ by simp
  have hb_in : b ∈ ({a', b', c'} : Finset V) := heq ▸ by simp
  have hc_in : c ∈ ({a', b', c'} : Finset V) := heq ▸ by simp
  simp only [mem_insert, mem_singleton] at ha_in hb_in hc_in
  refine ⟨?_, ?_, ?_⟩
  · rcases ha_in with rfl | rfl | rfl
    · rfl
    · exact absurd hb' (disjoint_left.mp h12 ha)
    · exact absurd hc' (disjoint_left.mp h13 ha)
  · rcases hb_in with rfl | rfl | rfl
    · exact absurd ha' (disjoint_right.mp h12 hb)
    · rfl
    · exact absurd hc' (disjoint_left.mp h23 hb)
  · rcases hc_in with rfl | rfl | rfl
    · exact absurd ha' (disjoint_right.mp h13 hc)
    · exact absurd hb' (disjoint_right.mp h23 hc)
    · rfl

/-- Center of a cross-part link cannot lie in `highVertices G l`. -/
private lemma center_notMem_highVertices [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {Sᵢ Sⱼ Hᵢ Hⱼ : Finset V}
    (hSi : Sᵢ ⊆ singleHighComplement G l) (hSj : Sⱼ ⊆ singleHighComplement G l)
    (hHij : Disjoint Hᵢ Hⱼ)
    (hd_i : Disjoint Sᵢ (openNhbd G (highVertices G l \ Hᵢ)))
    (hd_j : Disjoint Sⱼ (openNhbd G (highVertices G l \ Hⱼ)))
    {u v : V} (hu : u ∈ Sᵢ) (hv : v ∈ Sⱼ)
    {f₁ f₂ : Finset V} {q : V} (hlink : IsLink G u v f₁ f₂ q) :
    q ∉ highVertices G l := by
  intro hqH
  have hq1 : q ∈ f₁ := (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self q)).1
  have hq2 : q ∈ f₂ := (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self q)).2
  by_cases hqHi : q ∈ Hᵢ
  · have hqNotHj : q ∉ Hⱼ := disjoint_left.mp hHij hqHi
    have hqDiff : q ∈ highVertices G l \ Hⱼ := mem_sdiff.mpr ⟨hqH, hqNotHj⟩
    have hvNotH : v ∉ highVertices G l := (mem_singleHighComplement_iff.mp (hSj hv)).1
    have hvNotDiff : v ∉ highVertices G l \ Hⱼ := fun hm ↦ hvNotH (mem_sdiff.mp hm).1
    have hvN : v ∈ openNhbd G (highVertices G l \ Hⱼ) :=
      mem_openNhbd_iff.mpr ⟨hvNotDiff, f₂, hlink.mem_edges_right, hlink.mem_right,
        q, mem_inter.mpr ⟨hq2, hqDiff⟩⟩
    exact disjoint_left.mp hd_j hv hvN
  · have hqDiff : q ∈ highVertices G l \ Hᵢ := mem_sdiff.mpr ⟨hqH, hqHi⟩
    have huNotH : u ∉ highVertices G l := (mem_singleHighComplement_iff.mp (hSi hu)).1
    have huNotDiff : u ∉ highVertices G l \ Hᵢ := fun hm ↦ huNotH (mem_sdiff.mp hm).1
    have huN : u ∈ openNhbd G (highVertices G l \ Hᵢ) :=
      mem_openNhbd_iff.mpr ⟨huNotDiff, f₁, hlink.mem_edges_left, hlink.mem_left,
        q, mem_inter.mpr ⟨hq1, hqDiff⟩⟩
    exact disjoint_left.mp hd_i hu huN

/-- Both endpoints of a `u, v`-link with center `q` lie in `openNhbd G {q}`. -/
private lemma endpoints_mem_openNhbd_center [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {u v : V} {f₁ f₂ : Finset V} {q : V}
    (hlink : IsLink G u v f₁ f₂ q) :
    u ∈ openNhbd G {q} ∧ v ∈ openNhbd G {q} := by
  have hq1 : q ∈ f₁ := (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self q)).1
  have hq2 : q ∈ f₂ := (mem_inter.mp (hlink.inter_eq ▸ mem_singleton_self q)).2
  have huq : u ≠ q := fun hEq ↦ hlink.notMem_right (hEq ▸ hq2)
  have hvq : v ≠ q := fun hEq ↦ hlink.notMem_left (hEq ▸ hq1)
  exact ⟨mem_openNhbd_singleton_iff.mpr ⟨huq, f₁, hlink.mem_edges_left, hlink.mem_left, hq1⟩,
    mem_openNhbd_singleton_iff.mpr ⟨hvq, f₂, hlink.mem_edges_right, hlink.mem_right, hq2⟩⟩

/-- Symmetry bijection `#((B ×ˢ A).filter IsGoodPair) = #((A ×ˢ B).filter IsGoodPair)`. -/
private lemma card_goodPairs_comm [DecidableEq V] (G : UniformHypergraph 3 V) (A B : Finset V) :
    by classical exact #((B ×ˢ A).filter fun p ↦ IsGoodPair G p.1 p.2) =
      #((A ×ˢ B).filter fun p ↦ IsGoodPair G p.1 p.2) := by
  classical
  refine card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun p hp ↦ ?_)
  · rcases mem_filter.mp hp with ⟨hpBA, hgood⟩
    rcases mem_product.mp hpBA with ⟨hb, ha⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hgood.symm⟩
  · exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · rcases mem_filter.mp hp with ⟨hpAB, hgood⟩
    rcases mem_product.mp hpAB with ⟨ha, hb⟩
    exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hgood.symm⟩, rfl⟩

/-- Upper bound `l ^ 2 * (#P₁₂ + #P₁₃ + #P₂₃) ≤ 12 * |V| ^ 2` on cross-part good pairs. -/
private lemma cross_goodPairs_mul_le [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hE : #G.edges ≤ 2 * Fintype.card V) (hl : 1 ≤ l)
    {S₁ S₂ S₃ H₁ H₂ H₃ : Finset V}
    (hS1 : S₁ ⊆ singleHighComplement G l) (hS2 : S₂ ⊆ singleHighComplement G l)
    (hS3 : S₃ ⊆ singleHighComplement G l)
    (hS12 : Disjoint S₁ S₂) (hS13 : Disjoint S₁ S₃) (hS23 : Disjoint S₂ S₃)
    (hH12 : Disjoint H₁ H₂) (hH13 : Disjoint H₁ H₃) (hH23 : Disjoint H₂ H₃)
    (hd1 : Disjoint S₁ (openNhbd G (highVertices G l \ H₁)))
    (hd2 : Disjoint S₂ (openNhbd G (highVertices G l \ H₂)))
    (hd3 : Disjoint S₃ (openNhbd G (highVertices G l \ H₃))) :
    by classical exact
      l ^ 2 * (#((S₁ ×ˢ S₂).filter fun p ↦ IsGoodPair G p.1 p.2) +
        #((S₁ ×ˢ S₃).filter fun p ↦ IsGoodPair G p.1 p.2) +
        #((S₂ ×ˢ S₃).filter fun p ↦ IsGoodPair G p.1 p.2)) ≤
        12 * Fintype.card V ^ 2 := by
  classical
  set n := Fintype.card V
  let gp (A B : Finset V) : Finset (V × V) := (A ×ˢ B).filter fun p ↦ IsGoodPair G p.1 p.2
  let Q : Finset (V × V) := gp S₁ S₂ ∪ gp S₂ S₁ ∪ gp S₁ S₃ ∪ gp S₃ S₁ ∪ gp S₂ S₃ ∪ gp S₃ S₂
  have hdisj_prod : ∀ {A B C D : Finset V}, (Disjoint A C ∨ Disjoint B D) →
      Disjoint (gp A B) (gp C D) := by
    intro A B C D h
    refine disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rcases mem_product.mp (mem_filter.mp hp1).1 with ⟨ha, hb⟩
    rcases mem_product.mp (mem_filter.mp hp2).1 with ⟨hc, hd⟩
    rcases h with hAC | hBD
    · exact disjoint_left.mp hAC ha hc
    · exact disjoint_left.mp hBD hb hd
  have hQcard : #Q = 2 * (#(gp S₁ S₂) + #(gp S₁ S₃) + #(gp S₂ S₃)) := by
    have hd_a : Disjoint (gp S₁ S₂) (gp S₂ S₁) := hdisj_prod (Or.inl hS12)
    have hd_b : Disjoint (gp S₁ S₂ ∪ gp S₂ S₁) (gp S₁ S₃) :=
      disjoint_union_left.mpr ⟨hdisj_prod (Or.inr hS23), hdisj_prod (Or.inl hS12.symm)⟩
    have hd_c : Disjoint (gp S₁ S₂ ∪ gp S₂ S₁ ∪ gp S₁ S₃) (gp S₃ S₁) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨hdisj_prod (Or.inl hS13), hdisj_prod (Or.inl hS23)⟩, hdisj_prod (Or.inl hS13)⟩
    have hd_d : Disjoint (gp S₁ S₂ ∪ gp S₂ S₁ ∪ gp S₁ S₃ ∪ gp S₃ S₁) (gp S₂ S₃) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨hdisj_prod (Or.inl hS12), hdisj_prod (Or.inr hS13)⟩, hdisj_prod (Or.inl hS12)⟩,
        hdisj_prod (Or.inl hS23.symm)⟩
    have hd_e : Disjoint (gp S₁ S₂ ∪ gp S₂ S₁ ∪ gp S₁ S₃ ∪ gp S₃ S₁ ∪ gp S₂ S₃) (gp S₃ S₂) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨disjoint_union_left.mpr ⟨hdisj_prod (Or.inl hS13), hdisj_prod (Or.inl hS23)⟩,
          hdisj_prod (Or.inl hS13)⟩, hdisj_prod (Or.inr hS12)⟩, hdisj_prod (Or.inl hS23)⟩
    dsimp only [Q]
    rw [card_union_of_disjoint hd_e, card_union_of_disjoint hd_d, card_union_of_disjoint hd_c,
      card_union_of_disjoint hd_b, card_union_of_disjoint hd_a]
    have hc12 : #(gp S₂ S₁) = #(gp S₁ S₂) := card_goodPairs_comm G S₁ S₂
    have hc13 : #(gp S₃ S₁) = #(gp S₁ S₃) := card_goodPairs_comm G S₁ S₃
    have hc23 : #(gp S₃ S₂) = #(gp S₂ S₃) := card_goodPairs_comm G S₂ S₃
    omega
  let W : Finset (V × V) :=
    (univ \ highVertices G l).biUnion fun q ↦ openNhbd G {q} ×ˢ openNhbd G {q}
  have hQsubW : Q ⊆ W := by
    have hsub_one : ∀ {A B HA HB : Finset V},
        A ⊆ singleHighComplement G l → B ⊆ singleHighComplement G l → Disjoint HA HB →
        Disjoint A (openNhbd G (highVertices G l \ HA)) →
        Disjoint B (openNhbd G (highVertices G l \ HB)) → gp A B ⊆ W := by
      intro A B HA HB hA hB hHAB hdA hdB p hp
      rcases mem_filter.mp hp with ⟨hpAB, hgood⟩
      rcases mem_product.mp hpAB with ⟨ha, hb⟩
      rcases isGoodPair_iff.mp hgood with ⟨f₁, f₂, q, hlink⟩
      have hqNotH := center_notMem_highVertices hA hB hHAB hdA hdB ha hb hlink
      rcases endpoints_mem_openNhbd_center hlink with ⟨huN, hvN⟩
      exact mem_biUnion.mpr ⟨q, mem_sdiff.mpr ⟨mem_univ q, hqNotH⟩, mem_product.mpr ⟨huN, hvN⟩⟩
    dsimp only [Q]
    refine union_subset (union_subset
      (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_) ?_
    · exact hsub_one hS1 hS2 hH12 hd1 hd2
    · exact hsub_one hS2 hS1 hH12.symm hd2 hd1
    · exact hsub_one hS1 hS3 hH13 hd1 hd3
    · exact hsub_one hS3 hS1 hH13.symm hd3 hd1
    · exact hsub_one hS2 hS3 hH23 hd2 hd3
    · exact hsub_one hS3 hS2 hH23.symm hd3 hd2
  have hWle : l ^ 2 * #W ≤ 24 * n ^ 2 := by
    have h1 : #W ≤ ∑ q ∈ univ \ highVertices G l, 4 * G.degree q * G.degree q := by
      calc #W ≤ ∑ q ∈ univ \ highVertices G l, #(openNhbd G {q} ×ˢ openNhbd G {q}) :=
            card_biUnion_le
        _ ≤ ∑ q ∈ univ \ highVertices G l, 4 * G.degree q * G.degree q :=
            sum_le_sum fun q _ ↦ by
              rw [card_product]
              have hN := card_openNhbd_singleton_le G q
              calc #(openNhbd G {q}) * #(openNhbd G {q})
                  ≤ (2 * G.degree q) * (2 * G.degree q) := Nat.mul_le_mul hN hN
                _ = 4 * G.degree q * G.degree q := by ring
    calc l ^ 2 * #W
        ≤ l ^ 2 * ∑ q ∈ univ \ highVertices G l, 4 * G.degree q * G.degree q :=
          Nat.mul_le_mul_left _ h1
      _ = ∑ q ∈ univ \ highVertices G l, 4 * (l ^ 2 * G.degree q) * G.degree q := by
          rw [mul_sum]
          refine sum_congr rfl fun q _ ↦ by ring
      _ ≤ ∑ q ∈ univ \ highVertices G l, 4 * n * G.degree q :=
          sum_le_sum fun q hq ↦ by
            have hqNotH : q ∉ highVertices G l := (mem_sdiff.mp hq).2
            rw [mem_highVertices_iff_nat (by omega : 0 < l)] at hqNotH
            have hle_n : l ^ 2 * G.degree q ≤ n := by omega
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hle_n)
      _ = 4 * n * ∑ q ∈ univ \ highVertices G l, G.degree q := by
          rw [mul_sum]
      _ ≤ 4 * n * ∑ q : V, G.degree q :=
          Nat.mul_le_mul_left _ (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      _ = 4 * n * (3 * #G.edges) := by rw [G.sum_degree_eq_mul_card_edges]
      _ ≤ 4 * n * (3 * (2 * n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hE)
      _ = 24 * n ^ 2 := by ring
  have hQle : l ^ 2 * #Q ≤ 24 * n ^ 2 :=
    (Nat.mul_le_mul_left _ (card_le_card hQsubW)).trans hWle
  rw [hQcard] at hQle
  have hmul2 : 2 * (l ^ 2 * (#(gp S₁ S₂) + #(gp S₁ S₃) + #(gp S₂ S₃))) ≤ 2 * (12 * n ^ 2) := by
    calc 2 * (l ^ 2 * (#(gp S₁ S₂) + #(gp S₁ S₃) + #(gp S₂ S₃)))
        = l ^ 2 * (2 * (#(gp S₁ S₂) + #(gp S₁ S₃) + #(gp S₂ S₃))) := by ring
      _ ≤ 24 * n ^ 2 := hQle
      _ = 2 * (12 * n ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left hmul2 (by omega)

/-- **No-three-partition lemma**: there cannot exist three pairwise disjoint subsets
`S₁, S₂, S₃ ⊆ singleHighComplement G l` each of size at least `4 * |V| / l` together with pairwise
disjoint `H₁, H₂, H₃` such that `Sᵢ` has no neighbor in `highVertices G l \ Hᵢ`. -/
private lemma not_three_partition [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 1 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {S₁ S₂ S₃ H₁ H₂ H₃ : Finset V}
    (hS1 : S₁ ⊆ singleHighComplement G l) (hS2 : S₂ ⊆ singleHighComplement G l)
    (hS3 : S₃ ⊆ singleHighComplement G l)
    (hS12 : Disjoint S₁ S₂) (hS13 : Disjoint S₁ S₃) (hS23 : Disjoint S₂ S₃)
    (hH12 : Disjoint H₁ H₂) (hH13 : Disjoint H₁ H₃) (hH23 : Disjoint H₂ H₃)
    (hd1 : Disjoint S₁ (openNhbd G (highVertices G l \ H₁)))
    (hd2 : Disjoint S₂ (openNhbd G (highVertices G l \ H₂)))
    (hd3 : Disjoint S₃ (openNhbd G (highVertices G l \ H₃)))
    (hc1 : 4 * Fintype.card V ≤ l * #S₁)
    (hc2 : 4 * Fintype.card V ≤ l * #S₂)
    (hc3 : 4 * Fintype.card V ≤ l * #S₃) : False := by
  classical
  set n := Fintype.card V
  let T : Finset (V × V × V) := S₁ ×ˢ S₂ ×ˢ S₃
  let T_in : Finset (V × V × V) := T.filter fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ G.edges
  let T_out : Finset (V × V × V) := T.filter fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∉ G.edges
  have hT_split : #T = #T_in + #T_out :=
    (card_filter_add_card_filter_not (fun t : V × V × V ↦
      ({t.1, t.2.1, t.2.2} : Finset V) ∈ G.edges)).symm
  have hTin_le : #T_in ≤ #G.edges := by
    refine card_le_card_of_injOn (fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V))
      (fun t ht ↦ (mem_filter.mp ht).2) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
    rcases mem_product.mp (mem_filter.mp ht₁).1 with ⟨ha₁, hbc₁⟩
    rcases mem_product.mp hbc₁ with ⟨hb₁, hc₁⟩
    rcases mem_product.mp (mem_filter.mp ht₂).1 with ⟨ha₂, hbc₂⟩
    rcases mem_product.mp hbc₂ with ⟨hb₂, hc₂⟩
    rcases triple_inj_of_disjoint hS12 hS13 hS23 ha₁ hb₁ hc₁ ha₂ hb₂ hc₂ heq with ⟨h1, h2, h3⟩
    exact Prod.ext h1 (Prod.ext h2 h3)
  let gp (A B : Finset V) : Finset (V × V) := (A ×ˢ B).filter fun p ↦ IsGoodPair G p.1 p.2
  have hTout_sub : T_out ⊆
      (gp S₁ S₂ ×ˢ S₃).image (fun p ↦ (p.1.1, p.1.2, p.2)) ∪
      (gp S₁ S₃ ×ˢ S₂).image (fun p ↦ (p.1.1, p.2, p.1.2)) ∪
      (S₁ ×ˢ gp S₂ S₃).image (fun p ↦ (p.1, p.2.1, p.2.2)) := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htT, hnotE⟩
    rcases mem_product.mp htT with ⟨ha, hbc⟩
    rcases mem_product.mp hbc with ⟨hb, hc⟩
    have hab : t.1 ≠ t.2.1 := fun h ↦ disjoint_left.mp hS12 ha (h ▸ hb)
    have hac : t.1 ≠ t.2.2 := fun h ↦ disjoint_left.mp hS13 ha (h ▸ hc)
    have hbc' : t.2.1 ≠ t.2.2 := fun h ↦ disjoint_left.mp hS23 hb (h ▸ hc)
    rcases exists_isLink_of_notMem hsat hab hac hbc' hnotE with
      ⟨e₁, e₂, q, hl, _, _⟩ | ⟨e₁, e₂, q, hl, _, _⟩ | ⟨e₁, e₂, q, hl, _, _⟩
    · refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨((t.1, t.2.1), t.2.2), ?_, rfl⟩))
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, isGoodPair_iff.mpr ⟨e₁, e₂, q, hl⟩⟩, hc⟩
    · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨((t.1, t.2.2), t.2.1), ?_, rfl⟩))
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha, hc⟩, isGoodPair_iff.mpr ⟨e₁, e₂, q, hl⟩⟩, hb⟩
    · refine mem_union_right _ (mem_image.mpr ⟨(t.1, (t.2.1, t.2.2)), ?_, rfl⟩)
      exact mem_product.mpr
        ⟨ha, mem_filter.mpr ⟨mem_product.mpr ⟨hb, hc⟩, isGoodPair_iff.mpr ⟨e₁, e₂, q, hl⟩⟩⟩
  have hTout_le : #T_out ≤ #(gp S₁ S₂) * #S₃ + #(gp S₁ S₃) * #S₂ + #S₁ * #(gp S₂ S₃) := by
    calc #T_out
        ≤ #((gp S₁ S₂ ×ˢ S₃).image (fun p ↦ (p.1.1, p.1.2, p.2)) ∪
            (gp S₁ S₃ ×ˢ S₂).image (fun p ↦ (p.1.1, p.2, p.1.2)) ∪
            (S₁ ×ˢ gp S₂ S₃).image (fun p ↦ (p.1, p.2.1, p.2.2))) := card_le_card hTout_sub
      _ ≤ #((gp S₁ S₂ ×ˢ S₃).image (fun p ↦ (p.1.1, p.1.2, p.2)) ∪
            (gp S₁ S₃ ×ˢ S₂).image (fun p ↦ (p.1.1, p.2, p.1.2))) +
          #((S₁ ×ˢ gp S₂ S₃).image (fun p ↦ (p.1, p.2.1, p.2.2))) := card_union_le _ _
      _ ≤ #((gp S₁ S₂ ×ˢ S₃).image (fun p ↦ (p.1.1, p.1.2, p.2))) +
          #((gp S₁ S₃ ×ˢ S₂).image (fun p ↦ (p.1.1, p.2, p.1.2))) +
          #((S₁ ×ˢ gp S₂ S₃).image (fun p ↦ (p.1, p.2.1, p.2.2))) :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ #(gp S₁ S₂ ×ˢ S₃) + #(gp S₁ S₃ ×ˢ S₂) + #(S₁ ×ˢ gp S₂ S₃) :=
          Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) card_image_le
      _ = #(gp S₁ S₂) * #S₃ + #(gp S₁ S₃) * #S₂ + #S₁ * #(gp S₂ S₃) := by
          simp [card_product]
  set M := max #S₁ (max #S₂ #S₃)
  set m := min #S₁ (min #S₂ #S₃)
  have hM1 : #S₁ ≤ M := le_max_left _ _
  have hM2 : #S₂ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : #S₃ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hm_ge : 4 * n ≤ l * m := by
    have hmin : m = #S₁ ∨ m = #S₂ ∨ m = #S₃ := by
      rcases min_choice #S₁ (min #S₂ #S₃) with h | h
      · exact Or.inl h
      · rcases min_choice #S₂ #S₃ with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    rcases hmin with h | h | h <;> { rw [h]; assumption }
  have hm_le_M : m ≤ M := (min_le_left _ _).trans hM1
  have hM_ge : 4 * n ≤ l * M := hm_ge.trans (Nat.mul_le_mul_left l hm_le_M)
  set P := #(gp S₁ S₂) + #(gp S₁ S₃) + #(gp S₂ S₃)
  have hT_card : #T = #S₁ * #S₂ * #S₃ := by
    dsimp only [T]
    rw [card_product, card_product, Nat.mul_assoc]
  have hMm2_le : M * m ^ 2 ≤ 2 * n + P * M := by
    calc M * m ^ 2
        ≤ #S₁ * #S₂ * #S₃ := max_mul_min_sq_le #S₁ #S₂ #S₃
      _ = #T_in + #T_out := by rw [← hT_card, hT_split]
      _ ≤ 2 * n + (#(gp S₁ S₂) * #S₃ + #(gp S₁ S₃) * #S₂ + #S₁ * #(gp S₂ S₃)) :=
          Nat.add_le_add (hTin_le.trans hE) hTout_le
      _ ≤ 2 * n + (#(gp S₁ S₂) * M + #(gp S₁ S₃) * M + M * #(gp S₂ S₃)) :=
          Nat.add_le_add_left (Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_left _ hM3) (Nat.mul_le_mul_left _ hM2))
            (Nat.mul_le_mul_right _ hM1)) _
      _ = 2 * n + P * M := by dsimp only [P]; ring
  have hPle : l ^ 2 * P ≤ 12 * n ^ 2 :=
    cross_goodPairs_mul_le hE hl hS1 hS2 hS3 hS12 hS13 hS23 hH12 hH13 hH23 hd1 hd2 hd3
  have hsq : 16 * n ^ 2 ≤ l ^ 2 * m ^ 2 := by
    calc 16 * n ^ 2 = (4 * n) * (4 * n) := by ring
      _ ≤ (l * m) * (l * m) := Nat.mul_le_mul hm_ge hm_ge
      _ = l ^ 2 * m ^ 2 := by ring
  have hstep1 : 4 * n ^ 2 * M + 12 * n ^ 2 * M ≤ 2 * n * l ^ 2 + 12 * n ^ 2 * M := by
    calc 4 * n ^ 2 * M + 12 * n ^ 2 * M
        = 16 * n ^ 2 * M := by ring
      _ ≤ (l ^ 2 * m ^ 2) * M := Nat.mul_le_mul_right M hsq
      _ = l ^ 2 * (M * m ^ 2) := by ring
      _ ≤ l ^ 2 * (2 * n + P * M) := Nat.mul_le_mul_left _ hMm2_le
      _ = 2 * n * l ^ 2 + (l ^ 2 * P) * M := by ring
      _ ≤ 2 * n * l ^ 2 + 12 * n ^ 2 * M :=
          Nat.add_le_add_left (Nat.mul_le_mul_right M hPle) _
  have hstep2 : 4 * n ^ 2 * M ≤ 2 * n * l ^ 2 := Nat.le_of_add_le_add_right hstep1
  have hstep3 : 16 * n ^ 3 ≤ 2 * n * l ^ 3 := by
    calc 16 * n ^ 3 = 4 * n ^ 2 * (4 * n) := by ring
      _ ≤ 4 * n ^ 2 * (l * M) := Nat.mul_le_mul_left _ hM_ge
      _ = l * (4 * n ^ 2 * M) := by ring
      _ ≤ l * (2 * n * l ^ 2) := Nat.mul_le_mul_left l hstep2
      _ = 2 * n * l ^ 3 := by ring
  have hn_pos : 1 ≤ n := by
    have hl3 : 1 ≤ l ^ 3 := Nat.one_le_pow 3 l hl
    omega
  have hl3_mul : 2 * n * l ^ 3 ≤ 2 * n ^ 2 := by
    calc 2 * n * l ^ 3 ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) hn
      _ = 2 * n ^ 2 := by ring
  have hn3_gt : 2 * n ^ 2 < 16 * n ^ 3 := by
    calc 2 * n ^ 2 ≤ 2 * n ^ 2 * n := Nat.le_mul_of_pos_right _ hn_pos
      _ = 2 * n ^ 3 := by ring
      _ < 16 * n ^ 3 := by
          have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn_pos
          omega
  omega

/-! ### 2. Greedy Block Splitting and Fiber Partition of `singleHighComplement` -/

/-- Greedy list prefix split with accumulator: if every element has weight `≤ d`, `acc ≤ d`, and
`d ≤ acc + sum`, then some prefix brings `acc + prefix_sum` into `[d, 2 * d]`. -/
private lemma exists_append_split_acc {α : Type*} (w : α → ℕ) (d : ℕ) :
    ∀ (L : List α) (acc : ℕ), (∀ x ∈ L, w x ≤ d) → acc ≤ d → d ≤ acc + (L.map w).sum →
      ∃ L₁ L₂ : List α, L = L₁ ++ L₂ ∧
        d ≤ acc + (L₁.map w).sum ∧ acc + (L₁.map w).sum ≤ 2 * d := by
  intro L
  induction L with
  | nil =>
    intro acc _ hacc hge
    simp only [List.map_nil, List.sum_nil, add_zero] at hge
    exact ⟨[], [], rfl, by simp [hge], by simp; omega⟩
  | cons a tl ih =>
    intro acc hall hacc hge
    simp only [List.map_cons, List.sum_cons] at hge
    have hwa : w a ≤ d := hall a List.mem_cons_self
    by_cases hhit : d ≤ acc + w a
    · refine ⟨[a], tl, rfl, ?_, ?_⟩
      · simp; omega
      · simp; omega
    · rcases ih (acc + w a) (fun x hx ↦ hall x (List.mem_cons_of_mem a hx))
          (by omega) (by omega) with ⟨L₁, L₂, hEq, hlo, hhi⟩
      refine ⟨a :: L₁, L₂, by simp [hEq], ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; omega
      · simp only [List.map_cons, List.sum_cons]; omega

/-- Greedy list prefix split: if every element of `L` has weight `≤ d` and `d ≤ (L.map w).sum`,
then `L = L₁ ++ L₂` with `d ≤ (L₁.map w).sum ≤ 2 * d`. -/
private lemma exists_append_split {α : Type*} (w : α → ℕ) (d : ℕ) (L : List α)
    (hall : ∀ x ∈ L, w x ≤ d) (hge : d ≤ (L.map w).sum) :
    ∃ L₁ L₂ : List α, L = L₁ ++ L₂ ∧ d ≤ (L₁.map w).sum ∧ (L₁.map w).sum ≤ 2 * d := by
  rcases exists_append_split_acc w d L 0 hall (Nat.zero_le d) (by simpa using hge) with
    ⟨L₁, L₂, hEq, hlo, hhi⟩
  exact ⟨L₁, L₂, hEq, by simpa using hlo, by simpa using hhi⟩

/-- Union of first components of a list of finset pairs. -/
private def unionFst [DecidableEq V] : List (Finset V × Finset V) → Finset V
  | [] => ∅
  | p :: tl => p.1 ∪ unionFst tl

/-- Union of second components of a list of finset pairs. -/
private def unionSnd [DecidableEq V] : List (Finset V × Finset V) → Finset V
  | [] => ∅
  | p :: tl => p.2 ∪ unionSnd tl

private lemma mem_unionFst_iff [DecidableEq V] {L : List (Finset V × Finset V)} {z : V} :
    z ∈ unionFst L ↔ ∃ p ∈ L, z ∈ p.1 := by
  induction L with
  | nil => simp [unionFst]
  | cons a tl ih =>
    rw [unionFst, mem_union, ih]
    simp

private lemma mem_unionSnd_iff [DecidableEq V] {L : List (Finset V × Finset V)} {h : V} :
    h ∈ unionSnd L ↔ ∃ p ∈ L, h ∈ p.2 := by
  induction L with
  | nil => simp [unionSnd]
  | cons a tl ih =>
    rw [unionSnd, mem_union, ih]
    simp

private lemma mul_card_unionFst_eq_sum [DecidableEq V] (l : ℕ)
    {L : List (Finset V × Finset V)} (hp : L.Pairwise (fun p q ↦ Disjoint p.1 q.1)) :
    l * #(unionFst L) = (L.map fun p ↦ l * #p.1).sum := by
  induction L with
  | nil => simp [unionFst]
  | cons a tl ih =>
    rcases List.pairwise_cons.mp hp with ⟨ha_tl, htl⟩
    have hdisj : Disjoint a.1 (unionFst tl) := by
      refine disjoint_left.mpr fun z hza hztl ↦ ?_
      rcases mem_unionFst_iff.mp hztl with ⟨q, hq, hzq⟩
      exact disjoint_left.mp (ha_tl q hq) hza hzq
    rw [unionFst, card_union_of_disjoint hdisj, Nat.mul_add, ih htl]
    simp

private lemma disjoint_unionFst_of_append [DecidableEq V] {L₁ L₂ : List (Finset V × Finset V)}
    (hp : (L₁ ++ L₂).Pairwise (fun p q ↦ Disjoint p.1 q.1)) :
    Disjoint (unionFst L₁) (unionFst L₂) := by
  have hrel := (List.pairwise_append.mp hp).2.2
  refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  rcases mem_unionFst_iff.mp hz1 with ⟨p, hp1, hzp⟩
  rcases mem_unionFst_iff.mp hz2 with ⟨q, hq2, hzq⟩
  exact disjoint_left.mp (hrel p hp1 q hq2) hzp hzq

private lemma disjoint_unionSnd_of_append [DecidableEq V] {L₁ L₂ : List (Finset V × Finset V)}
    (hp : (L₁ ++ L₂).Pairwise (fun p q ↦ Disjoint p.2 q.2)) :
    Disjoint (unionSnd L₁) (unionSnd L₂) := by
  have hrel := (List.pairwise_append.mp hp).2.2
  refine disjoint_left.mpr fun h hh1 hh2 ↦ ?_
  rcases mem_unionSnd_iff.mp hh1 with ⟨p, hp1, hhp⟩
  rcases mem_unionSnd_iff.mp hh2 with ⟨q, hq2, hhq⟩
  exact disjoint_left.mp (hrel p hp1 q hq2) hhp hhq

/-- A valid piece `(T, K)` for grouping `singleHighComplement G l`: `T ⊆ S`, `K ⊆ H`, and every
high neighbor of any vertex of `T` lies in `K`. -/
private def IsValidPiece [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (p : Finset V × Finset V) : Prop :=
  p.1 ⊆ singleHighComplement G l ∧ p.2 ⊆ highVertices G l ∧
    ∀ z ∈ p.1, ∀ h ∈ highVertices G l, z ∈ openNhbd G {h} → h ∈ p.2

private lemma unionFst_subset_singleHigh [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {L : List (Finset V × Finset V)}
    (hall : ∀ p ∈ L, IsValidPiece G l p) :
    unionFst L ⊆ singleHighComplement G l := by
  intro z hz
  rcases mem_unionFst_iff.mp hz with ⟨p, hp, hzp⟩
  exact (hall p hp).1 hzp

private lemma disjoint_unionFst_openNhbd_sdiff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {L : List (Finset V × Finset V)}
    (hall : ∀ p ∈ L, IsValidPiece G l p) :
    Disjoint (unionFst L) (openNhbd G (highVertices G l \ unionSnd L)) := by
  refine disjoint_left.mpr fun z hzU hzN ↦ ?_
  rcases mem_unionFst_iff.mp hzU with ⟨p, hpL, hzp⟩
  rcases mem_openNhbd_iff.mp hzN with ⟨_, e, he, hze, h, hhInter⟩
  rcases mem_inter.mp hhInter with ⟨hhe, hhDiff⟩
  rcases mem_sdiff.mp hhDiff with ⟨hhH, hhNotSnd⟩
  have hzNotH : z ∉ highVertices G l := (mem_singleHighComplement_iff.mp ((hall p hpL).1 hzp)).1
  have hzh : z ≠ h := fun hEq ↦ hzNotH (hEq ▸ hhH)
  have hzNh : z ∈ openNhbd G {h} := mem_openNhbd_singleton_iff.mpr ⟨hzh, e, he, hze, hhe⟩
  have hhInP : h ∈ p.2 := (hall p hpL).2.2 z hzp h hhH hzNh
  exact hhNotSnd (mem_unionSnd_iff.mpr ⟨p, hpL, hhInP⟩)

/-- Distinct high vertices have disjoint fibers inside `singleHighComplement G l`. -/
private lemma disjoint_singleHigh_fiber [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h₁ h₂ : V}
    (hh₁ : h₁ ∈ highVertices G l) (hh₂ : h₂ ∈ highVertices G l) (hne : h₁ ≠ h₂) :
    Disjoint (singleHighComplement G l ∩ openNhbd G {h₁})
      (singleHighComplement G l ∩ openNhbd G {h₂}) := by
  refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  rcases mem_inter.mp hz1 with ⟨hzS, hzN1⟩
  rcases mem_inter.mp hz2 with ⟨_, hzN2⟩
  have hle1 := (mem_singleHighComplement_iff.mp hzS).2
  have hm1 : h₁ ∈ openNhbd G {z} ∩ highVertices G l :=
    mem_inter.mpr ⟨mem_openNhbd_singleton_comm.mp hzN1, hh₁⟩
  have hm2 : h₂ ∈ openNhbd G {z} ∩ highVertices G l :=
    mem_inter.mpr ⟨mem_openNhbd_singleton_comm.mp hzN2, hh₂⟩
  have hgt : 1 < #(openNhbd G {z} ∩ highVertices G l) := one_lt_card.mpr ⟨h₁, hm1, h₂, hm2, hne⟩
  omega

/-- Each high-vertex fiber `(S ∩ N({h}), {h})` is a valid piece. -/
private lemma isValidPiece_fiber [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {h : V} (hh : h ∈ highVertices G l) :
    IsValidPiece G l (singleHighComplement G l ∩ openNhbd G {h}, {h}) := by
  refine ⟨inter_subset_left, singleton_subset_iff.mpr hh, fun z hz h' hh' hzNh' ↦ ?_⟩
  rcases mem_inter.mp hz with ⟨hzS, hzNh⟩
  by_contra hne
  have hm1 : h ∈ openNhbd G {z} ∩ highVertices G l :=
    mem_inter.mpr ⟨mem_openNhbd_singleton_comm.mp hzNh, hh⟩
  have hm2 : h' ∈ openNhbd G {z} ∩ highVertices G l :=
    mem_inter.mpr ⟨mem_openNhbd_singleton_comm.mp hzNh', hh'⟩
  have hle1 := (mem_singleHighComplement_iff.mp hzS).2
  have hgt : 1 < #(openNhbd G {z} ∩ highVertices G l) :=
    one_lt_card.mpr ⟨h, hm1, h', hm2, fun hEq ↦ hne (mem_singleton.mpr hEq.symm)⟩
  omega

/-- Fiber `S ∩ N({x})` is disjoint from `openNhbd G (H \ {x})`. -/
private lemma disjoint_fiber_openNhbd_sdiff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {x : V} (hxH : x ∈ highVertices G l) :
    Disjoint (singleHighComplement G l ∩ openNhbd G {x})
      (openNhbd G (highVertices G l \ {x})) := by
  have hp := isValidPiece_fiber hxH
  have hd := disjoint_unionFst_openNhbd_sdiff
    (L := [(singleHighComplement G l ∩ openNhbd G {x}, {x})])
    (fun p hm ↦ (List.mem_singleton.mp hm) ▸ hp)
  simpa [unionFst, unionSnd] using hd

/-- Each zero-high-neighbor singleton `({z}, ∅)` for `z ∈ S \ N(H)` is a valid piece. -/
private lemma isValidPiece_zero_singleton [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {z : V}
    (hz : z ∈ singleHighComplement G l \ openNhbd G (highVertices G l)) :
    IsValidPiece G l ({z}, ∅) := by
  rcases mem_sdiff.mp hz with ⟨hzS, hzNotNH⟩
  refine ⟨singleton_subset_iff.mpr hzS, empty_subset _, fun w hw h hhH hwNh ↦ ?_⟩
  rw [mem_singleton.mp hw] at hwNh
  rcases mem_openNhbd_singleton_iff.mp hwNh with ⟨_, e, he, hze, hhe⟩
  have hzNotH : z ∉ highVertices G l := (mem_singleHighComplement_iff.mp hzS).1
  exfalso
  exact hzNotNH (mem_openNhbd_iff.mpr ⟨hzNotH, e, he, hze, h, mem_inter.mpr ⟨hhe, hhH⟩⟩)

/-- Build the canonical piece list covering `S \ openNhbd G A` for any `A ⊆ highVertices G l`. -/
private lemma exists_piece_list_for_sdiff [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) {l : ℕ} (hl : 1 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {A : Finset V} (hAH : A ⊆ highVertices G l)
    (hsmall : ∀ h ∈ highVertices G l \ A,
      l * #(singleHighComplement G l ∩ openNhbd G {h}) ≤ 4 * Fintype.card V) :
    ∃ L : List (Finset V × Finset V),
      L.Pairwise (fun p q ↦ Disjoint p.1 q.1) ∧
      L.Pairwise (fun p q ↦ Disjoint p.2 q.2) ∧
      (∀ p ∈ L, IsValidPiece G l p) ∧
      (∀ p ∈ L, Disjoint p.2 A) ∧
      (∀ p ∈ L, l * #p.1 ≤ 4 * Fintype.card V) ∧
      unionFst L = singleHighComplement G l \ openNhbd G A := by
  classical
  let S := singleHighComplement G l
  let H := highVertices G l
  let S₀ := S \ openNhbd G H
  let L_H : List (Finset V × Finset V) :=
    (H \ A).toList.map fun h ↦ (S ∩ openNhbd G {h}, {h})
  let L_0 : List (Finset V × Finset V) :=
    S₀.toList.map fun z ↦ ({z}, (∅ : Finset V))
  refine ⟨L_H ++ L_0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (nodup_toList (H \ A)).imp_of_mem fun {h₁ h₂} hh₁ hh₂ hne ↦
        disjoint_singleHigh_fiber (mem_sdiff.mp (mem_toList.mp hh₁)).1
          (mem_sdiff.mp (mem_toList.mp hh₂)).1 hne
    · rw [List.pairwise_map]
      exact (nodup_toList S₀).imp fun {z₁ z₂} hne ↦ disjoint_singleton.mpr hne
    · intro p hp q hq
      rcases List.mem_map.mp hp with ⟨h, hh, rfl⟩
      rcases List.mem_map.mp hq with ⟨z, hz, rfl⟩
      have hhH : h ∈ H := (mem_sdiff.mp (mem_toList.mp hh)).1
      rcases mem_sdiff.mp (mem_toList.mp hz) with ⟨hzS, hzNotNH⟩
      refine disjoint_singleton_right.mpr fun hzIn ↦ ?_
      rcases mem_openNhbd_singleton_iff.mp (mem_inter.mp hzIn).2 with ⟨_, e, he, hze, hhe⟩
      exact hzNotNH (mem_openNhbd_iff.mpr
        ⟨(mem_singleHighComplement_iff.mp hzS).1, e, he, hze, h, mem_inter.mpr ⟨hhe, hhH⟩⟩)
  · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (nodup_toList (H \ A)).imp fun {h₁ h₂} hne ↦ disjoint_singleton.mpr hne
    · rw [List.pairwise_map]
      exact (nodup_toList S₀).imp fun _ ↦ disjoint_empty_left _
    · intro p _ q hq
      rcases List.mem_map.mp hq with ⟨_, _, rfl⟩
      exact disjoint_empty_right _
  · intro p hp
    rcases List.mem_append.mp hp with hpH | hp0
    · rcases List.mem_map.mp hpH with ⟨h, hh, rfl⟩
      exact isValidPiece_fiber (mem_sdiff.mp (mem_toList.mp hh)).1
    · rcases List.mem_map.mp hp0 with ⟨z, hz, rfl⟩
      exact isValidPiece_zero_singleton (mem_toList.mp hz)
  · intro p hp
    rcases List.mem_append.mp hp with hpH | hp0
    · rcases List.mem_map.mp hpH with ⟨h, hh, rfl⟩
      exact disjoint_singleton_left.mpr (mem_sdiff.mp (mem_toList.mp hh)).2
    · rcases List.mem_map.mp hp0 with ⟨_, _, rfl⟩
      exact disjoint_empty_left _
  · intro p hp
    rcases List.mem_append.mp hp with hpH | hp0
    · rcases List.mem_map.mp hpH with ⟨h, hh, rfl⟩
      exact hsmall h (mem_toList.mp hh)
    · rcases List.mem_map.mp hp0 with ⟨z, _, rfl⟩
      rw [card_singleton, mul_one]
      have hl_le : l ≤ l ^ 3 := by
        calc l = l * 1 := (mul_one l).symm
          _ ≤ l * l ^ 2 := Nat.mul_le_mul_left l (Nat.one_le_pow 2 l hl)
          _ = l ^ 3 := by ring
      omega
  · ext z
    rw [mem_unionFst_iff, mem_sdiff]
    constructor
    · rintro ⟨p, hp, hzp⟩
      rcases List.mem_append.mp hp with hpH | hp0
      · rcases List.mem_map.mp hpH with ⟨h, hh, rfl⟩
        rcases mem_sdiff.mp (mem_toList.mp hh) with ⟨hhH, hhNotA⟩
        rcases mem_inter.mp hzp with ⟨hzS, hzNh⟩
        refine ⟨hzS, fun hzNA ↦ ?_⟩
        rcases mem_openNhbd_iff.mp hzNA with ⟨_, e, he, hze, a, haInter⟩
        rcases mem_inter.mp haInter with ⟨hae, haA⟩
        have haH : a ∈ H := hAH haA
        have hzNotH : z ∉ H := (mem_singleHighComplement_iff.mp hzS).1
        have hza : z ≠ a := fun hEq ↦ hzNotH (hEq ▸ haH)
        have hzNa : z ∈ openNhbd G {a} := mem_openNhbd_singleton_iff.mpr ⟨hza, e, he, hze, hae⟩
        have hne : h ≠ a := fun hEq ↦ hhNotA (hEq ▸ haA)
        exact disjoint_left.mp (disjoint_singleHigh_fiber hhH haH hne) hzp
          (mem_inter.mpr ⟨hzS, hzNa⟩)
      · rcases List.mem_map.mp hp0 with ⟨w, hw, rfl⟩
        rw [mem_singleton.mp hzp]
        rcases mem_sdiff.mp (mem_toList.mp hw) with ⟨hwS, hwNotNH⟩
        refine ⟨hwS, fun hwNA ↦ ?_⟩
        rcases mem_openNhbd_iff.mp hwNA with ⟨_, e, he, hwe, a, haInter⟩
        rcases mem_inter.mp haInter with ⟨hae, haA⟩
        exact hwNotNH (mem_openNhbd_iff.mpr
          ⟨(mem_singleHighComplement_iff.mp hwS).1, e, he, hwe, a,
            mem_inter.mpr ⟨hae, hAH haA⟩⟩)
    · rintro ⟨hzS, hzNotNA⟩
      by_cases hzNH : z ∈ openNhbd G H
      · rcases mem_openNhbd_iff.mp hzNH with ⟨_, e, he, hze, h, hhInter⟩
        rcases mem_inter.mp hhInter with ⟨hhe, hhH⟩
        have hzNotH : z ∉ H := (mem_singleHighComplement_iff.mp hzS).1
        have hhNotA : h ∉ A := fun hhA ↦ hzNotNA (mem_openNhbd_iff.mpr
          ⟨fun hzA ↦ hzNotH (hAH hzA), e, he, hze, h, mem_inter.mpr ⟨hhe, hhA⟩⟩)
        have hzh : z ≠ h := fun hEq ↦ hzNotH (hEq ▸ hhH)
        have hzNh : z ∈ openNhbd G {h} := mem_openNhbd_singleton_iff.mpr ⟨hzh, e, he, hze, hhe⟩
        refine ⟨(S ∩ openNhbd G {h}, {h}), List.mem_append_left _ (List.mem_map.mpr
          ⟨h, mem_toList.mpr (mem_sdiff.mpr ⟨hhH, hhNotA⟩), rfl⟩), mem_inter.mpr ⟨hzS, hzNh⟩⟩
      · refine ⟨({z}, ∅), List.mem_append_right _ (List.mem_map.mpr
          ⟨z, mem_toList.mpr (mem_sdiff.mpr ⟨hzS, hzNH⟩), rfl⟩), mem_singleton_self z⟩

/-! ### 3. Case Analysis for Hub Set Construction -/

/-- Given a first block `(S₁, H₁)` of size `≥ 4 * |V| / l` and a disjoint valid piece list `L`
of total weight `≥ 12 * |V|`, greedy splitting of `L` contradicts `not_three_partition`. -/
private lemma false_of_first_and_piece_list [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 1 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {S₁ H₁ : Finset V} (hS1 : S₁ ⊆ singleHighComplement G l)
    (hd1 : Disjoint S₁ (openNhbd G (highVertices G l \ H₁)))
    (hc1 : 4 * Fintype.card V ≤ l * #S₁)
    {L : List (Finset V × Finset V)}
    (hp1 : L.Pairwise (fun p q ↦ Disjoint p.1 q.1))
    (hp2 : L.Pairwise (fun p q ↦ Disjoint p.2 q.2))
    (hval : ∀ p ∈ L, IsValidPiece G l p)
    (hle4 : ∀ p ∈ L, l * #p.1 ≤ 4 * Fintype.card V)
    (hdisjS1 : ∀ p ∈ L, Disjoint S₁ p.1)
    (hdisjH1 : ∀ p ∈ L, Disjoint H₁ p.2)
    (hsum3 : 3 * (4 * Fintype.card V) ≤ (L.map fun p ↦ l * #p.1).sum) : False := by
  let n := Fintype.card V
  rcases exists_append_split (fun p ↦ l * #p.1) (4 * n) L hle4 (by dsimp only [n]; omega) with
    ⟨L₂, L₃, hEq, hlo2, hhi2⟩
  subst hEq
  have hsum_app : (L₂.map fun p ↦ l * #p.1).sum + (L₃.map fun p ↦ l * #p.1).sum =
      ((L₂ ++ L₃).map fun p ↦ l * #p.1).sum := by simp [List.map_append, List.sum_append]
  have hlo3 : 4 * n ≤ (L₃.map fun p ↦ l * #p.1).sum := by dsimp only [n] at *; omega
  rcases List.pairwise_append.mp hp1 with ⟨hp1_2, hp1_3, _⟩
  have hc2 : 4 * n ≤ l * #(unionFst L₂) := by rwa [mul_card_unionFst_eq_sum l hp1_2]
  have hc3 : 4 * n ≤ l * #(unionFst L₃) := by rwa [mul_card_unionFst_eq_sum l hp1_3]
  have hS12 : Disjoint S₁ (unionFst L₂) := by
    refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rcases mem_unionFst_iff.mp hz2 with ⟨p, hp, hzp⟩
    exact disjoint_left.mp (hdisjS1 p (List.mem_append_left _ hp)) hz1 hzp
  have hS13 : Disjoint S₁ (unionFst L₃) := by
    refine disjoint_left.mpr fun z hz1 hz3 ↦ ?_
    rcases mem_unionFst_iff.mp hz3 with ⟨p, hp, hzp⟩
    exact disjoint_left.mp (hdisjS1 p (List.mem_append_right _ hp)) hz1 hzp
  have hH12 : Disjoint H₁ (unionSnd L₂) := by
    refine disjoint_left.mpr fun h hh1 hh2 ↦ ?_
    rcases mem_unionSnd_iff.mp hh2 with ⟨p, hp, hhp⟩
    exact disjoint_left.mp (hdisjH1 p (List.mem_append_left _ hp)) hh1 hhp
  have hH13 : Disjoint H₁ (unionSnd L₃) := by
    refine disjoint_left.mpr fun h hh1 hh3 ↦ ?_
    rcases mem_unionSnd_iff.mp hh3 with ⟨p, hp, hhp⟩
    exact disjoint_left.mp (hdisjH1 p (List.mem_append_right _ hp)) hh1 hhp
  exact not_three_partition hsat hE hl hn hS1
    (unionFst_subset_singleHigh fun p hp ↦ hval p (List.mem_append_left _ hp))
    (unionFst_subset_singleHigh fun p hp ↦ hval p (List.mem_append_right _ hp))
    hS12 hS13 (disjoint_unionFst_of_append hp1)
    hH12 hH13 (disjoint_unionSnd_of_append hp2) hd1
    (disjoint_unionFst_openNhbd_sdiff fun p hp ↦ hval p (List.mem_append_left _ hp))
    (disjoint_unionFst_openNhbd_sdiff fun p hp ↦ hval p (List.mem_append_right _ hp))
    hc1 hc2 hc3

/-- Two distinct high vertices `x ≠ y` each with large fiber cover `singleHighComplement G l`
up to `4 * |V| / l`. -/
private lemma sdiff_le_of_two_big_hubs [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 1 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {x y : V} (hxH : x ∈ highVertices G l) (hyH : y ∈ highVertices G l) (hxy : x ≠ y)
    (hxCard : 4 * Fintype.card V ≤ l * #(singleHighComplement G l ∩ openNhbd G {x}))
    (hyCard : 4 * Fintype.card V ≤ l * #(singleHighComplement G l ∩ openNhbd G {y})) :
    l * #(singleHighComplement G l \ openNhbd G {x, y}) ≤ 4 * Fintype.card V := by
  by_contra hgt
  push Not at hgt
  have hAH : ({x, y} : Finset V) ⊆ highVertices G l :=
    insert_subset_iff.mpr ⟨hxH, singleton_subset_iff.mpr hyH⟩
  have hS13 : Disjoint (singleHighComplement G l ∩ openNhbd G {x})
      (singleHighComplement G l \ openNhbd G {x, y}) := by
    refine disjoint_left.mpr fun z hz1 hz3 ↦ (mem_sdiff.mp hz3).2 ?_
    rcases mem_inter.mp hz1 with ⟨hzS, hzNx⟩
    rcases mem_openNhbd_singleton_iff.mp hzNx with ⟨_, e, he, hze, hxe⟩
    have hzNotH : z ∉ highVertices G l := (mem_singleHighComplement_iff.mp hzS).1
    exact mem_openNhbd_iff.mpr ⟨fun hzxy ↦ hzNotH (hAH hzxy), e, he, hze, x,
      mem_inter.mpr ⟨hxe, by simp⟩⟩
  have hS23 : Disjoint (singleHighComplement G l ∩ openNhbd G {y})
      (singleHighComplement G l \ openNhbd G {x, y}) := by
    refine disjoint_left.mpr fun z hz2 hz3 ↦ (mem_sdiff.mp hz3).2 ?_
    rcases mem_inter.mp hz2 with ⟨hzS, hzNy⟩
    rcases mem_openNhbd_singleton_iff.mp hzNy with ⟨_, e, he, hze, hye⟩
    have hzNotH : z ∉ highVertices G l := (mem_singleHighComplement_iff.mp hzS).1
    exact mem_openNhbd_iff.mpr ⟨fun hzxy ↦ hzNotH (hAH hzxy), e, he, hze, y,
      mem_inter.mpr ⟨hye, by simp⟩⟩
  have hd3 : Disjoint (singleHighComplement G l \ openNhbd G {x, y})
      (openNhbd G (highVertices G l \ (highVertices G l \ {x, y}))) := by
    rw [Finset.sdiff_sdiff_eq_self hAH]
    exact sdiff_disjoint
  exact not_three_partition hsat hE hl hn
    inter_subset_left inter_subset_left sdiff_subset
    (disjoint_singleHigh_fiber hxH hyH hxy) hS13 hS23
    (disjoint_singleton.mpr hxy)
    (disjoint_singleton_left.mpr fun hm ↦ (mem_sdiff.mp hm).2 (by simp))
    (disjoint_singleton_left.mpr fun hm ↦ (mem_sdiff.mp hm).2 (by simp))
    (disjoint_fiber_openNhbd_sdiff hxH)
    (disjoint_fiber_openNhbd_sdiff hyH)
    hd3 hxCard hyCard (by omega)

/-- A unique high vertex `x` with large fiber covers `singleHighComplement G l` up to
`12 * |V| / l`. -/
private lemma sdiff_le_of_unique_big_hub [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 1 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {x : V} (hxH : x ∈ highVertices G l)
    (hxCard : 4 * Fintype.card V ≤ l * #(singleHighComplement G l ∩ openNhbd G {x}))
    (hsmall : ∀ h ∈ highVertices G l \ {x},
      l * #(singleHighComplement G l ∩ openNhbd G {h}) ≤ 4 * Fintype.card V) :
    l * #(singleHighComplement G l \ openNhbd G {x}) ≤ 12 * Fintype.card V := by
  by_contra hgt
  push Not at hgt
  rcases exists_piece_list_for_sdiff G hl hn (singleton_subset_iff.mpr hxH) hsmall with
    ⟨L, hp1, hp2, hval, hdisjX, hle4, hUeq⟩
  have hsum3 : 3 * (4 * Fintype.card V) ≤ (L.map fun p ↦ l * #p.1).sum := by
    rw [← mul_card_unionFst_eq_sum l hp1, hUeq]; omega
  refine false_of_first_and_piece_list hsat hE hl hn inter_subset_left
    (disjoint_fiber_openNhbd_sdiff hxH) hxCard hp1 hp2 hval hle4 (fun p hp ↦ ?_)
    (fun p hp ↦ (hdisjX p hp).symm) hsum3
  refine disjoint_left.mpr fun z hz1 hzp ↦ ?_
  have hzDiff : z ∈ singleHighComplement G l \ openNhbd G {x} :=
    hUeq ▸ mem_unionFst_iff.mpr ⟨p, hp, hzp⟩
  exact (mem_sdiff.mp hzDiff).2 (mem_inter.mp hz1).2

/-- When `20 * |V| < l * #(singleHighComplement G l)`, at least one high vertex has fiber of size
at least `4 * |V| / l`. -/
private lemma not_all_small_hubs [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 1 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    (hSlarge : 20 * Fintype.card V < l * #(singleHighComplement G l))
    (hsmall : ∀ h ∈ highVertices G l \ (∅ : Finset V),
      l * #(singleHighComplement G l ∩ openNhbd G {h}) ≤ 4 * Fintype.card V) : False := by
  let n := Fintype.card V
  rcases exists_piece_list_for_sdiff G hl hn (empty_subset _) hsmall with
    ⟨L, hp1, hp2, hval, _, hle4, hUeq⟩
  have hNempty : openNhbd G (∅ : Finset V) = ∅ := by simp [openNhbd_def]
  rw [hNempty, sdiff_empty] at hUeq
  have hsum5 : 5 * (4 * n) ≤ (L.map fun p ↦ l * #p.1).sum := by
    rw [← mul_card_unionFst_eq_sum l hp1, hUeq]; dsimp only [n]; omega
  rcases exists_append_split (fun p ↦ l * #p.1) (4 * n) L hle4 (by omega) with
    ⟨L₁, L_rem, hEq1, hlo1, hhi1⟩
  subst hEq1
  have hsum_app1 : (L₁.map fun p ↦ l * #p.1).sum + (L_rem.map fun p ↦ l * #p.1).sum =
      ((L₁ ++ L_rem).map fun p ↦ l * #p.1).sum := by simp [List.map_append, List.sum_append]
  rcases List.pairwise_append.mp hp1 with ⟨hp1_1, hp1_rem, hrel1⟩
  rcases List.pairwise_append.mp hp2 with ⟨_, hp2_rem, hrel2⟩
  have hc1 : 4 * n ≤ l * #(unionFst L₁) := by rwa [mul_card_unionFst_eq_sum l hp1_1]
  refine false_of_first_and_piece_list hsat hE hl hn
    (unionFst_subset_singleHigh fun p hp ↦ hval p (List.mem_append_left _ hp))
    (disjoint_unionFst_openNhbd_sdiff fun p hp ↦ hval p (List.mem_append_left _ hp))
    hc1 hp1_rem hp2_rem
    (fun p hp ↦ hval p (List.mem_append_right _ hp))
    (fun p hp ↦ hle4 p (List.mem_append_right _ hp))
    (fun p hp ↦ disjoint_left.mpr fun z hz1 hzp ↦ by
      rcases mem_unionFst_iff.mp hz1 with ⟨q, hq, hzq⟩
      exact disjoint_left.mp (hrel1 q hq p hp) hzq hzp)
    (fun p hp ↦ disjoint_left.mpr fun h hh1 hhp ↦ by
      rcases mem_unionSnd_iff.mp hh1 with ⟨q, hq, hhq⟩
      exact disjoint_left.mp (hrel2 q hq p hp) hhq hhp)
    (by dsimp only [n] at *; omega)

/-! ### 4. Main Hub Cover Theorem and First Garbage Set Corollaries -/

/-- In any `C_3^{(3)}`-saturated `3`-uniform hypergraph `G` with `#G.edges ≤ 2 * |V|`, `21 ≤ l`,
and `l ^ 3 ≤ |V|`, there exists a good hub set `A ⊆ highVertices G l` (`1 ≤ #A ≤ 2`) covering all
but at most `20 * |V| / l` vertices of `singleHighComplement G l`. -/
theorem exists_isGoodHubSet [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 21 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) :
    ∃ A : Finset V, IsGoodHubSet G l A := by
  classical
  let n := Fintype.card V
  have hl1 : 1 ≤ l := by omega
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hreal_of_nat : ∀ {k c : ℕ}, c ≤ 20 → l * k ≤ c * n →
      (k : ℝ) ≤ 20 * (n : ℝ) / (l : ℝ) := by
    intro k c hc hlk
    rw [le_div_iff₀ hlR]
    have hmul : k * l ≤ 20 * n := by
      calc k * l = l * k := Nat.mul_comm k l
        _ ≤ c * n := hlk
        _ ≤ 20 * n := Nat.mul_le_mul_right n hc
    exact_mod_cast hmul
  by_cases hSsmall : l * #(singleHighComplement G l) ≤ 20 * n
  · have hHne : (highVertices G l).Nonempty := by
      by_contra hHempty
      rw [not_nonempty_iff_eq_empty] at hHempty
      have hSuniv : singleHighComplement G l = univ := by
        ext v
        simp only [mem_singleHighComplement_iff, hHempty, notMem_empty, not_false_eq_true,
          inter_empty, card_empty, zero_le, and_self, mem_univ]
      have hScard : #(singleHighComplement G l) = n := by rw [hSuniv, card_univ]
      rw [hScard] at hSsmall
      have hn_pos : 1 ≤ n := by
        have : 1 ≤ l ^ 3 := Nat.one_le_pow 3 l hl1
        dsimp only [n]; omega
      have h21 : 21 * n ≤ l * n := Nat.mul_le_mul_right n hl
      omega
    rcases hHne with ⟨x, hxH⟩
    refine ⟨{x}, isGoodHubSet_iff.mpr ⟨singleton_nonempty x, by simp,
      singleton_subset_iff.mpr hxH, ?_⟩⟩
    have hleS : #(singleHighComplement G l \ openNhbd G {x}) ≤ #(singleHighComplement G l) :=
      card_le_card sdiff_subset
    exact hreal_of_nat (le_refl 20) ((Nat.mul_le_mul_left l hleS).trans hSsmall)
  · push Not at hSsmall
    let bigH : Finset V := (highVertices G l).filter fun h ↦
      4 * n ≤ l * #(singleHighComplement G l ∩ openNhbd G {h})
    by_cases hbig2 : 2 ≤ #bigH
    · rcases one_lt_card.mp (by omega : 1 < #bigH) with ⟨x, hxB, y, hyB, hxy⟩
      rcases mem_filter.mp hxB with ⟨hxH, hxCard⟩
      rcases mem_filter.mp hyB with ⟨hyH, hyCard⟩
      refine ⟨{x, y}, isGoodHubSet_iff.mpr ⟨⟨x, by simp⟩, (card_pair hxy).le,
        insert_subset_iff.mpr ⟨hxH, singleton_subset_iff.mpr hyH⟩, ?_⟩⟩
      exact hreal_of_nat (by omega : 4 ≤ 20)
        (sdiff_le_of_two_big_hubs hsat hE hl1 hn hxH hyH hxy hxCard hyCard)
    · by_cases hbig1 : #bigH = 1
      · rcases card_eq_one.mp hbig1 with ⟨x, hxEq⟩
        have hxB : x ∈ bigH := hxEq ▸ mem_singleton_self x
        rcases mem_filter.mp hxB with ⟨hxH, hxCard⟩
        have hsmall : ∀ h ∈ highVertices G l \ {x},
            l * #(singleHighComplement G l ∩ openNhbd G {h}) ≤ 4 * n := by
          intro h hh
          rcases mem_sdiff.mp hh with ⟨hhH, hhNotx⟩
          have hhNotBig : h ∉ bigH := fun hm ↦ hhNotx (hxEq ▸ hm)
          have : ¬ (4 * n ≤ l * #(singleHighComplement G l ∩ openNhbd G {h})) := fun hge ↦
            hhNotBig (mem_filter.mpr ⟨hhH, hge⟩)
          omega
        refine ⟨{x}, isGoodHubSet_iff.mpr ⟨singleton_nonempty x, by simp,
          singleton_subset_iff.mpr hxH, ?_⟩⟩
        exact hreal_of_nat (by omega : 12 ≤ 20)
          (sdiff_le_of_unique_big_hub hsat hE hl1 hn hxH hxCard hsmall)
      · exfalso
        have hbig0 : #bigH = 0 := by omega
        have hbigEmpty : bigH = ∅ := card_eq_zero.mp hbig0
        have hsmall : ∀ h ∈ highVertices G l \ (∅ : Finset V),
            l * #(singleHighComplement G l ∩ openNhbd G {h}) ≤ 4 * n := by
          intro h hh
          have hhH : h ∈ highVertices G l := (mem_sdiff.mp hh).1
          have hhNotBig : h ∉ bigH := hbigEmpty ▸ notMem_empty h
          have : ¬ (4 * n ≤ l * #(singleHighComplement G l ∩ openNhbd G {h})) := fun hge ↦
            hhNotBig (mem_filter.mpr ⟨hhH, hge⟩)
          omega
        exact not_all_small_hubs hsat hE hl1 hn hSsmall hsmall

/-- Under saturation, `#G.edges ≤ 2 * |V|`, `21 ≤ l`, and `l ^ 3 ≤ |V|`, the canonical choice
`hubSet G l` is a good hub set. -/
theorem isGoodHubSet_hubSet [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 21 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) :
    IsGoodHubSet G l (hubSet G l) :=
  hubSet_spec (exists_isGoodHubSet hsat hE hl hn)

/-- Under saturation, `#G.edges ≤ 2 * |V|`, `21 ≤ l`, and `l ^ 3 ≤ |V|`, there exist
`x ∈ highVertices G l` and `y : V` covering all but at most `20 * |V| / l` vertices of
`singleHighComplement G l`. -/
theorem exists_high_pair_sdiff_le [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hsat : G.IsSaturated (looseCycle 3 3)) (hE : #G.edges ≤ 2 * Fintype.card V)
    (hl : 21 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) :
    ∃ x ∈ highVertices G l, ∃ y : V,
      (#(singleHighComplement G l \ openNhbd G {x, y}) : ℝ) ≤
        20 * (Fintype.card V : ℝ) / (l : ℝ) := by
  have hhub := isGoodHubSet_hubSet hsat hE hl hn
  rcases exists_pair_eq_hubSet hhub with ⟨x, hxH, y, _, heq⟩
  refine ⟨x, hxH, y, ?_⟩
  rw [← heq]
  exact (isGoodHubSet_iff.mp hhub).2.2.2

/-- Whenever `hubSet G l` is a good hub set, `#(bfR1 G l) ≤ 20 * |V| / l`. -/
theorem card_bfR1_le_real [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hhub : IsGoodHubSet G l (hubSet G l)) :
    (#(bfR1 G l) : ℝ) ≤ 20 * (Fintype.card V : ℝ) / (l : ℝ) := by
  have hsub : bfR1 G l ⊆ singleHighComplement G l \ openNhbd G (hubSet G l) := by
    intro v hv
    rcases mem_garbageR1_iff.mp (mem_bfR1_iff.mp hv) with ⟨_, hvS, hvNotN⟩
    exact mem_sdiff.mpr ⟨hvS, hvNotN⟩
  have hnat : #(bfR1 G l) ≤ #(singleHighComplement G l \ openNhbd G (hubSet G l)) :=
    card_le_card hsub
  exact (Nat.cast_le.mpr hnat).trans (isGoodHubSet_iff.mp hhub).2.2.2

/-- Whenever `hubSet G l` is a good hub set, `#(bfR1' G l) ≤ 340 * |V| / l`. -/
theorem card_bfR1'_le_real [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    (hhub : IsGoodHubSet G l (hubSet G l)) :
    (#(bfR1' G l) : ℝ) ≤ 340 * (Fintype.card V : ℝ) / (l : ℝ) := by
  have h17 : (#(bfR1' G l) : ℝ) ≤ 17 * (#(bfR1 G l) : ℝ) := by
    exact_mod_cast card_bfR1'_le G l
  have h20 := card_bfR1_le_real hhub
  calc (#(bfR1' G l) : ℝ)
      ≤ 17 * (#(bfR1 G l) : ℝ) := h17
    _ ≤ 17 * (20 * (Fintype.card V : ℝ) / (l : ℝ)) :=
        mul_le_mul_of_nonneg_left h20 (by positivity)
    _ = 340 * (Fintype.card V : ℝ) / (l : ℝ) := by ring

end HubCover

end Papers.arxiv_2202_07149
