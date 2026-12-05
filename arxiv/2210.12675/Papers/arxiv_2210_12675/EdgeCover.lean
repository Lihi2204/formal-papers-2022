module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Sandi Klavzar, R. Prabha,
   Andrew Arokiaraj, "The geodesic cover problem for butterfly networks", arXiv:2210.12675v3,
   https://arxiv.org/abs/2210.12675, DOI: https://doi.org/10.46298/fi.10201. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_12675.HalfCycleDecomp

/-!
# Edge Geodesic Cover and Partition Numbers of Butterfly Networks

Formalization of the inductive isometric cycle partition and
main edge geodesic cover and partition theorems from Section 4 of Paul Manuel, Sandi Klavžar, R.
Prabha, and Andrew Arokiaraj,
*The geodesic cover problem for butterfly networks*
(`geodesic_cover_problem.tex`, arXiv:2210.12675v3, CC0 1.0):

1. **Inductive isometric cycle partition**:
   `exists_isometricCycle_partition_butterflyGraph_ge_two` and
   `exists_isometricCycle_partition_butterflyGraph` partitioning $E(\mathrm{BF}(r))$ into
   $2^{r-1}$ pairwise edge-disjoint isometric cycles of length $4r$.
2. **Main edge geodesic cover and partition theorems**:
   `edgeGeodesicCoverNum_butterflyGraph_eq`, `edgeGeodesicPartitionNum_butterflyGraph_eq`
   (and `_of_two_le`), plus concrete witnesses on `butterflyGraph 2` and `butterflyGraph 3`.

## Main declarations

* `exists_isometricCycle_partition_butterflyGraph_ge_two`,
  `exists_isometricCycle_partition_butterflyGraph`.
* `edgeGeodesicPartitionNum_butterflyGraph_eq_of_two_le`,
  `edgeGeodesicCoverNum_butterflyGraph_eq_of_two_le`, `edgeGeodesicCoverNum_butterflyGraph_eq`,
  `edgeGeodesicPartitionNum_butterflyGraph_eq`, `butterflyGraph_two_edgeGeodesicCover_witness`,
  `butterflyGraph_three_edgeGeodesicCover_witness`.

## Source correspondence

* : `exists_isometricCycle_partition_butterflyGraph_ge_two`,
  `exists_isometricCycle_partition_butterflyGraph`.
* : `edgeGeodesicCoverNum_butterflyGraph_eq`,
  `edgeGeodesicPartitionNum_butterflyGraph_eq` (and `_of_two_le`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. Inductive Step and Isometric Cycle Partition -/

section IsometricCyclePartition

private lemma level_and_bit_last_of_cross_geodesic {r : ℕ} (hr : 1 ≤ r) {s t : Fin r → Bool}
    (hst : s ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ t ⟨r - 1, Nat.sub_lt hr one_pos⟩)
    {W : (butterflyGraph r).Walk (0, s) (0, t)} (hWlen : W.length = 2 * r) :
    (∀ m ≤ r, (W.getVert m).1.1 = m) ∧
    (∀ m, r ≤ m → m ≤ 2 * r → (W.getVert m).1.1 = 2 * r - m) ∧
    (∀ m < r, (W.getVert m).2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ = s ⟨r - 1, Nat.sub_lt hr one_pos⟩) ∧
    (∀ m, r < m → m ≤ 2 * r →
      (W.getVert m).2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ = t ⟨r - 1, Nat.sub_lt hr one_pos⟩) := by
  obtain ⟨wr, hwr, hwr_lev⟩ := exists_level_last_of_bit_last_ne hr hst W
  obtain ⟨mr, hmr_eq, hmr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hwr
  have hm_ge : r ≤ mr := by
    have h1 := natAbs_level_sub_le_length_walk (W.take mr)
    rw [Walk.take_length, min_eq_left hmr_le, hmr_eq, hwr_lev] at h1
    simpa only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast] using h1
  have hm_le : mr ≤ r := by
    have h2 := natAbs_level_sub_le_length_walk (W.drop mr)
    rw [Walk.drop_length, hWlen, hmr_eq, hwr_lev] at h2
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast] at h2; omega
  rw [show mr = r from le_antisymm hm_le hm_ge] at hmr_eq
  have hmid : (W.getVert r).1.1 = r := hmr_eq.symm ▸ hwr_lev
  have h1 : ∀ m ≤ r, (W.getVert m).1.1 = m := fun m hm ↦ by
    have hpre := natAbs_level_sub_le_length_walk (W.take m)
    have hmid_pre := natAbs_level_sub_le_length_walk ((W.drop m).take (r - m))
    rw [Walk.take_length, min_eq_left (by omega : m ≤ W.length)] at hpre
    rw [Walk.take_length, Walk.drop_length, hWlen, min_eq_left (by omega : r - m ≤ 2 * r - m),
      Walk.drop_getVert, Nat.add_sub_of_le hm, hmid] at hmid_pre
    simp only [Fin.val_zero, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast] at hpre
    omega
  have h2 : ∀ m, r ≤ m → m ≤ 2 * r → (W.getVert m).1.1 = 2 * r - m := fun m hrm hm2 ↦ by
    have hmid_suf := natAbs_level_sub_le_length_walk ((W.drop r).take (m - r))
    have hsuf := natAbs_level_sub_le_length_walk (W.drop m)
    rw [Walk.take_length, Walk.drop_length, hWlen, min_eq_left (by omega : m - r ≤ 2 * r - r),
      Walk.drop_getVert, Nat.add_sub_of_le hrm, hmid] at hmid_suf
    rw [Walk.drop_length, hWlen] at hsuf
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast] at hsuf; omega
  refine ⟨h1, h2, fun m hm ↦ ?_, fun m hrm hm2 ↦ ?_⟩
  · refine (walk_eq_bit_last_of_forall_level_ne_last hr (W.take m) fun w hw ↦ ?_).symm.trans
      (by simp)
    obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    rw [Walk.take_length, min_eq_left (by omega : m ≤ W.length)] at hk_le
    rw [Walk.take_getVert, min_eq_right hk_le] at hk_eq; rw [← hk_eq, h1 k (by omega)]; omega
  · refine walk_eq_bit_last_of_forall_level_ne_last hr (W.drop m) fun w hw ↦ ?_
    obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    rw [Walk.drop_length, hWlen] at hk_le; rw [Walk.drop_getVert] at hk_eq
    rw [← hk_eq, h2 (m + k) (by omega) (by omega)]; omega

private lemma proj_adj_level_zero {r : ℕ} (hr : 1 ≤ r) {z x : Fin (r + 1) × (Fin r → Bool)}
    (hz : z.1.1 = 0) (hadj : (butterflyGraph r).Adj z x) :
    butterflyProj r hr z = butterflyProj r hr x := by
  rcases butterflyGraph_adj_iff.mp hadj with ⟨hx_lev, hbit⟩ | ⟨_, _⟩
  · ext1
    · ext; simp [butterflyProj_apply, hz, hx_lev]
    · funext i; simp only [butterflyProj_apply]
      exact (hbit ⟨i.1 + 1, by omega⟩ (by dsimp; omega)).symm
  · omega

private lemma dist_proj_add_one_le_walk {r : ℕ} {b : Bool}
    {u : Fin (r + 1) × (Fin r → Bool)} {z : Fin (r + 2) × (Fin (r + 1) → Bool)} (hz0 : z.1.1 = 0)
    (q : (butterflyGraph (r + 1)).Walk z (butterflySubEmbed (r + 1) (Nat.succ_pos r) b u)) :
    (butterflyGraph r).dist (butterflyProj (r + 1) (Nat.succ_pos r) z) u + 1 ≤ q.length := by
  let v := butterflySubEmbed (r + 1) (Nat.succ_pos r) b u
  have hne : z ≠ v := fun h ↦ by
    have h1 := one_le_level_butterflySubEmbed (r + 1) (Nat.succ_pos r) b u
    change v.1.1 ≥ 1 at h1; rw [← h, hz0] at h1; omega
  obtain ⟨y, hzy, q', hq'⟩ := Walk.not_nil_iff.mp (Walk.not_nil_of_ne (p := q) hne)
  have hproj := proj_adj_level_zero (Nat.succ_pos r) hz0 hzy
  have hdist :
      (butterflyGraph r).dist (butterflyProj (r + 1) (Nat.succ_pos r) z) u ≤ q'.length := by
    have hpr := dist_butterflyProj_le (r + 1) (Nat.succ_pos r)
      ((connected_butterflyGraph (r + 1)) y v)
    change (butterflyGraph r).dist (butterflyProj (r + 1) (Nat.succ_pos r) y)
      (butterflyProj (r + 1) (Nat.succ_pos r) v) ≤ _ at hpr
    rw [← hproj, butterflyProj_butterflySubEmbed] at hpr; exact hpr.trans (dist_le q')
  have hlen : q.length = q'.length + 1 := by simp [hq']
  omega

private lemma sum_dist_level_zero_of_bit_last_ne {r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ w₀ : Fin (r + 1) × (Fin r → Bool)} (hℓ : u₁.1.1 = u₂.1.1) (hw₀ : w₀.1.1 = 0)
    (hbit : u₁.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ u₂.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩) :
    2 * r ≤ (butterflyGraph r).dist u₁ w₀ + (butterflyGraph r).dist w₀ u₂ := by
  by_cases hbw : w₀.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ = u₁.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩
  · have d1 := natAbs_level_sub_le_dist u₁ w₀
    have d2 := sub_level_add_le_dist_of_bit_last_ne hr (hbw ▸ hbit); rw [hw₀] at d1 d2; omega
  · have d1 := sub_level_add_le_dist_of_bit_last_ne hr (Ne.symm hbw)
    have d2 := natAbs_level_sub_le_dist w₀ u₂; rw [hw₀] at d1 d2; omega

private lemma dist_bridgeWalk_antipodal {r : ℕ} (hr : 1 ≤ r) {s t : Fin r → Bool}
    (hst : s ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ t ⟨r - 1, Nat.sub_lt hr one_pos⟩)
    {W : (butterflyGraph r).Walk (0, s) (0, t)} (hWlen : W.length = 2 * r)
    {k : ℕ} (hk : k ≤ 2 * r) : 2 * (r + 1) ≤ (butterflyGraph (r + 1)).dist
      (butterflySubEmbed (r + 1) (Nat.succ_pos r) false (W.getVert k))
      (butterflySubEmbed (r + 1) (Nat.succ_pos r) true (W.getVert (2 * r - k))) := by
  let u₁ := W.getVert k; let u₂ := W.getVert (2 * r - k)
  let v₁ := butterflySubEmbed (r + 1) (Nat.succ_pos r) false u₁
  let v₂ := butterflySubEmbed (r + 1) (Nat.succ_pos r) true u₂
  obtain ⟨q, hq⟩ := (connected_butterflyGraph (r + 1)).exists_walk_length_eq_dist v₁ v₂; rw [← hq]
  have hbit0 : v₁.2 ⟨0, Nat.succ_pos r⟩ ≠ v₂.2 ⟨0, Nat.succ_pos r⟩ := by
    dsimp only [v₁, v₂]; rw [butterflySubEmbed_bit_zero, butterflySubEmbed_bit_zero]; decide
  obtain ⟨z, hz, hz0⟩ := exists_level_zero_of_bit_zero_ne (r := r + 1) (Nat.succ_pos r) hbit0 q
  obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
  let w₀ : Fin (r + 1) × (Fin r → Bool) := butterflyProj (r + 1) (Nat.succ_pos r) z
  have hw₀_lev : w₀.1.1 = 0 := by simp [w₀, butterflyProj_apply, hz0]
  have hq₁_bound : (butterflyGraph r).dist u₁ w₀ + 1 ≤ q₁.length := by
    have h := dist_proj_add_one_le_walk hz0 q₁.reverse
    simpa [w₀, SimpleGraph.dist_comm, Walk.length_reverse] using h
  have hq₂_bound : (butterflyGraph r).dist w₀ u₂ + 1 ≤ q₂.length := dist_proj_add_one_le_walk hz0 q₂
  obtain ⟨hlev1, hlev2, hbit1, hbit2⟩ := level_and_bit_last_of_cross_geodesic hr hst hWlen
  have hsum_r : 2 * r ≤ (butterflyGraph r).dist u₁ w₀ + (butterflyGraph r).dist w₀ u₂ := by
    rcases lt_trichotomy k r with hkr | hkr_eq | hrk
    · have hl1 := hlev1 k (by omega); have hl2 := hlev2 (2 * r - k) (by omega) (by omega)
      exact sum_dist_level_zero_of_bit_last_ne hr (by dsimp [u₁, u₂]; omega) hw₀_lev
        (by dsimp [u₁, u₂]; rw [hbit1 k hkr, hbit2 (2 * r - k) (by omega) (by omega)]; exact hst)
    · subst hkr_eq
      have hl1 : u₁.1.1 = k := hlev1 k le_rfl
      have hl2 : u₂.1.1 = k := by
        rw [show u₂ = W.getVert (2 * k - k) from rfl, show 2 * k - k = k by omega]; exact hl1
      have d1 := natAbs_level_sub_le_dist u₁ w₀; have d2 := natAbs_level_sub_le_dist w₀ u₂
      rw [hl1, hw₀_lev] at d1; rw [hl2, hw₀_lev] at d2; omega
    · have hl1 := hlev2 k (by omega) hk; have hl2 := hlev1 (2 * r - k) (by omega)
      exact sum_dist_level_zero_of_bit_last_ne hr (by dsimp [u₁, u₂]; omega) hw₀_lev
        (by dsimp [u₁, u₂]; rw [hbit2 k hrk hk, hbit1 (2 * r - k) (by omega)]; exact hst.symm)
  rw [Walk.length_append]; omega

private lemma bridgeCycle_isIsometricCycle {r : ℕ} (hr : 1 ≤ r) (c : Bool) {s t : Fin r → Bool}
    (hst : s ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ t ⟨r - 1, Nat.sub_lt hr one_pos⟩)
    {W : (butterflyGraph r).Walk (0, s) (0, t)} (hW : W.IsPath) (hWlen : W.length = 2 * r) :
    ((bridgeWalk c false W).append (bridgeWalk c true W).reverse).IsIsometricCycle := by
  have hst' : s ≠ t := fun h ↦ hst (congrFun h ⟨r - 1, Nat.sub_lt hr one_pos⟩)
  let C := (bridgeWalk c false W).append (bridgeWalk c true W).reverse
  have hC_len : C.length = 2 * (2 * (r + 1)) := by simp [C, length_bridgeWalk, hWlen]; ring
  refine isIsometricCycle_of_antipodal_dist (bridgeCycle_isCycle c hst' hW) hC_len fun m hm ↦ ?_
  have hPf_len : (bridgeWalk c false W).length = 2 * r + 2 := by rw [length_bridgeWalk, hWlen]
  have hQt_len : (bridgeWalk c true W).length = 2 * r + 2 := by rw [length_bridgeWalk, hWlen]
  have hleft : C.getVert m = (bridgeWalk c false W).getVert m := by
    dsimp only [C]; rw [Walk.getVert_append]; split_ifs <;> [rfl; omega]
  have hright : C.getVert (m + 2 * (r + 1)) = (bridgeWalk c true W).getVert (2 * r + 2 - m) := by
    dsimp only [C]; rw [Walk.getVert_append]; split_ifs
    · omega
    · rw [Walk.getVert_reverse, hPf_len, hQt_len]; congr 1; omega
  rw [hleft, hright]; rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Walk.getVert_zero, Nat.sub_zero, ← hQt_len, Walk.getVert_length]
    have hidx : (⟨r, by omega⟩ : Fin (r + 1)) = (⟨r - 1, Nat.sub_lt hr one_pos⟩ : Fin r).succ := by
      ext; simp; omega
    have hbit : ((0 : Fin (r + 2)), prependBit c s).2 ⟨r, by omega⟩ ≠
        ((0 : Fin (r + 2)), prependBit c t).2 ⟨r, by omega⟩ := by
      change prependBit c s ⟨r, by omega⟩ ≠ prependBit c t ⟨r, by omega⟩
      rw [hidx, prependBit_succ, prependBit_succ]; exact hst
    simpa [two_mul] using sub_level_add_le_dist_of_bit_last_ne (r := r + 1) (Nat.succ_pos r) hbit
  · rw [show m = (m - 1) + 1 by omega, show 2 * r + 2 - ((m - 1) + 1) = (2 * r - (m - 1)) + 1 by
      omega, getVert_bridgeWalk_succ c false W (by omega),
      getVert_bridgeWalk_succ c true W (by omega)]
    exact dist_bridgeWalk_antipodal hr hst hWlen (by omega)

private lemma subEmbed_butterflyProj_of_level_ne_zero {r : ℕ}
    {a : Fin (r + 2) × (Fin (r + 1) → Bool)} (ha0 : a.1.1 ≠ 0) :
    butterflySubEmbed (r + 1) (Nat.succ_pos r) (a.2 0)
      (butterflyProj (r + 1) (Nat.succ_pos r) a) = a := by
  ext1
  · ext; rw [butterflySubEmbed_apply, butterflyProj_apply]; dsimp; omega
  · funext i; cases i using Fin.cases with
    | zero => rw [butterflySubEmbed_apply]; rfl
    | succ j => rw [butterflySubEmbed_apply, butterflyProj_apply]; exact congrArg a.2 (Fin.ext rfl)

private lemma mem_edgeSet_bridgeCycle_of_sub {r : ℕ} (c b : Bool) {s t : Fin r → Bool}
    (W : (butterflyGraph r).Walk (0, s) (0, t))
    {e₀ : Sym2 (Fin (r + 1) × (Fin r → Bool))} (he₀ : e₀ ∈ W.edges) :
    Sym2.map (butterflySubEmbed (r + 1) (Nat.succ_pos r) b) e₀ ∈
      ((bridgeWalk c false W).append (bridgeWalk c true W).reverse).edgeSet := by
  rw [mem_edgeSet_append_reverse_iff]; cases b
  · exact Or.inl ((mem_edgeSet_bridgeWalk_iff c false W _).mpr (Or.inr (Or.inr ⟨e₀, he₀, rfl⟩)))
  · exact Or.inr ((mem_edgeSet_bridgeWalk_iff c true W _).mpr (Or.inr (Or.inr ⟨e₀, he₀, rfl⟩)))

private lemma mem_edgeSet_bridgeCycle_of_zero {r : ℕ} (c b : Bool) {s t : Fin r → Bool}
    (W : (butterflyGraph r).Walk (0, s) (0, t)) {x : Fin r → Bool} (hx : x = s ∨ x = t) :
    s((0, prependBit c x), butterflySubEmbed (r + 1) (Nat.succ_pos r) b (0, x)) ∈
      ((bridgeWalk c false W).append (bridgeWalk c true W).reverse).edgeSet := by
  rw [mem_edgeSet_append_reverse_iff]; cases b <;> rcases hx with rfl | rfl
  · exact Or.inl ((mem_edgeSet_bridgeWalk_iff c false W _).mpr (Or.inl rfl))
  · exact Or.inl ((mem_edgeSet_bridgeWalk_iff c false W _).mpr (Or.inr (Or.inl rfl)))
  · exact Or.inr ((mem_edgeSet_bridgeWalk_iff c true W _).mpr (Or.inl rfl))
  · exact Or.inr ((mem_edgeSet_bridgeWalk_iff c true W _).mpr (Or.inr (Or.inl rfl)))

private lemma mem_bridgeCycle_cases {r : ℕ} (c : Bool) {s t : Fin r → Bool}
    (W : (butterflyGraph r).Walk (0, s) (0, t))
    {e : Sym2 (Fin (r + 2) × (Fin (r + 1) → Bool))}
    (he : e ∈ ((bridgeWalk c false W).append (bridgeWalk c true W).reverse).edgeSet) :
    (∃ (x : Fin r → Bool) (b : Bool), (x = s ∨ x = t) ∧
      e = s((0, prependBit c x), butterflySubEmbed (r + 1) (Nat.succ_pos r) b (0, x))) ∨
    (∃ (b : Bool) (e₀ : Sym2 (Fin (r + 1) × (Fin r → Bool))), e₀ ∈ W.edges ∧
      e = Sym2.map (butterflySubEmbed (r + 1) (Nat.succ_pos r) b) e₀) := by
  rw [mem_edgeSet_append_reverse_iff] at he; rcases he with hP | hQ
  · rw [mem_edgeSet_bridgeWalk_iff] at hP; rcases hP with rfl | rfl | ⟨e₀, he₀, rfl⟩ <;>
      [exact Or.inl ⟨s, false, Or.inl rfl, rfl⟩; exact Or.inl ⟨t, false, Or.inr rfl, rfl⟩;
       exact Or.inr ⟨false, e₀, he₀, rfl⟩]
  · rw [mem_edgeSet_bridgeWalk_iff] at hQ; rcases hQ with rfl | rfl | ⟨e₀, he₀, rfl⟩ <;>
      [exact Or.inl ⟨s, true, Or.inl rfl, rfl⟩; exact Or.inl ⟨t, true, Or.inr rfl, rfl⟩;
       exact Or.inr ⟨true, e₀, he₀, rfl⟩]

private lemma bridgeCycle_disjoint {r : ℕ}
    {s t : Fin (2 ^ (r - 1)) → (Fin r → Bool)}
    {P Q : ∀ i : Fin (2 ^ (r - 1)), (butterflyGraph r).Walk (0, s i) (0, t i)}
    (hbij : Function.Bijective
      (fun x : Fin (2 ^ (r - 1)) × Bool ↦ if x.2 then t x.1 else s x.1))
    (hiso : ∀ i, ((P i).append (Q i).reverse).IsIsometricCycle)
    (hdisj : Pairwise fun i j ↦
      Disjoint ((P i).append (Q i).reverse).edgeSet ((P j).append (Q j).reverse).edgeSet)
    {idx₁ idx₂ : Fin (2 ^ (r - 1))} {col₁ col₂ : Bool}
    (hkc : idx₁ ≠ idx₂ ∨ col₁ ≠ col₂) :
    Disjoint
      ((bridgeWalk col₁ false (if col₁ then Q idx₁ else P idx₁)).append
        (bridgeWalk col₁ true (if col₁ then Q idx₁ else P idx₁)).reverse).edgeSet
      ((bridgeWalk col₂ false (if col₂ then Q idx₂ else P idx₂)).append
        (bridgeWalk col₂ true (if col₂ then Q idx₂ else P idx₂)).reverse).edgeSet := by
  rw [Set.disjoint_left]; intro e he₁ he₂
  have not_zero_eq_sub : ∀ {b : Bool} {x y : Fin (r + 1) × (Fin r → Bool)}
      {z : Fin (r + 1) → Bool} {w : Fin (r + 2) × (Fin (r + 1) → Bool)},
      s((0, z), w) = Sym2.map (butterflySubEmbed (r + 1) (Nat.succ_pos r) b) s(x, y) →
      False := fun {b x y _ _} heq ↦ by
    rw [Sym2.map_mk, Sym2.eq_iff] at heq; rcases heq with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      [exact subEmbed_ne_level_zero b x _ h0.symm; exact subEmbed_ne_level_zero b y _ h0.symm]
  rcases mem_bridgeCycle_cases col₁ (if col₁ then Q idx₁ else P idx₁) he₁ with
      ⟨x₁, b₁, hx₁, rfl⟩ | ⟨b₁, e₀₁, he₀₁, rfl⟩ <;>
    rcases mem_bridgeCycle_cases col₂ (if col₂ then Q idx₂ else P idx₂) he₂ with
      ⟨x₂, b₂, hx₂, heq⟩ | ⟨b₂, e₀₂, he₀₂, heq⟩
  · rw [Sym2.eq_iff] at heq; rcases heq with ⟨hleft, _⟩ | ⟨hleft, _⟩
    · obtain ⟨hcol, hx⟩ := prependBit_inj (congrArg Prod.snd hleft)
      have hidx : idx₁ = idx₂ := by
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
        · exact congrArg Prod.fst (hbij.1 (a₁ := (idx₁, false)) (a₂ := (idx₂, false)) hx)
        · exact congrArg Prod.fst (hbij.1 (a₁ := (idx₁, false)) (a₂ := (idx₂, true)) hx)
        · exact congrArg Prod.fst (hbij.1 (a₁ := (idx₁, true)) (a₂ := (idx₂, false)) hx)
        · exact congrArg Prod.fst (hbij.1 (a₁ := (idx₁, true)) (a₂ := (idx₂, true)) hx)
      exact hkc.elim (fun h ↦ h hidx) (fun h ↦ h hcol)
    · exact subEmbed_ne_level_zero b₂ (0, x₂) _ hleft.symm
  · induction e₀₂ using Sym2.ind with | _ x y => exact not_zero_eq_sub heq
  · induction e₀₁ using Sym2.ind with | _ x y => exact not_zero_eq_sub heq.symm
  · induction e₀₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₀₂ using Sym2.ind with | _ u₂ v₂ =>
    have hbit0 : b₁ = b₂ := by
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;>
      · have hb := congrFun (congrArg Prod.snd h) ⟨0, Nat.succ_pos r⟩
        rw [butterflySubEmbed_bit_zero, butterflySubEmbed_bit_zero] at hb; exact hb
    subst hbit0
    have he₀ : s(u₁, v₁) = s(u₂, v₂) :=
      Sym2.map.injective (butterflySubEmbed (r + 1) (Nat.succ_pos r) b₁).injective heq
    by_cases hidx : idx₁ = idx₂
    · have hcol : col₁ ≠ col₂ := hkc.resolve_left (not_not.mpr hidx)
      have htrail := (hiso idx₁).1.isTrail.edges_nodup
      rw [Walk.edges_append, List.nodup_append'] at htrail
      have hdisjPQ : (P idx₁).edges.Disjoint (Q idx₁).edges := by
        simpa [Walk.edges_reverse] using htrail.2.2
      cases col₁ <;> cases col₂
      · exact hcol rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at he₀₁ he₀₂
        exact hdisjPQ he₀₁ (hidx ▸ he₀ ▸ he₀₂)
      · simp only [Bool.false_eq_true, ↓reduceIte] at he₀₁ he₀₂
        exact hdisjPQ (hidx ▸ he₀ ▸ he₀₂) he₀₁
      · exact hcol rfl
    · have hm₁ : s(u₁, v₁) ∈ ((P idx₁).append (Q idx₁).reverse).edgeSet := by
        rw [mem_edgeSet_append_reverse_iff]
        cases col₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he₀₁ <;>
          [exact Or.inl he₀₁; exact Or.inr he₀₁]
      have hm₂ : s(u₁, v₁) ∈ ((P idx₂).append (Q idx₂).reverse).edgeSet := by
        rw [he₀, mem_edgeSet_append_reverse_iff]
        cases col₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at he₀₂ <;>
          [exact Or.inl he₀₂; exact Or.inr he₀₂]
      exact Set.disjoint_left.mp (hdisj hidx) hm₁ hm₂

private lemma halfCycleDecomp_succ {r : ℕ} (hr : 2 ≤ r) (ih : HasHalfCycleDecomp r) :
    HasHalfCycleDecomp (r + 1) := by
  obtain ⟨s, t, P, Q, hbit, hlen, hiso, hvert, hdisj, hcov⟩ := (hasHalfCycleDecomp_iff r).mp ih
  have hr1 : 1 ≤ r := by omega
  have hbij : Function.Bijective
      (fun x : Fin (2 ^ (r - 1)) × Bool ↦ if x.2 then t x.1 else s x.1) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun σ ↦ by
      obtain ⟨i, hi | hi⟩ := hvert σ <;> [exact ⟨(i, false), hi.symm⟩; exact ⟨(i, true), hi.symm⟩],
      by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
         rw [← Nat.pow_succ]; congr 1; omega⟩
  have hPQ_geo : ∀ i : Fin (2 ^ (r - 1)), (P i).IsGeodesic ∧ (Q i).IsGeodesic := fun i ↦ by
    have hlenC : ((P i).append (Q i).reverse).length = 4 * r := by
      simp [(hlen i).1, (hlen i).2]; ring
    have hdist : (butterflyGraph r).dist (0, s i) (0, t i) = 2 * r := by
      have h0 : ((P i).append (Q i).reverse).getVert 0 = (0, s i) := Walk.getVert_zero _
      have h2r : ((P i).append (Q i).reverse).getVert (2 * r) = (0, t i) := by
        rw [Walk.getVert_append]; simp [(hlen i).1]
      have hd := (hiso i).2 0 (2 * r) (Nat.zero_le _) (by omega); rw [h0, h2r, hlenC] at hd; omega
    rw [Walk.isGeodesic_iff, Walk.isGeodesic_iff]
    exact ⟨(hlen i).1.trans hdist.symm, (hlen i).2.trans hdist.symm⟩
  have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
    cases r with | zero => omega | succ m => simp [Nat.pow_succ, mul_comm]
  let idx : Fin (2 ^ r) → Fin (2 ^ (r - 1)) := fun k ↦ ⟨k.1 / 2, by omega⟩
  let col : Fin (2 ^ r) → Bool := fun k ↦ decide (k.1 % 2 = 1)
  let sNew : Fin (2 ^ r) → (Fin (r + 1) → Bool) := fun k ↦ prependBit (col k) (s (idx k))
  let tNew : Fin (2 ^ r) → (Fin (r + 1) → Bool) := fun k ↦ prependBit (col k) (t (idx k))
  let W_of : ∀ k : Fin (2 ^ r), (butterflyGraph r).Walk (0, s (idx k)) (0, t (idx k)) := fun k ↦
    if col k then Q (idx k) else P (idx k)
  let PNew : ∀ k : Fin (2 ^ r), (butterflyGraph (r + 1)).Walk (0, sNew k) (0, tNew k) := fun k ↦
    bridgeWalk (col k) false (W_of k)
  let QNew : ∀ k : Fin (2 ^ r), (butterflyGraph (r + 1)).Walk (0, sNew k) (0, tNew k) := fun k ↦
    bridgeWalk (col k) true (W_of k)
  have mk_k_spec : ∀ (i : Fin (2 ^ (r - 1))) (b : Bool),
      ∃ k : Fin (2 ^ r), idx k = i ∧ col k = b := fun i b ↦
    ⟨⟨2 * i.1 + b.toNat, by cases b <;> simp <;> omega⟩,
     by ext; dsimp [idx]; cases b <;> simp; omega, by dsimp [col]; cases b <;> simp⟩
  refine (hasHalfCycleDecomp_iff (r + 1)).mpr ⟨sNew, tNew, PNew, QNew, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; refine ⟨by omega, ?_⟩
    obtain ⟨h_lt, hne⟩ := hbit (idx k)
    have hidx : (⟨r, by omega⟩ : Fin (r + 1)) = (⟨r - 1, h_lt⟩ : Fin r).succ := by ext; simp; omega
    change prependBit (col k) (s (idx k)) ⟨r, by omega⟩ ≠
      prependBit (col k) (t (idx k)) ⟨r, by omega⟩
    rw [hidx, prependBit_succ, prependBit_succ]; exact hne
  · intro k; refine ⟨?_, ?_⟩ <;>
    · dsimp only [PNew, QNew]; rw [length_bridgeWalk]
      cases hc : col k <;> simp [W_of, hc, (hlen (idx k)).1, (hlen (idx k)).2] <;> ring
  · intro k; obtain ⟨_, hne⟩ := hbit (idx k)
    have hW_path : (W_of k).IsPath := by
      cases hc : col k <;> (dsimp only [W_of]; rw [hc])
      · exact (hPQ_geo (idx k)).1.isPath
      · exact (hPQ_geo (idx k)).2.isPath
    have hW_len : (W_of k).length = 2 * r := by
      cases hc : col k <;> simp [W_of, hc, (hlen (idx k)).1, (hlen (idx k)).2]
    exact bridgeCycle_isIsometricCycle hr1 (col k) hne hW_path hW_len
  · intro σ; obtain ⟨i, hi | hi⟩ := hvert (fun j : Fin r ↦ σ j.succ) <;>
      obtain ⟨k, hidx, hcol⟩ := mk_k_spec i (σ 0)
    · exact ⟨k, Or.inl (by dsimp only [sNew]; rw [hidx, hcol, ← hi]; exact eq_prependBit_tail σ)⟩
    · exact ⟨k, Or.inr (by dsimp only [tNew]; rw [hidx, hcol, ← hi]; exact eq_prependBit_tail σ)⟩
  · intro k₁ k₂ hk
    have hkc : idx k₁ ≠ idx k₂ ∨ col k₁ ≠ col k₂ := by
      by_contra h; push Not at h; apply hk; ext
      have h1v := congrArg Fin.val h.1; dsimp [idx] at h1v
      have h2 : col k₁ = col k₂ := h.2; dsimp [col] at h2
      have hlt1 := Nat.mod_lt k₁.1 two_pos; have hlt2 := Nat.mod_lt k₂.1 two_pos
      rcases (by omega : k₁.1 % 2 = 0 ∨ k₁.1 % 2 = 1) with m1 | m1 <;>
        rcases (by omega : k₂.1 % 2 = 0 ∨ k₂.1 % 2 = 1) with m2 | m2 <;> simp_all <;> omega
    exact bridgeCycle_disjoint hbij hiso hdisj hkc
  · intro e he; induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he
      have hdir : ∀ {a b : Fin (r + 2) × (Fin (r + 1) → Bool)},
          (butterflyGraph (r + 1)).Adj a b → b.1.1 = a.1.1 + 1 →
          ∃ k : Fin (2 ^ r), s(a, b) ∈ ((PNew k).append (QNew k).reverse).edgeSet := by
        intro a b hadj hab_lev
        have hbit : ∀ i : Fin (r + 1), i.1 ≠ a.1.1 → b.2 i = a.2 i := by
          rcases butterflyGraph_adj_iff.mp hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h; omega]
        by_cases ha0 : a.1.1 = 0
        · let s_a : Fin r → Bool := fun i ↦ a.2 i.succ
          have ha_eq : a = (0, prependBit (a.2 0) s_a) :=
            Prod.ext (Fin.ext ha0) (eq_prependBit_tail a.2)
          have hb_eq : b = butterflySubEmbed (r + 1) (Nat.succ_pos r) (b.2 0) (0, s_a) := by
            ext1
            · ext; rw [butterflySubEmbed_apply]; simp [hab_lev, ha0]
            · funext i; cases i using Fin.cases with
              | zero => rw [butterflySubEmbed_apply]; rfl
              | succ j =>
                rw [butterflySubEmbed_apply]
                simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
                exact hbit j.succ (by simp [Fin.val_succ, ha0])
          obtain ⟨i, hi⟩ := hvert s_a; obtain ⟨k, hidx, hcol⟩ := mk_k_spec i (a.2 0); refine ⟨k, ?_⟩
          have hmem := mem_edgeSet_bridgeCycle_of_zero (col k) (b.2 0) (W_of k)
            (x := s_a) (by rw [hidx]; exact hi)
          dsimp only [PNew, QNew, sNew, tNew]; rw [hcol] at hmem ⊢; rw [← ha_eq, ← hb_eq] at hmem
          exact hmem
        · let b₀ := a.2 0; have hb_bit0 : b.2 0 = b₀ := hbit 0 (by simpa using Ne.symm ha0)
          let a₀ := butterflyProj (r + 1) (Nat.succ_pos r) a
          let b₀' := butterflyProj (r + 1) (Nat.succ_pos r) b
          have ha_emb := subEmbed_butterflyProj_of_level_ne_zero ha0
          have hb_emb : butterflySubEmbed (r + 1) (Nat.succ_pos r) b₀ b₀' = b := by
            have h1 := subEmbed_butterflyProj_of_level_ne_zero (a := b) (by omega)
            rwa [hb_bit0] at h1
          have hadj₀ : (butterflyGraph r).Adj a₀ b₀' := by
            have hrel := (butterflySubEmbed (r + 1) (Nat.succ_pos r) b₀).map_rel_iff
              (a := a₀) (b := b₀')
            rw [ha_emb, hb_emb] at hrel; exact hrel.mp hadj
          obtain ⟨i, hi⟩ := hcov s(a₀, b₀') hadj₀; rw [mem_edgeSet_append_reverse_iff] at hi
          have hsub_cov : ∀ (c₀ : Bool), s(a₀, b₀') ∈ (if c₀ then Q i else P i).edges →
              ∃ k : Fin (2 ^ r), s(a, b) ∈ ((PNew k).append (QNew k).reverse).edgeSet := by
            intro c₀ hc₀; obtain ⟨k, hidx, hcol⟩ := mk_k_spec i c₀; refine ⟨k, ?_⟩
            have hw : s(a₀, b₀') ∈ (W_of k).edges := by
              dsimp only [W_of]; rw [hcol, hidx]; exact hc₀
            have hmem := mem_edgeSet_bridgeCycle_of_sub (col k) b₀ (W_of k) hw
            rw [Sym2.map_mk, ha_emb, hb_emb] at hmem; exact hmem
          rcases hi with hiP | hiQ
          · exact hsub_cov false hiP
          · exact hsub_cov true hiQ
      rcases butterflyGraph_adj_iff.mp he with ⟨hv, _⟩ | ⟨hu, _⟩
      · exact hdir he hv
      · obtain ⟨k, hk⟩ := hdir he.symm hu; exact ⟨k, by simpa [Sym2.eq_swap] using hk⟩

private lemma hasHalfCycleDecomp_of_two_le (r : ℕ) (hr : 2 ≤ r) : HasHalfCycleDecomp r := by
  induction r, hr using Nat.le_induction with
  | base => exact hasHalfCycleDecomp_two
  | succ k hk ih => exact halfCycleDecomp_succ hk ih

/-- Strengthened inductive isometric cycle partition of `butterflyGraph r` for `2 ≤ r`:
`E(butterflyGraph r)` is partitioned by a `Finset` of `2 ^ (r - 1)` pairwise edge-disjoint
isometric cycles of length `4 * r`, each visiting two distinct vertices at level `0` (at index `0`
and index `2 * r`). -/
theorem exists_isometricCycle_partition_butterflyGraph_ge_two (r : ℕ) (hr : 2 ≤ r) :
    ∃ S : Finset (Σ u : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u u),
      S.card = 2 ^ (r - 1) ∧
      (∀ c ∈ S, c.2.IsIsometricCycle ∧ c.2.length = 4 * r ∧
        c.1.1.1 = 0 ∧ (c.2.getVert (2 * r)).1.1 = 0 ∧ c.1 ≠ c.2.getVert (2 * r)) ∧
      ((S : Set (Σ u, (butterflyGraph r).Walk u u)).Pairwise
        fun c₁ c₂ ↦ Disjoint c₁.2.edgeSet c₂.2.edgeSet) ∧
      (⋃ c ∈ S, c.2.edgeSet) = (butterflyGraph r).edgeSet := by
  classical
  obtain ⟨s, t, P, Q, hbit, hlen, hiso, _, hdisj, hcov⟩ :=
    (hasHalfCycleDecomp_iff r).mp (hasHalfCycleDecomp_of_two_le r hr)
  let cyc : Fin (2 ^ (r - 1)) → Σ u : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u u :=
    fun i ↦ ⟨(0, s i), (P i).append (Q i).reverse⟩
  have hcyc_inj : Function.Injective cyc := by
    intro i j hij; by_contra hne
    have he_mem : s((0, s i), ((P i).append (Q i).reverse).snd) ∈
        ((P i).append (Q i).reverse).edgeSet :=
      Walk.mem_edgeSet.mpr (Walk.mk_start_snd_mem_edges (hiso i).isCycle.not_nil)
    have hsame : ((P i).append (Q i).reverse).edgeSet = ((P j).append (Q j).reverse).edgeSet :=
      congrArg (fun x : Σ u, (butterflyGraph r).Walk u u ↦ x.2.edgeSet) hij
    rw [hsame] at he_mem
    exact Set.disjoint_left.mp (hdisj hne)
      (Walk.mem_edgeSet.mpr (Walk.mk_start_snd_mem_edges (hiso i).isCycle.not_nil)) he_mem
  let S := Finset.univ.image cyc
  refine ⟨S, Finset.card_image_of_injective _ hcyc_inj |>.trans (Finset.card_fin _), ?_, ?_, ?_⟩
  · intro c hc; rw [Finset.mem_image] at hc; obtain ⟨i, -, rfl⟩ := hc
    have hget : ((P i).append (Q i).reverse).getVert (2 * r) = (0, t i) := by
      rw [Walk.getVert_append]; simp [(hlen i).1]
    have hne : ((0 : Fin (r + 1)), s i) ≠ (0, t i) := fun h ↦ by
      obtain ⟨h_lt, hbit_ne⟩ := hbit i; exact hbit_ne (congrFun (congrArg Prod.snd h) ⟨r - 1, h_lt⟩)
    refine ⟨hiso i, ?_, rfl, ?_, ?_⟩
    · simp [cyc, (hlen i).1, (hlen i).2]; ring
    · dsimp only [cyc]; rw [hget]; rfl
    · dsimp only [cyc]; rw [hget]; exact hne
  · intro c₁ hc₁ c₂ hc₂ hne; rw [Finset.mem_coe, Finset.mem_image] at hc₁ hc₂
    obtain ⟨i, -, rfl⟩ := hc₁; obtain ⟨j, -, rfl⟩ := hc₂
    exact hdisj (fun h ↦ hne (congrArg cyc h))
  · ext e; refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · rw [Set.mem_iUnion₂] at he; obtain ⟨c, _, hec⟩ := he; exact c.2.edgeSet_subset_edgeSet hec
    · obtain ⟨i, hi⟩ := hcov e he; rw [Set.mem_iUnion₂]
      exact ⟨cyc i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩

/-- **Inductive isometric cycle partition**: for `3 ≤ r`, the edge
set of `butterflyGraph r` is partitioned by a `Finset` of `2 ^ (r - 1)` pairwise edge-disjoint
isometric cycles of length `4 * r`, each containing two distinct vertices at level `0`. -/
theorem exists_isometricCycle_partition_butterflyGraph (r : ℕ) (hr : 3 ≤ r) :
    ∃ S : Finset (Σ u : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u u),
      S.card = 2 ^ (r - 1) ∧
      (∀ c ∈ S, c.2.IsIsometricCycle ∧ c.2.length = 4 * r ∧
        c.1.1.1 = 0 ∧ (c.2.getVert (2 * r)).1.1 = 0 ∧ c.1 ≠ c.2.getVert (2 * r)) ∧
      ((S : Set (Σ u, (butterflyGraph r).Walk u u)).Pairwise
        fun c₁ c₂ ↦ Disjoint c₁.2.edgeSet c₂.2.edgeSet) ∧
      (⋃ c ∈ S, c.2.edgeSet) = (butterflyGraph r).edgeSet :=
  exists_isometricCycle_partition_butterflyGraph_ge_two r (by omega)

end IsometricCyclePartition

/-! ### 2. Main Edge Geodesic Cover and Partition Theorems and Witnesses -/

section MainTheorems

/-- For `2 ≤ r`, the edge geodesic partition number of `butterflyGraph r` equals `2 ^ r`. -/
theorem edgeGeodesicPartitionNum_butterflyGraph_eq_of_two_le (r : ℕ) (hr : 2 ≤ r) :
    (butterflyGraph r).edgeGeodesicPartitionNum = 2 ^ r := by
  obtain ⟨S, hcard, hS, hdisj, hcov⟩ := exists_isometricCycle_partition_butterflyGraph_ge_two r hr
  have hup : (butterflyGraph r).edgeGeodesicPartitionNum ≤ 2 * S.card :=
    edgeGeodesicPartitionNum_le_two_mul_of_finset_cycle_partition S
      (fun c hc ↦ ⟨(hS c hc).1, ⟨2 * r, by rw [(hS c hc).2.1]; ring⟩⟩) hdisj hcov.symm.subset
  have hpow : 2 * 2 ^ (r - 1) = 2 ^ r := by
    cases r with | zero => omega | succ m => simp [Nat.pow_succ, mul_comm]
  rw [hcard, hpow] at hup; exact le_antisymm hup (two_pow_le_edgeGeodesicPartitionNum r hr)

/-- For `2 ≤ r`, the edge geodesic cover number of `butterflyGraph r` equals `2 ^ r`. -/
theorem edgeGeodesicCoverNum_butterflyGraph_eq_of_two_le (r : ℕ) (hr : 2 ≤ r) :
    (butterflyGraph r).edgeGeodesicCoverNum = 2 ^ r :=
  le_antisymm ((edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum (butterflyGraph r)).trans_eq
    (edgeGeodesicPartitionNum_butterflyGraph_eq_of_two_le r hr))
    (two_pow_le_edgeGeodesicCoverNum r hr)

/-- **Main edge geodesic cover theorem**: for every `r ≥ 3`,
`(butterflyGraph r).edgeGeodesicCoverNum = 2 ^ r`. -/
theorem edgeGeodesicCoverNum_butterflyGraph_eq (r : ℕ) (hr : 3 ≤ r) :
    (butterflyGraph r).edgeGeodesicCoverNum = 2 ^ r :=
  edgeGeodesicCoverNum_butterflyGraph_eq_of_two_le r (by omega)

/-- **Main edge geodesic partition theorem**: for every `r ≥ 3`,
`(butterflyGraph r).edgeGeodesicPartitionNum = 2 ^ r`. -/
theorem edgeGeodesicPartitionNum_butterflyGraph_eq (r : ℕ) (hr : 3 ≤ r) :
    (butterflyGraph r).edgeGeodesicPartitionNum = 2 ^ r :=
  edgeGeodesicPartitionNum_butterflyGraph_eq_of_two_le r (by omega)

/-- **Concrete witness on `butterflyGraph 2`**: `butterflyGraph 2` has `16` `(2, 4)`-edges and
satisfies `edgeGeodesicCoverNum = 4` and `edgeGeodesicPartitionNum = 4`. -/
theorem butterflyGraph_two_edgeGeodesicCover_witness :
    (Finset.univ.filter (IsTwoFourEdge 2)).card = 16 ∧
      (butterflyGraph 2).edgeGeodesicCoverNum = 4 ∧
      (butterflyGraph 2).edgeGeodesicPartitionNum = 4 :=
  ⟨by simpa using card_twoFourEdges_eq 2 le_rfl,
    by simpa using edgeGeodesicCoverNum_butterflyGraph_eq_of_two_le 2 le_rfl,
    by simpa using edgeGeodesicPartitionNum_butterflyGraph_eq_of_two_le 2 le_rfl⟩

/-- **Concrete witness on `butterflyGraph 3`**: `butterflyGraph 3` has `32` `(2, 4)`-edges
(out of `48` edges), exhibits both a `(2, 4)`-edge and a `(4, 4)`-edge, and satisfies
`edgeGeodesicCoverNum = 8` and `edgeGeodesicPartitionNum = 8`. -/
theorem butterflyGraph_three_edgeGeodesicCover_witness :
    (Finset.univ.filter (IsTwoFourEdge 3)).card = 32 ∧
      IsTwoFourEdge 3 s((0, fun _ ↦ false), (1, fun _ ↦ false)) ∧
      ¬ IsTwoFourEdge 3 s((1, fun _ ↦ false), (2, fun _ ↦ false)) ∧
      (butterflyGraph 3).edgeGeodesicCoverNum = 8 ∧
      (butterflyGraph 3).edgeGeodesicPartitionNum = 8 := by
  refine ⟨by simpa using card_twoFourEdges_eq 3 (by decide), ?_, ?_,
    by simpa using edgeGeodesicCoverNum_butterflyGraph_eq 3 (by decide),
    by simpa using edgeGeodesicPartitionNum_butterflyGraph_eq 3 (by decide)⟩
  · rw [isTwoFourEdge_iff_boundary_level (by decide)]; exact ⟨by decide, Or.inl rfl⟩
  · rw [isTwoFourEdge_iff_boundary_level (by decide)]; intro ⟨_, h⟩; simp at h

end MainTheorems

end Papers.arxiv_2210_12675
