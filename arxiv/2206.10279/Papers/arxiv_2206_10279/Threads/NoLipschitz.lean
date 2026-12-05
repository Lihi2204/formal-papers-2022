module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Hájek, Andrés Quilis, "A complete
   metric space without non-trivial separable Lipschitz retracts", arXiv:2206.10279,
   https://arxiv.org/abs/2206.10279, DOI: https://doi.org/10.1016/j.jfa.2023.109941. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10279.Threads.Basic

/-!
# Diagonal Non-Existence of Lipschitz Maps Between Threads

This module formalizes the small-gaps predicate and the diagonal non-existence theorem for
Lipschitz maps between threads (`\label{nolipschitzmap}`, Section 2.2) from Petr Hájek and
Andrés Quilis, *A complete metric space without non-trivial separable Lipschitz retracts*
(`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `HasSmallGaps`, `hasSmallGaps_def`: the property that a thread `S` has at most `k` gaps of
  length strictly greater than `γ k` for every `k : ℕ`.
- `hasSmallGaps_of_enum`: deriving `HasSmallGaps` from a decreasing gap enumeration bounded
  pointwise by `γ`.
- `hasSmallGaps_subthread`: inheritance of `HasSmallGaps` by closed subthreads.
- `hasSmallGaps_mono`: monotonicity of `HasSmallGaps` in the sequence `γ`.
- `hasSmallGaps_of_gapLength_lt`: bounding all gap lengths of `S` when `γ 0 < r`.
- `exists_seq_no_lipschitzWith_of_no_interval`: generalized diagonal theorem for families of
  threads of positive Lebesgue measure with empty interior and constants `0 < K' ≤ K`.
- `exists_seq_no_lipschitzWith`: exact-paper diagonal non-existence theorem for threads with
  infinitely many gaps in every intersecting open
  interval and constants `1 ≤ K' ≤ K`.

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 2.2 (`\label{nolipschitzmap}`, lines 530–596): `HasSmallGaps`,
    `exists_seq_no_lipschitzWith_of_no_interval`, `exists_seq_no_lipschitzWith`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_10279

open MeasureTheory
open scoped NNReal

/-! ### Small-Gaps Predicate -/

/-- A thread `S` has small gaps bounded by `γ : ℕ → ℝ` if for every `k : ℕ`, there do not exist
`k + 1` distinct gaps of `S` of length strictly greater than `γ k`. -/
def HasSmallGaps (S : RThread) (γ : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ¬ ∃ f : Fin (k + 1) → S.Point × S.Point,
    Function.Injective f ∧ ∀ i, S.IsGap (f i).1 (f i).2 ∧ γ k < dist (f i).1 (f i).2

theorem hasSmallGaps_def (S : RThread) (γ : ℕ → ℝ) :
    HasSmallGaps S γ ↔ ∀ k : ℕ, ¬ ∃ f : Fin (k + 1) → S.Point × S.Point,
      Function.Injective f ∧ ∀ i, S.IsGap (f i).1 (f i).2 ∧ γ k < dist (f i).1 (f i).2 :=
  Iff.rfl

/-- If `C : ℕ → S.Point × S.Point` enumerates all gaps of `S` with decreasing lengths bounded
pointwise by `γ`, then `HasSmallGaps S γ`. -/
theorem hasSmallGaps_of_enum {S : RThread} {γ : ℕ → ℝ} {C : ℕ → S.Point × S.Point}
    (henum : ∀ p q : S.Point, S.IsGap p q → ∃ k, C k = (p, q))
    (hanti : Antitone fun k ↦ dist (C k).1 (C k).2)
    (hle : ∀ k, dist (C k).1 (C k).2 ≤ γ k) :
    HasSmallGaps S γ := by
  intro k ⟨f, hf_inj, hf⟩
  let m : Fin (k + 1) → ℕ := fun i ↦ Classical.choose (henum (f i).1 (f i).2 (hf i).1)
  have hm_eq : ∀ i, C (m i) = f i :=
    fun i ↦ Classical.choose_spec (henum (f i).1 (f i).2 (hf i).1)
  have hm_lt : ∀ i, m i < k := fun i ↦ by
    by_contra! hge
    have h1 : dist (f i).1 (f i).2 ≤ dist (C k).1 (C k).2 := by
      simpa only [hm_eq i] using hanti hge
    linarith [(hf i).2, hle k]
  let g : Fin (k + 1) → Fin k := fun i ↦ ⟨m i, hm_lt i⟩
  have hg_inj : Function.Injective g := fun i₁ i₂ h ↦
    hf_inj (by rw [← hm_eq i₁, ← hm_eq i₂, Fin.mk.inj h])
  have hcard := Fintype.card_le_of_injective g hg_inj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Every closed subthread `[p, q]_T` (`p < q`) inherits `HasSmallGaps` from `T`. -/
theorem hasSmallGaps_subthread {T : RThread} {γ : ℕ → ℝ} (hT : HasSmallGaps T γ)
    {p q : T.Point} (hpq : p < q) : HasSmallGaps (T.subthread p q hpq) γ := by
  intro k ⟨f, hf_inj, hf⟩
  let iso := T.subthreadIso p q hpq
  let g : Fin (k + 1) → T.Point × T.Point := fun i ↦ ((iso.symm (f i).1).1, (iso.symm (f i).2).1)
  refine hT k ⟨g, fun i₁ i₂ h ↦ hf_inj ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · have h1 : iso.symm (f i₁).1 = iso.symm (f i₂).1 :=
      Subtype.ext (congrArg Prod.fst h)
    have h2 : iso.symm (f i₁).2 = iso.symm (f i₂).2 :=
      Subtype.ext (congrArg Prod.snd h)
    exact Prod.ext (iso.symm.injective h1) (iso.symm.injective h2)
  · refine (T.isGap_subthreadIso_iff hpq).mp ?_
    dsimp only [iso]
    simpa only [IsometryEquiv.apply_symm_apply] using (hf i).1
  · have hd : dist (g i).1 (g i).2 = dist (f i).1 (f i).2 := by
      dsimp only [g]
      rw [← Subtype.dist_eq, iso.symm.dist_eq]
    rw [hd]
    exact (hf i).2

/-- `HasSmallGaps` is monotone with respect to pointwise larger sequences. -/
theorem hasSmallGaps_mono {S : RThread} {γ₁ γ₂ : ℕ → ℝ}
    (hS : HasSmallGaps S γ₁) (hle : ∀ k, γ₁ k ≤ γ₂ k) : HasSmallGaps S γ₂ :=
  fun k ⟨f, hf_inj, hf⟩ ↦ hS k ⟨f, hf_inj, fun i ↦ ⟨(hf i).1, (hle k).trans_lt (hf i).2⟩⟩

/-- If `HasSmallGaps S γ` and `γ 0 < r`, then every gap of `S` has length strictly less
than `r`. -/
theorem hasSmallGaps_of_gapLength_lt {S : RThread} {γ : ℕ → ℝ} {r : ℝ}
    (hS : HasSmallGaps S γ) (hr : γ 0 < r) :
    ∀ p q : S.Point, S.IsGap p q → dist p q < r := by
  intro p q hpq
  by_contra! hle
  exact hS 0 ⟨fun _ ↦ (p, q), fun _ _ _ ↦ Fin.ext (by omega),
    fun _ ↦ ⟨hpq, hr.trans_le hle⟩⟩

/-! ### Diagonal Non-Existence Construction -/

private theorem exists_gap_not_subset_iUnion_Ioo {U : RThread} {ε : ℝ}
    (hvol : ENNReal.ofReal ε < MeasureTheory.volume U.carrier)
    (hint : interior U.carrier = ∅)
    {m : ℕ} (u v : Fin m → ℝ)
    (hD : MeasureTheory.volume (⋃ i : Fin m, Set.Ioo (u i) (v i)) < ENNReal.ofReal ε) :
    ∃ p q : U.Point, U.IsGap p q ∧
      ¬ Set.Ioo p.val q.val ⊆ ⋃ i : Fin m, Set.Ioo (u i) (v i) := by
  classical
  let D : Set ℝ := ⋃ i : Fin m, Set.Ioo (u i) (v i)
  let E : Finset ℝ := Finset.univ.image u ∪ Finset.univ.image v
  let S : Set ℝ := (U.carrier \ D) \ (E : Set ℝ)
  have hE_vol : MeasureTheory.volume (E : Set ℝ) = 0 := E.finite_toSet.measure_zero _
  have hS_pos : 0 < MeasureTheory.volume S := by
    rw [pos_iff_ne_zero]
    intro hS0
    have hsub : U.carrier ⊆ S ∪ (D ∪ (E : Set ℝ)) := by
      intro x hx
      by_cases hxD : x ∈ D
      · exact Or.inr (Or.inl hxD)
      · by_cases hxE : x ∈ (E : Set ℝ)
        · exact Or.inr (Or.inr hxE)
        · exact Or.inl ⟨⟨hx, hxD⟩, hxE⟩
    have hle : MeasureTheory.volume U.carrier ≤ MeasureTheory.volume D := by
      calc MeasureTheory.volume U.carrier
          ≤ MeasureTheory.volume (S ∪ (D ∪ (E : Set ℝ))) := measure_mono hsub
        _ ≤ MeasureTheory.volume S + MeasureTheory.volume (D ∪ (E : Set ℝ)) :=
            measure_union_le _ _
        _ ≤ MeasureTheory.volume S + (MeasureTheory.volume D + MeasureTheory.volume (E : Set ℝ)) :=
            add_le_add le_rfl (measure_union_le _ _)
        _ = MeasureTheory.volume D := by rw [hS0, hE_vol, zero_add, add_zero]
    exact not_lt_of_ge hle (hD.trans hvol)
  let A : Fin (E.card + 1) → Set ℝ := fun k ↦ {t ∈ S | (E.filter (· < t)).card = k.val}
  have hSA : S ⊆ ⋃ k : Fin (E.card + 1), A k := fun t ht ↦ by
    have hlt : (E.filter (· < t)).card < E.card + 1 :=
      Nat.lt_succ_of_le (Finset.card_filter_le _ _)
    exact Set.mem_iUnion.mpr ⟨⟨(E.filter (· < t)).card, hlt⟩, ht, rfl⟩
  have hk_ex : ∃ k : Fin (E.card + 1), MeasureTheory.volume (A k) ≠ 0 := by
    by_contra! hzero
    exact hS_pos.ne' (le_bot_iff.mp ((measure_mono hSA).trans_eq (measure_iUnion_null hzero)))
  obtain ⟨k, hk_ne⟩ := hk_ex
  have hA_nontriv : (A k).Nontrivial := by
    rw [← Set.not_subsingleton_iff]
    intro hsub
    exact hk_ne (hsub.measure_zero _)
  obtain ⟨a, ha, b, hb, hab⟩ := hA_nontriv
  have hxy_ex : ∃ x y : ℝ, x ∈ A k ∧ y ∈ A k ∧ x < y := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, ha, hb, hlt⟩
    · exact ⟨b, a, hb, ha, hgt⟩
  obtain ⟨x, y, hxA, hyA, hxy⟩ := hxy_ex
  have hE_disj : ∀ e ∈ E, ¬ (x < e ∧ e < y) := by
    intro e he ⟨hxe, hey⟩
    have hsub : E.filter (· < x) ⊆ E.filter (· < y) := fun z hz ↦ by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hxy⟩
    have hss : E.filter (· < x) ⊂ E.filter (· < y) :=
      (Finset.ssubset_iff_of_subset hsub).mpr
        ⟨e, Finset.mem_filter.mpr ⟨he, hey⟩, fun hzx ↦
          not_lt_of_gt hxe (Finset.mem_filter.mp hzx).2⟩
    have hcard := Finset.card_lt_card hss
    linarith [hxA.2, hyA.2]
  have hD_disj : Disjoint (Set.Ioo x y) D := by
    rw [Set.disjoint_left]
    intro t ht htD
    rw [Set.mem_iUnion] at htD
    obtain ⟨i, hti⟩ := htD
    have hui_E : u i ∈ E :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hvi_E : v i ∈ E :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hu_le : u i ≤ x := by
      by_contra! hxu
      exact hE_disj (u i) hui_E ⟨hxu, hti.1.trans ht.2⟩
    have hu_lt : u i < x := lt_of_le_of_ne hu_le fun h ↦ hxA.1.2 (h ▸ hui_E)
    have hv_ge : y ≤ v i := by
      by_contra! hvy
      exact hE_disj (v i) hvi_E ⟨ht.1.trans hti.2, hvy⟩
    exact hxA.1.1.2 (Set.mem_iUnion.mpr ⟨i, hu_lt, hxy.trans_le hv_ge⟩)
  have hnot_sub : ¬ Set.Ioo x y ⊆ U.carrier := by
    intro hsub
    have hm : (x + y) / 2 ∈ interior U.carrier :=
      interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
    rw [hint] at hm
    exact hm
  obtain ⟨z, hz_Ioo, hz_not⟩ := Set.not_subset.mp hnot_sub
  have hSL_bdd : BddAbove (U.carrier ∩ Set.Iic z) := ⟨z, fun _ h ↦ h.2⟩
  have hSR_bdd : BddBelow (U.carrier ∩ Set.Ici z) := ⟨z, fun _ h ↦ h.2⟩
  have hp_mem := (U.isClosed_carrier.inter isClosed_Iic).csSup_mem
    ⟨x, hxA.1.1.1, hz_Ioo.1.le⟩ hSL_bdd
  have hq_mem := (U.isClosed_carrier.inter isClosed_Ici).csInf_mem
    ⟨y, hyA.1.1.1, hz_Ioo.2.le⟩ hSR_bdd
  let p : U.Point := ⟨_, hp_mem.1⟩
  let q : U.Point := ⟨_, hq_mem.1⟩
  have hpz : p.val < z := lt_of_le_of_ne hp_mem.2 fun h ↦ hz_not (h ▸ p.mem)
  have hzq : z < q.val := lt_of_le_of_ne hq_mem.2 fun h ↦ hz_not (h.symm ▸ q.mem)
  have hgap : U.IsGap p q := (U.isGap_iff p q).mpr ⟨RThread.Point.lt_iff.mpr (hpz.trans hzq),
    fun w ↦ by
      by_cases hwz : w.val ≤ z
      exacts [Or.inl (le_csSup hSL_bdd ⟨w.mem, hwz⟩),
        Or.inr (csInf_le hSR_bdd ⟨w.mem, le_of_not_ge hwz⟩)]⟩
  have hxp : x ≤ p.val := le_csSup hSL_bdd ⟨hxA.1.1.1, hz_Ioo.1.le⟩
  have hqy : q.val ≤ y := csInf_le hSR_bdd ⟨hyA.1.1.1, hz_Ioo.2.le⟩
  refine ⟨p, q, hgap, fun hsub ↦ ?_⟩
  have hmid_pq : (p.val + q.val) / 2 ∈ Set.Ioo p.val q.val :=
    ⟨by linarith [hpz.trans hzq], by linarith [hpz.trans hzq]⟩
  have hmid_xy : (p.val + q.val) / 2 ∈ Set.Ioo x y :=
    ⟨hxp.trans_lt hmid_pq.1, hmid_pq.2.trans_le hqy⟩
  exact Set.disjoint_left.mp hD_disj hmid_xy (hsub hmid_pq)

private theorem sum_half_pow_le_one (k : ℕ) :
    ∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
  have h_eq : ∀ n : ℕ, ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h_eq]
  linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) k]

private noncomputable def chooseGapNotSubset (U : RThread) (D : Set ℝ) : U.Point × U.Point :=
  let _ := Classical.propDecidable
  if h : ∃ p q : U.Point, U.IsGap p q ∧ ¬ Set.Ioo p.val q.val ⊆ D then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (U.zero, U.endpoint)

private theorem chooseGapNotSubset_spec {U : RThread} {D : Set ℝ}
    (h : ∃ p q : U.Point, U.IsGap p q ∧ ¬ Set.Ioo p.val q.val ⊆ D) :
    U.IsGap (chooseGapNotSubset U D).1 (chooseGapNotSubset U D).2 ∧
      ¬ Set.Ioo (chooseGapNotSubset U D).1.val (chooseGapNotSubset U D).2.val ⊆ D := by
  dsimp only [chooseGapNotSubset]
  split_ifs
  exact Classical.choose_spec (Classical.choose_spec h)

private noncomputable def chainStep {k : ℕ} (K : ℝ≥0) (U : RThread) (f : Fin k → ℝ) :
    List (Fin k) → (U.Point × U.Point) × List (ℝ × ℝ)
  | [] => (chooseGapNotSubset U ∅, [])
  | j :: l =>
    let prev := chainStep K U f l
    let r := (K : ℝ) * f j
    let ivs := (prev.1.2.val - r, prev.1.1.val + r) :: prev.2
    (chooseGapNotSubset U (⋃ e ∈ ivs, Set.Ioo e.1 e.2), ivs)

private theorem chainStep_spec {k : ℕ} {K : ℝ≥0} (hK : (0 : ℝ) < K) {U : RThread} {ε : ℝ}
    (hε : 0 < ε) (hvol : ENNReal.ofReal ε < MeasureTheory.volume U.carrier)
    (hint : interior U.carrier = ∅)
    (f : Fin k → ℝ)
    (hf : ∀ j : Fin k, 0 < f j ∧ f j < (1 / 2 : ℝ) ^ (j.val + 2) * (K : ℝ)⁻¹ * ε) :
    ∀ l : List (Fin k), l.Nodup →
      U.IsGap (chainStep K U f l).1.1 (chainStep K U f l).1.2 ∧
      ¬ Set.Ioo (chainStep K U f l).1.1.val (chainStep K U f l).1.2.val ⊆
        (⋃ e ∈ (chainStep K U f l).2, Set.Ioo e.1 e.2) ∧
      MeasureTheory.volume (⋃ e ∈ (chainStep K U f l).2, Set.Ioo e.1 e.2) ≤
        ENNReal.ofReal (∑ j ∈ l.toFinset, 2 * ((K : ℝ) * f j)) := by
  classical
  intro l hl
  induction l with
  | nil =>
    have hD_lt : MeasureTheory.volume (⋃ i : Fin 0, Set.Ioo (0 : ℝ) 0) < ENNReal.ofReal ε := by
      simpa using ENNReal.ofReal_pos.mpr hε
    have hex := exists_gap_not_subset_iUnion_Ioo hvol hint (fun _ : Fin 0 ↦ (0 : ℝ))
      (fun _ : Fin 0 ↦ (0 : ℝ)) hD_lt
    have hex' : ∃ p q : U.Point, U.IsGap p q ∧ ¬ Set.Ioo p.val q.val ⊆ ∅ := by
      simpa using hex
    have hspec := chooseGapNotSubset_spec hex'
    refine ⟨hspec.1, by simpa [chainStep] using hspec.2, ?_⟩
    simp [chainStep]
  | cons j l ih =>
    obtain ⟨hj_not, hl_nodup⟩ := List.nodup_cons.mp hl
    obtain ⟨hgap_l, hnot_l, hvol_l⟩ := ih hl_nodup
    set prev := chainStep K U f l
    set r := (K : ℝ) * f j
    set ivs := (prev.1.2.val - r, prev.1.1.val + r) :: prev.2
    have hr_pos : 0 < r := mul_pos hK (hf j).1
    have hgap_lt : prev.1.1.val < prev.1.2.val := RThread.Point.lt_iff.mp hgap_l.1
    have hD_eq : (⋃ e ∈ ivs, Set.Ioo e.1 e.2) =
        sweeping prev.1.1.val prev.1.2.val r ∪ (⋃ e ∈ prev.2, Set.Ioo e.1 e.2) := by
      ext x
      simp [ivs, sweeping_def]
    have hsum_nonneg : 0 ≤ ∑ x ∈ l.toFinset, 2 * ((K : ℝ) * f x) :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg two_pos.le (mul_nonneg hK.le (hf x).1.le)
    have hvol_ivs : MeasureTheory.volume (⋃ e ∈ ivs, Set.Ioo e.1 e.2) ≤
        ENNReal.ofReal (∑ x ∈ (j :: l).toFinset, 2 * ((K : ℝ) * f x)) := by
      have hj_notin_fin : j ∉ l.toFinset := by simpa using hj_not
      have hfin_eq : (j :: l).toFinset = insert j l.toFinset := by
        ext x; simp
      calc MeasureTheory.volume (⋃ e ∈ ivs, Set.Ioo e.1 e.2)
          ≤ MeasureTheory.volume (sweeping prev.1.1.val prev.1.2.val r) +
              MeasureTheory.volume (⋃ e ∈ prev.2, Set.Ioo e.1 e.2) := by
            rw [hD_eq]; exact measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * r) + ENNReal.ofReal (∑ x ∈ l.toFinset, 2 * ((K : ℝ) * f x)) :=
            add_le_add (volume_sweeping_lt hgap_lt hr_pos).le hvol_l
        _ = ENNReal.ofReal (2 * r + ∑ x ∈ l.toFinset, 2 * ((K : ℝ) * f x)) :=
            (ENNReal.ofReal_add (by linarith) hsum_nonneg).symm
        _ = ENNReal.ofReal (∑ x ∈ (j :: l).toFinset, 2 * ((K : ℝ) * f x)) := by
            rw [hfin_eq, Finset.sum_insert hj_notin_fin]
    have hsum_lt : ∑ x ∈ (j :: l).toFinset, 2 * ((K : ℝ) * f x) < ε := by
      have hne : (j :: l).toFinset.Nonempty := ⟨j, by simp⟩
      have hterm_lt : ∀ x : Fin k, 2 * ((K : ℝ) * f x) < (1 / 2 : ℝ) ^ (x.val + 1) * ε := by
        intro x
        have hx := (hf x).2
        have hmul : 2 * ((K : ℝ) * f x) <
            2 * ((K : ℝ) * ((1 / 2 : ℝ) ^ (x.val + 2) * (K : ℝ)⁻¹ * ε)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hx hK) two_pos
        have hsimp : 2 * ((K : ℝ) * ((1 / 2 : ℝ) ^ (x.val + 2) * (K : ℝ)⁻¹ * ε)) =
            (1 / 2 : ℝ) ^ (x.val + 1) * ε := by
          rw [pow_succ']
          field_simp [hK.ne']
        exact hsimp ▸ hmul
      calc ∑ x ∈ (j :: l).toFinset, 2 * ((K : ℝ) * f x)
          < ∑ x ∈ (j :: l).toFinset, (1 / 2 : ℝ) ^ (x.val + 1) * ε :=
            Finset.sum_lt_sum_of_nonempty hne fun x _ ↦ hterm_lt x
        _ ≤ ∑ x : Fin k, (1 / 2 : ℝ) ^ (x.val + 1) * ε :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦ by positivity
        _ = (∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ (m + 1)) * ε := by
            rw [Fin.sum_univ_eq_sum_range (fun m ↦ (1 / 2 : ℝ) ^ (m + 1) * ε), ← Finset.sum_mul]
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (sum_half_pow_le_one k) hε.le
        _ = ε := one_mul ε
    have hvol_lt : MeasureTheory.volume (⋃ e ∈ ivs, Set.Ioo e.1 e.2) < ENNReal.ofReal ε :=
      hvol_ivs.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hsum_lt)
    let u : Fin ivs.length → ℝ := fun i ↦ ivs[i].1
    let v : Fin ivs.length → ℝ := fun i ↦ ivs[i].2
    have hUi : (⋃ e ∈ ivs, Set.Ioo e.1 e.2) = ⋃ i : Fin ivs.length, Set.Ioo (u i) (v i) := by
      ext x
      simp only [Set.mem_iUnion, List.mem_iff_getElem, u, v]
      constructor
      · rintro ⟨e, ⟨i, hi, rfl⟩, hx⟩; exact ⟨⟨i, hi⟩, hx⟩
      · rintro ⟨i, hx⟩; exact ⟨ivs[i], ⟨i.val, i.isLt, rfl⟩, hx⟩
    have hD_lt : MeasureTheory.volume (⋃ i : Fin ivs.length, Set.Ioo (u i) (v i)) <
        ENNReal.ofReal ε := hUi ▸ hvol_lt
    have hex := exists_gap_not_subset_iUnion_Ioo hvol hint u v hD_lt
    have hex' : ∃ p q : U.Point, U.IsGap p q ∧
        ¬ Set.Ioo p.val q.val ⊆ ⋃ e ∈ ivs, Set.Ioo e.1 e.2 := by
      rwa [hUi]
    have hspec := chooseGapNotSubset_spec hex'
    exact ⟨hspec.1, hspec.2, hvol_ivs⟩

private theorem finite_nodup_list (k : ℕ) : Finite {l : List (Fin k) // l.Nodup} := by
  let g : {l : List (Fin k) // l.Nodup} → (Fin k → Option (Fin k)) := fun l i ↦ l.1[i.val]?
  refine Finite.of_injective g fun l₁ l₂ h ↦ Subtype.ext (List.ext_getElem? fun n ↦ ?_)
  have h1 : l₁.1.length ≤ k := by simpa using l₁.2.length_le_card
  have h2 : l₂.1.length ≤ k := by simpa using l₂.2.length_le_card
  by_cases hn : n < k
  · exact congrFun h ⟨n, hn⟩
  · have hn1 : l₁.1.length ≤ n := h1.trans (not_lt.mp hn)
    have hn2 : l₂.1.length ≤ n := h2.trans (not_lt.mp hn)
    rw [List.getElem?_eq_none hn1, List.getElem?_eq_none hn2]

private theorem exists_step_val {k : ℕ} {K : ℝ≥0} (hK : (0 : ℝ) < K) {U : RThread} {ε : ℝ}
    (hε : 0 < ε) (hvol : ENNReal.ofReal ε < MeasureTheory.volume U.carrier)
    (hint : interior U.carrier = ∅)
    (f : Fin k → ℝ)
    (hf : ∀ j : Fin k, 0 < f j ∧ f j < (1 / 2 : ℝ) ^ (j.val + 2) * (K : ℝ)⁻¹ * ε) :
    ∃ c : ℝ, 0 < c ∧ c < (1 / 2 : ℝ) ^ (k + 2) * (K : ℝ)⁻¹ * ε ∧
      (∀ hk : 0 < k, c ≤ f ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) ∧
      ∀ (K' : ℝ≥0), (0 : ℝ) < K' → K' ≤ K →
        ∀ (S : RThread), (∀ p q : S.Point, S.IsGap p q → dist p q < U.width / K') →
        ∀ (r : ℕ) (hr : r ≤ k) (B : Fin r → S.Point × S.Point),
          (∀ j : Fin r, S.IsGap (B j).1 (B j).2) →
          (∀ j : Fin r, dist (B j).1 (B j).2 ≤ f ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) →
          (∀ p q : S.Point, S.IsGap p q → c < dist p q → ∃ j : Fin r, B j = (p, q)) →
          ¬ ∃ F : S.Point → U.Point,
            LipschitzWith K' F ∧ F S.zero = U.zero ∧ F S.endpoint = U.endpoint := by
  classical
  have hfin : Finite {l : List (Fin k) // l.Nodup} := finite_nodup_list k
  let s : Finset {l : List (Fin k) // l.Nodup} := Set.Finite.toFinset (Set.finite_univ)
  have hs_ne : s.Nonempty := ⟨⟨[], List.nodup_nil⟩, by simp [s]⟩
  let gapDiff : {l : List (Fin k) // l.Nodup} → ℝ :=
    fun l ↦ (chainStep K U f l.1).1.2.val - (chainStep K U f l.1).1.1.val
  let α : ℝ := s.inf' hs_ne gapDiff
  have hα_pos : 0 < α := by
    rw [Finset.lt_inf'_iff]
    intro l _
    have hgap := (chainStep_spec hK hε hvol hint f hf l.1 l.2).1
    exact sub_pos.mpr (RThread.Point.lt_iff.mp hgap.1)
  have hα_le : ∀ l : List (Fin k), (hl : l.Nodup) →
      α ≤ (chainStep K U f l).1.2.val - (chainStep K U f l).1.1.val := fun l hl ↦
    Finset.inf'_le gapDiff (show (⟨l, hl⟩ : {l : List (Fin k) // l.Nodup}) ∈ s by
      simp only [s, Set.Finite.mem_toFinset, Set.mem_univ])
  let bound : ℝ :=
    if hk : 0 < k then
      min ((1 / 2 : ℝ) ^ (k + 2) * (K : ℝ)⁻¹ * ε)
        (min ((K : ℝ)⁻¹ * α) (f ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩))
    else
      min ((1 / 2 : ℝ) ^ (k + 2) * (K : ℝ)⁻¹ * ε) ((K : ℝ)⁻¹ * α)
  have hbound_pos : 0 < bound := by
    dsimp only [bound]
    split_ifs with hk
    · exact lt_min (by positivity) (lt_min (by positivity)
        (hf ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).1)
    · exact lt_min (by positivity) (by positivity)
  refine ⟨bound / 2, half_pos hbound_pos, ?_, ?_, ?_⟩
  · have hble : bound ≤ (1 / 2 : ℝ) ^ (k + 2) * (K : ℝ)⁻¹ * ε := by
      dsimp only [bound]; split_ifs <;> exact min_le_left _ _
    linarith
  · intro hk
    have hble : bound ≤ f ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
      dsimp only [bound]
      split_ifs
      exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  · intro K' hK'_pos hK'_le S hgap r hr B hB_gap hB_le hB_cov ⟨F, hF, h0, hl⟩
    have hKc_lt_α : (K : ℝ) * (bound / 2) < α := by
      have hble : bound ≤ (K : ℝ)⁻¹ * α := by
        dsimp only [bound]
        split_ifs
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact min_le_right _ _
      have hlt : bound / 2 < (K : ℝ)⁻¹ * α := by linarith
      calc (K : ℝ) * (bound / 2)
          < (K : ℝ) * ((K : ℝ)⁻¹ * α) := mul_lt_mul_of_pos_left hlt hK
        _ = α := by field_simp [hK.ne']
    obtain ⟨G, hG_mono, hG_lip, hG0, hGl⟩ := exists_monotone_lipschitzWith_of_endpoints hF h0 hl
    let Inv (l : List (Fin k)) : Prop :=
      l.Nodup ∧ ∀ j : Fin k, j ∈ l → ∃ hj : j.val < r, ∃ t : List (Fin k),
        t.Nodup ∧ JumpsOver G (B ⟨j.val, hj⟩).1 (B ⟨j.val, hj⟩).2
          (chainStep K U f t).1.1 (chainStep K U f t).1.2 ∧
        sweeping (chainStep K U f t).1.1.val (chainStep K U f t).1.2.val ((K : ℝ) * f j) ⊆
          (⋃ e ∈ (chainStep K U f l).2, Set.Ioo e.1 e.2)
    have hchain : ∀ i : ℕ, ∃ l : List (Fin k), l.length = i ∧ Inv l := by
      intro i
      induction i with
      | zero => exact ⟨[], rfl, List.nodup_nil, fun j hj ↦ False.elim (List.not_mem_nil hj)⟩
      | succ i ih =>
        obtain ⟨l, hl_len, hl_nodup, hl_inv⟩ := ih
        obtain ⟨hgap_l, hnot_l, _⟩ := chainStep_spec hK hε hvol hint f hf l hl_nodup
        obtain ⟨pS, qS, hjump_l⟩ :=
          exists_gap_jumpsOver_of_lipschitzWith hG_mono hG_lip hG0 hGl hgap_l
        have hdist_pS : dist pS qS < U.width / K' := hgap pS qS hjump_l.1
        have hsub_le := sub_le_mul_gapLength_of_jumpsOver hK'_pos hG_lip hG_mono hdist_pS hjump_l
        have hdist_gt : bound / 2 < dist pS qS := by
          have h1 : (K : ℝ) * (bound / 2) < (K : ℝ) * dist pS qS := by
            calc (K : ℝ) * (bound / 2)
                < α := hKc_lt_α
              _ ≤ (chainStep K U f l).1.2.val - (chainStep K U f l).1.1.val := hα_le l hl_nodup
              _ ≤ (K' : ℝ) * dist pS qS := hsub_le
              _ ≤ (K : ℝ) * dist pS qS :=
                  mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hK'_le) dist_nonneg
          exact lt_of_mul_lt_mul_left h1 hK.le
        obtain ⟨j, hj_eq⟩ := hB_cov pS qS hjump_l.1 hdist_gt
        let j' : Fin k := ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
        have hj'_notin : j' ∉ l := by
          intro hj'_mem
          obtain ⟨hj_r, t, ht_nodup, hjump_t, hsweep_sub⟩ := hl_inv j' hj'_mem
          have hj_eq_fin : (⟨j'.val, hj_r⟩ : Fin r) = j := Fin.ext rfl
          rw [hj_eq_fin, hj_eq] at hjump_t
          have hnot_sweep : ¬ Set.Ioo (chainStep K U f l).1.1.val (chainStep K U f l).1.2.val ⊆
              sweeping (chainStep K U f t).1.1.val (chainStep K U f t).1.2.val ((K : ℝ) * f j') :=
            fun hsub ↦ hnot_l (hsub.trans hsweep_sub)
          have hlt_mul := lt_mul_gapLength_of_not_subset_sweeping hK'_pos
            (mul_pos hK (hf j').1) hG_lip hG_mono hdist_pS hjump_t hjump_l hnot_sweep
          have hdist_le : dist pS qS ≤ f j' := by simpa only [hj_eq] using hB_le j
          have hmul_le : (K' : ℝ) * dist pS qS ≤ (K : ℝ) * f j' :=
            (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hK'_le) dist_nonneg).trans
              (mul_le_mul_of_nonneg_left hdist_le hK.le)
          exact (lt_irrefl _) (hlt_mul.trans_le hmul_le)
        refine ⟨j' :: l, by simp [hl_len], List.nodup_cons.mpr ⟨hj'_notin, hl_nodup⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_l
        · refine ⟨j.isLt, l, hl_nodup, ?_, ?_⟩
          · have hfin : (⟨j'.val, j.isLt⟩ : Fin r) = j := Fin.ext rfl
            rw [hfin, hj_eq]
            exact hjump_l
          · intro z hz
            refine Set.mem_iUnion.mpr ⟨((chainStep K U f l).1.2.val - (K : ℝ) * f j',
              (chainStep K U f l).1.1.val + (K : ℝ) * f j'), ?_⟩
            refine Set.mem_iUnion.mpr ⟨List.mem_cons_self, ?_⟩
            simpa only [sweeping_def] using hz
        · obtain ⟨hx_r, t, ht_nodup, hjump_t, hsweep_sub⟩ := hl_inv x hx_l
          refine ⟨hx_r, t, ht_nodup, hjump_t, fun z hz ↦ ?_⟩
          have hz_l := hsweep_sub hz
          rw [Set.mem_iUnion₂] at hz_l ⊢
          obtain ⟨e, he_l, hze⟩ := hz_l
          exact ⟨e, List.mem_cons_of_mem _ he_l, hze⟩
    obtain ⟨l, hl_len, hl_nodup, -⟩ := hchain (k + 1)
    have hcard : l.length ≤ Fintype.card (Fin k) := hl_nodup.length_le_card
    simp only [hl_len, Fintype.card_fin] at hcard
    omega

/-! ### Diagonal Non-Existence Theorems -/

/-- **Generalized diagonal non-existence theorem**: for any `K > 0`, `ε > 0`, and sequence of
threads `T : ℕ → RThread` with `ENNReal.ofReal ε < volume (T n).carrier` and empty interior
`interior (T n).carrier = ∅`, there exists a positive decreasing sequence `γ : ℕ → ℝ` such that
no thread `S` satisfying `HasSmallGaps S γ` and having all gaps shorter than `(T n).width / K'`
admits a `K'`-Lipschitz map (`0 < K' ≤ K`) to `T n` sending `S.zero ↦ (T n).zero` and
`S.endpoint ↦ (T n).endpoint`. -/
theorem exists_seq_no_lipschitzWith_of_no_interval {K : ℝ≥0} (hK : (0 : ℝ) < K)
    {T : ℕ → RThread} {ε : ℝ} (hε : 0 < ε)
    (hvol : ∀ n, ENNReal.ofReal ε < MeasureTheory.volume (T n).carrier)
    (hint : ∀ n, interior (T n).carrier = ∅) :
    ∃ γ : ℕ → ℝ, Antitone γ ∧ (∀ k, 0 < γ k) ∧
      ∀ (K' : ℝ≥0), (0 : ℝ) < K' → K' ≤ K →
        ∀ (S : RThread), HasSmallGaps S γ → ∀ n : ℕ,
          (∀ p q : S.Point, S.IsGap p q → dist p q < (T n).width / K') →
          ¬ ∃ F : S.Point → (T n).Point,
            LipschitzWith K' F ∧ F S.zero = (T n).zero ∧ F S.endpoint = (T n).endpoint := by
  classical
  let StepHyp (k : ℕ) (f : Fin k → ℝ) : Prop :=
    ∀ j : Fin k, 0 < f j ∧ f j < (1 / 2 : ℝ) ^ (j.val + 2) * (K : ℝ)⁻¹ * ε
  let GoodPrefix (k : ℕ) (f : Fin k → ℝ) : Prop :=
    StepHyp k f ∧ Antitone f ∧
      ∀ (m : Fin k) (K' : ℝ≥0), (0 : ℝ) < K' → K' ≤ K →
        ∀ (S : RThread), (∀ p q : S.Point, S.IsGap p q → dist p q < (T m.val).width / K') →
        ∀ (r : ℕ) (hr : r ≤ m.val) (B : Fin r → S.Point × S.Point),
          (∀ j : Fin r, S.IsGap (B j).1 (B j).2) →
          (∀ j : Fin r, dist (B j).1 (B j).2 ≤ f ⟨j.val, (lt_of_lt_of_le j.isLt hr).trans m.isLt⟩) →
          (∀ p q : S.Point, S.IsGap p q → f m < dist p q → ∃ j : Fin r, B j = (p, q)) →
          ¬ ∃ F : S.Point → (T m.val).Point,
            LipschitzWith K' F ∧ F S.zero = (T m.val).zero ∧ F S.endpoint = (T m.val).endpoint
  let pref : (k : ℕ) → {f : Fin k → ℝ // GoodPrefix k f} := Nat.rec
    ⟨Fin.elim0, ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩⟩
    fun k prev ↦
      let c := Classical.choose (exists_step_val hK hε (hvol k) (hint k) prev.1 prev.2.1)
      have hc := Classical.choose_spec (exists_step_val hK hε (hvol k) (hint k) prev.1 prev.2.1)
      let f' : Fin (k + 1) → ℝ := fun i ↦ if hi : i.val < k then prev.1 ⟨i.val, hi⟩ else c
      have hf'_hyp : StepHyp (k + 1) f' := fun j ↦ by
        dsimp only [f']
        split_ifs with hj
        · simpa only [] using prev.2.1 ⟨j.val, hj⟩
        · have hj_eq : j.val = k := le_antisymm (Nat.le_of_lt_succ j.isLt) (not_lt.mp hj)
          rw [hj_eq]
          exact ⟨hc.1, hc.2.1⟩
      have hf'_anti : Antitone f' := by
        intro i j hij
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · simp only [f', hi, hj, ↓reduceDIte]
          exact prev.2.2.1 hij
        · simp only [f', hi, hj, ↓reduceDIte]
          exact (hc.2.2.1 (Nat.zero_lt_of_lt hi)).trans (prev.2.2.1 (Nat.le_sub_one_of_lt hi))
        · exfalso
          have hle : i.val ≤ j.val := hij
          omega
        · simp only [f', hi, hj, ↓reduceDIte, le_rfl]
      have hf'_main : ∀ (m : Fin (k + 1)) (K' : ℝ≥0), (0 : ℝ) < K' → K' ≤ K →
          ∀ (S : RThread), (∀ p q : S.Point, S.IsGap p q → dist p q < (T m.val).width / K') →
          ∀ (r : ℕ) (hr : r ≤ m.val) (B : Fin r → S.Point × S.Point),
            (∀ j : Fin r, S.IsGap (B j).1 (B j).2) →
            (∀ j : Fin r, dist (B j).1 (B j).2 ≤
              f' ⟨j.val, (lt_of_lt_of_le j.isLt hr).trans m.isLt⟩) →
            (∀ p q : S.Point, S.IsGap p q → f' m < dist p q → ∃ j : Fin r, B j = (p, q)) →
            ¬ ∃ F : S.Point → (T m.val).Point,
              LipschitzWith K' F ∧ F S.zero = (T m.val).zero ∧
                F S.endpoint = (T m.val).endpoint := by
        intro m K' hK'_pos hK'_le S hgap r hr B hB_gap hB_le hB_cov
        by_cases hm : m.val < k
        · let m' : Fin k := ⟨m.val, hm⟩
          have hfm : f' m = prev.1 m' := by
            dsimp only [f']
            split_ifs
            rfl
          exact prev.2.2.2 m' K' hK'_pos hK'_le S hgap r hr B hB_gap
            (fun j ↦ (hB_le j).trans_eq (by
              have hj_lt : j.val < k := (lt_of_lt_of_le j.isLt hr).trans hm
              simp only [f', hj_lt, ↓reduceDIte]))
            (fun p q hpq hgt ↦ hB_cov p q hpq (hfm ▸ hgt))
        · obtain rfl : m = Fin.last k :=
            Fin.ext (le_antisymm (Nat.le_of_lt_succ m.isLt) (not_lt.mp hm))
          have hfm : f' (Fin.last k) = c := by simp [f']
          exact hc.2.2.2 K' hK'_pos hK'_le S hgap r hr B hB_gap
            (fun j ↦ (hB_le j).trans_eq (by
              have hj_lt : j.val < k := lt_of_lt_of_le j.isLt hr
              simp only [f', hj_lt, ↓reduceDIte]))
            (fun p q hpq hgt ↦ hB_cov p q hpq (hfm ▸ hgt))
      ⟨f', hf'_hyp, hf'_anti, hf'_main⟩
  let γ : ℕ → ℝ := fun k ↦ (pref (k + 1)).1 (Fin.last k)
  have hpref_eq : ∀ (k : ℕ) (j : Fin k), (pref k).1 j = γ j.val := by
    intro k
    induction k with
    | zero => intro j; exact j.elim0
    | succ k ih =>
      intro j
      by_cases hj : j.val < k
      · simpa [pref, hj] using ih ⟨j.val, hj⟩
      · have hj_eq : j = Fin.last k :=
          Fin.ext (le_antisymm (Nat.le_of_lt_succ j.isLt) (not_lt.mp hj))
        rw [hj_eq]
        rfl
  refine ⟨γ, ?_, fun k ↦ (pref (k + 1)).2.1 (Fin.last k) |>.1, ?_⟩
  · intro m n hmn
    have h1 := (pref (n + 1)).2.2.1 (show (⟨m, Nat.lt_succ_of_le hmn⟩ : Fin (n + 1)) ≤ Fin.last n
      from hmn)
    simpa only [hpref_eq (n + 1) ⟨m, Nat.lt_succ_of_le hmn⟩] using h1
  · intro K' hK'_pos hK'_le S hS n hgap ⟨F, hF, h0, hl⟩
    let A : Set (S.Point × S.Point) := {g | S.IsGap g.1 g.2 ∧ γ n < dist g.1 g.2}
    have hA_fin : A.Finite := by
      by_contra hA_inf
      obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hA_inf (n + 1)
      have heq : Fintype.card s = n + 1 := by simp [hs_card]
      let e := (Fintype.equivFinOfCardEq heq).symm
      refine hS n ⟨fun i ↦ (e i).1, fun i₁ i₂ h ↦ e.injective (Subtype.ext h), fun i ↦ ?_⟩
      exact hs_sub (e i).2
    let Fset : Finset (S.Point × S.Point) := hA_fin.toFinset
    have hF_card : Fset.card ≤ n := by
      by_contra! hn
      let emb : Fin (n + 1) ↪ Fset := (Fin.castLEEmb hn).trans Fset.equivFin.symm.toEmbedding
      refine hS n ⟨fun i ↦ (emb i).1, fun i₁ i₂ h ↦ emb.injective (Subtype.ext h), fun i ↦ ?_⟩
      exact hA_fin.mem_toFinset.mp (emb i).2
    let rRel : S.Point × S.Point → S.Point × S.Point → Prop :=
      fun g₁ g₂ ↦ dist g₂.1 g₂.2 ≤ dist g₁.1 g₁.2
    have h_total : Std.Total rRel := ⟨fun a b ↦ le_total (dist b.1 b.2) (dist a.1 a.2)⟩
    have h_trans : IsTrans (S.Point × S.Point) rRel := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
    let L : List (S.Point × S.Point) := Fset.toList.insertionSort rRel
    have hL_len : L.length = Fset.card := by
      rw [List.length_insertionSort, Finset.length_toList]
    have hL_nodup : L.Nodup :=
      (List.perm_insertionSort rRel Fset.toList).nodup_iff.mpr Fset.nodup_toList
    have hL_pair : L.Pairwise rRel := List.pairwise_insertionSort rRel Fset.toList
    let B : Fin L.length → S.Point × S.Point := fun i ↦ L[i]
    have hB_mem : ∀ i : Fin L.length, B i ∈ A := fun i ↦
      hA_fin.mem_toFinset.mp (Finset.mem_toList.mp ((List.mem_insertionSort rRel).mp
        (List.getElem_mem ..)))
    have hB_gap : ∀ i : Fin L.length, S.IsGap (B i).1 (B i).2 := fun i ↦ (hB_mem i).1
    have hB_anti : ∀ {i j : Fin L.length}, i ≤ j → dist (B j).1 (B j).2 ≤ dist (B i).1 (B i).2 :=
      fun hij ↦ hL_pair.rel_get_of_le hij
    have hB_le : ∀ j : Fin L.length, dist (B j).1 (B j).2 ≤ γ j.val := fun j ↦ by
      by_contra! hgt
      let g : Fin (j.val + 1) → S.Point × S.Point :=
        fun i ↦ B ⟨i.val, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp i.isLt) j.isLt⟩
      have hg_inj : Function.Injective g := fun i₁ i₂ h ↦ by
        have hidx := (List.nodup_iff_injective_getElem.mp hL_nodup) h
        exact Fin.ext (Fin.mk.inj hidx)
      refine hS j.val ⟨g, hg_inj, fun i ↦ ⟨hB_gap _, hgt.trans_le (hB_anti ?_)⟩⟩
      exact Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.isLt)
    have hB_cov : ∀ p q : S.Point, S.IsGap p q → γ n < dist p q →
        ∃ j : Fin L.length, B j = (p, q) := by
      intro p q hpq hgt
      have hmem : (p, q) ∈ L := (List.mem_insertionSort rRel).mpr
        (Finset.mem_toList.mpr (hA_fin.mem_toFinset.mpr ⟨hpq, hgt⟩))
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨j, hj_lt⟩, hj_eq⟩
    exact (pref (n + 1)).2.2.2 (Fin.last n) K' hK'_pos hK'_le S hgap L.length (hL_len ▸ hF_card)
      B hB_gap (fun j ↦ by simpa only [hpref_eq] using hB_le j)
      (fun p q hpq hgt ↦ hB_cov p q hpq (by simpa only [γ] using hgt)) ⟨F, hF, h0, hl⟩

/-- **Diagonal non-existence theorem**: for any `K ≥ 1`, `ε > 0`, and sequence of threads
`T : ℕ → RThread` with `ENNReal.ofReal ε < volume (T n).carrier` and infinitely many gaps in
every intersecting open interval, there exists a positive decreasing sequence `γ : ℕ → ℝ` such
that for any `1 ≤ K' ≤ K` and any thread `S` with a decreasing enumeration
`C : ℕ → S.Point × S.Point` of all its gaps satisfying `dist (C k).1 (C k).2 ≤ γ k` and
`dist (C 0).1 (C 0).2 < (T n).width / K'`, there is no `K'`-Lipschitz map `S.Point → (T n).Point`
sending `S.zero ↦ (T n).zero` and `S.endpoint ↦ (T n).endpoint`. -/
theorem exists_seq_no_lipschitzWith {K : ℝ≥0} (hK : 1 ≤ (K : ℝ))
    {T : ℕ → RThread} {ε : ℝ} (hε : 0 < ε)
    (hvol : ∀ n, ENNReal.ofReal ε < MeasureTheory.volume (T n).carrier)
    (hinf : ∀ (n : ℕ) (a b : ℝ), a < b → (Set.Ioo a b ∩ (T n).carrier).Nonempty →
      {g : (T n).Point × (T n).Point |
        (T n).IsGap g.1 g.2 ∧ Set.Ioo g.1.val g.2.val ⊆ Set.Ioo a b}.Infinite) :
    ∃ γ : ℕ → ℝ, Antitone γ ∧ (∀ k, 0 < γ k) ∧
      ∀ (K' : ℝ≥0), 1 ≤ (K' : ℝ) → K' ≤ K →
        ∀ (S : RThread) (C : ℕ → S.Point × S.Point),
          (∀ p q : S.Point, S.IsGap p q → ∃ k, C k = (p, q)) →
          Antitone (fun k ↦ dist (C k).1 (C k).2) →
          (∀ k, dist (C k).1 (C k).2 ≤ γ k) →
          ∀ n : ℕ, dist (C 0).1 (C 0).2 < (T n).width / K' →
          ¬ ∃ F : S.Point → (T n).Point,
            LipschitzWith K' F ∧ F S.zero = (T n).zero ∧ F S.endpoint = (T n).endpoint := by
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one hK
  have hint : ∀ n, interior (T n).carrier = ∅ := by
    intro n
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    rw [Real.ball_eq_Ioo] at hr_sub
    have hne : (Set.Ioo (x - r) (x + r) ∩ (T n).carrier).Nonempty :=
      ⟨x, ⟨by linarith, by linarith⟩, interior_subset hx⟩
    obtain ⟨⟨p, q⟩, hgap, hsub⟩ := (hinf n (x - r) (x + r) (by linarith) hne).nonempty
    have hmid_mem : (p.val + q.val) / 2 ∈ Set.Ioo p.val q.val :=
      ⟨by linarith [RThread.Point.lt_iff.mp hgap.1], by linarith [RThread.Point.lt_iff.mp hgap.1]⟩
    have hdisj := ((T n).isGap_iff_disjoint p q).mp hgap |>.2
    exact Set.disjoint_left.mp hdisj hmid_mem (hr_sub (hsub hmid_mem))
  obtain ⟨γ, hγ_anti, hγ_pos, hmain⟩ :=
    exists_seq_no_lipschitzWith_of_no_interval hK_pos hε hvol hint
  refine ⟨γ, hγ_anti, hγ_pos, fun K' hK'1 hK'K S C henum hanti hle n h0 ↦ ?_⟩
  have hK'_pos : (0 : ℝ) < K' := lt_of_lt_of_le zero_lt_one hK'1
  have hS : HasSmallGaps S γ := hasSmallGaps_of_enum henum hanti hle
  have hgap : ∀ p q : S.Point, S.IsGap p q → dist p q < (T n).width / K' := by
    intro p q hpq
    obtain ⟨k, hk⟩ := henum p q hpq
    have hle0 : dist p q ≤ dist (C 0).1 (C 0).2 := by
      simpa only [hk] using hanti (Nat.zero_le k)
    exact hle0.trans_lt h0
  exact hmain K' hK'_pos hK'K S hS n hgap

end Papers.arxiv_2206_10279
