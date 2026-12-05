module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Barria, Carlos Martinez-Ranero,
   "Autohomeomorphisms of the finite powers of the double arrow", arXiv:2208.00509,
   https://arxiv.org/abs/2208.00509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Papers.arxiv_2208_00509.Defs

/-!
# Local Monotonicity and Strict Monotonicity on Alexandroff's Double Arrow

Formalizes `Propositions 2.1–2.2` of `arXiv:2208.00509` (`Section 2`).

## Main declarations

- `Papers.arxiv_2208_00509.proposition_2_1_local_monotone`: every continuous map
  $\mathbb{A} \to \mathbb{A}$ is monotone or antitone on each member of a pairwise disjoint
  sequence of nonempty clopen intervals with dense union (`Proposition 2.1`).
- `Papers.arxiv_2208_00509.proposition_2_2_local_strict_monotone`: every continuous monotone or
  antitone map $\mathbb{A} \to \mathbb{A}$ is constant, strictly monotone, or strictly antitone on
  some nonempty clopen interval (`Proposition 2.2`).
- `Papers.arxiv_2208_00509.exists_clopenInterval_const_or_strictMono`: local constant/strict
  monotonicity extraction inside any nonempty clopen interval.

## Source correspondence

- `main.tex` Section 2 (`lines 147–149`): `proposition_2_1_local_monotone`.
- `main.tex` Section 2 (`lines 151–153`):
  `proposition_2_2_local_strict_monotone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_00509

open Filter Set Topology TopologicalSpace

section Helpers

private noncomputable abbrev mkL (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : DoubleArrow :=
  DoubleArrow.mkLeft ⟨t, h0, h1⟩

private noncomputable abbrev mkR (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) : DoubleArrow :=
  DoubleArrow.mkRight ⟨t, h0, h1⟩

private lemma mkL_lt_mkR {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : mkL t h0 h1.le < mkR t h0.le h1 :=
  DoubleArrow.lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩)

private lemma mkL_lt_mkL {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hst : s < t) : mkL s hs0 hs1 < mkL t ht0 ht1 :=
  DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp hst))

private lemma mkL_le_mkL {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hst : s ≤ t) : mkL s hs0 hs1 ≤ mkL t ht0 ht1 :=
  hst.lt_or_eq.elim (fun h ↦ (mkL_lt_mkL hs0 hs1 ht0 ht1 h).le) (fun h ↦ by subst h; exact le_rfl)

private lemma mkR_le_mkR {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hst : s ≤ t) : mkR s hs0 hs1 ≤ mkR t ht0 ht1 :=
  DoubleArrow.le_iff.mpr (hst.lt_or_eq.elim
    (fun h ↦ .inl (Subtype.coe_lt_coe.mp h)) (fun h ↦ .inr ⟨Subtype.ext h, le_rfl⟩))

private lemma mkR_lt_mkL {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hst : s < t) : mkR s hs0 hs1 < mkL t ht0 ht1 :=
  DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp hst))

private lemma no_between_mkL_mkR {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (x : DoubleArrow) :
    ¬ (mkL t h0 h1.le < x ∧ x < mkR t h0.le h1) := by
  rintro ⟨h1x, hx2⟩
  rcases DoubleArrow.lt_iff.mp h1x with hlt | ⟨heq, hs1⟩ <;>
    rcases DoubleArrow.lt_iff.mp hx2 with hlt2 | ⟨heq2, hs2⟩
  · exact lt_asymm hlt hlt2
  · have : t < (x.pi : ℝ) := hlt; have : (x.pi : ℝ) = t := congrArg Subtype.val heq2; linarith
  · have : t = (x.pi : ℝ) := congrArg Subtype.val heq; have : (x.pi : ℝ) < t := hlt2; linarith
  · cases hx : x.side <;> simp [hx] at hs1 hs2

private lemma mem_clopenInterval_iff {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (x : DoubleArrow) :
    x ∈ DoubleArrow.clopenInterval a b ha hab hb ↔
      (a < (x.pi : ℝ) ∨ (x.pi : ℝ) = a ∧ x.side = true) ∧
      ((x.pi : ℝ) < b ∨ (x.pi : ℝ) = b ∧ x.side = false) := by
  simp only [DoubleArrow.clopenInterval_def, Set.mem_Icc, DoubleArrow.le_iff,
    DoubleArrow.pi_mkRight, DoubleArrow.side_mkRight, DoubleArrow.pi_mkLeft,
    DoubleArrow.side_mkLeft, Subtype.ext_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦
      ⟨h1.imp Subtype.coe_lt_coe.mpr fun ⟨h, hs⟩ ↦
        ⟨h.symm, by cases hx : x.side <;> rw [hx] at hs; exact absurd hs (by decide)⟩,
       h2.imp Subtype.coe_lt_coe.mpr fun ⟨h, hs⟩ ↦
        ⟨h, by cases hx : x.side <;> rw [hx] at hs; exact absurd hs (by decide)⟩⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨h1.imp Subtype.coe_lt_coe.mp fun ⟨h, hs⟩ ↦ ⟨h.symm, by rw [hs]⟩,
       h2.imp Subtype.coe_lt_coe.mp fun ⟨h, hs⟩ ↦ ⟨h, by rw [hs]⟩⟩⟩

private lemma exists_cut_of_lt {p q : DoubleArrow} (hpq : p < q) :
    ∃ (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1), p ≤ mkL c hc0 hc1 ∧ mkL c hc0 hc1 < q := by
  rcases DoubleArrow.lt_iff.mp hpq with hpi | ⟨hpi, hside⟩
  · obtain ⟨r, hpr, hrq⟩ := exists_rat_btwn (show (p.pi : ℝ) < (q.pi : ℝ) from hpi)
    exact ⟨r, p.pi.2.1.trans_lt hpr, hrq.le.trans q.pi.2.2,
      (DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp hpr))).le,
      DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp hrq))⟩
  · have hpside : p.side = false := by
      cases hp : p.side
      · rfl
      · rw [hp] at hside; cases hside
    have hqside : q.side = true := by
      rw [hpside] at hside; cases hq : q.side
      · rw [hq] at hside; cases hside
      · rfl
    rcases DoubleArrow.eq_mkLeft_or_mkRight p with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨s.1, s.2.1, s.2.2, le_rfl, DoubleArrow.lt_iff.mpr (.inr ⟨hpi, by simp [hqside]⟩)⟩
    · rw [DoubleArrow.side_mkRight] at hpside; cases hpside

private noncomputable def flipDAFun (p : DoubleArrow) : DoubleArrow where
  toSplitInterval := SplitInterval.flipHomeomorph p.toSplitInterval
  bottom_le := (SplitInterval.ext (Subtype.ext (by change 1 - (1 : ℝ) = (0 : ℝ); norm_num)) rfl :
    SplitInterval.flipHomeomorph doubleArrowTop = doubleArrowBottom) ▸
    SplitInterval.flipHomeomorph_le_iff.mpr p.le_top
  le_top := (SplitInterval.ext (Subtype.ext (by change 1 - (0 : ℝ) = (1 : ℝ); norm_num)) rfl :
    SplitInterval.flipHomeomorph doubleArrowBottom = doubleArrowTop) ▸
    SplitInterval.flipHomeomorph_le_iff.mpr p.bottom_le

private noncomputable def flipDA : DoubleArrow ≃ₜ DoubleArrow where
  toFun := flipDAFun
  invFun := flipDAFun
  left_inv p := DoubleArrow.ext (SplitInterval.flipHomeomorph_flipHomeomorph p.toSplitInterval)
  right_inv p := DoubleArrow.ext (SplitInterval.flipHomeomorph_flipHomeomorph p.toSplitInterval)
  continuous_toFun := DoubleArrow.isEmbedding_toSplitInterval.continuous_iff.mpr
    (SplitInterval.flipHomeomorph.continuous.comp
      DoubleArrow.isEmbedding_toSplitInterval.continuous)
  continuous_invFun := DoubleArrow.isEmbedding_toSplitInterval.continuous_iff.mpr
    (SplitInterval.flipHomeomorph.continuous.comp
      DoubleArrow.isEmbedding_toSplitInterval.continuous)

private lemma flipDA_le_iff {p q : DoubleArrow} : flipDA p ≤ flipDA q ↔ q ≤ p :=
  SplitInterval.flipHomeomorph_le_iff

private lemma flipDA_lt_iff {p q : DoubleArrow} : flipDA p < flipDA q ↔ q < p :=
  SplitInterval.flipHomeomorph_lt_iff

private lemma tendsto_one_div_succ : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 1
      (tendsto_atTop_atTop_of_monotone Nat.mono_cast fun b ↦ ⟨⌈b⌉₊, Nat.le_ceil b⟩))

private lemma tendsto_mkR_left {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {s : ℕ → ℝ}
    (hs0 : ∀ k, 0 ≤ s k) (hst : ∀ k, s k < t) (hlim : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun k ↦ mkR (s k) (hs0 k) ((hst k).trans_le ht1)) atTop (𝓝 (mkL t ht0 ht1)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have hapi : (a.pi : ℝ) < t := by
      rcases DoubleArrow.lt_iff.mp ha with hlt | ⟨_, hs⟩
      · exact hlt
      · cases ha_side : a.side <;> rw [ha_side] at hs <;> cases hs
    filter_upwards [hlim.eventually (Ioi_mem_nhds hapi)] with k hk
    exact DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp hk))
  · exact Eventually.of_forall fun k ↦
      (mkR_lt_mkL (hs0 k) ((hst k).trans_le ht1) ht0 ht1 (hst k)).trans ha

private lemma tendsto_mkR_right {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {s : ℕ → ℝ}
    (hts : ∀ k, t < s k) (hs1 : ∀ k, s k < 1) (hlim : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun k ↦ mkR (s k) (ht0.trans (hts k).le) (hs1 k)) atTop (𝓝 (mkR t ht0 ht1)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · exact Eventually.of_forall fun k ↦
      ha.trans ((mkR_le_mkR ht0 ht1 (ht0.trans (hts k).le) (hs1 k) (hts k).le).lt_of_ne'
        (fun h ↦ (hts k).ne' (congrArg (fun p : DoubleArrow ↦ (p.pi : ℝ)) h)))
  · have hapi : t < (a.pi : ℝ) := by
      rcases DoubleArrow.lt_iff.mp ha with hlt | ⟨_, hs⟩
      · exact hlt
      · cases ha_side : a.side <;> rw [ha_side] at hs <;> cases hs
    filter_upwards [hlim.eventually (Iio_mem_nhds hapi)] with k hk
    exact DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp hk))

private lemma exists_nat_Icc_left_subset {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {U : Set DoubleArrow}
    (hU : IsOpen U) (htU : mkL t ht0 ht1.le ∈ U) :
    ∃ n : ℕ, ∀ x, mkR (max 0 (t - 1 / ((n : ℝ) + 1))) (le_max_left _ _)
      (max_lt zero_lt_one ((sub_lt_self t (by positivity)).trans ht1)) ≤ x →
      x ≤ mkL t ht0 ht1.le → x ∈ U := by
  have hbot : mkL t ht0 ht1.le ≠ ⊥ := fun h ↦ by
    have hs := congrArg DoubleArrow.side h
    rw [DoubleArrow.side_mkLeft, DoubleArrow.bot_eq_mkRight, DoubleArrow.side_mkRight] at hs
    cases hs
  obtain ⟨u, hut, huU⟩ :=
    exists_Ioc_subset_of_mem_nhds (hU.mem_nhds htU) ⟨⊥, bot_lt_iff_ne_bot.mpr hbot⟩
  have hupi : (u.pi : ℝ) < t := by
    rcases DoubleArrow.lt_iff.mp hut with hlt | ⟨_, hs⟩
    · exact hlt
    · cases hu : u.side <;> rw [hu] at hs <;> cases hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hupi)
  refine ⟨n, fun x hx1 hx2 ↦ huU ⟨lt_of_lt_of_le ?_ hx1, hx2⟩⟩
  refine DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_))
  change (u.pi : ℝ) < max 0 (t - 1 / ((n : ℝ) + 1)); exact lt_max_of_lt_right (by linarith)

private lemma exists_nat_Icc_right_subset {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {U : Set DoubleArrow}
    (hU : IsOpen U) (htU : mkR t ht0.le ht1 ∈ U) :
    ∃ n : ℕ, ∀ x, mkR t ht0.le ht1 ≤ x →
      x ≤ mkL (min 1 (t + 1 / ((n : ℝ) + 1)))
        (lt_min zero_lt_one (add_pos ht0 (by positivity))) (min_le_left _ _) → x ∈ U := by
  have htop : mkR t ht0.le ht1 ≠ ⊤ := fun h ↦ by
    have hs := congrArg DoubleArrow.side h
    rw [DoubleArrow.side_mkRight, DoubleArrow.top_eq_mkLeft, DoubleArrow.side_mkLeft] at hs
    cases hs
  obtain ⟨v, htv, hvU⟩ :=
    exists_Ico_subset_of_mem_nhds (hU.mem_nhds htU) ⟨⊤, lt_top_iff_ne_top.mpr htop⟩
  have hvpi : t < (v.pi : ℝ) := by
    rcases DoubleArrow.lt_iff.mp htv with hlt | ⟨_, hs⟩
    · exact hlt
    · cases hv : v.side <;> rw [hv] at hs <;> cases hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hvpi)
  refine ⟨n, fun x hx1 hx2 ↦ hvU ⟨hx1, lt_of_le_of_lt hx2 ?_⟩⟩
  refine DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_))
  change min 1 (t + 1 / ((n : ℝ) + 1)) < (v.pi : ℝ); exact min_lt_iff.mpr (.inr (by linarith))

end Helpers

section Proposition21

private lemma monotoneOn_clopenInterval_of_mkLeft_le_mkRight {h : DoubleArrow → DoubleArrow}
    (hh : Continuous h) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hjump : ∀ t (ht0 : 0 < t) (ht1 : t < 1), u < t → t < v →
      h (mkL t ht0 ht1.le) ≤ h (mkR t ht0.le ht1)) :
    MonotoneOn h (DoubleArrow.clopenInterval u v hu huv hv) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  by_contra hnotle
  obtain ⟨c, hc0, hc1, hyc, hcx⟩ := exists_cut_of_lt (lt_of_not_ge hnotle)
  let U : Set DoubleArrow := Set.Iic (mkL c hc0 hc1)
  have hUclopen : IsClopen U := DoubleArrow.isClopen_Iic_false ⟨c, hc0, hc1⟩
  let E : Set DoubleArrow := {w ∈ Set.Icc x y | h w ∉ U}
  have hEclosed : IsClosed E :=
    isClosed_Icc.inter ((isClosed_compl_iff.mpr hUclopen.2).preimage hh)
  let ES := DoubleArrow.toSplitInterval '' E
  have hESlub : IsLUB ES (sSup ES) := isLUB_csSup
    (Set.Nonempty.image DoubleArrow.toSplitInterval ⟨x, ⟨le_rfl, hlt.le⟩, not_le.mpr hcx⟩)
    ⟨⊤, fun _ _ ↦ le_top⟩
  obtain ⟨z, hzE, hz_eq⟩ := hESlub.mem_of_isClosed
    (Set.Nonempty.image DoubleArrow.toSplitInterval ⟨x, ⟨le_rfl, hlt.le⟩, not_le.mpr hcx⟩)
    (DoubleArrow.isClosedEmbedding_toSplitInterval.isClosedMap E hEclosed)
  have hzy_lt : z < y := lt_of_le_of_ne hzE.1.2 fun hzy ↦ hzE.2 (hzy ▸ hyc)
  rcases DoubleArrow.eq_mkLeft_or_mkRight z with ⟨t, hzt⟩ | ⟨t, hzt⟩
  · subst hzt
    have hut : u < t.1 := by
      rcases DoubleArrow.lt_iff.mp (lt_of_le_of_ne (hx.1.trans hzE.1.1) fun heq ↦ by
        have hs := congrArg DoubleArrow.side heq; simp at hs) with h1 | ⟨_, hs⟩
      · exact h1
      · cases hs
    have htv : t.1 < v := by
      rcases DoubleArrow.lt_iff.mp (hzy_lt.trans_le hy.2) with h1 | ⟨_, hs⟩
      · exact h1
      · simp at hs
    have hr_le_y : mkR t.1 t.2.1.le (htv.trans_le hv) ≤ y := by
      by_contra hnot; exact no_between_mkL_mkR t.2.1 (htv.trans_le hv) y ⟨hzy_lt, lt_of_not_ge hnot⟩
    have hr_not_E : mkR t.1 t.2.1.le (htv.trans_le hv) ∉ E := fun hrE ↦ by
      have hle := hESlub.1 ⟨_, hrE, rfl⟩; rw [← hz_eq] at hle
      exact not_lt_of_ge hle (mkL_lt_mkR t.2.1 (htv.trans_le hv))
    have hhr_in_U : h (mkR t.1 t.2.1.le (htv.trans_le hv)) ∈ U := by
      by_contra hnotU
      exact hr_not_E ⟨⟨hzE.1.1.trans (mkL_lt_mkR t.2.1 (htv.trans_le hv)).le, hr_le_y⟩, hnotU⟩
    exact hzE.2 ((hjump t.1 t.2.1 (htv.trans_le hv) hut htv).trans hhr_in_U)
  · subst hzt
    have hty : t.1 < (y.pi : ℝ) := by
      rcases DoubleArrow.lt_iff.mp hzy_lt with h1 | ⟨_, hs⟩
      · exact h1
      · cases hy_side : y.side <;> rw [hy_side] at hs <;> cases hs
    let s : ℕ → ℝ := fun k ↦ t.1 + ((y.pi : ℝ) - t.1) * (1 / ((k : ℝ) + 1 + 1))
    have hts : ∀ k, t.1 < s k := fun k ↦ by
      have : 0 < ((y.pi : ℝ) - t.1) * (1 / ((k : ℝ) + 1 + 1)) :=
        mul_pos (sub_pos.mpr hty) (by positivity)
      dsimp [s]; linarith
    have hsy : ∀ k, s k < (y.pi : ℝ) := fun k ↦ by
      have hdiv : 1 / ((k : ℝ) + 1 + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have := mul_lt_mul_of_pos_left hdiv (sub_pos.mpr hty); dsimp [s]; linarith
    have hslim : Tendsto s atTop (𝓝 t.1) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((y.pi : ℝ) - t.1) * (1 / ((k : ℝ) + 1 + 1))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_one_div_succ.comp (tendsto_add_atTop_nat 1))
      simpa [s] using tendsto_const_nhds.add h0
    have hw_in_U : ∀ k, h (mkR (s k) (t.2.1.trans (hts k).le) ((hsy k).trans_le y.pi.2.2)) ∈ U := by
      intro k
      have hw_gt : DoubleArrow.mkRight t <
          mkR (s k) (t.2.1.trans (hts k).le) ((hsy k).trans_le y.pi.2.2) :=
        DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp (hts k)))
      have hw_le : mkR (s k) (t.2.1.trans (hts k).le) ((hsy k).trans_le y.pi.2.2) ≤ y :=
        (DoubleArrow.lt_iff.mpr (.inl (show
          (mkR (s k) (t.2.1.trans (hts k).le) ((hsy k).trans_le y.pi.2.2)).pi < y.pi from
          hsy k))).le
      by_contra hnotU
      have hle := hESlub.1 ⟨_, ⟨⟨hzE.1.1.trans hw_gt.le, hw_le⟩, hnotU⟩, rfl⟩
      rw [← hz_eq] at hle; exact not_lt_of_ge hle hw_gt
    have hlim_U :
        Tendsto (fun k ↦ h (mkR (s k) (t.2.1.trans (hts k).le) ((hsy k).trans_le y.pi.2.2)))
          atTop (𝓝 (h (DoubleArrow.mkRight t))) := (hh.tendsto _).comp
      (tendsto_mkR_right t.2.1 t.2.2 hts (fun k ↦ (hsy k).trans_le y.pi.2.2) hslim)
    exact hzE.2 (hUclopen.1.mem_of_tendsto hlim_U (Eventually.of_forall hw_in_U))

private lemma exists_local_monotone_subinterval {h : DoubleArrow → DoubleArrow} (hh : Continuous h)
    {u₀ v₀ : ℝ} (hu₀ : 0 ≤ u₀) (huv₀ : u₀ < v₀) (hv₀ : v₀ ≤ 1) :
    ∃ (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1),
      u₀ ≤ u ∧ v ≤ v₀ ∧
      (MonotoneOn h (DoubleArrow.clopenInterval u v hu huv hv) ∨
        AntitoneOn h (DoubleArrow.clopenInterval u v hu huv hv)) := by
  let S : Bool × Bool × ℕ → Set ℝ := fun ⟨b₁, b₂, n⟩ ↦
    {t : ℝ | ∃ (ht0 : 0 < t) (ht1 : t < 1),
      (∀ x, mkR (max 0 (t - 1 / ((n : ℝ) + 1))) (le_max_left _ _)
        (max_lt zero_lt_one ((sub_lt_self t (by positivity)).trans ht1)) ≤ x →
        x ≤ mkL t ht0 ht1.le →
        if b₁ then h x ≤ h (mkL t ht0 ht1.le) else h (mkL t ht0 ht1.le) ≤ h x) ∧
      (∀ x, mkR t ht0.le ht1 ≤ x →
        x ≤ mkL (min 1 (t + 1 / ((n : ℝ) + 1)))
          (lt_min zero_lt_one (add_pos ht0 (by positivity))) (min_le_left _ _) →
        if b₂ then h x ≤ h (mkR t ht0.le ht1) else h (mkR t ht0.le ht1) ≤ h x)}
  have hcover : Set.Ioo (0 : ℝ) 1 ⊆ ⋃ p, S p := by
    rintro t ⟨ht0, ht1⟩
    obtain ⟨b₁, n₁, hn₁⟩ : ∃ (b₁ : Bool) (n₁ : ℕ), ∀ x,
        mkR (max 0 (t - 1 / ((n₁ : ℝ) + 1))) (le_max_left _ _)
          (max_lt zero_lt_one ((sub_lt_self t (by positivity)).trans ht1)) ≤ x →
        x ≤ mkL t ht0 ht1.le →
        if b₁ then h x ≤ h (mkL t ht0 ht1.le) else h (mkL t ht0 ht1.le) ≤ h x := by
      rcases DoubleArrow.eq_mkLeft_or_mkRight (h (mkL t ht0 ht1.le)) with ⟨s, hs⟩ | ⟨s, hs⟩
      · obtain ⟨n₁, hn₁⟩ := exists_nat_Icc_left_subset ht0 ht1
          ((DoubleArrow.isClopen_Iic_false s).2.preimage hh)
          (show h (mkL t ht0 ht1.le) ≤ mkL s.1 s.2.1 s.2.2 from hs.le)
        exact ⟨true, n₁, fun x hx1 hx2 ↦ (hn₁ x hx1 hx2).trans_eq hs.symm⟩
      · obtain ⟨n₁, hn₁⟩ := exists_nat_Icc_left_subset ht0 ht1
          ((DoubleArrow.isClopen_Ici_true s).2.preimage hh)
          (show mkR s.1 s.2.1 s.2.2 ≤ h (mkL t ht0 ht1.le) from hs.ge)
        exact ⟨false, n₁, fun x hx1 hx2 ↦ hs.trans_le (hn₁ x hx1 hx2)⟩
    obtain ⟨b₂, n₂, hn₂⟩ : ∃ (b₂ : Bool) (n₂ : ℕ), ∀ x, mkR t ht0.le ht1 ≤ x →
        x ≤ mkL (min 1 (t + 1 / ((n₂ : ℝ) + 1)))
          (lt_min zero_lt_one (add_pos ht0 (by positivity))) (min_le_left _ _) →
        if b₂ then h x ≤ h (mkR t ht0.le ht1) else h (mkR t ht0.le ht1) ≤ h x := by
      rcases DoubleArrow.eq_mkLeft_or_mkRight (h (mkR t ht0.le ht1)) with ⟨s, hs⟩ | ⟨s, hs⟩
      · obtain ⟨n₂, hn₂⟩ := exists_nat_Icc_right_subset ht0 ht1
          ((DoubleArrow.isClopen_Iic_false s).2.preimage hh)
          (show h (mkR t ht0.le ht1) ≤ mkL s.1 s.2.1 s.2.2 from hs.le)
        exact ⟨true, n₂, fun x hx1 hx2 ↦ (hn₂ x hx1 hx2).trans_eq hs.symm⟩
      · obtain ⟨n₂, hn₂⟩ := exists_nat_Icc_right_subset ht0 ht1
          ((DoubleArrow.isClopen_Ici_true s).2.preimage hh)
          (show mkR s.1 s.2.1 s.2.2 ≤ h (mkR t ht0.le ht1) from hs.ge)
        exact ⟨false, n₂, fun x hx1 hx2 ↦ hs.trans_le (hn₂ x hx1 hx2)⟩
    refine Set.mem_iUnion.mpr ⟨(b₁, b₂, max n₁ n₂), ht0, ht1, fun x hx1 hx2 ↦ hn₁ x ?_ hx2,
      fun x hx1 hx2 ↦ hn₂ x hx1 ?_⟩
    · refine le_trans (mkR_le_mkR _ _ _ _ (max_le_max_left 0 (sub_le_sub_left ?_ t))) hx1
      gcongr; exact Nat.le_max_left n₁ n₂
    · refine hx2.trans (mkL_le_mkL _ _ _ _ (min_le_min_left 1 (add_le_add_right ?_ t)))
      gcongr; exact Nat.le_max_right n₁ n₂
  let F : Option (Bool × Bool × ℕ) → Set ℝ := fun o ↦
    match o with | none => (Set.Ioo (0 : ℝ) 1)ᶜ | some p => closure (S p)
  have hbaire : Dense (⋃ o, interior (F o)) :=
    dense_iUnion_interior_of_closed
      (fun o ↦ match o with | none => isOpen_Ioo.isClosed_compl | some _ => isClosed_closure)
      (by ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
          · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hcover ht); exact ⟨some p, subset_closure hp⟩
          · exact ⟨none, ht⟩)
  obtain ⟨w, hw_ioo, hw_int⟩ := dense_iff_inter_open.mp hbaire
    (Set.Ioo u₀ v₀) isOpen_Ioo ⟨(u₀ + v₀) / 2, by linarith, by linarith⟩
  obtain ⟨o, hw_o⟩ := Set.mem_iUnion.mp hw_int
  cases o with
  | none => exact False.elim (interior_subset hw_o ⟨hu₀.trans_lt hw_ioo.1, hw_ioo.2.trans_le hv₀⟩)
  | some p =>
    rcases p with ⟨b₁, b₂, n⟩
    obtain ⟨δ, hδpos, hδball⟩ :=
      Metric.isOpen_iff.mp (isOpen_Ioo.inter isOpen_interior) w ⟨hw_ioo, hw_o⟩
    let ε : ℝ := min (δ / 2) (1 / (3 * ((n : ℝ) + 1)))
    have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
    have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
    have hε_small : 2 * ε < 1 / ((n : ℝ) + 1) := by
      have h1 : ε ≤ 1 / (3 * ((n : ℝ) + 1)) := min_le_right _ _
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h3 : 3 * (1 / (3 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by field_simp
      linarith
    let u : ℝ := w - ε; let v : ℝ := w + ε
    have hu_mem : u ∈ Set.Ioo u₀ v₀ := (hδball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by dsimp [u]; linarith)]
      dsimp [u]; linarith)).1
    have hv_mem : v ∈ Set.Ioo u₀ v₀ := (hδball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by dsimp [v]; linarith)]
      dsimp [v]; linarith)).1
    have hu : 0 ≤ u := hu₀.trans hu_mem.1.le
    have huv : u < v := by dsimp [u, v]; linarith
    have hv : v ≤ 1 := hv_mem.2.le.trans hv₀
    have hIoo_sub : Set.Ioo u v ⊆ closure (S (b₁, b₂, n)) := fun x hx ↦
      interior_subset (hδball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        dsimp [u, v] at hx; exact ⟨by linarith [hx.1, hε_lt_δ], by linarith [hx.2, hε_lt_δ]⟩)).2
    have hjump_dir : ∀ t (ht0 : 0 < t) (ht1 : t < 1), u < t → t < v →
        if b₂ then h (mkR t ht0.le ht1) ≤ h (mkL t ht0 ht1.le)
        else h (mkL t ht0 ht1.le) ≤ h (mkR t ht0.le ht1) := by
      intro t ht0 ht1 hut htv
      have hex_s : ∀ k : ℕ, ∃ s : ℝ,
          max u (t - 1 / ((k : ℝ) + 1)) < s ∧ s < t ∧ s ∈ S (b₁, b₂, n) := fun k ↦ by
        let a : ℝ := max u (t - 1 / ((k : ℝ) + 1))
        have hat : a < t := max_lt hut (sub_lt_self t (by positivity))
        obtain ⟨s, hs_ioo, hs_S⟩ := mem_closure_iff.mp
          (hIoo_sub ⟨(le_max_left _ _).trans_lt (by linarith : a < (a + t) / 2),
            (by linarith : (a + t) / 2 < t).trans htv⟩)
          (Set.Ioo a t) isOpen_Ioo ⟨by linarith, by linarith⟩
        exact ⟨s, hs_ioo.1, hs_ioo.2, hs_S⟩
      choose s hsk_gt hsk_lt hsk_S using hex_s
      have hsk_ge_u : ∀ k, u ≤ s k := fun k ↦ (le_max_left _ _).trans (hsk_gt k).le
      have hsk_lim : Tendsto s atTop (𝓝 t) := tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun k : ℕ ↦ t - 1 / ((k : ℝ) + 1)) (h := fun _ ↦ t)
        (by simpa using tendsto_const_nhds.sub tendsto_one_div_succ) tendsto_const_nhds
        (fun k ↦ (le_max_right _ _).trans (hsk_gt k).le) (fun k ↦ (hsk_lt k).le)
      have hlim_mkL := (hh.tendsto _).comp
        (tendsto_mkR_left ht0 ht1.le (fun k ↦ hu.trans (hsk_ge_u k)) hsk_lt hsk_lim)
      have hstep : ∀ k, if b₂ then h (mkR t ht0.le ht1) ≤
            h (mkR (s k) (hu.trans (hsk_ge_u k)) ((hsk_lt k).trans ht1))
          else h (mkR (s k) (hu.trans (hsk_ge_u k)) ((hsk_lt k).trans ht1)) ≤
            h (mkR t ht0.le ht1) := fun k ↦ by
        rcases hsk_S k with ⟨hs0, hs1, _, hR⟩
        refine hR (mkR t ht0.le ht1) (mkR_le_mkR _ _ _ _ (hsk_lt k).le) ((mkR_lt_mkL _ _ _ _ ?_).le)
        refine lt_min ht1 ?_
        have hts : t - s k < v - u := by linarith [htv, hsk_ge_u k]
        dsimp [u, v] at hts; linarith
      cases hb₂ : b₂
      · simp only [hb₂, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        exact le_of_tendsto' hlim_mkL hstep
      · simp only [hb₂, ↓reduceIte] at hstep ⊢
        exact ge_of_tendsto' hlim_mkL hstep
    refine ⟨u, v, hu, huv, hv, hu_mem.1.le, hv_mem.2.le, ?_⟩
    cases hb₂ : b₂
    · simp only [hb₂, Bool.false_eq_true, ↓reduceIte] at hjump_dir
      exact Or.inl (monotoneOn_clopenInterval_of_mkLeft_le_mkRight hh hu huv hv hjump_dir)
    · simp only [hb₂, ↓reduceIte] at hjump_dir
      have hflip_mono := monotoneOn_clopenInterval_of_mkLeft_le_mkRight (flipDA.continuous.comp hh)
        hu huv hv (fun t ht0 ht1 hut htv ↦ flipDA_le_iff.mpr (hjump_dir t ht0 ht1 hut htv))
      exact Or.inr fun x hx y hy hxy ↦ flipDA_le_iff.mp (hflip_mono hx hy hxy)

private structure RatIv where
  q : ℚ
  r : ℚ
  hq : (0 : ℝ) ≤ q
  hqr : (q : ℝ) < r
  hr : (r : ℝ) ≤ 1

private instance : Countable RatIv :=
  Function.Injective.countable (f := fun I : RatIv ↦ (I.q, I.r)) fun I J h ↦ by
    cases I; cases J; simp only [Prod.mk.injEq, RatIv.mk.injEq] at h ⊢; exact h

private noncomputable def RatIv.toSet (I : RatIv) : Set DoubleArrow :=
  DoubleArrow.clopenInterval I.q I.r I.hq I.hqr I.hr

private lemma RatIv.mem_iff (I : RatIv) (x : DoubleArrow) :
    x ∈ I.toSet ↔
      ((I.q : ℝ) < (x.pi : ℝ) ∨ (x.pi : ℝ) = I.q ∧ x.side = true) ∧
      ((x.pi : ℝ) < I.r ∨ (x.pi : ℝ) = I.r ∧ x.side = false) :=
  mem_clopenInterval_iff I.hq I.hqr I.hr x

private lemma RatIv.disjoint_of_le {I J : RatIv} (h : I.r ≤ J.q) : Disjoint I.toSet J.toSet := by
  rw [Set.disjoint_left]; intro x hxI hxJ; rw [I.mem_iff] at hxI; rw [J.mem_iff] at hxJ
  have hle : (I.r : ℝ) ≤ (J.q : ℝ) := by exact_mod_cast h
  rcases hxI.2 with h1 | ⟨h1, hs1⟩ <;> rcases hxJ.1 with h2 | ⟨h2, hs2⟩ <;> try linarith
  rw [hs1] at hs2; cases hs2

private def diffOne (I J : RatIv) : List RatIv :=
  (if h : I.q < min I.r J.q then [⟨I.q, min I.r J.q, I.hq, by exact_mod_cast h,
    (by exact_mod_cast min_le_left I.r J.q : ((min I.r J.q : ℚ) : ℝ) ≤ I.r).trans I.hr⟩] else []) ++
  (if h : max I.q J.r < I.r then [⟨max I.q J.r, I.r,
    I.hq.trans (by exact_mod_cast le_max_left I.q J.r), by exact_mod_cast h, I.hr⟩] else [])

private lemma mem_diffOne_subset {I J K : RatIv} (hK : K ∈ diffOne I J) :
    K.toSet ⊆ I.toSet \ J.toSet := by
  simp only [diffOne, List.mem_append] at hK
  rcases hK with hL | hR
  · split_ifs at hL with hL_lt
    · simp only [List.mem_singleton] at hL; subst hL
      have hmin_r : ((min I.r J.q : ℚ) : ℝ) ≤ I.r := by exact_mod_cast min_le_left I.r J.q
      have hmin_q : ((min I.r J.q : ℚ) : ℝ) ≤ J.q := by exact_mod_cast min_le_right I.r J.q
      intro x hx; rw [RatIv.mem_iff] at hx; rw [Set.mem_sdiff, I.mem_iff, J.mem_iff]
      refine ⟨⟨hx.1, ?_⟩, fun hxJ ↦ ?_⟩
      · rcases hx.2 with h | ⟨h, hs⟩
        · exact Or.inl (h.trans_le hmin_r)
        · exact (lt_or_eq_of_le (h ▸ hmin_r)).elim Or.inl (fun heq ↦ Or.inr ⟨heq, hs⟩)
      · rcases hx.2 with h1 | ⟨h1, hs1⟩ <;> rcases hxJ.1 with h2 | ⟨h2, hs2⟩ <;> try linarith
        rw [hs1] at hs2; cases hs2
    · simp at hL
  · split_ifs at hR with hR_lt
    · simp only [List.mem_singleton] at hR; subst hR
      have hmax_q : (I.q : ℝ) ≤ ((max I.q J.r : ℚ) : ℝ) := by exact_mod_cast le_max_left I.q J.r
      have hmax_r : (J.r : ℝ) ≤ ((max I.q J.r : ℚ) : ℝ) := by exact_mod_cast le_max_right I.q J.r
      intro x hx; rw [RatIv.mem_iff] at hx; rw [Set.mem_sdiff, I.mem_iff, J.mem_iff]
      refine ⟨⟨?_, hx.2⟩, fun hxJ ↦ ?_⟩
      · rcases hx.1 with h | ⟨h, hs⟩
        · exact Or.inl (hmax_q.trans_lt h)
        · exact (lt_or_eq_of_le (h ▸ hmax_q)).elim Or.inl (fun heq ↦ Or.inr ⟨heq.symm, hs⟩)
      · rcases hx.1 with h1 | ⟨h1, hs1⟩ <;> rcases hxJ.2 with h2 | ⟨h2, hs2⟩ <;> try linarith
        rw [hs1] at hs2; cases hs2
    · simp at hR

private lemma pairwise_diffOne (I J : RatIv) :
    (diffOne I J).Pairwise (fun K₁ K₂ ↦ Disjoint K₁.toSet K₂.toSet) := by
  unfold diffOne; split_ifs with hL hR
  · refine List.pairwise_cons.mpr ⟨fun K hK ↦ (List.mem_singleton.mp hK) ▸ ?_,
      List.pairwise_singleton _ _⟩
    have hqr : J.q ≤ J.r := by exact_mod_cast J.hqr.le
    exact RatIv.disjoint_of_le ((min_le_right I.r J.q).trans (hqr.trans (le_max_right I.q J.r)))
  · exact List.pairwise_singleton _ _
  · exact List.pairwise_singleton _ _
  · exact List.Pairwise.nil

private lemma union_diffOne (I J : RatIv) : I.toSet \ J.toSet ⊆ ⋃ K ∈ diffOne I J, K.toSet := by
  intro x ⟨hxI, hxJ⟩; rw [I.mem_iff] at hxI; rw [J.mem_iff] at hxJ
  simp only [diffOne, List.mem_append, Set.mem_iUnion]
  by_cases hL_cond : (x.pi : ℝ) < J.q ∨ (x.pi : ℝ) = J.q ∧ x.side = false
  · have hL_lt : I.q < min I.r J.q := lt_min (by exact_mod_cast I.hqr) (by
      rcases hxI.1 with h1 | ⟨h1, hs1⟩ <;> rcases hL_cond with h2 | ⟨h2, hs2⟩
      · exact_mod_cast h1.trans h2
      · exact_mod_cast h2 ▸ h1
      · exact_mod_cast h1 ▸ h2
      · rw [hs1] at hs2; cases hs2)
    let KL : RatIv := ⟨I.q, min I.r J.q, I.hq, by exact_mod_cast hL_lt,
      (by exact_mod_cast min_le_left I.r J.q : ((min I.r J.q : ℚ) : ℝ) ≤ I.r).trans I.hr⟩
    refine ⟨KL, Or.inl (by simp [hL_lt, KL]), (KL.mem_iff x).mpr ⟨hxI.1, ?_⟩⟩
    by_cases hle : I.r ≤ J.q
    · have hm : ((KL.r : ℚ) : ℝ) = I.r := by dsimp [KL]; rw [min_eq_left hle]
      simpa [hm] using hxI.2
    · push Not at hle
      have hm : ((KL.r : ℚ) : ℝ) = J.q := by dsimp [KL]; rw [min_eq_right hle.le]
      simpa [hm] using hL_cond
  · have hR_cond : (J.r : ℝ) < (x.pi : ℝ) ∨ (x.pi : ℝ) = J.r ∧ x.side = true := by
      have hJ1 : (J.q : ℝ) < (x.pi : ℝ) ∨ (x.pi : ℝ) = J.q ∧ x.side = true := by
        rcases lt_trichotomy (x.pi : ℝ) J.q with hlt | heq | hgt
        · exact False.elim (hL_cond (Or.inl hlt))
        · cases hxs : x.side
          · exact False.elim (hL_cond (Or.inr ⟨heq, hxs⟩))
          · exact Or.inr ⟨heq, rfl⟩
        · exact Or.inl hgt
      rcases lt_trichotomy (x.pi : ℝ) J.r with hlt | heq | hgt
      · exact False.elim (hxJ ⟨hJ1, Or.inl hlt⟩)
      · cases hxs : x.side
        · exact False.elim (hxJ ⟨hJ1, Or.inr ⟨heq, hxs⟩⟩)
        · exact Or.inr ⟨heq, rfl⟩
      · exact Or.inl hgt
    have hR_lt : max I.q J.r < I.r := max_lt (by exact_mod_cast I.hqr) (by
      rcases hR_cond with h1 | ⟨h1, hs1⟩ <;> rcases hxI.2 with h2 | ⟨h2, hs2⟩
      · exact_mod_cast h1.trans h2
      · exact_mod_cast h2 ▸ h1
      · exact_mod_cast h1 ▸ h2
      · rw [hs1] at hs2; cases hs2)
    let KR : RatIv := ⟨max I.q J.r, I.r,
      I.hq.trans (by exact_mod_cast le_max_left I.q J.r), by exact_mod_cast hR_lt, I.hr⟩
    refine ⟨KR, Or.inr (by simp [hR_lt, KR]), (KR.mem_iff x).mpr ⟨?_, hxI.2⟩⟩
    by_cases hle : I.q ≤ J.r
    · have hm : ((KR.q : ℚ) : ℝ) = J.r := by dsimp [KR]; rw [max_eq_right hle]
      simpa [hm] using hR_cond
    · push Not at hle
      have hm : ((KR.q : ℚ) : ℝ) = I.q := by dsimp [KR]; rw [max_eq_left hle.le]
      simpa [hm] using hxI.1

private def diffList (I : RatIv) : List RatIv → List RatIv
  | [] => [I]
  | J :: L => (diffList I L).flatMap (fun K ↦ diffOne K J)

private lemma mem_diffList_prop {I K : RatIv} {L : List RatIv} (hK : K ∈ diffList I L) :
    K.toSet ⊆ I.toSet ∧ ∀ J ∈ L, Disjoint K.toSet J.toSet := by
  induction L generalizing K with
  | nil => simp only [diffList, List.mem_singleton] at hK; subst hK; exact ⟨Subset.rfl, by simp⟩
  | cons J L ih =>
    obtain ⟨M, hM, hKM⟩ := List.mem_flatMap.mp hK
    have hsub := mem_diffOne_subset hKM; obtain ⟨hMI, hML⟩ := ih hM
    refine ⟨hsub.trans (Set.sdiff_subset.trans hMI), fun J' hJ' ↦ ?_⟩
    rcases List.mem_cons.mp hJ' with rfl | hJ'
    · exact Set.disjoint_left.mpr fun x hxK hxJ ↦ (hsub hxK).2 hxJ
    · exact (hML J' hJ').mono_left (hsub.trans Set.sdiff_subset)

private lemma pairwise_diffList (I : RatIv) (L : List RatIv) :
    (diffList I L).Pairwise (fun K₁ K₂ ↦ Disjoint K₁.toSet K₂.toSet) := by
  induction L with
  | nil => exact List.pairwise_singleton _ _
  | cons J L ih =>
    simp only [diffList, List.pairwise_flatMap]
    exact ⟨fun K _ ↦ pairwise_diffOne K J, ih.imp fun {K₁ K₂} hdisj M₁ hM₁ M₂ hM₂ ↦
      hdisj.mono ((mem_diffOne_subset hM₁).trans Set.sdiff_subset)
        ((mem_diffOne_subset hM₂).trans Set.sdiff_subset)⟩

private lemma union_diffList (I : RatIv) (L : List RatIv) :
    I.toSet ⊆ (⋃ K ∈ diffList I L, K.toSet) ∪ (⋃ J ∈ L, J.toSet) := by
  induction L with
  | nil => exact fun x hx ↦ Or.inl (Set.mem_iUnion₂.mpr ⟨I, List.mem_singleton.mpr rfl, hx⟩)
  | cons J L ih =>
    intro x hx; rcases ih hx with hxM | hxL
    · obtain ⟨M, hM, hxM⟩ := Set.mem_iUnion₂.mp hxM
      by_cases hxJ : x ∈ J.toSet
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨J, List.mem_cons_self, hxJ⟩)
      · obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp (union_diffOne M J ⟨hxM, hxJ⟩)
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨K, List.mem_flatMap.mpr ⟨M, hM, hK⟩, hxK⟩)
    · obtain ⟨J', hJ', hxJ'⟩ := Set.mem_iUnion₂.mp hxL
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨J', List.mem_cons_of_mem _ hJ', hxJ'⟩)

private def nthSlice (m : ℕ) (I : RatIv) : RatIv where
  q := I.q + (I.r - I.q) / ((m : ℚ) + 2)
  r := I.q + (I.r - I.q) / ((m : ℚ) + 1)
  hq := by
    have h1 : 0 ≤ (I.r - I.q) / ((m : ℚ) + 2) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast I.hqr.le)) (by positivity)
    exact_mod_cast add_nonneg (by exact_mod_cast I.hq) h1
  hqr := by
    have hd : (0 : ℚ) < I.r - I.q := sub_pos.mpr (by exact_mod_cast I.hqr)
    have hlt : (I.r - I.q) / ((m : ℚ) + 2) < (I.r - I.q) / ((m : ℚ) + 1) :=
      div_lt_div_of_pos_left hd (by positivity) (by linarith)
    exact_mod_cast add_lt_add_right hlt I.q
  hr := by
    have hd : (0 : ℚ) ≤ I.r - I.q := sub_nonneg.mpr (by exact_mod_cast I.hqr.le)
    have hle : (I.r - I.q) / ((m : ℚ) + 1) ≤ I.r - I.q :=
      div_le_self hd (by linarith [show (0 : ℚ) ≤ m from Nat.cast_nonneg m])
    exact (by exact_mod_cast (by linarith : I.q + (I.r - I.q) / ((m : ℚ) + 1) ≤ I.r) :
      ((I.q + (I.r - I.q) / ((m : ℚ) + 1) : ℚ) : ℝ) ≤ I.r).trans I.hr

private lemma nthSlice_subset (m : ℕ) (I : RatIv) : (nthSlice m I).toSet ⊆ I.toSet := by
  intro x hx; rw [RatIv.mem_iff] at hx ⊢
  have hq : (I.q : ℝ) < (nthSlice m I).q := by exact_mod_cast (show I.q < (nthSlice m I).q from
    lt_add_of_pos_right _ (div_pos (sub_pos.mpr (by exact_mod_cast I.hqr)) (by positivity)))
  have hr : ((nthSlice m I).r : ℝ) ≤ I.r := by
    exact_mod_cast (show (nthSlice m I).r ≤ I.r by
      dsimp [nthSlice]; have := div_le_self (sub_nonneg.mpr (by exact_mod_cast I.hqr.le))
        (by linarith [show (0 : ℚ) ≤ m from Nat.cast_nonneg m] : (1 : ℚ) ≤ (m : ℚ) + 1); linarith)
  exact ⟨Or.inl (hq.trans_le (hx.1.elim le_of_lt (fun ⟨h, _⟩ ↦ h.ge))),
    hx.2.elim (fun h ↦ Or.inl (h.trans_le hr))
      (fun ⟨h, hs⟩ ↦ (lt_or_eq_of_le (h ▸ hr)).elim Or.inl (fun heq ↦ Or.inr ⟨heq, hs⟩))⟩

private lemma pairwise_nthSlice (I : RatIv) :
    Pairwise (fun m₁ m₂ ↦ Disjoint (nthSlice m₁ I).toSet (nthSlice m₂ I).toSet) := by
  intro m₁ m₂ hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine (RatIv.disjoint_of_le ?_).symm; dsimp [nthSlice]
  have hd : (0 : ℚ) ≤ I.r - I.q := sub_nonneg.mpr (by exact_mod_cast I.hqr.le)
  have hm : ((m₁ : ℚ) + 2) ≤ (m₂ : ℚ) + 1 := by exact_mod_cast (by omega : m₁ + 2 ≤ m₂ + 1)
  exact add_le_add_right (div_le_div_of_nonneg_left hd (by positivity) hm) I.q

private lemma mem_union_nthSlice {I : RatIv} {x : DoubleArrow} (hx : x ∈ I.toSet)
    (hx_gt : (I.q : ℝ) < (x.pi : ℝ)) : x ∈ ⋃ m : ℕ, (nthSlice m I).toSet := by
  classical
  have hd : (0 : ℝ) < (I.r : ℝ) - I.q := sub_pos.mpr I.hqr
  let P : ℕ → Prop := fun m ↦
    mkR (nthSlice m I).q (nthSlice m I).hq ((nthSlice m I).hqr.trans_le (nthSlice m I).hr) ≤ x
  have hex : ∃ m : ℕ, P m := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hx_gt) hd)
    refine ⟨m, (DoubleArrow.lt_iff.mpr (.inl (show
      (mkR (nthSlice m I).q (nthSlice m I).hq ((nthSlice m I).hqr.trans_le (nthSlice m I).hr)).pi <
      x.pi from ?_))).le⟩
    have hm' : 1 / ((m : ℝ) + 2) < ((x.pi : ℝ) - I.q) / ((I.r : ℝ) - I.q) :=
      (div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)).trans hm
    rw [div_lt_div_iff₀ (by positivity) hd] at hm'
    have hq : ((nthSlice m I).q : ℝ) = I.q + ((I.r : ℝ) - I.q) / ((m : ℝ) + 2) := by
      dsimp [nthSlice]; push_cast; ring
    have hdiv : ((I.r : ℝ) - I.q) / ((m : ℝ) + 2) < (x.pi : ℝ) - I.q :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    change ((nthSlice m I).q : ℝ) < (x.pi : ℝ); linarith
  let m := Nat.find hex
  refine Set.mem_iUnion.mpr ⟨m, Nat.find_spec hex, ?_⟩
  cases hm0 : m with
  | zero =>
    have hr : (nthSlice 0 I).r = I.r := by dsimp [nthSlice]; ring
    convert hx.2 using 2
    exact Subtype.ext (congrArg Rat.cast hr)
  | succ m' =>
    have hmin : ¬ P m' := Nat.find_min hex (by omega : m' < m)
    have hlt : x < mkR (nthSlice m' I).q (nthSlice m' I).hq
        ((nthSlice m' I).hqr.trans_le (nthSlice m' I).hr) := not_le.mp hmin
    have hrq : (nthSlice (m' + 1) I).r = (nthSlice m' I).q := by
      dsimp [nthSlice]; push_cast; ring
    have hr1 : ((nthSlice (m' + 1) I).r : ℝ) < 1 :=
      (congrArg Rat.cast hrq).trans_lt ((nthSlice m' I).hqr.trans_le (nthSlice m' I).hr)
    have hmk : mkR (nthSlice m' I).q (nthSlice m' I).hq
        ((nthSlice m' I).hqr.trans_le (nthSlice m' I).hr) =
        mkR (nthSlice (m' + 1) I).r
          ((nthSlice (m' + 1) I).hq.trans (nthSlice (m' + 1) I).hqr.le) hr1 :=
      DoubleArrow.ext_pi_side (Subtype.ext (congrArg Rat.cast hrq.symm)) rfl
    rw [hmk] at hlt
    rcases DoubleArrow.lt_iff.mp hlt with h1 | ⟨hpi, hs⟩
    · exact DoubleArrow.le_iff.mpr (.inl h1)
    · refine DoubleArrow.le_iff.mpr (.inr ⟨hpi, ?_⟩)
      cases hxs : x.side <;> rw [hxs] at hs <;> first | exact le_rfl | cases hs

private def greedyList (enumIv : ℕ → RatIv) : ℕ → List RatIv
  | 0 => [enumIv 0]
  | k + 1 => greedyList enumIv k ++ diffList (enumIv (k + 1)) (greedyList enumIv k)

/-- **Proposition 2.1** (`main.tex` line 147, citing Hernández-Gutiérrez 2013 Prop. 3.1):
for every continuous function $h : \mathbb{A} \to \mathbb{A}$, there exists a pairwise disjoint
sequence $(J_n)_{n \in \mathbb{N}}$ of nonempty clopen intervals such that $\bigcup_{n} J_n$ is
dense in $\mathbb{A}$ and $h|_{J_n}$ is monotone or antitone for every $n \in \mathbb{N}$. -/
theorem proposition_2_1_local_monotone (h : DoubleArrow → DoubleArrow) (hh : Continuous h) :
    ∃ (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, a n < b n) (hb : ∀ n, b n ≤ 1),
      Pairwise (fun i j ↦ Disjoint (DoubleArrow.clopenInterval (a i) (b i) (ha i) (hab i) (hb i))
        (DoubleArrow.clopenInterval (a j) (b j) (ha j) (hab j) (hb j))) ∧
      Dense (⋃ n, DoubleArrow.clopenInterval (a n) (b n) (ha n) (hab n) (hb n)) ∧
      ∀ n, MonotoneOn h (DoubleArrow.clopenInterval (a n) (b n) (ha n) (hab n) (hb n)) ∨
        AntitoneOn h (DoubleArrow.clopenInterval (a n) (b n) (ha n) (hab n) (hb n)) := by
  let GoodIv : Set RatIv := {I : RatIv | MonotoneOn h I.toSet ∨ AntitoneOn h I.toSet}
  have hGood_of_sub : ∀ {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1),
      (MonotoneOn h (DoubleArrow.clopenInterval u v hu huv hv) ∨
        AntitoneOn h (DoubleArrow.clopenInterval u v hu huv hv)) →
      ∃ I ∈ GoodIv, I.toSet ⊆ DoubleArrow.clopenInterval u v hu huv hv := by
    intro u v hu huv hv hmono
    obtain ⟨q, huq, hqv⟩ := exists_rat_btwn huv; obtain ⟨r, hqr, hrv⟩ := exists_rat_btwn hqv
    let I : RatIv := ⟨q, r, hu.trans huq.le, by exact_mod_cast hqr, hrv.le.trans hv⟩
    have hsub : I.toSet ⊆ DoubleArrow.clopenInterval u v hu huv hv := fun x hx ↦ by
      rw [I.mem_iff] at hx; rw [mem_clopenInterval_iff]
      exact ⟨Or.inl (huq.trans_le (hx.1.elim le_of_lt (fun ⟨h, _⟩ ↦ h.ge))),
        Or.inl ((hx.2.elim le_of_lt (fun ⟨h, _⟩ ↦ h.le)).trans_lt hrv)⟩
    exact ⟨I, hmono.elim (fun hm ↦ Or.inl (hm.mono hsub)) (fun ha ↦ Or.inr (ha.mono hsub)), hsub⟩
  have hGood_ne : GoodIv.Nonempty := by
    obtain ⟨u, v, hu, huv, hv, _, _, hmono⟩ :=
      exists_local_monotone_subinterval hh le_rfl zero_lt_one le_rfl
    obtain ⟨I, hI, _⟩ := hGood_of_sub hu huv hv hmono; exact ⟨I, hI⟩
  obtain ⟨enumSub, henum_surj⟩ := (Set.to_countable GoodIv).exists_surjective hGood_ne
  let enumIv : ℕ → RatIv := fun k ↦ (enumSub k).1
  have henum_good : ∀ k, enumIv k ∈ GoodIv := fun k ↦ (enumSub k).2
  have hgl : ∀ k, (∀ I ∈ greedyList enumIv k, I ∈ GoodIv) ∧
      (greedyList enumIv k).Pairwise (fun K₁ K₂ ↦ Disjoint K₁.toSet K₂.toSet) ∧
      (enumIv k).toSet ⊆ ⋃ I ∈ greedyList enumIv k, I.toSet := by
    intro k; induction k with
    | zero =>
      exact ⟨fun I hI ↦ (List.mem_singleton.mp hI) ▸ henum_good 0, List.pairwise_singleton _ _,
        fun x hx ↦ Set.mem_iUnion₂.mpr ⟨enumIv 0, List.mem_singleton.mpr rfl, hx⟩⟩
    | succ k ih =>
      rcases ih with ⟨hgood, hpw, _⟩
      refine ⟨fun I hI ↦ ?_, ?_, fun x hx ↦ ?_⟩
      · rcases List.mem_append.mp hI with h1 | h2
        · exact hgood I h1
        · exact (henum_good (k + 1)).elim (fun hm ↦ Or.inl (hm.mono (mem_diffList_prop h2).1))
            (fun ha ↦ Or.inr (ha.mono (mem_diffList_prop h2).1))
      · exact List.pairwise_append.mpr
          ⟨hpw, pairwise_diffList _ _, fun K hK M hM ↦ ((mem_diffList_prop hM).2 K hK).symm⟩
      · rcases union_diffList (enumIv (k + 1)) (greedyList enumIv k) hx with h1 | h2
        · obtain ⟨I, hI, hxI⟩ := Set.mem_iUnion₂.mp h1
          exact Set.mem_iUnion₂.mpr ⟨I, List.mem_append_right _ hI, hxI⟩
        · obtain ⟨I, hI, hxI⟩ := Set.mem_iUnion₂.mp h2
          exact Set.mem_iUnion₂.mpr ⟨I, List.mem_append_left _ hI, hxI⟩
  have hgl_mono : ∀ k m, k ≤ m → ∀ I ∈ greedyList enumIv k, I ∈ greedyList enumIv m := by
    intro k m hkm; induction hkm with
    | refl => exact fun _ h ↦ h
    | @step m _ ih => exact fun I hI ↦ List.mem_append_left _ (ih I hI)
  let Idx := {I : RatIv // ∃ k, I ∈ greedyList enumIv k}
  have hget_good : ∀ p : Idx, p.1 ∈ GoodIv := fun ⟨_, k, hk⟩ ↦ (hgl k).1 _ hk
  have hget_pw : Pairwise (fun p q : Idx ↦ Disjoint p.1.toSet q.1.toSet) := by
    rintro ⟨I, k₁, hI⟩ ⟨J, k₂, hJ⟩ hne
    let m := max k₁ k₂
    have hIm : I ∈ greedyList enumIv m := hgl_mono k₁ m (le_max_left _ _) I hI
    have hJm : J ∈ greedyList enumIv m := hgl_mono k₂ m (le_max_right _ _) J hJ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hIm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hJm
    have hij : i ≠ j := fun h ↦ hne (Subtype.ext (by subst h; rfl))
    have hpw := (hgl m).2.1; rw [List.pairwise_iff_getElem] at hpw
    rcases lt_or_gt_of_ne hij with h1 | h2
    · exact hpw i j hi hj h1
    · exact (hpw j i hj hi h2).symm
  have hget_dense : Dense (⋃ p : Idx, p.1.toSet) := by
    rw [dense_iff_inter_open]; intro U hU hne
    obtain ⟨q₀, r₀, hq₀, hqr₀, hr₀, hsub₀⟩ := DoubleArrow.exists_rat_clopenInterval_subset hU hne
    obtain ⟨u, v, hu, huv, hv, huq, hvr, hmono⟩ :=
      exists_local_monotone_subinterval hh hq₀ hqr₀ hr₀
    obtain ⟨I, hIgood, hIsub⟩ := hGood_of_sub hu huv hv hmono
    obtain ⟨k, hk⟩ := henum_surj ⟨I, hIgood⟩
    have hIk : enumIv k = I := congrArg Subtype.val hk
    obtain ⟨y, hy⟩ := DoubleArrow.nonempty_clopenInterval (enumIv k).hq (enumIv k).hqr (enumIv k).hr
    obtain ⟨J, hJk, hyJ⟩ := Set.mem_iUnion₂.mp ((hgl k).2.2 hy)
    exact ⟨y, hsub₀
      ⟨(mkR_le_mkR hq₀ (hqr₀.trans_le hr₀) hu (huv.trans_le hv) huq).trans (hIsub (hIk ▸ hy)).1,
       (hIsub (hIk ▸ hy)).2.trans (mkL_le_mkL (hu.trans_lt huv) hv (hq₀.trans_lt hqr₀) hr₀ hvr)⟩,
      Set.mem_iUnion.mpr ⟨⟨J, k, hJk⟩, hyJ⟩⟩
  suffices hex_seq : ∃ seq : ℕ → RatIv, Pairwise (fun i j ↦ Disjoint (seq i).toSet (seq j).toSet) ∧
      Dense (⋃ n, (seq n).toSet) ∧ ∀ n, seq n ∈ GoodIv by
    obtain ⟨seq, hpw, hdense, hgood⟩ := hex_seq
    exact ⟨fun n ↦ (seq n).q, fun n ↦ (seq n).r, fun n ↦ (seq n).hq, fun n ↦ (seq n).hqr,
      fun n ↦ (seq n).hr, hpw, hdense, hgood⟩
  by_cases hinf : Infinite Idx
  · obtain ⟨g, hg⟩ := Countable.exists_injective_nat Idx
    obtain ⟨e, he⟩ :=
      Function.Embedding.schroeder_bernstein (Infinite.natEmbedding Idx).injective hg
    let eqv : ℕ ≃ Idx := Equiv.ofBijective e he
    refine ⟨fun n ↦ (eqv n).1, fun i j hij ↦ hget_pw (eqv.injective.ne hij), ?_,
      fun n ↦ hget_good (eqv n)⟩
    have huniv : (⋃ n, (eqv n).1.toSet) = ⋃ p : Idx, p.1.toSet := by
      ext x; simp only [Set.mem_iUnion]; exact ⟨fun ⟨n, hn⟩ ↦ ⟨eqv n, hn⟩,
        fun ⟨p, hp⟩ ↦ ⟨eqv.symm p, by simpa using hp⟩⟩
    rw [huniv]; exact hget_dense
  · have hfin : Finite Idx := not_infinite_iff_finite.mp hinf
    classical
    rcases nonempty_fintype Idx with ⟨_⟩
    let p₀ : Idx := ⟨enumIv 0, 0, List.mem_singleton.mpr rfl⟩
    let restList : List Idx := (Finset.univ.erase p₀).toList
    let seq : ℕ → RatIv := fun n ↦
      if h : n < restList.length then (restList[n]'h).1
      else nthSlice (n - restList.length) p₀.1
    refine ⟨seq, ?_, ?_, ?_⟩
    · intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      dsimp [seq]; split_ifs with hi hj hj
      · exact hget_pw ((Finset.nodup_toList (Finset.univ.erase p₀)).getElem_inj_iff.ne.mpr hij)
      · exact (hget_pw (Finset.ne_of_mem_erase
          (Finset.mem_toList.mp (restList.getElem_mem hi)))).mono_right (nthSlice_subset _ _)
      · omega
      · exact pairwise_nthSlice p₀.1 (by omega)
    · rw [dense_iff_inter_open]; intro U hU hne
      obtain ⟨z, hzU, hzS⟩ := dense_iff_inter_open.mp hget_dense U hU hne
      obtain ⟨p, hzp⟩ := Set.mem_iUnion.mp hzS
      by_cases hp0 : p = p₀
      · subst hp0
        by_cases hgt : (p₀.1.q : ℝ) < (z.pi : ℝ)
        · obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp (mem_union_nthSlice hzp hgt)
          exact ⟨z, hzU, Set.mem_iUnion.mpr ⟨restList.length + m, by
            dsimp [seq]; split_ifs
            · omega
            · rw [Nat.add_sub_cancel_left]; exact hzm⟩⟩
        · obtain ⟨q₁, r₁, hq₁, hqr₁, hr₁, hsub₁⟩ := DoubleArrow.exists_rat_clopenInterval_subset
            (hU.inter (DoubleArrow.isClopen_clopenInterval p₀.1.hq p₀.1.hqr p₀.1.hr).2)
            ⟨z, hzU, hzp⟩
          let w := mkL r₁ (hq₁.trans_lt hqr₁) hr₁
          have hw_mem : w ∈ U ∩ p₀.1.toSet :=
            hsub₁ (Set.right_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft hq₁ hqr₁ hr₁).le)
          have hw_gt : (p₀.1.q : ℝ) < (w.pi : ℝ) := by
            have hq_le : (p₀.1.q : ℝ) ≤ q₁ := by
              rcases (p₀.1.mem_iff _).mp (hsub₁ (Set.left_mem_Icc.mpr
                (DoubleArrow.mkRight_lt_mkLeft hq₁ hqr₁ hr₁).le)).2 with h1 | ⟨heq, _⟩
              · exact h1.le
              · exact heq.ge
            exact hq_le.trans_lt (show (q₁ : ℝ) < (w.pi : ℝ) from hqr₁)
          obtain ⟨m, hwm⟩ := Set.mem_iUnion.mp (mem_union_nthSlice hw_mem.2 hw_gt)
          exact ⟨w, hw_mem.1, Set.mem_iUnion.mpr ⟨restList.length + m, by
            dsimp [seq]; split_ifs
            · omega
            · rw [Nat.add_sub_cancel_left]; exact hwm⟩⟩
      · obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem (Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨hp0, Finset.mem_univ p⟩))
        change i < restList.length at hi
        exact ⟨z, hzU, Set.mem_iUnion.mpr ⟨i, by
          dsimp [seq]; split_ifs
          rw [congrArg Subtype.val hpi]; exact hzp⟩⟩
    · intro n; dsimp [seq]; split_ifs with hn
      · exact hget_good _
      · exact (hget_good p₀).elim (fun hm ↦ Or.inl (hm.mono (nthSlice_subset _ _)))
          (fun ha ↦ Or.inr (ha.mono (nthSlice_subset _ _)))

end Proposition21

section Proposition22

private lemma proposition_2_2_of_monotone (h : DoubleArrow → DoubleArrow) (hh : Continuous h)
    (hmono : Monotone h) :
    ∃ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1),
      (∃ c : DoubleArrow, ∀ x ∈ DoubleArrow.clopenInterval a b ha hab hb, h x = c) ∨
      StrictMonoOn h (DoubleArrow.clopenInterval a b ha hab hb) ∨
      StrictAntiOn h (DoubleArrow.clopenInterval a b ha hab hb) := by
  by_cases hflat : ∃ x y : DoubleArrow, (x.pi : ℝ) < (y.pi : ℝ) ∧ h x = h y
  · obtain ⟨x, y, hxy, hheq⟩ := hflat
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    obtain ⟨r, hqr, hry⟩ := exists_rat_btwn hqy
    have hq0 : (0 : ℝ) ≤ q := x.pi.2.1.trans hxq.le
    have hqr' : (q : ℝ) < r := by exact_mod_cast hqr
    have hr1 : (r : ℝ) ≤ 1 := hry.le.trans y.pi.2.2
    refine ⟨q, r, hq0, hqr', hr1,
      Or.inl ⟨h x, fun z hz ↦ le_antisymm
        (hheq ▸ hmono (hz.2.trans (DoubleArrow.lt_iff.mpr (.inl (show
          (mkL r (hq0.trans_lt hqr') hr1).pi < y.pi from hry))).le))
        (hmono ((DoubleArrow.lt_iff.mpr (.inl (show
          x.pi < (mkR q hq0 (hqr'.trans_le hr1)).pi from hxq))).le.trans hz.1))⟩⟩
  · push Not at hflat
    have hstrict_pi : ∀ x y : DoubleArrow, (x.pi : ℝ) < (y.pi : ℝ) → h x < h y := fun x y hxy ↦
      lt_of_le_of_ne (hmono (DoubleArrow.lt_iff.mpr (.inl hxy)).le) (hflat x y hxy)
    refine ⟨0, 1, le_rfl, zero_lt_one, le_rfl, Or.inr (Or.inl fun x _ y _ hxy ↦ ?_)⟩
    rcases DoubleArrow.lt_iff.mp hxy with hpi | ⟨hpi, hside⟩
    · exact hstrict_pi x y hpi
    · have hxside : x.side = false := by
        cases hx : x.side
        · rfl
        · rw [hx] at hside; cases hside
      have hyside : y.side = true := by
        rw [hxside] at hside; cases hy : y.side
        · rw [hy] at hside; cases hside
        · rfl
      rcases DoubleArrow.eq_mkLeft_or_mkRight x with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have ht1 : t.1 < 1 := by
          rcases lt_or_eq_of_le t.2.2 with hlt | heq
          · exact hlt
          · exfalso
            have hy1 : (y.pi : ℝ) = 1 := (congrArg Subtype.val hpi).symm.trans heq
            rcases DoubleArrow.le_iff.mp (le_top : y ≤ ⊤) with h1 | ⟨_, hs⟩
            · have : (y.pi : ℝ) < 1 := h1; linarith
            · rw [hyside] at hs; exact absurd hs (by decide)
        have hy_eq : y = mkR t.1 t.2.1.le ht1 :=
          DoubleArrow.ext_pi_side (Subtype.ext (congrArg Subtype.val hpi.symm)) hyside
        rw [hy_eq]
        refine lt_of_le_of_ne (hmono (mkL_lt_mkR t.2.1 ht1).le) fun heq ↦ ?_
        rcases DoubleArrow.eq_mkLeft_or_mkRight (h (mkR t.1 t.2.1.le ht1)) with ⟨s, hs⟩ | ⟨s, hs⟩
        · obtain ⟨n, hn⟩ := exists_nat_Icc_right_subset t.2.1 ht1
            ((DoubleArrow.isClopen_Iic_false s).2.preimage hh)
            (show h (mkR t.1 t.2.1.le ht1) ≤ mkL s.1 s.2.1 s.2.2 from hs.le)
          let t' : ℝ := min ((t.1 + 1) / 2) (t.1 + 1 / (2 * ((n : ℝ) + 1)))
          have htt' : t.1 < t' := lt_min (by linarith) (lt_add_of_pos_right t.1 (by positivity))
          have ht'1 : t' < 1 := min_lt_iff.mpr (.inl (by linarith))
          have hmem : h (mkR t' (t.2.1.le.trans htt'.le) ht'1) ≤ h (mkR t.1 t.2.1.le ht1) := by
            refine (hn _ (mkR_le_mkR t.2.1.le ht1 (t.2.1.le.trans htt'.le) ht'1 htt'.le)
              ((mkR_lt_mkL _ _ _ _ (lt_min ht'1 ?_)).le)).trans_eq hs.symm
            have h1 : t' ≤ t.1 + 1 / (2 * ((n : ℝ) + 1)) := min_le_right _ _
            have h2 : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) :=
              div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
            linarith
          exact not_lt_of_ge hmem (hstrict_pi _ _ htt')
        · obtain ⟨n, hn⟩ := exists_nat_Icc_left_subset t.2.1 ht1
            ((DoubleArrow.isClopen_Ici_true s).2.preimage hh)
            (show mkR s.1 s.2.1 s.2.2 ≤ h (mkL t.1 t.2.1 ht1.le) from (heq.trans hs).ge)
          let t' : ℝ := max (t.1 / 2) (t.1 - 1 / (2 * ((n : ℝ) + 1)))
          have ht'0 : 0 < t' := lt_max_of_lt_left (half_pos t.2.1)
          have ht't : t' < t.1 := max_lt (half_lt_self t.2.1) (sub_lt_self t.1 (by positivity))
          have hmem : h (mkL t.1 t.2.1 ht1.le) ≤ h (mkL t' ht'0 (ht't.le.trans ht1.le)) := by
            refine (heq.trans hs).trans_le (hn _ ((mkR_lt_mkL _ _ _ _ (max_lt ht'0 ?_)).le)
              (mkL_lt_mkL ht'0 (ht't.le.trans ht1.le) t.2.1 ht1.le ht't).le)
            have h1 : t.1 - 1 / (2 * ((n : ℝ) + 1)) ≤ t' := le_max_right _ _
            have h2 : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) :=
              div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
            linarith
          exact not_lt_of_ge hmem (hstrict_pi _ _ ht't)
      · rw [DoubleArrow.side_mkRight] at hxside; cases hxside

/-- **Proposition 2.2** (`main.tex` line 151): every continuous monotone or antitone function
$h : \mathbb{A} \to \mathbb{A}$ is either constant or strictly monotone (strictly increasing or
strictly decreasing) on some nonempty clopen interval. -/
theorem proposition_2_2_local_strict_monotone (h : DoubleArrow → DoubleArrow) (hh : Continuous h)
    (hmono : Monotone h ∨ Antitone h) :
    ∃ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1),
      (∃ c : DoubleArrow, ∀ x ∈ DoubleArrow.clopenInterval a b ha hab hb, h x = c) ∨
      StrictMonoOn h (DoubleArrow.clopenInterval a b ha hab hb) ∨
      StrictAntiOn h (DoubleArrow.clopenInterval a b ha hab hb) := by
  rcases hmono with hm | ha
  · exact proposition_2_2_of_monotone h hh hm
  · obtain ⟨a, b, ha0, hab, hb, hres⟩ := proposition_2_2_of_monotone (flipDA ∘ h)
      (flipDA.continuous.comp hh) (fun _ _ hxy ↦ flipDA_le_iff.mpr (ha hxy))
    refine ⟨a, b, ha0, hab, hb, ?_⟩
    rcases hres with ⟨c, hc⟩ | hsm | hsa
    · exact Or.inl ⟨flipDA.symm c, fun x hx ↦ by simpa using congrArg flipDA.symm (hc x hx)⟩
    · exact Or.inr (Or.inr fun x hx y hy hxy ↦ flipDA_lt_iff.mp (hsm hx hy hxy))
    · exact Or.inr (Or.inl fun x hx y hy hxy ↦ flipDA_lt_iff.mp (hsa hx hy hxy))

private noncomputable def rescaleDA {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (w : DoubleArrow) : DoubleArrow where
  toSplitInterval := SplitInterval.mk ⟨a + (w.pi : ℝ) * (b - a),
    by nlinarith [w.pi.2.1, sub_pos.mpr hab], by nlinarith [w.pi.2.2, sub_pos.mpr hab]⟩ w.side
  bottom_le := SplitInterval.le_iff.mpr (by
    rcases lt_or_eq_of_le (show 0 ≤ a + (w.pi : ℝ) * (b - a) by
        nlinarith [w.pi.2.1, sub_pos.mpr hab]) with hlt | heq
    · exact .inl (Subtype.coe_lt_coe.mp hlt)
    · refine .inr ⟨Subtype.ext heq, ?_⟩
      have hw0 : (w.pi : ℝ) = 0 := ((mul_eq_zero.mp (by
        nlinarith [w.pi.2.1, sub_pos.mpr hab] : (w.pi : ℝ) * (b - a) = 0)).resolve_right
        (sub_pos.mpr hab).ne')
      rcases SplitInterval.le_iff.mp w.bottom_le with h1 | ⟨_, hs⟩
      · have : (0 : ℝ) < (w.pi : ℝ) := h1; linarith
      · exact hs)
  le_top := SplitInterval.le_iff.mpr (by
    rcases lt_or_eq_of_le (show a + (w.pi : ℝ) * (b - a) ≤ 1 by
        nlinarith [w.pi.2.2, sub_pos.mpr hab]) with hlt | heq
    · exact .inl (Subtype.coe_lt_coe.mp hlt)
    · refine .inr ⟨Subtype.ext heq, ?_⟩
      have hw1 : (w.pi : ℝ) = 1 := by
        linarith [(mul_eq_zero.mp (by nlinarith [w.pi.2.2, sub_pos.mpr hab] :
          (1 - (w.pi : ℝ)) * (b - a) = 0)).resolve_right (sub_pos.mpr hab).ne']
      rcases SplitInterval.le_iff.mp w.le_top with h1 | ⟨_, hs⟩
      · have : (w.pi : ℝ) < 1 := h1; linarith
      · exact hs)

private lemma rescaleDA_strictMono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    StrictMono (rescaleDA ha hab hb) := by
  intro w₁ w₂ hw; have hba : 0 < b - a := sub_pos.mpr hab
  rcases DoubleArrow.lt_iff.mp hw with hpi | ⟨hpi, hside⟩
  · have hpi' : (w₁.pi : ℝ) < (w₂.pi : ℝ) := hpi
    exact DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp (show
      a + (w₁.pi : ℝ) * (b - a) < a + (w₂.pi : ℝ) * (b - a) by nlinarith)))
  · exact DoubleArrow.lt_iff.mpr (.inr ⟨Subtype.ext (by
      change a + (w₁.pi : ℝ) * (b - a) = a + (w₂.pi : ℝ) * (b - a)
      rw [congrArg Subtype.val hpi]), hside⟩)

private lemma rescaleDA_mem_clopenInterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (w : DoubleArrow) : rescaleDA ha hab hb w ∈ DoubleArrow.clopenInterval a b ha hab hb := by
  have hlo : rescaleDA ha hab hb ⊥ = mkR a ha (hab.trans_le hb) :=
    DoubleArrow.ext_pi_side (Subtype.ext (by change a + (0 : ℝ) * (b - a) = a; ring)) rfl
  have hhi : rescaleDA ha hab hb ⊤ = mkL b (ha.trans_lt hab) hb :=
    DoubleArrow.ext_pi_side (Subtype.ext (by change a + (1 : ℝ) * (b - a) = b; ring)) rfl
  exact ⟨(show mkR a ha (hab.trans_le hb) ≤ rescaleDA ha hab hb w from
      hlo.symm.le.trans ((rescaleDA_strictMono ha hab hb).monotone bot_le)),
    (show rescaleDA ha hab hb w ≤ mkL b (ha.trans_lt hab) hb from
      ((rescaleDA_strictMono ha hab hb).monotone le_top).trans hhi.le)⟩

private lemma range_rescaleDA {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Set.range (rescaleDA ha hab hb) = DoubleArrow.clopenInterval a b ha hab hb := by
  ext x; refine ⟨by rintro ⟨w, rfl⟩; exact rescaleDA_mem_clopenInterval ha hab hb w, fun hx ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab; rw [mem_clopenInterval_iff] at hx
  have hcoord : a ≤ (x.pi : ℝ) ∧ (x.pi : ℝ) ≤ b :=
    ⟨hx.1.elim le_of_lt (fun ⟨h, _⟩ ↦ h.ge), hx.2.elim le_of_lt (fun ⟨h, _⟩ ↦ h.le)⟩
  let t : ℝ := ((x.pi : ℝ) - a) / (b - a)
  refine ⟨{ toSplitInterval := SplitInterval.mk ⟨t, div_nonneg (sub_nonneg.mpr hcoord.1) hba.le,
              (div_le_one hba).mpr (sub_le_sub_right hcoord.2 a)⟩ x.side
            bottom_le := SplitInterval.le_iff.mpr ((div_nonneg (sub_nonneg.mpr hcoord.1)
              hba.le).lt_or_eq.elim (fun h ↦ .inl (Subtype.coe_lt_coe.mp h)) (fun h ↦
              .inr ⟨Subtype.ext h, by
                have hxa : (x.pi : ℝ) = a := by
                  have := (div_eq_zero_iff.mp h.symm).resolve_right hba.ne'; linarith
                rcases hx.1 with h1 | ⟨_, hs⟩
                · linarith
                · change true ≤ x.side; simp [hs]⟩))
            le_top := SplitInterval.le_iff.mpr (((div_le_one hba).mpr (sub_le_sub_right
              hcoord.2 a)).lt_or_eq.elim (fun h ↦ .inl (Subtype.coe_lt_coe.mp h)) (fun h ↦
              .inr ⟨Subtype.ext h, by
                have hxb : (x.pi : ℝ) = b := by
                  have := (div_eq_iff hba.ne').mp h; linarith
                rcases hx.2 with h1 | ⟨_, hs⟩
                · linarith
                · change x.side ≤ false; simp [hs]⟩)) },
    DoubleArrow.ext_pi_side (Subtype.ext (by
      change a + t * (b - a) = (x.pi : ℝ); dsimp [t]; rw [div_mul_cancel₀ _ hba.ne']; ring)) rfl⟩

private lemma rescaleDA_continuous {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Continuous (rescaleDA ha hab hb) := by
  rw [OrderTopology.continuous_iff]; let f := rescaleDA ha hab hb
  have hf_mono := rescaleDA_strictMono ha hab hb; intro u; refine ⟨?_, ?_⟩
  · by_cases hlo : u < mkR a ha (hab.trans_le hb)
    · rw [show f ⁻¹' Set.Ioi u = Set.univ from Set.eq_univ_of_forall fun w ↦
        hlo.trans_le (rescaleDA_mem_clopenInterval ha hab hb w).1]
      exact isOpen_univ
    · push Not at hlo; by_cases hhi : mkL b (ha.trans_lt hab) hb ≤ u
      · rw [show f ⁻¹' Set.Ioi u = ∅ from Set.eq_empty_of_forall_notMem fun w hw ↦
          not_lt_of_ge (hhi.trans' (rescaleDA_mem_clopenInterval ha hab hb w).2) hw]
        exact isOpen_empty
      · push Not at hhi; obtain ⟨w₀, rfl⟩ := (range_rescaleDA ha hab hb).ge ⟨hlo, hhi.le⟩
        rw [show f ⁻¹' Set.Ioi (f w₀) = Set.Ioi w₀ by ext w; exact hf_mono.lt_iff_lt]
        exact isOpen_Ioi
  · by_cases hhi : mkL b (ha.trans_lt hab) hb < u
    · rw [show f ⁻¹' Set.Iio u = Set.univ from Set.eq_univ_of_forall fun w ↦
        (rescaleDA_mem_clopenInterval ha hab hb w).2.trans_lt hhi]
      exact isOpen_univ
    · push Not at hhi; by_cases hlo : u ≤ mkR a ha (hab.trans_le hb)
      · rw [show f ⁻¹' Set.Iio u = ∅ from Set.eq_empty_of_forall_notMem fun w hw ↦
          not_lt_of_ge ((rescaleDA_mem_clopenInterval ha hab hb w).1.trans' hlo) hw]
        exact isOpen_empty
      · push Not at hlo; obtain ⟨w₀, rfl⟩ := (range_rescaleDA ha hab hb).ge ⟨hlo.le, hhi⟩
        rw [show f ⁻¹' Set.Iio (f w₀) = Set.Iio w₀ by ext w; exact hf_mono.lt_iff_lt]
        exact isOpen_Iio

private lemma image_rescaleDA_clopenInterval {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (hb₀ : b₀ ≤ 1)
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1) :
    ∃ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1),
      DoubleArrow.clopenInterval a b ha hab hb ⊆ DoubleArrow.clopenInterval a₀ b₀ ha₀ hab₀ hb₀ ∧
      DoubleArrow.clopenInterval a b ha hab hb =
        rescaleDA ha₀ hab₀ hb₀ '' DoubleArrow.clopenInterval a₁ b₁ ha₁ hab₁ hb₁ := by
  let f := rescaleDA ha₀ hab₀ hb₀; have hba : 0 < b₀ - a₀ := sub_pos.mpr hab₀
  let a : ℝ := a₀ + a₁ * (b₀ - a₀); let b : ℝ := a₀ + b₁ * (b₀ - a₀)
  have ha : 0 ≤ a := by nlinarith
  have hab : a < b := by nlinarith
  have hb : b ≤ 1 := by nlinarith
  have hlo : f (mkR a₁ ha₁ (hab₁.trans_le hb₁)) = mkR a ha (hab.trans_le hb) :=
    DoubleArrow.ext_pi_side rfl rfl
  have hhi : f (mkL b₁ (ha₁.trans_lt hab₁) hb₁) = mkL b (ha.trans_lt hab) hb :=
    DoubleArrow.ext_pi_side rfl rfl
  have hsub : DoubleArrow.clopenInterval a b ha hab hb ⊆
      DoubleArrow.clopenInterval a₀ b₀ ha₀ hab₀ hb₀ := fun x hx ↦
    ⟨(rescaleDA_mem_clopenInterval ha₀ hab₀ hb₀ (mkR a₁ ha₁ (hab₁.trans_le hb₁))).1.trans
        (hlo.symm.le.trans (show mkR a ha (hab.trans_le hb) ≤ x from hx.1)),
      ((show x ≤ mkL b (ha.trans_lt hab) hb from hx.2).trans hhi.symm.le).trans
        (rescaleDA_mem_clopenInterval ha₀ hab₀ hb₀ (mkL b₁ (ha₁.trans_lt hab₁) hb₁)).2⟩
  refine ⟨a, b, ha, hab, hb, hsub, ?_⟩
  ext x; constructor
  · intro hx; obtain ⟨w, rfl⟩ := (range_rescaleDA ha₀ hab₀ hb₀).ge (hsub hx)
    refine ⟨w, ⟨not_lt.mp fun hlt ↦ not_lt_of_ge
        (hlo.symm.le.trans (show mkR a ha (hab.trans_le hb) ≤ f w from hx.1))
        (rescaleDA_strictMono ha₀ hab₀ hb₀ hlt),
      not_lt.mp fun hlt ↦ not_lt_of_ge
        ((show f w ≤ mkL b (ha.trans_lt hab) hb from hx.2).trans hhi.symm.le)
        (rescaleDA_strictMono ha₀ hab₀ hb₀ hlt)⟩, rfl⟩
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact ⟨(show mkR a ha (hab.trans_le hb) ≤ f w from
        hlo.symm.le.trans ((rescaleDA_strictMono ha₀ hab₀ hb₀).monotone hw1)),
      (show f w ≤ mkL b (ha.trans_lt hab) hb from
        ((rescaleDA_strictMono ha₀ hab₀ hb₀).monotone hw2).trans hhi.le)⟩

/-- Local normal form on any nonempty clopen interval: every continuous map
$h : \mathbb{A} \to \mathbb{A}$ restricts on some nonempty clopen subinterval of
$[\langle a_0, 1\rangle, \langle b_0, 0\rangle]$ to a constant, strictly increasing, or strictly
decreasing map. -/
theorem exists_clopenInterval_const_or_strictMono (h : DoubleArrow → DoubleArrow)
    (hh : Continuous h) {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (hb₀ : b₀ ≤ 1) :
    ∃ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1),
      DoubleArrow.clopenInterval a b ha hab hb ⊆ DoubleArrow.clopenInterval a₀ b₀ ha₀ hab₀ hb₀ ∧
      ((∃ c : DoubleArrow, ∀ x ∈ DoubleArrow.clopenInterval a b ha hab hb, h x = c) ∨
        StrictMonoOn h (DoubleArrow.clopenInterval a b ha hab hb) ∨
        StrictAntiOn h (DoubleArrow.clopenInterval a b ha hab hb)) := by
  let h₁ : DoubleArrow → DoubleArrow := h ∘ rescaleDA ha₀ hab₀ hb₀
  obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, _, _, hmono₁⟩ :=
    proposition_2_1_local_monotone h₁ (hh.comp (rescaleDA_continuous ha₀ hab₀ hb₀))
  let h₂ : DoubleArrow → DoubleArrow := h₁ ∘ rescaleDA (ha₁ 0) (hab₁ 0) (hb₁ 0)
  have hmono₂ : Monotone h₂ ∨ Antitone h₂ := (hmono₁ 0).elim
    (fun hm ↦ Or.inl fun _ _ hxy ↦ hm (rescaleDA_mem_clopenInterval _ _ _ _)
      (rescaleDA_mem_clopenInterval _ _ _ _) ((rescaleDA_strictMono _ _ _).monotone hxy))
    (fun ha ↦ Or.inr fun _ _ hxy ↦ ha (rescaleDA_mem_clopenInterval _ _ _ _)
      (rescaleDA_mem_clopenInterval _ _ _ _) ((rescaleDA_strictMono _ _ _).monotone hxy))
  obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hres₂⟩ := proposition_2_2_local_strict_monotone h₂
    ((hh.comp (rescaleDA_continuous ha₀ hab₀ hb₀)).comp
      (rescaleDA_continuous (ha₁ 0) (hab₁ 0) (hb₁ 0))) hmono₂
  obtain ⟨w₁, z₁, hw₁, hwz₁, hz₁, _, himg₂⟩ :=
    image_rescaleDA_clopenInterval (ha₁ 0) (hab₁ 0) (hb₁ 0) ha₂ hab₂ hb₂
  obtain ⟨a, b, ha, hab, hb, hsub₀, himg₀⟩ :=
    image_rescaleDA_clopenInterval ha₀ hab₀ hb₀ hw₁ hwz₁ hz₁
  have hlift : ∀ x ∈ DoubleArrow.clopenInterval a b ha hab hb,
      ∃ z ∈ DoubleArrow.clopenInterval a₂ b₂ ha₂ hab₂ hb₂,
        rescaleDA ha₀ hab₀ hb₀ (rescaleDA (ha₁ 0) (hab₁ 0) (hb₁ 0) z) = x := by
    intro x hx; rw [himg₀] at hx; rcases hx with ⟨w, hw, rfl⟩
    rw [himg₂] at hw; rcases hw with ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  refine ⟨a, b, ha, hab, hb, hsub₀, ?_⟩
  rcases hres₂ with ⟨c, hc⟩ | hsm | hsa
  · refine Or.inl ⟨c, fun x hx ↦ ?_⟩; obtain ⟨z, hz, rfl⟩ := hlift x hx; exact hc z hz
  · refine Or.inr (Or.inl fun x hx y hy hxy ↦ ?_)
    obtain ⟨zx, hzx, rfl⟩ := hlift x hx; obtain ⟨zy, hzy, rfl⟩ := hlift y hy
    refine hsm hzx hzy (not_le.mp fun hnot ↦ not_lt_of_ge ?_ hxy)
    exact (rescaleDA_strictMono ha₀ hab₀ hb₀).monotone
      ((rescaleDA_strictMono (ha₁ 0) (hab₁ 0) (hb₁ 0)).monotone hnot)
  · refine Or.inr (Or.inr fun x hx y hy hxy ↦ ?_)
    obtain ⟨zx, hzx, rfl⟩ := hlift x hx; obtain ⟨zy, hzy, rfl⟩ := hlift y hy
    refine hsa hzx hzy (not_le.mp fun hnot ↦ not_lt_of_ge ?_ hxy)
    exact (rescaleDA_strictMono ha₀ hab₀ hb₀).monotone
      ((rescaleDA_strictMono (ha₁ 0) (hab₁ 0) (hb₁ 0)).monotone hnot)

end Proposition22

end Papers.arxiv_2208_00509
