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

public import Papers.arxiv_2206_10279.Skein.FirstReduction
public import Papers.arxiv_2206_10279.Skein.SecondReduction

/-!
# Conflict Thread Construction and Crossing-Gap Engine in `Sk(ω₁)`

This module formalizes Section 4.4, Part 1 (*Defining the conflicting thread $T^*$*) together with
the crossing-gap engine for Claim `\label{reduceorderlemma}` (B)/(C) of Petr Hájek and Andrés
Quilis, *A complete metric space without non-trivial separable Lipschitz retracts*
(`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`,
lines 1086–1174 and 1252–1260).

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `exists_anchor_pair_and_succ_ord`: Fact 1 — anchor pair $p, q \in S$ with $0 < d(p, q) < 1/8$
  and successor ordinal $\lambda + 1 < \omega_1$ separating their ancestors with
  $P_{\lambda+1}(p)$ in a thread interior at stage $\lambda + 1$.
- `exists_clopen_sep_skSub`, `not_exists_lipschitz_into_skSub_of_small_gaps`: Fact 2 — compact
  clopen separation of $\mathrm{Sk}(\lambda + 1)$ and the
  resulting obstruction to $2K$-Lipschitz maps from small-gap threads.
- `totallySeparatedSpace_of_interior_eq_empty`, `instTotallySeparatedSpace_subthread`:
  total separatedness for empty-interior threads and subthreads.
- `ConflictData`, `ConflictData.Tstar`, `ConflictData.inclTstar`,
  `instTotallySeparatedSpace_Tstar`, `exists_conflictData`: combined conflict-thread package
  (Facts 1–5, including `\label{widehatScontainsancestry}`).
- `ConflictData.exists_large_gap_of_crossing`: crossing-gap lower bound for subthread crossings of
  threads in $\mathcal{T}_0$.

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 4.4, Fact 1 (lines 1094–1122): `exists_anchor_pair_and_succ_ord`.
  - Section 4.4, Fact 2 (`\label{Finalthread}`, lines 1124–1141):
    `exists_clopen_sep_skSub`, `not_exists_lipschitz_into_skSub_of_small_gaps`.
  - Section 4.4, Facts 3–5 (`\label{widehatScontainsancestry}`, lines 1143–1174):
    `ConflictData`, `ConflictData.Tstar`,
    `ConflictData.inclTstar`, `exists_conflictData`.
  - Section 4.4, Claim `\label{reduceorderlemma}` (B)/(C) crossing step (lines 1252–1260):
    `ConflictData.exists_large_gap_of_crossing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_10279

open Filter MeasureTheory Metric Set
open scoped NNReal Ordinal Topology

/-! ### Fact 1: Anchor Pair and Separating Successor Ordinal -/

private theorem mem_skGen_succ_of_notMem {lam : Ordinal.{0}} {x : SkOmega1}
    (hx_sub : x ∈ skSub (Order.succ lam)) (hx_not : x ∉ skSub lam) :
    x ∈ skGen (Order.succ lam) := by
  refine ⟨hx_sub, ?_⟩
  simp only [mem_iUnion, not_exists]
  exact fun α hα ↦ hx_not (skSub_mono (Order.le_of_lt_succ α.2) hα)

/-- Fact 1 (Section 4.4): in any nonempty subset `S ⊆ Sk(ω₁)` with no isolated points, there exist
`p, q ∈ S` with `0 < dist p q < 1 / 8` and a countable successor ordinal `Order.succ lam` such that
`p, q ∈ B(Sk(lam + 1), 1 / 8)°`, their order-`(lam + 1)` ancestors are distinct, and
`ancestor (Order.succ lam) p` lies in a thread interior at stage `lam + 1`. -/
theorem exists_anchor_pair_and_succ_ord {S : Set SkOmega1}
    (hS_ne : S.Nonempty)
    (hS_no_iso : ∀ x ∈ S, ∀ r > 0, ∃ y ∈ S, y ≠ x ∧ dist x y < r) :
    ∃ (p q : SkOmega1) (lam : Ordinal.{0}) (hlam : lam < omega1)
      (i₀ : skPairs lam) (γ₀ : DeltaSeq),
      p ∈ S ∧ q ∈ S ∧ 0 < dist p q ∧ dist p q < 1 / 8 ∧
      p ∈ openBallSet (skSub (Order.succ lam)) (1 / 8) ∧
      q ∈ openBallSet (skSub (Order.succ lam)) (1 / 8) ∧
      ancestor (Order.succ lam) p ≠ ancestor (Order.succ lam) q ∧
      ancestor (Order.succ lam) p ∈ pairThreadInterior hlam i₀ γ₀ := by
  obtain ⟨p₀, hp₀⟩ := hS_ne
  obtain ⟨q₀, hq₀, hq₀_ne, hdpq₀⟩ := hS_no_iso p₀ hp₀ (1 / 8) (by norm_num)
  have hdpq₀_pos : 0 < dist p₀ q₀ := dist_pos.mpr hq₀_ne.symm
  let E : Set Ordinal.{0} := {β | β < omega1 ∧ p₀ ∈ openBallSet (skSub β) (1 / 8) ∧
    q₀ ∈ openBallSet (skSub β) (1 / 8) ∧ ancestor β p₀ ≠ ancestor β q₀}
  have hE_ne : E.Nonempty := by
    let μ := max (skOrd p₀) (skOrd q₀)
    have hp₀_μ : p₀ ∈ skSub μ := skSub_mono (le_max_left _ _) (mem_skSub_skOrd p₀)
    have hq₀_μ : q₀ ∈ skSub μ := skSub_mono (le_max_right _ _) (mem_skSub_skOrd q₀)
    refine ⟨μ, max_lt (skOrd_lt_omega1 p₀) (skOrd_lt_omega1 q₀),
      subset_openBallSet (by norm_num) hp₀_μ, subset_openBallSet (by norm_num) hq₀_μ, ?_⟩
    rw [ancestor_of_mem_skSub hp₀_μ, ancestor_of_mem_skSub hq₀_μ]
    exact hq₀_ne.symm
  set β₀ : Ordinal.{0} := sInf E
  have hβ₀_mem : β₀ ∈ E := csInf_mem hE_ne
  obtain ⟨hβ₀_lt, hp₀_ball, hq₀_ball, hanc_ne⟩ := hβ₀_mem
  have hap_mem : ancestor β₀ p₀ ∈ skSub β₀ :=
    ancestor_mem_skSub (existsUnique_ancestor_of_mem_openBallSet hβ₀_lt hp₀_ball).exists
  have haq_mem : ancestor β₀ q₀ ∈ skSub β₀ :=
    ancestor_mem_skSub (existsUnique_ancestor_of_mem_openBallSet hβ₀_lt hq₀_ball).exists
  have hβ₀_ne0 : β₀ ≠ 0 := by
    intro h0
    have hap0 : ancestor β₀ p₀ ∈ ({anchorA_sk, anchorB_sk} : Set SkOmega1) := by
      simpa only [h0, skSub_zero] using hap_mem
    have haq0 : ancestor β₀ q₀ ∈ ({anchorA_sk, anchorB_sk} : Set SkOmega1) := by
      simpa only [h0, skSub_zero] using haq_mem
    have hdist_half : dist (ancestor β₀ p₀) (ancestor β₀ q₀) = 1 / 2 := by
      rcases hap0 with h1 | h1 <;> rcases haq0 with h2 | h2
      · exact (hanc_ne (h1.trans h2.symm)).elim
      · rw [h1, h2]; exact dist_anchorA_sk_anchorB_sk
      · rw [h1, h2, dist_comm]; exact dist_anchorA_sk_anchorB_sk
      · exact (hanc_ne (h1.trans h2.symm)).elim
    linarith [dist_ancestor_le_dist hβ₀_lt hp₀_ball hq₀_ball]
  have hβ₀_nlim : ¬ Order.IsSuccLimit β₀ := by
    intro hlim
    have hcl_eq : skSub β₀ = closure (⋃ α : Set.Iio β₀, skSub α.1) :=
      skSub_eq_closure_iUnion_of_isSuccLimit hlim hβ₀_lt.le
    have hex_prev : ∀ x, x ∈ openBallSet (skSub β₀) (1 / 8) →
        ∃ α < β₀, x ∈ openBallSet (skSub α) (1 / 8) := fun x hx ↦ by
      obtain ⟨z, hz_sub, hxz⟩ := (mem_openBallSet_iff (skSub_nonempty β₀)).mp hx
      obtain ⟨y, hy_u, hzy⟩ :=
        Metric.mem_closure_iff.mp (hcl_eq ▸ hz_sub) (1 / 8 - dist x z) (by linarith)
      obtain ⟨⟨α, hα⟩, hyα⟩ := mem_iUnion.mp hy_u
      refine ⟨α, hα, (mem_openBallSet_iff (skSub_nonempty α)).mpr ⟨y, hyα, ?_⟩⟩
      linarith [dist_triangle x z y, dist_comm y z]
    obtain ⟨α₁, hα₁, hp₀_α₁⟩ := hex_prev p₀ hp₀_ball
    obtain ⟨α₂, hα₂, hq₀_α₂⟩ := hex_prev q₀ hq₀_ball
    let αstar : Ordinal.{0} := max α₁ α₂
    have hp₀_ge : ∀ δ, αstar ≤ δ → p₀ ∈ openBallSet (skSub δ) (1 / 8) := fun δ hδ ↦
      openBallSet_mono (skSub_nonempty α₁) (skSub_mono ((le_max_left α₁ α₂).trans hδ)) hp₀_α₁
    have hq₀_ge : ∀ δ, αstar ≤ δ → q₀ ∈ openBallSet (skSub δ) (1 / 8) := fun δ hδ ↦
      openBallSet_mono (skSub_nonempty α₂) (skSub_mono ((le_max_right α₁ α₂).trans hδ)) hq₀_α₂
    have hanc_eq : ∀ δ, αstar ≤ δ → δ < β₀ → ancestor δ p₀ = ancestor δ q₀ := fun δ h1 h2 ↦ by
      by_contra hne
      exact not_lt_of_ge (csInf_le' (show δ ∈ E from ⟨h2.trans hβ₀_lt, hp₀_ge δ h1,
        hq₀_ge δ h1, hne⟩)) h2
    obtain ⟨u, hu_u, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hcl_eq ▸ hap_mem)
    obtain ⟨v, hv_u, hv_lim⟩ := mem_closure_iff_seq_limit.mp (hcl_eq ▸ haq_mem)
    choose αu hαu using fun n ↦ mem_iUnion.mp (hu_u n)
    choose αv hαv using fun n ↦ mem_iUnion.mp (hv_u n)
    let δ : ℕ → Ordinal.{0} := fun n ↦ max αstar (max (αu n).1 (αv n).1)
    have hdist_le : ∀ n, dist (ancestor β₀ p₀) (ancestor β₀ q₀) ≤
        dist (u n) (ancestor β₀ p₀) + dist (v n) (ancestor β₀ q₀) := fun n ↦ by
      have hδ_ge : αstar ≤ δ n := le_max_left _ _
      have hδ_lt : δ n < β₀ := max_lt (max_lt hα₁ hα₂) (max_lt (αu n).2 (αv n).2)
      have hδ_ω : δ n < omega1 := hδ_lt.trans hβ₀_lt
      have hp_δ := hp₀_ge (δ n) hδ_ge; have hq_δ := hq₀_ge (δ n) hδ_ge
      have hbp := dist_eq_dist_ancestor_add hδ_ω (ancestor_mem_openBallSet hδ_lt.le hβ₀_lt hp_δ)
        (skSub_mono ((le_max_left _ _).trans (le_max_right _ _)) (hαu n))
      have hbq := dist_eq_dist_ancestor_add hδ_ω (ancestor_mem_openBallSet hδ_lt.le hβ₀_lt hq_δ)
        (skSub_mono ((le_max_right _ _).trans (le_max_right _ _)) (hαv n))
      rw [ancestor_ancestor_eq hδ_lt.le hβ₀_lt hp_δ] at hbp
      rw [ancestor_ancestor_eq hδ_lt.le hβ₀_lt hq_δ] at hbq
      have h1 : dist (ancestor β₀ p₀) (ancestor (δ n) p₀) ≤ dist (u n) (ancestor β₀ p₀) := by
        rw [dist_comm (u n)]; linarith [dist_nonneg (x := ancestor (δ n) p₀) (y := u n)]
      have h2 : dist (ancestor (δ n) p₀) (ancestor β₀ q₀) ≤ dist (v n) (ancestor β₀ q₀) := by
        rw [hanc_eq (δ n) hδ_ge hδ_lt, dist_comm (ancestor (δ n) q₀), dist_comm (v n)]
        linarith [dist_nonneg (x := ancestor (δ n) q₀) (y := v n)]
      exact (dist_triangle _ (ancestor (δ n) p₀) _).trans (add_le_add h1 h2)
    have hzero : Tendsto (fun n ↦ dist (u n) (ancestor β₀ p₀) + dist (v n) (ancestor β₀ q₀))
        atTop (nhds 0) := by
      simpa only [add_zero] using
        (tendsto_iff_dist_tendsto_zero.mp hu_lim).add (tendsto_iff_dist_tendsto_zero.mp hv_lim)
    exact hanc_ne (dist_eq_zero.mp (le_antisymm
      (ge_of_tendsto hzero (Eventually.of_forall hdist_le)) dist_nonneg))
  have hsucc_ex : ∃ lam : Ordinal.{0}, β₀ = Order.succ lam := by
    by_contra hno
    exact hβ₀_nlim (Order.isSuccLimit_iff_of_orderBot.mpr
      ⟨hβ₀_ne0, Order.isSuccPrelimit_of_succ_ne fun α hα ↦ hno ⟨α, hα.symm⟩⟩)
  obtain ⟨lam, hβ₀_eq⟩ := hsucc_ex
  have hlam : lam < omega1 := (Order.lt_succ lam).trans (hβ₀_eq ▸ hβ₀_lt)
  rw [hβ₀_eq] at hβ₀_lt hp₀_ball hq₀_ball hanc_ne hap_mem haq_mem
  have hnot_both : ¬ (ancestor (Order.succ lam) p₀ ∈ skSub lam ∧
      ancestor (Order.succ lam) q₀ ∈ skSub lam) := by
    rintro ⟨hap_lam, haq_lam⟩
    have hto_lam : ∀ x, x ∈ openBallSet (skSub (Order.succ lam)) (1 / 8) →
        ancestor (Order.succ lam) x ∈ skSub lam →
        x ∈ openBallSet (skSub lam) (1 / 8) ∧
          ancestor lam x = ancestor (Order.succ lam) x := fun x hx hax ↦ by
      have hd : dist x (ancestor (Order.succ lam) x) < 1 / 8 := by
        rw [(ancestor_mem_ancestors
          (existsUnique_ancestor_of_mem_openBallSet hβ₀_lt hx).exists).2]; exact hx
      have hx_lam : x ∈ openBallSet (skSub lam) (1 / 8) :=
        (mem_openBallSet_iff (skSub_nonempty lam)).mpr ⟨_, hax, hd⟩
      exact ⟨hx_lam, by
        rw [← ancestor_ancestor_eq (Order.le_succ lam) hβ₀_lt hx_lam, ancestor_of_mem_skSub hax]⟩
    obtain ⟨hp₀_lam, hap_eq⟩ := hto_lam p₀ hp₀_ball hap_lam
    obtain ⟨hq₀_lam, haq_eq⟩ := hto_lam q₀ hq₀_ball haq_lam
    have hle : β₀ ≤ lam := csInf_le' (show lam ∈ E from
      ⟨hlam, hp₀_lam, hq₀_lam, by rwa [hap_eq, haq_eq]⟩)
    exact not_lt_of_ge (hβ₀_eq ▸ hle) (Order.lt_succ lam)
  rcases not_and_or.mp hnot_both with hap_not | haq_not
  · obtain ⟨i₀, γ₀, hint⟩ :=
      exists_pairThread_of_mem_skGen hlam (mem_skGen_succ_of_notMem hap_mem hap_not)
    exact ⟨p₀, q₀, lam, hlam, i₀, γ₀, hp₀, hq₀, hdpq₀_pos, hdpq₀, hp₀_ball, hq₀_ball,
      hanc_ne, hint⟩
  · obtain ⟨i₀, γ₀, hint⟩ :=
      exists_pairThread_of_mem_skGen hlam (mem_skGen_succ_of_notMem haq_mem haq_not)
    exact ⟨q₀, p₀, lam, hlam, i₀, γ₀, hq₀, hp₀, by rwa [dist_comm], by rwa [dist_comm],
      hq₀_ball, hp₀_ball, hanc_ne.symm, hint⟩

/-! ### Fact 2: Clopen Separation in `Sk(λ + 1)` -/

/-- Clopen separation of `x ∈ pairThreadInterior hlam i₀ γ₀` from any distinct
`y ∈ skSub (Order.succ lam)` by a compact set `C₀ ⊆ skSub (Order.succ lam)` and its closed
complement `C₁ = skSub (Order.succ lam) \ C₀` at strictly positive distance `d₀ > 0`. -/
theorem exists_clopen_sep_skSub {lam : Ordinal.{0}} (hlam : lam < omega1)
    {i₀ : skPairs lam} {γ₀ : DeltaSeq} {x y : SkOmega1}
    (hx_int : x ∈ pairThreadInterior hlam i₀ γ₀)
    (hy_sub : y ∈ skSub (Order.succ lam)) (hxy : x ≠ y) :
    ∃ (C₀ C₁ : Set SkOmega1) (d₀ : ℝ),
      IsCompact C₀ ∧ IsClosed C₁ ∧ C₀ ⊆ skSub (Order.succ lam) ∧
      C₁ = skSub (Order.succ lam) \ C₀ ∧
      x ∈ C₀ ∧ y ∈ C₁ ∧ C₀ ∪ C₁ = skSub (Order.succ lam) ∧
      0 < d₀ ∧ ∀ u ∈ C₀, ∀ v ∈ C₁, d₀ ≤ dist u v := by
  obtain ⟨C₀, hC₀_comp, hC₀_int, hx_C₀, hC₀_diam, hC₀_clopen⟩ :=
    exists_clopen_in_skSub_of_mem_skGen hlam hx_int (dist_pos.mpr hxy)
  have hC₀_sub : C₀ ⊆ skSub (Order.succ lam) := fun z hz ↦
    (pairThreadInterior_subset_skGen hlam i₀ γ₀ (hC₀_int hz)).1
  let C₁ : Set SkOmega1 := skSub (Order.succ lam) \ C₀
  have hy_C₁ : y ∈ C₁ := ⟨hy_sub, fun hy_C₀ ↦
    not_lt_of_ge (Metric.dist_le_diam_of_mem hC₀_comp.isBounded hx_C₀ hy_C₀) hC₀_diam⟩
  have hC₁_closed : IsClosed C₁ := by
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hC₀_clopen.isOpen
    have hC₁_eq : C₁ = skSub (Order.succ lam) ∩ Uᶜ := by
      ext z
      exact ⟨fun ⟨hz, hnot⟩ ↦ ⟨hz, fun hzU ↦ hnot (show (⟨z, hz⟩ : skSub _) ∈ (↑) ⁻¹' C₀ from
          hU_eq ▸ hzU)⟩,
        fun ⟨hz, hnotU⟩ ↦ ⟨hz, fun hzC ↦ hnotU (show (⟨z, hz⟩ : skSub _) ∈ (↑) ⁻¹' U from
          hU_eq.symm ▸ hzC)⟩⟩
    rw [hC₁_eq]
    exact (isClosed_skSub (Order.succ_le_of_lt hlam)).inter hU_open.isClosed_compl
  obtain ⟨u₀, hu₀_C₀, hu₀_min⟩ := hC₀_comp.exists_isMinOn ⟨x, hx_C₀⟩
    (Metric.continuous_infDist_pt C₁).continuousOn
  have hd₀_pos : 0 < Metric.infDist u₀ C₁ := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC₁_closed.isOpen_compl u₀ (fun h ↦ h.2 hu₀_C₀)
    refine hr.trans_le ((Metric.le_infDist ⟨y, hy_C₁⟩).mpr fun v hv ↦ ?_)
    by_contra! hlt
    exact hball (Metric.mem_ball.mpr (by rwa [dist_comm])) hv
  exact ⟨C₀, C₁, Metric.infDist u₀ C₁, hC₀_comp, hC₁_closed, hC₀_sub, rfl, hx_C₀, hy_C₁,
    Set.union_sdiff_cancel hC₀_sub, hd₀_pos,
    fun u hu v hv ↦ (hu₀_min hu).trans (Metric.infDist_le_dist_of_mem hv)⟩

/-- Fact 2: if `C₀, C₁` are closed sets covering `Sk(λ + 1)` at mutual
distance at least `d₀ > 0` with `x ∈ C₀` and `y ∈ C₁`, then no thread `T` whose gaps all have
length `< d₀ / (2 * K)` admits a `(2 * K)`-Lipschitz map into `Sk(λ + 1)` sending `0 ↦ x` and
`endpoint ↦ y`. -/
theorem not_exists_lipschitz_into_skSub_of_small_gaps {lam : Ordinal.{0}}
    {C₀ C₁ : Set SkOmega1} {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁)
    (hcov : skSub (Order.succ lam) ⊆ C₀ ∪ C₁)
    (hsep : ∀ u ∈ C₀, ∀ v ∈ C₁, d₀ ≤ dist u v)
    {x y : SkOmega1} (hx : x ∈ C₀) (hy : y ∈ C₁)
    {K : ℝ≥0} (hK : (0 : ℝ) < K)
    {T : RThread} (hgap : ∀ u v : T.Point, T.IsGap u v → dist u v < d₀ / (2 * (K : ℝ))) :
    ¬ ∃ F : T.Point → SkOmega1,
      LipschitzWith (2 * K) F ∧ (∀ t, F t ∈ skSub (Order.succ lam)) ∧
      F T.zero = x ∧ F T.endpoint = y := by
  rintro ⟨F, hF, hF_mem, hF0, hF1⟩
  have h2K : (0 : ℝ) < (2 * K : ℝ≥0) := by push_cast; positivity
  exact not_exists_lipschitzWith_separated h2K hd₀ hC₀ hC₁ hsep
    (fun u v huv ↦ by push_cast; exact hgap u v huv)
    ⟨F, hF, fun t ↦ hcov (hF_mem t), hF0 ▸ hx, T.endpoint, hF1 ▸ hy⟩

/-! ### Total Separatedness and Subthread Measure Helpers -/

/-- Every `RThread` whose underlying carrier has empty interior is totally separated. -/
theorem totallySeparatedSpace_of_interior_eq_empty {T : RThread}
    (hint : interior T.carrier = ∅) : TotallySeparatedSpace T.Point where
  isTotallySeparated_univ := by
    have hsep : ∀ x y : T.Point, x < y →
        ∃ u v : Set T.Point, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧
          Set.univ ⊆ u ∪ v ∧ Disjoint u v := fun x y hxy ↦ by
      have hnot : ¬ Set.Ioo x.val y.val ⊆ T.carrier := fun hsub ↦ by
        have hm : (x.val + y.val) / 2 ∈ interior T.carrier :=
          interior_maximal hsub isOpen_Ioo ⟨by linarith [RThread.Point.lt_iff.mp hxy],
            by linarith [RThread.Point.lt_iff.mp hxy]⟩
        rw [hint] at hm; exact hm
      obtain ⟨w, hw_Ioo, hw_not⟩ := Set.not_subset.mp hnot
      refine ⟨{z : T.Point | z.val < w}, {z : T.Point | w < z.val},
        isOpen_lt (RThread.Point.continuous_val T) continuous_const,
        isOpen_lt continuous_const (RThread.Point.continuous_val T),
        hw_Ioo.1, hw_Ioo.2,
        fun z _ ↦ lt_or_gt_of_ne (fun (heq : z.val = w) ↦ hw_not (heq ▸ z.mem)),
        Set.disjoint_left.mpr fun z h1 h2 ↦ lt_asymm (show z.val < w from h1) h2⟩
    intro x _ y _ hxy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hsep x y hlt
    · obtain ⟨u, v, hu, hv, hyu, hxv, hcov, hdisj⟩ := hsep y x hgt
      exact ⟨v, u, hv, hu, hxv, hyu, fun z hz ↦ (hcov hz).symm, hdisj.symm⟩

/-- Every closed subthread of a totally separated thread is totally separated. -/
instance instTotallySeparatedSpace_subthread (T : RThread) [TotallySeparatedSpace T.Point]
    (p q : T.Point) (hpq : p < q) : TotallySeparatedSpace (T.subthread p q hpq).Point where
  isTotallySeparated_univ := fun x _ y _ hxy ↦ by
    let iso := T.subthreadIso p q hpq
    let f : (T.subthread p q hpq).Point → T.Point := fun z ↦ (iso.symm z).1
    have hf : Continuous f := continuous_subtype_val.comp iso.symm.continuous
    obtain ⟨u, v, hu, hv, hxu, hyv, hcov, hdisj⟩ :=
      TotallySeparatedSpace.isTotallySeparated_univ (x := f x) (y := f y) trivial trivial
        (fun h ↦ hxy (iso.symm.injective (Subtype.ext h)))
    exact ⟨f ⁻¹' u, f ⁻¹' v, hu.preimage hf, hv.preimage hf, hxu, hyv,
      fun z _ ↦ hcov (mem_univ (f z)), hdisj.preimage f⟩

private theorem one_quarter_lt_volume_subthread_fatThread (γ : DeltaSeq) (a : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) {x y : (fatThread γ a ha ha1).Point}
    (hx : x.val < 1 / 8) (hy : 7 / 8 < y.val) (hxy : x < y) :
    ENNReal.ofReal (1 / 4) <
      MeasureTheory.volume ((fatThread γ a ha ha1).subthread x y hxy).carrier := by
  let A : Set ℝ := fatThreadSet γ ∩ Set.Icc x.val y.val
  have hshift : ((fatThread γ a ha ha1).subthread x y hxy).carrier =
      (fun t ↦ x.val + t) ⁻¹' A := by
    change (fun t ↦ t - x.val) '' A = (fun t ↦ x.val + t) ⁻¹' A
    ext z
    exact ⟨fun ⟨t, ht, htz⟩ ↦ by simpa only [mem_preimage, ← htz, add_sub_cancel] using ht,
      fun hz ↦ ⟨x.val + z, hz, add_sub_cancel_left x.val z⟩⟩
  have hcov : fatThreadSet γ ⊆ A ∪ (Set.Ico (0 : ℝ) (1 / 8) ∪ Set.Ioc (7 / 8) 1) := by
    intro t ht; have ht01 := fatThreadSet_subset_Icc γ ht
    by_cases h1 : t < x.val
    · exact Or.inr (Or.inl ⟨ht01.1, h1.trans hx⟩)
    · by_cases h2 : y.val < t
      · exact Or.inr (Or.inr ⟨hy.trans h2, ht01.2⟩)
      · exact Or.inl ⟨ht, le_of_not_gt h1, le_of_not_gt h2⟩
  have hends : MeasureTheory.volume (Set.Ico (0 : ℝ) (1 / 8) ∪ Set.Ioc (7 / 8) 1) ≤
      ENNReal.ofReal (1 / 4) := by
    calc MeasureTheory.volume (Set.Ico (0 : ℝ) (1 / 8) ∪ Set.Ioc (7 / 8) 1)
        ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) (1 / 8)) +
            MeasureTheory.volume (Set.Ioc (7 / 8 : ℝ) 1) := measure_union_le _ _
      _ = ENNReal.ofReal (1 / 8 - 0) + ENNReal.ofReal (1 - 7 / 8) := by
            rw [Real.volume_Ico, Real.volume_Ioc]
      _ = ENNReal.ofReal (1 / 4) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hfat_le : MeasureTheory.volume (fatThreadSet γ) ≤
      MeasureTheory.volume A + ENNReal.ofReal (1 / 4) :=
    (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add le_rfl hends))
  rw [hshift, MeasureTheory.measure_preimage_add]
  by_contra! hle
  have hsum : MeasureTheory.volume (fatThreadSet γ) ≤ ENNReal.ofReal (1 / 2) :=
    hfat_le.trans ((add_le_add hle le_rfl).trans_eq (by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num))
  exact not_lt_of_ge hsum (one_half_lt_volume_fatThreadSet γ)

private theorem interior_subthread_eq_empty {T : RThread} (hint : interior T.carrier = ∅)
    {x y : T.Point} (hxy : x < y) : interior (T.subthread x y hxy).carrier = ∅ := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.addRight (-x.val)
  have he : (T.subthread x y hxy).carrier = e '' (T.carrier ∩ Set.Icc x.val y.val) := by
    change (fun t ↦ t - x.val) '' _ = (fun t ↦ t + -x.val) '' _
    simp only [sub_eq_add_neg]
  rw [he, ← e.image_interior,
    Set.subset_empty_iff.mp ((interior_mono Set.inter_subset_left).trans_eq hint), Set.image_empty]

private theorem exists_countable_subset_dense {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (U : Set X) :
    ∃ D : Set X, D.Countable ∧ D ⊆ U ∧ U ⊆ closure D := by
  obtain ⟨E, hEc, hEd⟩ := TopologicalSpace.exists_countable_dense U
  refine ⟨((↑) : U → X) '' E, hEc.image _, by rintro _ ⟨x, -, rfl⟩; exact x.2, fun u hu ↦ ?_⟩
  exact image_closure_subset_closure_image continuous_subtype_val
    ⟨⟨u, hu⟩, hEd.closure_eq ▸ mem_univ _, rfl⟩

/-! ### Conflict Thread Package `ConflictData` (Facts 1–5) -/

/-- Bundled data for the conflict thread `T* = T_{γ*}(p, q)` constructed in Section 4.4, Part 1
(Facts 1–5) for a separable subset `S ⊆ Sk(ω₁)` with no isolated points and constant `K > 0`. -/
structure ConflictData (S : Set SkOmega1) (K : ℝ≥0) where
  /-- First anchor point `p ∈ S` of `T*`. -/
  p : SkOmega1
  /-- Second anchor point `q ∈ S` of `T*`. -/
  q : SkOmega1
  /-- Membership `p ∈ S`. -/
  hp : p ∈ S
  /-- Membership `q ∈ S`. -/
  hq : q ∈ S
  /-- Positivity `0 < dist p q`. -/
  hpq_pos : 0 < dist p q
  /-- Upper bound `dist p q ≤ 1 / 2`. -/
  hpq_le : dist p q ≤ 1 / 2
  /-- Predecessor ordinal `lam0 < ω₁` of the target stage `Order.succ lam0`. -/
  lam0 : Ordinal.{0}
  /-- Countability `lam0 < ω₁`. -/
  hlam0 : lam0 < omega1
  /-- `p` lies in `B(Sk(lam0 + 1), 1 / 8)°`. -/
  hp_ball : p ∈ openBallSet (skSub (Order.succ lam0)) (1 / 8)
  /-- `q` lies in `B(Sk(lam0 + 1), 1 / 8)°`. -/
  hq_ball : q ∈ openBallSet (skSub (Order.succ lam0)) (1 / 8)
  /-- Distinctness of the order-`(lam0 + 1)` ancestors of `p` and `q`. -/
  hanc_ne : ancestor (Order.succ lam0) p ≠ ancestor (Order.succ lam0) q
  /-- Closed separable ancestor-closed enlargement `Shat ⊇ S` (Fact 3). -/
  Shat : Set SkOmega1
  /-- Closedness of `Shat`. -/
  hShat_closed : IsClosed Shat
  /-- Separability of `Shat`. -/
  hShat_sep : TopologicalSpace.IsSeparable Shat
  /-- Inclusion `S ⊆ Shat`. -/
  hS_sub : S ⊆ Shat
  /-- Closure of `Shat` under `< 1 / 8`-ancestors (Fact 3). -/
  hShat_anc : ∀ x ∈ Shat, ∀ β < omega1,
    x ∈ openBallSet (skSub β) (1 / 8) → ancestor β x ∈ Shat
  /-- Countable family `T0` of threads covering all successor-generation points of `Shat`. -/
  T0 : Set (Σ lam : {α : Ordinal.{0} // α < omega1}, skPairs lam.1 × DeltaSeq)
  /-- Countability of `T0`. -/
  hT0_count : T0.Countable
  /-- Covering property of `T0` on successor-generation points of `Shat`. -/
  hT0_cov : ∀ x ∈ Shat, ∀ (lam : Ordinal.{0}) (hlam : lam < omega1),
    x ∈ skGen (Order.succ lam) →
    ∃ i γ, (⟨⟨lam, hlam⟩, i, γ⟩ :
      Σ lam : {α : Ordinal.{0} // α < omega1}, skPairs lam.1 × DeltaSeq) ∈ T0 ∧
      x ∈ pairThreadInterior hlam i γ
  /-- Countable dense subset `D1 τ` of `{x | x.val < 1 / 8}` in `pairThread τ`. -/
  D1 : ∀ τ : (Σ lam : {α : Ordinal.{0} // α < omega1}, skPairs lam.1 × DeltaSeq),
    Set (pairThread τ.2.1 τ.2.2).Point
  /-- Countable dense subset `D2 τ` of `{y | 7 / 8 < y.val}` in `pairThread τ`. -/
  D2 : ∀ τ : (Σ lam : {α : Ordinal.{0} // α < omega1}, skPairs lam.1 × DeltaSeq),
    Set (pairThread τ.2.1 τ.2.2).Point
  /-- Inclusion `D1 τ ⊆ {x | x.val < 1 / 8}`. -/
  hD1_sub : ∀ τ, D1 τ ⊆ {x | x.val < 1 / 8}
  /-- Density `{x | x.val < 1 / 8} ⊆ closure (D1 τ)`. -/
  hD1_dense : ∀ τ, {x | x.val < 1 / 8} ⊆ closure (D1 τ)
  /-- Inclusion `D2 τ ⊆ {y | 7 / 8 < y.val}`. -/
  hD2_sub : ∀ τ, D2 τ ⊆ {y | 7 / 8 < y.val}
  /-- Density `{y | 7 / 8 < y.val} ⊆ closure (D2 τ)`. -/
  hD2_dense : ∀ τ, {y | 7 / 8 < y.val} ⊆ closure (D2 τ)
  /-- Diagonal gap sequence `γ* ∈ Δ` defining `T*` (Fact 4). -/
  γstar : DeltaSeq
  /-- Uniform small-gap bound `γstar k < 1 / (16 * K)` (Fact 4). -/
  hγstar_small : ∀ k, γstar.toFun k < 1 / (16 * (K : ℝ))
  /-- Diagonal Lipschitz obstruction on subthreads `[x, y]_τ` (Fact 4). -/
  hno_lip_subthread : ∀ (L' : ℝ≥0), (0 : ℝ) < L' → L' ≤ 2 * K →
    ∀ (Tsub : RThread), HasSmallGaps Tsub γstar.toFun →
    ∀ τ ∈ T0, ∀ x ∈ D1 τ, ∀ y ∈ D2 τ, ∀ (hxy : x < y),
      (∀ u v : Tsub.Point, Tsub.IsGap u v →
        dist u v < ((pairThread τ.2.1 τ.2.2).subthread x y hxy).width / (L' : ℝ)) →
      ¬ ∃ G : Tsub.Point → ((pairThread τ.2.1 τ.2.2).subthread x y hxy).Point,
        LipschitzWith L' G ∧
        G Tsub.zero = ((pairThread τ.2.1 τ.2.2).subthread x y hxy).zero ∧
        G Tsub.endpoint = ((pairThread τ.2.1 τ.2.2).subthread x y hxy).endpoint
  /-- Final obstruction on `T*` into `Sk(lam0 + 1)` (Fact 5). -/
  hno_final : ¬ ∃ F : (skeinThread p q hpq_pos hpq_le γstar).Point → SkOmega1,
    LipschitzWith (2 * K) F ∧
    (∀ t, F t ∈ skSub (Order.succ lam0)) ∧
    F (skeinThread p q hpq_pos hpq_le γstar).zero = ancestor (Order.succ lam0) p ∧
    F (skeinThread p q hpq_pos hpq_le γstar).endpoint = ancestor (Order.succ lam0) q

/-- The conflict thread `T* = T_{γ*}(p, q)` associated to `cd : ConflictData S K`. -/
noncomputable abbrev ConflictData.Tstar {S : Set SkOmega1} {K : ℝ≥0}
    (cd : ConflictData S K) : RThread :=
  skeinThread cd.p cd.q cd.hpq_pos cd.hpq_le cd.γstar

/-- Isometric embedding of `cd.Tstar` into `Sk(ω₁)` sending `0 ↦ cd.p` and `1 ↦ cd.q`. -/
noncomputable abbrev ConflictData.inclTstar {S : Set SkOmega1} {K : ℝ≥0}
    (cd : ConflictData S K) : cd.Tstar.Point → SkOmega1 :=
  inclSkeinThread cd.p cd.q cd.hpq_pos cd.hpq_le cd.γstar

/-- The conflict thread `cd.Tstar` is totally separated. -/
instance instTotallySeparatedSpace_Tstar {S : Set SkOmega1} {K : ℝ≥0} (cd : ConflictData S K) :
    TotallySeparatedSpace cd.Tstar.Point :=
  totallySeparatedSpace_of_interior_eq_empty
    (interior_skeinThread_eq_empty cd.p cd.q cd.hpq_pos cd.hpq_le cd.γstar)

/-- Existence of the conflict-thread package `ConflictData S K` (Section 4.4, Part 1, Facts 1–5)
for any nonempty separable subset `S ⊆ Sk(ω₁)` with no isolated points and any `K > 0`. -/
theorem exists_conflictData {S : Set SkOmega1}
    (hS_sep : TopologicalSpace.IsSeparable S) (hS_ne : S.Nonempty)
    (hS_no_iso : ∀ x ∈ S, ∀ r > 0, ∃ y ∈ S, y ≠ x ∧ dist x y < r)
    {K : ℝ≥0} (hK : (0 : ℝ) < K) :
    Nonempty (ConflictData S K) := by
  classical
  obtain ⟨p, q, lam0, hlam0, i₀, γ₀, hp, hq, hpq_pos, hpq_lt, hp_ball, hq_ball, hanc_ne,
    hp_int⟩ := exists_anchor_pair_and_succ_ord hS_ne hS_no_iso
  have hpq_le : dist p q ≤ 1 / 2 := by linarith
  have hsucc0 : Order.succ lam0 < omega1 := isSuccLimit_omega1.succ_lt hlam0
  have haq_sub : ancestor (Order.succ lam0) q ∈ skSub (Order.succ lam0) :=
    ancestor_mem_skSub (existsUnique_ancestor_of_mem_openBallSet hsucc0 hq_ball).exists
  obtain ⟨C₀, C₁, d₀, hC₀_comp, hC₁_closed, _, _, hx_C₀, hy_C₁, hcov_eq, hd₀, hsep⟩ :=
    exists_clopen_sep_skSub hlam0 hp_int haq_sub hanc_ne
  obtain ⟨Shat, hShat_closed, hShat_sep, hS_sub, hShat_anc⟩ :=
    exists_separable_ancestor_closed hS_sep
  let Idx := Σ lam : {α : Ordinal.{0} // α < omega1}, skPairs lam.1 × DeltaSeq
  obtain ⟨T0, hT0_count, hT0_cov⟩ := exists_countable_threads_covering_succ_gen hShat_sep
  choose D1 hD1_count hD1_sub hD1_dense using fun τ : Idx ↦
    exists_countable_subset_dense {x : (pairThread τ.2.1 τ.2.2).Point | x.val < 1 / 8}
  choose D2 hD2_count hD2_sub hD2_dense using fun τ : Idx ↦
    exists_countable_subset_dense {y : (pairThread τ.2.1 τ.2.2).Point | 7 / 8 < y.val}
  let SubIdx := Σ τ : T0, (D1 τ.1) × (D2 τ.1)
  have _ : Countable T0 := hT0_count.to_subtype
  have _ : ∀ τ : T0, Countable (D1 τ.1) := fun τ ↦ (hD1_count τ.1).to_subtype
  have _ : ∀ τ : T0, Countable (D2 τ.1) := fun τ ↦ (hD2_count τ.1).to_subtype
  have hSub_ne : Nonempty SubIdx := by
    have hap_Shat := hShat_anc p (hS_sub hp) (Order.succ lam0) hsucc0 hp_ball
    obtain ⟨i₁, γ₁, hτ₁, -⟩ :=
      hT0_cov _ hap_Shat lam0 hlam0 (pairThreadInterior_subset_skGen hlam0 i₀ γ₀ hp_int)
    let τ₁ : Idx := ⟨⟨lam0, hlam0⟩, i₁, γ₁⟩
    obtain ⟨x₁, -, hx₁⟩ := mem_closure_iff.mp
      (hD1_dense τ₁ (show (pairThread i₁ γ₁).zero.val < 1 / 8 by rw [RThread.zero_val]; norm_num))
      Set.univ isOpen_univ (mem_univ _)
    obtain ⟨y₁, -, hy₁⟩ := mem_closure_iff.mp
      (hD2_dense τ₁ (show 7 / 8 < (pairThread i₁ γ₁).endpoint.val by
        rw [RThread.endpoint_val, fatThread_len]; norm_num))
      Set.univ isOpen_univ (mem_univ _)
    exact ⟨⟨⟨τ₁, hτ₁⟩, ⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩⟩
  obtain ⟨enum, henum_surj⟩ := exists_surjective_nat SubIdx
  let hxy_of : ∀ s : SubIdx, s.2.1.1 < s.2.2.1 := fun s ↦ by
    have h1 : s.2.1.1.val < 1 / 8 := hD1_sub s.1.1 s.2.1.2
    have h2 : 7 / 8 < s.2.2.1.val := hD2_sub s.1.1 s.2.2.2
    exact RThread.Point.lt_iff.mpr (by linarith)
  let T_of : SubIdx → RThread := fun s ↦
    (pairThread s.1.1.2.1 s.1.1.2.2).subthread s.2.1.1 s.2.2.1 (hxy_of s)
  let Tseq : ℕ → RThread := fun n ↦ T_of (enum n)
  have h2K_pos : (0 : ℝ) < (2 * K : ℝ≥0) := by push_cast; positivity
  obtain ⟨γraw, hγraw_anti, hγraw_pos, hγraw_no⟩ :=
    exists_seq_no_lipschitzWith_of_no_interval (K := 2 * K) h2K_pos (T := Tseq) (ε := 1 / 4)
      (by norm_num)
      (fun n ↦ one_quarter_lt_volume_subthread_fatThread _ _ _ _
        (hD1_sub (enum n).1.1 (enum n).2.1.2) (hD2_sub (enum n).1.1 (enum n).2.2.2)
        (hxy_of (enum n)))
      (fun n ↦ interior_subthread_eq_empty (interior_fatThreadSet_eq_empty _) (hxy_of (enum n)))
  obtain ⟨γstar, hγstar_le, hγstar_lt⟩ := DeltaSeq.exists_le_and_lt γraw hγraw_anti hγraw_pos
    (lt_min (by positivity : (0 : ℝ) < 1 / (16 * (K : ℝ))) (by positivity : 0 < d₀ / (2 * K)))
  refine ⟨⟨p, q, hp, hq, hpq_pos, hpq_le, lam0, hlam0, hp_ball, hq_ball, hanc_ne,
    Shat, hShat_closed, hShat_sep, hS_sub, hShat_anc, T0, hT0_count, hT0_cov,
    D1, D2, hD1_sub, hD1_dense, hD2_sub, hD2_dense, γstar,
    fun k ↦ (hγstar_lt k).trans_le (min_le_left _ _), ?_, ?_⟩⟩
  · intro L' hL'_pos hL'_le Tsub hTsub τ hτ x hx y hy hxy hgap
    obtain ⟨n, hn⟩ := henum_surj ⟨⟨τ, hτ⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩
    have hTn : Tseq n = (pairThread τ.2.1 τ.2.2).subthread x y hxy := by
      change T_of (enum n) = _; rw [hn]
    rw [← hTn] at hgap ⊢
    exact hγraw_no L' hL'_pos hL'_le Tsub (hasSmallGaps_mono hTsub hγstar_le) n hgap
  · exact not_exists_lipschitz_into_skSub_of_small_gaps hd₀ hC₀_comp.isClosed hC₁_closed
      hcov_eq.symm.subset hsep hx_C₀ hy_C₁ hK
      (fun _ _ hgap ↦ gapLength_lt_of_skeinThread ((hγstar_lt 0).trans_le (min_le_right _ _)) hgap)

/-! ### Crossing-Gap Engine for Claim `\label{reduceorderlemma}` (B)/(C) -/

private theorem dist_pairThread_zero_eq {lam : Ordinal.{0}} (i : skPairs lam) (γ : DeltaSeq)
    (t : (pairThread i γ).Point) :
    dist t (pairThread i γ).zero = min t.val (1 - t.val + (pairThread i γ).width) := by
  rw [RThread.Point.dist_eq, threadDist_def, RThread.zero_val, fatThread_len, sub_zero,
    abs_of_nonneg t.val_nonneg,
    min_eq_right (by linarith [t.val_nonneg] :
      0 + (1 - t.val) + (pairThread i γ).width ≤ t.val + (1 - 0) + (pairThread i γ).width),
    zero_add]

private theorem dist_pairThread_endpoint_eq {lam : Ordinal.{0}} (i : skPairs lam) (γ : DeltaSeq)
    (t : (pairThread i γ).Point) :
    dist t (pairThread i γ).endpoint = min (1 - t.val) (t.val + (pairThread i γ).width) := by
  have ht1 : t.val ≤ 1 := by simpa only [fatThread_len] using t.val_le_len
  rw [RThread.Point.dist_eq, threadDist_def, RThread.endpoint_val, fatThread_len,
    abs_of_nonpos (sub_nonpos.mpr ht1), neg_sub,
    min_eq_left (by linarith :
      t.val + (1 - 1) + (pairThread i γ).width ≤ 1 + (1 - t.val) + (pairThread i γ).width),
    sub_self, add_zero]

private theorem pairThread_val_lt_of_ancestor_eq_A {lam : Ordinal.{0}} (hlam : lam < omega1)
    {i : skPairs lam} {γ : DeltaSeq} {t : (pairThread i γ).Point}
    (ht : inclPairThread hlam i γ t ∈ openBallSet (skSub lam) (1 / 8))
    (hA : ancestor lam (inclPairThread hlam i γ t) = skPairA hlam i) :
    t.val < 1 / 8 := by
  have hd_eq : dist (inclPairThread hlam i γ t) (skPairA hlam i) =
      Metric.infDist (inclPairThread hlam i γ t) (skSub lam) :=
    hA ▸ (ancestor_mem_ancestors (existsUnique_ancestor_of_mem_openBallSet hlam ht).exists).2
  have hd0_lt : dist t (pairThread i γ).zero < 1 / 8 := by
    rw [← (isometry_inclPairThread hlam i γ).dist_eq, inclPairThread_zero, hd_eq]; exact ht
  have hd0_le : dist t (pairThread i γ).zero ≤ dist t (pairThread i γ).endpoint := by
    rw [← (isometry_inclPairThread hlam i γ).dist_eq, ← (isometry_inclPairThread hlam i γ).dist_eq,
      inclPairThread_zero, inclPairThread_endpoint, hd_eq, infDist_skSub_pairThread hlam i γ t]
    exact min_le_right _ _
  rw [dist_pairThread_zero_eq] at hd0_lt hd0_le; rw [dist_pairThread_endpoint_eq] at hd0_le
  rcases le_total t.val (1 - t.val + (pairThread i γ).width) with h | h
  · rwa [min_eq_left h] at hd0_lt
  · rw [min_eq_right h] at hd0_le
    linarith [hd0_le.trans (min_le_left _ _), (pairThread i γ).width_pos]

private theorem pairThread_val_gt_of_ancestor_eq_B {lam : Ordinal.{0}} (hlam : lam < omega1)
    {i : skPairs lam} {γ : DeltaSeq} {t : (pairThread i γ).Point}
    (ht : inclPairThread hlam i γ t ∈ openBallSet (skSub lam) (1 / 8))
    (hB : ancestor lam (inclPairThread hlam i γ t) = skPairB hlam i) :
    7 / 8 < t.val := by
  have hd_eq : dist (inclPairThread hlam i γ t) (skPairB hlam i) =
      Metric.infDist (inclPairThread hlam i γ t) (skSub lam) :=
    hB ▸ (ancestor_mem_ancestors (existsUnique_ancestor_of_mem_openBallSet hlam ht).exists).2
  have hd1_lt : dist t (pairThread i γ).endpoint < 1 / 8 := by
    rw [← (isometry_inclPairThread hlam i γ).dist_eq, inclPairThread_endpoint, hd_eq]; exact ht
  have hd1_le : dist t (pairThread i γ).endpoint ≤ dist t (pairThread i γ).zero := by
    rw [← (isometry_inclPairThread hlam i γ).dist_eq, ← (isometry_inclPairThread hlam i γ).dist_eq,
      inclPairThread_zero, inclPairThread_endpoint, hd_eq, infDist_skSub_pairThread hlam i γ t]
    exact min_le_left _ _
  rw [dist_pairThread_endpoint_eq] at hd1_lt hd1_le; rw [dist_pairThread_zero_eq] at hd1_le
  rcases le_total (1 - t.val) (t.val + (pairThread i γ).width) with h | h
  · rw [min_eq_left h] at hd1_lt; linarith
  · rw [min_eq_right h] at hd1_le
    linarith [hd1_le.trans (min_le_left _ _), (pairThread i γ).width_pos]

private theorem pairThread_width_le_dist_of_ends {lam : Ordinal.{0}} {i : skPairs lam}
    {γ : DeltaSeq} {x y : (pairThread i γ).Point}
    (hx : x.val < 1 / 8) (hy : 7 / 8 < y.val) :
    (pairThread i γ).width ≤ dist x y := by
  have hlen : (pairThread i γ).len = 1 := fatThread_len ..
  have hw_le : (pairThread i γ).width ≤ 1 / 2 := i.2.2.2.2
  rw [RThread.Point.dist_eq, threadDist_def, hlen]
  refine le_min ?_ (le_min ?_ ?_)
  · rw [abs_sub_comm, abs_of_pos (by linarith : 0 < y.val - x.val)]; linarith
  · linarith [x.val_nonneg, show y.val ≤ 1 from hlen ▸ y.val_le_len]
  · linarith [y.val_nonneg, show x.val ≤ 1 from hlen ▸ x.val_le_len]

private theorem exists_large_gap_of_thread_crossing {S : Set SkOmega1} {K : ℝ≥0}
    (cd : ConflictData S K)
    {lam : Ordinal.{0}} (hlam : lam < omega1) {i : skPairs lam} {γ : DeltaSeq}
    (hτ : (⟨⟨lam, hlam⟩, i, γ⟩ :
      Σ lam : {α : Ordinal.{0} // α < omega1}, skPairs lam.1 × DeltaSeq) ∈ cd.T0)
    {L L' : ℝ≥0} (hLL' : L < L') (hL' : L' ≤ 2 * K)
    {S_dom : RThread} [TotallySeparatedSpace S_dom.Point]
    (hsmall : HasSmallGaps S_dom cd.γstar.toFun)
    {h : S_dom.Point → (pairThread i γ).Point} (hh : LipschitzWith L h)
    (hh0 : (h S_dom.zero).val < 1 / 8) (hh1 : 7 / 8 < (h S_dom.endpoint).val) :
    ∃ u v : S_dom.Point, S_dom.IsGap u v ∧
      (pairThread i γ).width / (L' : ℝ) ≤ dist u v := by
  by_contra! hno
  let τ : Σ lam : {α : Ordinal.{0} // α < omega1}, skPairs lam.1 × DeltaSeq :=
    ⟨⟨lam, hlam⟩, i, γ⟩
  have hL'_pos : (0 : ℝ) < L' := lt_of_le_of_lt L.coe_nonneg (NNReal.coe_lt_coe.mpr hLL')
  obtain ⟨P, Q, hPQ, x', y', F', hx', hy', hF'_lip, hF'0, hF'1, -⟩ :=
    exists_subthread_lipschitzWith_dense_endpoints
      (isOpen_lt (RThread.Point.continuous_val _) continuous_const)
      (isOpen_lt continuous_const (RThread.Point.continuous_val _))
      (cd.hD1_dense τ) (cd.hD2_dense τ) hh hh0 hh1 (tsub_pos_of_lt hLL')
  rw [add_tsub_cancel_of_le hLL'.le] at hF'_lip
  let S_PQ : RThread := S_dom.subthread P Q hPQ
  let iso_dom := S_dom.subthreadIso P Q hPQ
  let F_PQ : S_PQ.Point → (pairThread i γ).Point := F' ∘ iso_dom.symm
  have hF_PQ_lip : LipschitzWith L' F_PQ := by
    simpa only [mul_one] using hF'_lip.comp iso_dom.symm.isometry.lipschitzWith
  have hF_PQ0 : F_PQ S_PQ.zero = x' := by
    have h0 : iso_dom.symm S_PQ.zero = ⟨P, left_mem_Icc.mpr hPQ.le⟩ := by
      rw [← RThread.subthreadIso_zero S_dom P Q hPQ, IsometryEquiv.symm_apply_apply]
    change F' (iso_dom.symm S_PQ.zero) = x'; rw [h0, hF'0]
  have hF_PQ1 : F_PQ S_PQ.endpoint = y' := by
    have h1 : iso_dom.symm S_PQ.endpoint = ⟨Q, right_mem_Icc.mpr hPQ.le⟩ := by
      rw [← RThread.subthreadIso_endpoint S_dom P Q hPQ, IsometryEquiv.symm_apply_apply]
    change F' (iso_dom.symm S_PQ.endpoint) = y'; rw [h1, hF'1]
  have hgap_PQ : ∀ u v : S_PQ.Point, S_PQ.IsGap u v →
      dist u v < (pairThread i γ).width / (L' : ℝ) := fun u v huv ↦ by
    have hgap_dom : S_dom.IsGap (iso_dom.symm u).1 (iso_dom.symm v).1 :=
      (S_dom.isGap_subthreadIso_iff hPQ).mp
        (by simpa only [iso_dom, IsometryEquiv.apply_symm_apply] using huv)
    have hdist_eq : dist u v = dist (iso_dom.symm u).1 (iso_dom.symm v).1 := by
      rw [← Subtype.dist_eq, iso_dom.symm.dist_eq]
    rw [hdist_eq]; exact hno _ _ hgap_dom
  have hx'_lt : x'.val < 1 / 8 := cd.hD1_sub τ hx'
  have hy'_gt : 7 / 8 < y'.val := cd.hD2_sub τ hy'
  have hx'y' : x' < y' := RThread.Point.lt_iff.mpr (by linarith)
  have hclamp_lip := lipschitzWith_clampSubthread hL'_pos hF_PQ_lip hx'y' hF_PQ0 hF_PQ1 hgap_PQ
  let T_tar : RThread := (pairThread i γ).subthread x' y' hx'y'
  let iso_tar := (pairThread i γ).subthreadIso x' y' hx'y'
  let G : S_PQ.Point → T_tar.Point := fun t ↦
    iso_tar ⟨clampSubthread F_PQ x' y' t, clampSubthread_mem_Icc F_PQ hx'y'.le t⟩
  have hG_lip : LipschitzWith L' G := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    dsimp only [G]; rw [iso_tar.dist_eq, Subtype.dist_eq]; exact hclamp_lip.dist_le_mul t₁ t₂
  have hG0 : G S_PQ.zero = T_tar.zero := by
    dsimp only [G]
    rw [show (⟨clampSubthread F_PQ x' y' S_PQ.zero,
        clampSubthread_mem_Icc F_PQ hx'y'.le S_PQ.zero⟩ : Set.Icc x' y') =
        ⟨x', left_mem_Icc.mpr hx'y'.le⟩ from Subtype.ext (clampSubthread_zero F_PQ hF_PQ0),
      RThread.subthreadIso_zero]
  have hG1 : G S_PQ.endpoint = T_tar.endpoint := by
    dsimp only [G]
    rw [show (⟨clampSubthread F_PQ x' y' S_PQ.endpoint,
        clampSubthread_mem_Icc F_PQ hx'y'.le S_PQ.endpoint⟩ : Set.Icc x' y') =
        ⟨y', right_mem_Icc.mpr hx'y'.le⟩ from
          Subtype.ext (clampSubthread_endpoint F_PQ hx'y' hF_PQ1),
      RThread.subthreadIso_endpoint]
  have hwidth_le : (pairThread i γ).width ≤ T_tar.width := by
    rw [RThread.subthread_width]; exact pairThread_width_le_dist_of_ends hx'_lt hy'_gt
  exact cd.hno_lip_subthread L' hL'_pos hL' S_PQ (hasSmallGaps_subthread hsmall hPQ)
    τ hτ x' hx' y' hy' hx'y' (fun u v huv ↦ (hgap_PQ u v huv).trans_le
      (div_le_div_of_nonneg_right hwidth_le hL'_pos.le)) ⟨G, hG_lip, hG0, hG1⟩

/-- Crossing-gap engine (Section 4.4, Claim `\label{reduceorderlemma}` (B)/(C)): if an
`L`-Lipschitz map `F : cd.Tstar.Point → SkOmega1` (`L < L' ≤ 2 * K`) maps a subthread `[a, b]`
into a thread `Set.range (inclPairThread hlam i γ)` belonging to `cd.T0`, and `F a`, `F b` lie in
`B(Sk(λ), 1 / 8)°` with distinct order-`λ` ancestors, then `[a, b]` contains a gap `(c, d)` of
`cd.Tstar` satisfying `dist (skPairA hlam i) (skPairB hlam i) ≤ L' * (d.val - c.val)`. -/
theorem ConflictData.exists_large_gap_of_crossing {S : Set SkOmega1} {K : ℝ≥0}
    (cd : ConflictData S K)
    {lam : Ordinal.{0}} (hlam : lam < omega1) {i : skPairs lam} {γ : DeltaSeq}
    (hτ : (⟨⟨lam, hlam⟩, i, γ⟩ :
      Σ lam : {α : Ordinal.{0} // α < omega1}, skPairs lam.1 × DeltaSeq) ∈ cd.T0)
    {L L' : ℝ≥0} (hLL' : L < L') (hL' : L' ≤ 2 * K)
    {F : cd.Tstar.Point → SkOmega1} (hF : LipschitzWith L F)
    {a b : cd.Tstar.Point} (hab : a < b)
    (himg : ∀ t ∈ Set.Icc a b, F t ∈ Set.range (inclPairThread hlam i γ))
    (ha_ball : F a ∈ openBallSet (skSub lam) (1 / 8))
    (hb_ball : F b ∈ openBallSet (skSub lam) (1 / 8))
    (hanc_ne : ancestor lam (F a) ≠ ancestor lam (F b)) :
    ∃ c d : cd.Tstar.Point,
      cd.Tstar.IsGap c d ∧ a ≤ c ∧ d ≤ b ∧
      dist (skPairA hlam i) (skPairB hlam i) ≤ (L' : ℝ) * (d.val - c.val) := by
  let S_ab : RThread := cd.Tstar.subthread a b hab
  let iso_ab := cd.Tstar.subthreadIso a b hab
  let g : S_ab.Point → (pairThread i γ).Point := fun s ↦
    Classical.choose (himg (iso_ab.symm s).1 (iso_ab.symm s).2)
  have hg_spec : ∀ s : S_ab.Point, inclPairThread hlam i γ (g s) = F (iso_ab.symm s).1 :=
    fun s ↦ Classical.choose_spec (himg (iso_ab.symm s).1 (iso_ab.symm s).2)
  have hg_lip : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    rw [← (isometry_inclPairThread hlam i γ).dist_eq, hg_spec s₁, hg_spec s₂]
    have h1 := hF.dist_le_mul (iso_ab.symm s₁).1 (iso_ab.symm s₂).1
    rwa [← Subtype.dist_eq, iso_ab.symm.dist_eq] at h1
  have hg0_eq : inclPairThread hlam i γ (g S_ab.zero) = F a := by
    have h0 : iso_ab.symm S_ab.zero = ⟨a, left_mem_Icc.mpr hab.le⟩ := by
      rw [← RThread.subthreadIso_zero cd.Tstar a b hab, IsometryEquiv.symm_apply_apply]
    rw [hg_spec, congrArg Subtype.val h0]
  have hg1_eq : inclPairThread hlam i γ (g S_ab.endpoint) = F b := by
    have h1 : iso_ab.symm S_ab.endpoint = ⟨b, right_mem_Icc.mpr hab.le⟩ := by
      rw [← RThread.subthreadIso_endpoint cd.Tstar a b hab, IsometryEquiv.symm_apply_apply]
    rw [hg_spec, congrArg Subtype.val h1]
  have ha_anc := ancestor_pairThread_mem_anchors hlam (hg0_eq.symm ▸ ha_ball)
  have hb_anc := ancestor_pairThread_mem_anchors hlam (hg1_eq.symm ▸ hb_ball)
  rw [hg0_eq] at ha_anc; rw [hg1_eq] at hb_anc
  have hsmall_ab : HasSmallGaps S_ab cd.γstar.toFun :=
    hasSmallGaps_subthread (hasSmallGaps_skeinThread cd.p cd.q cd.hpq_pos cd.hpq_le cd.γstar) hab
  have hgap_ab : ∃ u v : S_ab.Point, S_ab.IsGap u v ∧
      (pairThread i γ).width / (L' : ℝ) ≤ dist u v := by
    rcases ha_anc with hA_a | hB_a <;> rcases hb_anc with hA_b | hB_b
    · exact (hanc_ne (hA_a.trans hA_b.symm)).elim
    · exact exists_large_gap_of_thread_crossing cd hlam hτ hLL' hL' hsmall_ab hg_lip
        (pairThread_val_lt_of_ancestor_eq_A hlam (hg0_eq.symm ▸ ha_ball) (hg0_eq.symm ▸ hA_a))
        (pairThread_val_gt_of_ancestor_eq_B hlam (hg1_eq.symm ▸ hb_ball) (hg1_eq.symm ▸ hB_b))
    · let h_rev : S_ab.reverse.Point → (pairThread i γ).Point := g ∘ S_ab.reverseIso
      have hh_lip : LipschitzWith L h_rev := by
        simpa only [mul_one] using hg_lip.comp S_ab.reverseIso.isometry.lipschitzWith
      have hh0_lt : (h_rev S_ab.reverse.zero).val < 1 / 8 := by
        simpa only [h_rev, Function.comp_apply, RThread.reverseIso_zero] using
          pairThread_val_lt_of_ancestor_eq_A hlam (hg1_eq.symm ▸ hb_ball) (hg1_eq.symm ▸ hA_b)
      have hh1_gt : 7 / 8 < (h_rev S_ab.reverse.endpoint).val := by
        simpa only [h_rev, Function.comp_apply, RThread.reverseIso_endpoint] using
          pairThread_val_gt_of_ancestor_eq_B hlam (hg0_eq.symm ▸ ha_ball) (hg0_eq.symm ▸ hB_a)
      obtain ⟨u, v, huv_gap, huv_dist⟩ := exists_large_gap_of_thread_crossing cd hlam hτ hLL' hL'
        (hasSmallGaps_reverse hsmall_ab) hh_lip hh0_lt hh1_gt
      refine ⟨S_ab.reverseIso v, S_ab.reverseIso u, (S_ab.isGap_reverse_iff u v).mp huv_gap, ?_⟩
      rwa [dist_comm, S_ab.reverseIso.dist_eq]
    · exact (hanc_ne (hB_a.trans hB_b.symm)).elim
  obtain ⟨u, v, huv_gap, huv_dist⟩ := hgap_ab
  let c : cd.Tstar.Point := (iso_ab.symm u).1
  let d : cd.Tstar.Point := (iso_ab.symm v).1
  have hcd_gap : cd.Tstar.IsGap c d := (cd.Tstar.isGap_subthreadIso_iff hab).mp
    (by simpa only [iso_ab, IsometryEquiv.apply_symm_apply] using huv_gap)
  have hcd_dist : dist c d = dist u v := by
    change dist (iso_ab.symm u).1 (iso_ab.symm v).1 = dist u v
    rw [← Subtype.dist_eq, iso_ab.symm.dist_eq]
  have hL'_pos : (0 : ℝ) < L' := lt_of_le_of_lt L.coe_nonneg (NNReal.coe_lt_coe.mpr hLL')
  have hdiv : dist (skPairA hlam i) (skPairB hlam i) / (L' : ℝ) ≤ d.val - c.val := by
    calc dist (skPairA hlam i) (skPairB hlam i) / (L' : ℝ)
        = (pairThread i γ).width / (L' : ℝ) := by rw [skPair_dist_eq hlam i, fatThread_width]
      _ ≤ dist u v := huv_dist
      _ = dist c d := hcd_dist.symm
      _ ≤ d.val - c.val := RThread.Point.dist_le_sub hcd_gap.1.le
  exact ⟨c, d, hcd_gap, (iso_ab.symm u).2.1, (iso_ab.symm v).2.2,
    ((div_le_iff₀ hL'_pos).mp hdiv).trans_eq (mul_comm _ _)⟩

end Papers.arxiv_2206_10279
