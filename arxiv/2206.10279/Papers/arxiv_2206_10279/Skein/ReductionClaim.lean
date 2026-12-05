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

public import Papers.arxiv_2206_10279.Skein.ConflictThread

/-!
# Order-Reduction Claim for Lipschitz Maps on the Conflict Thread

This module formalizes Claim `\label{reduceorderlemma}` (Parts (A), (B), and (C)) from Section 4.4
of Petr Hájek and Andrés Quilis, *A complete metric space without non-trivial separable Lipschitz
retracts* (`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`).

Given a Lipschitz map $F \colon T^* \to \widehat{S}$ with $\|F\|_{\mathrm{Lip}} < 2K$ and
$F(p) = P_\beta(p)$, $F(q) = P_\beta(q)$ for some $\beta \ge \beta_0 = \lambda_0 + 1$:

- **Part (A)** (`ConflictData.reduceOrder_limit`): if $\mathrm{ord}(F(T^*))$ is a limit
  ordinal, compactness of $F(T^*)$ places $F(T^*)$ inside
  $B(\mathrm{Sk}(\widehat{\beta}), 1/8)^\circ$ for some
  $\widehat{\beta} < \mathrm{ord}(F(T^*))$, and composing with $P_{\widehat{\beta}}$
  strictly lowers the order while preserving the Lipschitz constant $L$.
- **Unified Successor Reduction** (`ConflictData.reduceOrder_succ_unified`): decomposes
  $F^{-1}(G_{\alpha + 1})$ into pairwise disjoint order-convex components $J$ inside open
  preimages of thread interiors, replaces $F$ on each component using either a single anchor
  or a crossing gap from `ConflictData.exists_large_gap_of_crossing`, and bounds the resulting
  Lipschitz constant via `lipschitzWith_iff_of_thread` and $1$-Lipschitzness of $P_\alpha$.
- **Parts (B) and (C)** (`ConflictData.reduceOrder_succ_lt`, `ConflictData.reduceOrder_succ_eq`):
  direct corollaries of the unified successor reduction for $\beta < \alpha + 1$ and
  $\beta = \alpha + 1 > \beta_0$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `ConflictData.reduceOrder_limit`: Claim `\label{reduceorderlemma}` (A).
- `ConflictData.reduceOrder_succ_unified`: unified component replacement lowering $G_{\alpha + 1}$
  into $\mathrm{Sk}(\alpha)$.
- `ConflictData.reduceOrder_succ_lt`: Claim `\label{reduceorderlemma}` (B).
- `ConflictData.reduceOrder_succ_eq`: Claim `\label{reduceorderlemma}` (C).

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 4.4, Claim `\label{reduceorderlemma}` (lines 1183–1340):
    `ConflictData.reduceOrder_limit` (A), `ConflictData.reduceOrder_succ_lt` (B),
    `ConflictData.reduceOrder_succ_eq` (C).

## Proof note

In Claim `\label{reduceorderlemma}` (A), composing with the $1$-Lipschitz ancestor retraction
$P_{\widehat{\beta}}$ preserves the input Lipschitz constant $L \le 2K$ (the paper text writes
"$K$-Lipschitz" in (A) while the hypothesis assumes $\|F\|_{\mathrm{Lip}} < 2K$, and the
inductive argument uses only the strict upper bound $< 2K$).
-/

public section

namespace Papers.arxiv_2206_10279

open Filter Metric Set
open scoped NNReal Ordinal Topology

/-! ### Part (A): Limit Ordinal Order Reduction -/

private theorem succ_lam0_lt_skOrdSet_of_map {S : Set SkOmega1} {K : ℝ≥0}
    (cd : ConflictData S K)
    {L : ℝ≥0} (hL : L ≤ 2 * K) {F : cd.Tstar.Point → SkOmega1} (hF : LipschitzWith L F)
    {β : Ordinal.{0}} (hβ₀ : Order.succ cd.lam0 ≤ β) (hβ_lt : β < omega1)
    (hF0 : F cd.Tstar.zero = ancestor β cd.p)
    (hF1 : F cd.Tstar.endpoint = ancestor β cd.q) :
    Order.succ cd.lam0 < skOrdSet (Set.range F) := by
  by_contra! hle
  have hsub : Set.range F ⊆ skSub (Order.succ cd.lam0) := skOrdSet_le_iff.mp hle
  have hF0_sub : F cd.Tstar.zero ∈ skSub (Order.succ cd.lam0) := hsub ⟨cd.Tstar.zero, rfl⟩
  have hF1_sub : F cd.Tstar.endpoint ∈ skSub (Order.succ cd.lam0) := hsub ⟨cd.Tstar.endpoint, rfl⟩
  have hanc0 : ancestor (Order.succ cd.lam0) cd.p = F cd.Tstar.zero := by
    rw [← ancestor_ancestor_eq hβ₀ hβ_lt cd.hp_ball, ← hF0, ancestor_of_mem_skSub hF0_sub]
  have hanc1 : ancestor (Order.succ cd.lam0) cd.q = F cd.Tstar.endpoint := by
    rw [← ancestor_ancestor_eq hβ₀ hβ_lt cd.hq_ball, ← hF1, ancestor_of_mem_skSub hF1_sub]
  exact cd.hno_final ⟨F, hF.weaken hL, fun t ↦ hsub ⟨t, rfl⟩, hanc0.symm, hanc1.symm⟩

/-- **Claim `\label{reduceorderlemma}` (A)**: If `skOrdSet (Set.range F)` is a limit ordinal,
composing `F` with a suitable order-`β̂` ancestor retraction strictly lowers the skein order while
preserving the Lipschitz constant `L`. -/
theorem ConflictData.reduceOrder_limit {S : Set SkOmega1} {K : ℝ≥0}
    (cd : ConflictData S K)
    {L : ℝ≥0} (hL : L ≤ 2 * K) {F : cd.Tstar.Point → SkOmega1} (hF : LipschitzWith L F)
    (hF_Shat : ∀ t, F t ∈ cd.Shat)
    {β : Ordinal.{0}} (hβ₀ : Order.succ cd.lam0 ≤ β) (hβ_lt : β < omega1)
    (hF0 : F cd.Tstar.zero = ancestor β cd.p)
    (hF1 : F cd.Tstar.endpoint = ancestor β cd.q)
    (hlim : Order.IsSuccLimit (skOrdSet (Set.range F))) :
    ∃ (β' : Ordinal.{0}) (F' : cd.Tstar.Point → SkOmega1),
      Order.succ cd.lam0 ≤ β' ∧ β' < omega1 ∧
      LipschitzWith L F' ∧ (∀ t, F' t ∈ cd.Shat) ∧
      F' cd.Tstar.zero = ancestor β' cd.p ∧ F' cd.Tstar.endpoint = ancestor β' cd.q ∧
      skOrdSet (Set.range F') < skOrdSet (Set.range F) := by
  let α := skOrdSet (Set.range F)
  have hα_lt : α < omega1 :=
    skOrdSet_lt_omega1_of_isSeparable (isCompact_range hF.continuous).isSeparable
  have hα_gt : Order.succ cd.lam0 < α :=
    succ_lam0_lt_skOrdSet_of_map cd hL hF hβ₀ hβ_lt hF0 hF1
  have hclos : skSub α = closure (⋃ η : Set.Iio α, skSub η.1) :=
    skSub_eq_closure_iUnion_of_isSuccLimit hlim hα_lt.le
  have hFt_approx : ∀ t : cd.Tstar.Point,
      ∃ (η : Ordinal.{0}), η < α ∧ ∃ y ∈ skSub η, dist (F t) y < 1 / 16 := by
    intro t
    have hmem : F t ∈ closure (⋃ η : Set.Iio α, skSub η.1) :=
      hclos ▸ subset_skSub_skOrdSet (Set.range F) ⟨t, rfl⟩
    obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hmem (1 / 16) (by norm_num)
    obtain ⟨⟨η, hη⟩, hyη⟩ := mem_iUnion.mp hy_mem
    exact ⟨η, hη, y, hyη, hy_dist⟩
  choose η_of hη_lt y_of hy_mem hy_dist using hFt_approx
  have hcov : Set.range F ⊆ ⋃ t : cd.Tstar.Point, Metric.ball (F t) (1 / 16) := by
    rintro _ ⟨t, rfl⟩
    exact mem_iUnion.mpr ⟨t, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨s, hs⟩ := (isCompact_range hF.continuous).elim_finite_subcover
    (fun t : cd.Tstar.Point ↦ Metric.ball (F t) (1 / 16))
    (fun _ ↦ Metric.isOpen_ball) hcov
  let βhat : Ordinal.{0} := max (Order.succ cd.lam0) (s.sup η_of)
  have hβhat_lt_α : βhat < α := by
    refine max_lt hα_gt ?_
    exact (Finset.sup_lt_iff hlim.bot_lt).mpr fun t _ ↦ hη_lt t
  have hβhat_lt : βhat < omega1 := hβhat_lt_α.trans hα_lt
  have hβ₀_le_hat : Order.succ cd.lam0 ≤ βhat := le_max_left _ _
  have hF_ball : ∀ t : cd.Tstar.Point, F t ∈ openBallSet (skSub βhat) (1 / 8) := by
    intro t
    have ht_mem : F t ∈ ⋃ u ∈ s, Metric.ball (F u) (1 / 16) := hs ⟨t, rfl⟩
    simp only [mem_iUnion, exists_prop] at ht_mem
    obtain ⟨u, hu_s, htu⟩ := ht_mem
    rw [mem_openBallSet_iff (skSub_nonempty βhat)]
    refine ⟨y_of u, skSub_mono ((Finset.le_sup hu_s).trans (le_max_right _ _)) (hy_mem u), ?_⟩
    have h1 : dist (F t) (F u) < 1 / 16 := Metric.mem_ball.mp htu
    linarith [dist_triangle (F t) (F u) (y_of u), hy_dist u]
  let F' : cd.Tstar.Point → SkOmega1 := fun t ↦ ancestor βhat (F t)
  let β' : Ordinal.{0} := min β βhat
  have hβ'_ge : Order.succ cd.lam0 ≤ β' := le_min hβ₀ hβ₀_le_hat
  have hβ'_lt : β' < omega1 := (min_le_left _ _).trans_lt hβ_lt
  have hF'_lip : LipschitzWith L F' := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦
    (dist_ancestor_le_dist hβhat_lt (hF_ball t₁) (hF_ball t₂)).trans (hF.dist_le_mul t₁ t₂)
  have hF'_Shat : ∀ t, F' t ∈ cd.Shat := fun t ↦
    cd.hShat_anc (F t) (hF_Shat t) βhat hβhat_lt (hF_ball t)
  have hF'_sub : Set.range F' ⊆ skSub βhat := by
    rintro _ ⟨t, rfl⟩
    exact ancestor_mem_skSub (existsUnique_ancestor_of_mem_openBallSet hβhat_lt (hF_ball t)).exists
  have hF'0 : F' cd.Tstar.zero = ancestor β' cd.p := by
    dsimp only [F', β']
    rw [hF0]
    rcases le_total β βhat with hle | hle
    · rw [min_eq_left hle]
      have hp_mem : ancestor β cd.p ∈ skSub βhat :=
        skSub_mono hle (ancestor_mem_skSub
          (existsUnique_ancestor_of_mem_openBallSet hβ_lt
            (openBallSet_mono (skSub_nonempty _) (skSub_mono hβ₀) cd.hp_ball)).exists)
      exact ancestor_of_mem_skSub hp_mem
    · rw [min_eq_right hle]
      exact ancestor_ancestor_eq hle hβ_lt
        (openBallSet_mono (skSub_nonempty _) (skSub_mono hβ₀_le_hat) cd.hp_ball)
  have hF'1 : F' cd.Tstar.endpoint = ancestor β' cd.q := by
    dsimp only [F', β']
    rw [hF1]
    rcases le_total β βhat with hle | hle
    · rw [min_eq_left hle]
      have hq_mem : ancestor β cd.q ∈ skSub βhat :=
        skSub_mono hle (ancestor_mem_skSub
          (existsUnique_ancestor_of_mem_openBallSet hβ_lt
            (openBallSet_mono (skSub_nonempty _) (skSub_mono hβ₀) cd.hq_ball)).exists)
      exact ancestor_of_mem_skSub hq_mem
    · rw [min_eq_right hle]
      exact ancestor_ancestor_eq hle hβ_lt
        (openBallSet_mono (skSub_nonempty _) (skSub_mono hβ₀_le_hat) cd.hq_ball)
  exact ⟨β', F', hβ'_ge, hβ'_lt, hF'_lip, hF'_Shat, hF'0, hF'1,
    (skOrdSet_le_iff.mpr hF'_sub).trans_lt hβhat_lt_α⟩

/-! ### Part (B) and (C): Unified Successor-Stage Component Replacement -/

private lemma thread_pt_sInf_mem {T : RThread} {J : Set T.Point} (hJ : J.Nonempty) :
    sInf ((fun x : T.Point ↦ x.val) '' J) ∈ T.carrier := by
  have hne : ((fun x : T.Point ↦ x.val) '' J).Nonempty := hJ.image _
  have hbdd : BddBelow ((fun x : T.Point ↦ x.val) '' J) :=
    ⟨0, by rintro _ ⟨x, -, rfl⟩; exact x.val_nonneg⟩
  have hcl : sInf ((fun x : T.Point ↦ x.val) '' J) ∈
      closure ((fun x : T.Point ↦ x.val) '' J) := csInf_mem_closure hne hbdd
  exact T.isClosed_carrier.closure_subset_iff.mpr
    (by rintro _ ⟨x, -, rfl⟩; exact x.mem) hcl

private lemma thread_pt_sSup_mem {T : RThread} {J : Set T.Point} (hJ : J.Nonempty) :
    sSup ((fun x : T.Point ↦ x.val) '' J) ∈ T.carrier := by
  have hne : ((fun x : T.Point ↦ x.val) '' J).Nonempty := hJ.image _
  have hbdd : BddAbove ((fun x : T.Point ↦ x.val) '' J) :=
    ⟨T.len, by rintro _ ⟨x, -, rfl⟩; exact x.val_le_len⟩
  have hcl : sSup ((fun x : T.Point ↦ x.val) '' J) ∈
      closure ((fun x : T.Point ↦ x.val) '' J) := csSup_mem_closure hne hbdd
  exact T.isClosed_carrier.closure_subset_iff.mpr
    (by rintro _ ⟨x, -, rfl⟩; exact x.mem) hcl

private noncomputable def compInf {T : RThread} (J : Set T.Point) (hJ : J.Nonempty) : T.Point :=
  ⟨sInf ((fun x : T.Point ↦ x.val) '' J), thread_pt_sInf_mem hJ⟩

private noncomputable def compSup {T : RThread} (J : Set T.Point) (hJ : J.Nonempty) : T.Point :=
  ⟨sSup ((fun x : T.Point ↦ x.val) '' J), thread_pt_sSup_mem hJ⟩

private lemma compInf_le {T : RThread} {J : Set T.Point} (hJ : J.Nonempty) {s : T.Point}
    (hs : s ∈ J) : compInf J hJ ≤ s := by
  change sInf ((fun x : T.Point ↦ x.val) '' J) ≤ s.val
  exact csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; exact x.val_nonneg⟩ ⟨s, hs, rfl⟩

private lemma le_compSup {T : RThread} {J : Set T.Point} (hJ : J.Nonempty) {s : T.Point}
    (hs : s ∈ J) : s ≤ compSup J hJ := by
  change s.val ≤ sSup ((fun x : T.Point ↦ x.val) '' J)
  exact le_csSup ⟨T.len, by rintro _ ⟨x, -, rfl⟩; exact x.val_le_len⟩ ⟨s, hs, rfl⟩

private lemma compInf_mem_closure {T : RThread} {J : Set T.Point} (hJ : J.Nonempty) :
    compInf J hJ ∈ closure J := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : (compInf J hJ).val < (compInf J hJ).val + ε := by linarith
  obtain ⟨_, ⟨x, hxJ, rfl⟩, hxlt⟩ := exists_lt_of_csInf_lt (hJ.image _) hlt
  refine ⟨x, hxJ, ?_⟩
  have hle := compInf_le hJ hxJ
  exact (RThread.Point.dist_le_sub hle).trans_lt (by linarith)

private lemma compSup_mem_closure {T : RThread} {J : Set T.Point} (hJ : J.Nonempty) :
    compSup J hJ ∈ closure J := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : (compSup J hJ).val - ε < (compSup J hJ).val := by linarith
  obtain ⟨_, ⟨x, hxJ, rfl⟩, hxgt⟩ := exists_lt_of_lt_csSup (hJ.image _) hlt
  refine ⟨x, hxJ, ?_⟩
  have hle := le_compSup hJ hxJ
  rw [dist_comm]
  exact (RThread.Point.dist_le_sub hle).trans_lt (by linarith)

private lemma exists_lt_in_comp_of_compInf_lt {T : RThread} {J : Set T.Point} (hJ : J.Nonempty)
    {u : T.Point} (hu : compInf J hJ < u) : ∃ s ∈ J, s < u := by
  obtain ⟨_, ⟨s, hsJ, rfl⟩, hslt⟩ := exists_lt_of_csInf_lt (hJ.image _) (RThread.Point.lt_iff.mp hu)
  exact ⟨s, hsJ, RThread.Point.lt_iff.mpr hslt⟩

private lemma exists_gt_in_comp_of_lt_compSup {T : RThread} {J : Set T.Point} (hJ : J.Nonempty)
    {u : T.Point} (hu : u < compSup J hJ) : ∃ s ∈ J, u < s := by
  obtain ⟨_, ⟨s, hsJ, rfl⟩, hsgt⟩ := exists_lt_of_lt_csSup (hJ.image _) (RThread.Point.lt_iff.mp hu)
  exact ⟨s, hsJ, RThread.Point.lt_iff.mpr hsgt⟩

/-- Order-convex connected component of `t` inside an open subset `U ⊆ T.Point`. -/
private def orderComp {T : RThread} (U : Set T.Point) (t : T.Point) : Set T.Point :=
  {s | ∀ u : T.Point, min t s ≤ u → u ≤ max t s → u ∈ U}

private lemma mem_orderComp_self {T : RThread} {U : Set T.Point} {t : T.Point} (ht : t ∈ U) :
    t ∈ orderComp U t := fun u h1 h2 ↦ by
  rw [min_self] at h1; rw [max_self] at h2
  rwa [le_antisymm h2 h1]

private lemma orderComp_subset {T : RThread} {U : Set T.Point} {t : T.Point} :
    orderComp U t ⊆ U := fun s hs ↦ hs s (min_le_right _ _) (le_max_right _ _)

private lemma orderComp_convex {T : RThread} {U : Set T.Point} {t : T.Point}
    {s₁ s₂ u : T.Point} (hs₁ : s₁ ∈ orderComp U t) (hs₂ : s₂ ∈ orderComp U t)
    (h1 : s₁ ≤ u) (h2 : u ≤ s₂) : u ∈ orderComp U t := by
  intro w hw1 hw2
  rcases le_total w t with hwt | htw
  · have hw_min : min t s₁ ≤ w := (min_le_min_left t h1).trans hw1
    exact hs₁ w hw_min (hwt.trans (le_max_left _ _))
  · have hw_max : w ≤ max t s₂ := hw2.trans (max_le_max_left t h2)
    exact hs₂ w ((min_le_left _ _).trans htw) hw_max

private lemma orderComp_eq_of_mem {T : RThread} {U : Set T.Point} {t₁ t₂ : T.Point}
    (h : t₂ ∈ orderComp U t₁) : orderComp U t₁ = orderComp U t₂ := by
  have hsymm : t₁ ∈ orderComp U t₂ := fun u h1 h2 ↦ h u (by rwa [min_comm]) (by rwa [max_comm])
  have htrans : ∀ {a b c : T.Point}, b ∈ orderComp U a → c ∈ orderComp U b → c ∈ orderComp U a := by
    intro a b c hab hbc u hu1 hu2
    rcases le_total u b with hub | hbu
    · rcases le_total a c with hac | hca
      · rw [min_eq_left hac] at hu1
        exact hab u ((min_le_left a b).trans hu1) (hub.trans (le_max_right a b))
      · rw [min_eq_right hca] at hu1
        exact hbc u ((min_le_right b c).trans hu1) (hub.trans (le_max_left b c))
    · rcases le_total a c with hac | hca
      · rw [max_eq_right hac] at hu2
        exact hbc u ((min_le_left b c).trans hbu) (hu2.trans (le_max_right b c))
      · rw [max_eq_left hca] at hu2
        exact hab u ((min_le_right a b).trans hbu) (hu2.trans (le_max_left a b))
  exact Set.Subset.antisymm (fun s hs ↦ htrans hsymm hs) (fun s hs ↦ htrans h hs)

private lemma orderComp_left_gap {T : RThread} {U : Set T.Point} (hU : IsOpen U) {t : T.Point}
    (ht : t ∈ U) (ha_in : compInf (orderComp U t) ⟨t, mem_orderComp_self ht⟩ ∈ U)
    (ha_gt : T.zero < compInf (orderComp U t) ⟨t, mem_orderComp_self ht⟩) :
    ∃ a' : T.Point, T.IsGap a' (compInf (orderComp U t) ⟨t, mem_orderComp_self ht⟩) ∧ a' ∉ U := by
  let J := orderComp U t
  have hJ : J.Nonempty := ⟨t, mem_orderComp_self ht⟩
  let a := compInf J hJ
  have ha_J : a ∈ J := by
    intro u hu1 hu2
    have hat : a ≤ t := compInf_le hJ (mem_orderComp_self ht)
    rw [min_eq_right hat] at hu1; rw [max_eq_left hat] at hu2
    rcases eq_or_lt_of_le hu1 with rfl | hlt
    · exact ha_in
    · obtain ⟨s, hsJ, hsu⟩ := exists_lt_in_comp_of_compInf_lt hJ hlt
      exact orderComp_subset (orderComp_convex hsJ (mem_orderComp_self ht) hsu.le hu2)
  let V : Set T.Point := {x | x < a}
  have hV : V.Nonempty := ⟨T.zero, ha_gt⟩
  let a' := compSup V hV
  have ha'_le : a' ≤ a := by
    change sSup ((fun x : T.Point ↦ x.val) '' V) ≤ a.val
    exact csSup_le (hV.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (RThread.Point.lt_iff.mp hx).le)
  have ha'_lt : a' < a := by
    refine lt_of_le_of_ne ha'_le fun heq ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU a ha_in
    have hlt_sup : a'.val - δ < a'.val := by linarith
    obtain ⟨_, ⟨x, hxV, rfl⟩, hxgt⟩ := exists_lt_of_lt_csSup (hV.image _) hlt_sup
    have hxa : x < a := hxV
    have hx_J : x ∈ J := by
      dsimp only [J]
      rw [orderComp_eq_of_mem ha_J]
      intro u hu1 hu2
      rw [min_eq_right hxa.le] at hu1; rw [max_eq_left hxa.le] at hu2
      have hdist : dist u a < δ := by
        have h1 := RThread.Point.dist_le_sub hu2
        have hx_le_u : x.val ≤ u.val := hu1
        have ha'_eq : a'.val = a.val := congrArg RThread.Point.val heq
        linarith
      exact hball (Metric.mem_ball.mpr hdist)
    exact not_lt_of_ge (compInf_le hJ hx_J) hxa
  have hgap : T.IsGap a' a := by
    rw [RThread.isGap_iff]
    refine ⟨ha'_lt, fun z ↦ ?_⟩
    by_cases hza : z < a
    · exact Or.inl (le_compSup hV hza)
    · exact Or.inr (le_of_not_gt hza)
  have ha'_not : a' ∉ U := by
    intro ha'_U
    have ha'_J : a' ∈ J := by
      dsimp only [J]
      rw [orderComp_eq_of_mem ha_J]
      intro u hu1 hu2
      rw [min_eq_right ha'_lt.le] at hu1; rw [max_eq_left ha'_lt.le] at hu2
      rcases (RThread.isGap_iff T a' a).mp hgap |>.2 u with hle | hge
      · rwa [le_antisymm hle hu1]
      · rwa [le_antisymm hu2 hge]
    exact not_lt_of_ge (compInf_le hJ ha'_J) ha'_lt
  exact ⟨a', hgap, ha'_not⟩

private lemma orderComp_right_gap {T : RThread} {U : Set T.Point} (hU : IsOpen U) {t : T.Point}
    (ht : t ∈ U) (hb_in : compSup (orderComp U t) ⟨t, mem_orderComp_self ht⟩ ∈ U)
    (hb_lt : compSup (orderComp U t) ⟨t, mem_orderComp_self ht⟩ < T.endpoint) :
    ∃ b' : T.Point, T.IsGap (compSup (orderComp U t) ⟨t, mem_orderComp_self ht⟩) b' ∧ b' ∉ U := by
  let J := orderComp U t
  have hJ : J.Nonempty := ⟨t, mem_orderComp_self ht⟩
  let b := compSup J hJ
  have hb_J : b ∈ J := by
    intro u hu1 hu2
    have htb : t ≤ b := le_compSup hJ (mem_orderComp_self ht)
    rw [min_eq_left htb] at hu1; rw [max_eq_right htb] at hu2
    rcases eq_or_lt_of_le hu2 with rfl | hlt
    · exact hb_in
    · obtain ⟨s, hsJ, hus⟩ := exists_gt_in_comp_of_lt_compSup hJ hlt
      exact orderComp_subset (orderComp_convex (mem_orderComp_self ht) hsJ hu1 hus.le)
  let V : Set T.Point := {x | b < x}
  have hV : V.Nonempty := ⟨T.endpoint, hb_lt⟩
  let b' := compInf V hV
  have hb_le' : b ≤ b' := by
    change b.val ≤ sInf ((fun x : T.Point ↦ x.val) '' V)
    exact le_csInf (hV.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (RThread.Point.lt_iff.mp hx).le)
  have hb_lt' : b < b' := by
    refine lt_of_le_of_ne hb_le' fun heq ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU b hb_in
    have hlt_inf : b'.val < b'.val + δ := by linarith
    obtain ⟨_, ⟨x, hxV, rfl⟩, hxlt⟩ := exists_lt_of_csInf_lt (hV.image _) hlt_inf
    have hbx : b < x := hxV
    have hx_J : x ∈ J := by
      dsimp only [J]
      rw [orderComp_eq_of_mem hb_J]
      intro u hu1 hu2
      rw [min_eq_left hbx.le] at hu1; rw [max_eq_right hbx.le] at hu2
      have hdist : dist u b < δ := by
        rw [dist_comm]
        have h1 := RThread.Point.dist_le_sub hu1
        have hu_le_x : u.val ≤ x.val := hu2
        have hb'_eq : b.val = b'.val := congrArg RThread.Point.val heq
        linarith
      exact hball (Metric.mem_ball.mpr hdist)
    exact not_lt_of_ge (le_compSup hJ hx_J) hbx
  have hgap : T.IsGap b b' := by
    rw [RThread.isGap_iff]
    refine ⟨hb_lt', fun z ↦ ?_⟩
    by_cases hbz : b < z
    · exact Or.inr (compInf_le hV hbz)
    · exact Or.inl (le_of_not_gt hbz)
  have hb'_not : b' ∉ U := by
    intro hb'_U
    have hb'_J : b' ∈ J := by
      dsimp only [J]
      rw [orderComp_eq_of_mem hb_J]
      intro u hu1 hu2
      rw [min_eq_left hb_lt'.le] at hu1; rw [max_eq_right hb_lt'.le] at hu2
      rcases (RThread.isGap_iff T b b').mp hgap |>.2 u with hle | hge
      · rwa [le_antisymm hle hu1]
      · rwa [le_antisymm hu2 hge]
    exact not_lt_of_ge (le_compSup hJ hb'_J) hb_lt'
  exact ⟨b', hgap, hb'_not⟩

private lemma disjoint_orderComp_sep {T : RThread} {U₁ U₂ : Set T.Point} {t₁ t₂ : T.Point}
    (ht₁ : t₁ ∈ U₁) (ht₂ : t₂ ∈ U₂)
    (hdisj : Disjoint (orderComp U₁ t₁) (orderComp U₂ t₂))
    {s₁ s₂ : T.Point} (hs₁ : s₁ ∈ orderComp U₁ t₁) (hs₂ : s₂ ∈ orderComp U₂ t₂)
    (hs12 : s₁ ≤ s₂) :
    compSup (orderComp U₁ t₁) ⟨t₁, mem_orderComp_self ht₁⟩ ≤
      compInf (orderComp U₂ t₂) ⟨t₂, mem_orderComp_self ht₂⟩ := by
  let J₁ := orderComp U₁ t₁
  let J₂ := orderComp U₂ t₂
  have hJ₁ : J₁.Nonempty := ⟨t₁, mem_orderComp_self ht₁⟩
  have hJ₂ : J₂.Nonempty := ⟨t₂, mem_orderComp_self ht₂⟩
  by_contra! hlt
  obtain ⟨x, hx₂, hxb₁⟩ := exists_lt_in_comp_of_compInf_lt hJ₂ hlt
  rcases le_total s₁ x with h1 | h1
  · obtain ⟨y, hy₁, hxy⟩ := exists_gt_in_comp_of_lt_compSup hJ₁ hxb₁
    exact Set.disjoint_left.mp hdisj (orderComp_convex hs₁ hy₁ h1 hxy.le) hx₂
  · exact Set.disjoint_left.mp hdisj hs₁ (orderComp_convex hx₂ hs₂ h1 hs12)

/-- Unified successor-stage component replacement lemma: removes all `G_{α + 1}` values from an
`L`-Lipschitz map `F : cd.Tstar.Point → cd.Shat ∩ skSub (Order.succ α)` (`L < L' ≤ 2 * K`) whose
endpoints lie in `B(Sk(α), 1 / 8)°`, producing an `L'`-Lipschitz map into `cd.Shat ∩ skSub α`
sending the endpoints to `ancestor α (F 0)` and `ancestor α (F 1)`. -/
theorem ConflictData.reduceOrder_succ_unified {S : Set SkOmega1} {K : ℝ≥0}
    (cd : ConflictData S K)
    {α : Ordinal.{0}} (hα : α < omega1)
    {L L' : ℝ≥0} (hLL' : L < L') (hL' : L' ≤ 2 * K)
    {F : cd.Tstar.Point → SkOmega1} (hF : LipschitzWith L F)
    (hF_Shat : ∀ t, F t ∈ cd.Shat)
    (hF_sub : ∀ t, F t ∈ skSub (Order.succ α))
    (hF0_ball : F cd.Tstar.zero ∈ openBallSet (skSub α) (1 / 8))
    (hF1_ball : F cd.Tstar.endpoint ∈ openBallSet (skSub α) (1 / 8)) :
    ∃ F' : cd.Tstar.Point → SkOmega1,
      LipschitzWith L' F' ∧ (∀ t, F' t ∈ cd.Shat) ∧ (∀ t, F' t ∈ skSub α) ∧
      F' cd.Tstar.zero = ancestor α (F cd.Tstar.zero) ∧
      F' cd.Tstar.endpoint = ancestor α (F cd.Tstar.endpoint) := by
  classical
  have hK_pos : (0 : ℝ) < K := by
    have h0 : (0 : ℝ) < L' := lt_of_le_of_lt L.coe_nonneg (NNReal.coe_lt_coe.mpr hLL')
    have hle : (L' : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hL'
    linarith
  have hF_gen : ∀ {t : cd.Tstar.Point}, F t ∉ skSub α →
      ∃ i γ, (⟨⟨α, hα⟩, i, γ⟩ :
        Σ lam : {o : Ordinal.{0} // o < omega1}, skPairs lam.1 × DeltaSeq) ∈ cd.T0 ∧
        F t ∈ pairThreadInterior hα i γ := by
    intro t ht
    have hgen : F t ∈ skGen (Order.succ α) := by
      refine ⟨hF_sub t, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro η hη
      exact ht (skSub_mono (Order.le_of_lt_succ η.2) hη)
    exact cd.hT0_cov (F t) (hF_Shat t) α hα hgen
  let U : ∀ (i : skPairs α) (γ : DeltaSeq), Set cd.Tstar.Point :=
    fun i γ ↦ {s | F s ∈ pairThreadInterior hα i γ}
  have hU_open : ∀ i γ, IsOpen (U i γ) := fun i γ ↦ by
    let Fsub : cd.Tstar.Point → skSub (Order.succ α) := fun t ↦ ⟨F t, hF_sub t⟩
    have hcont : Continuous Fsub := hF.continuous.subtype_mk hF_sub
    exact (isOpen_pairThreadInterior_in_skSub hα i γ).preimage hcont
  let compOf (t : cd.Tstar.Point) (ht : F t ∉ skSub α) : Set cd.Tstar.Point :=
    orderComp (U (Classical.choose (hF_gen ht))
      (Classical.choose (Classical.choose_spec (hF_gen ht)))) t
  have hcomp_props : ∀ (t : cd.Tstar.Point) (ht : F t ∉ skSub α),
      let i := Classical.choose (hF_gen ht)
      let γ := Classical.choose (Classical.choose_spec (hF_gen ht))
      let J := compOf t ht
      have hJ : J.Nonempty :=
        ⟨t, mem_orderComp_self (Classical.choose_spec (Classical.choose_spec (hF_gen ht))).2⟩
      let a := compInf J hJ
      let b := compSup J hJ
      (⟨⟨α, hα⟩, i, γ⟩ :
        Σ lam : {o : Ordinal.{0} // o < omega1}, skPairs lam.1 × DeltaSeq) ∈ cd.T0 ∧
      (∀ u ∈ Set.Icc a b, F u ∈ Set.range (inclPairThread hα i γ)) ∧
      F a ∈ openBallSet (skSub α) (1 / 8) ∧
      F b ∈ openBallSet (skSub α) (1 / 8) := by
    intro t ht
    set i := Classical.choose (hF_gen ht)
    set γ := Classical.choose (Classical.choose_spec (hF_gen ht))
    have hspec := Classical.choose_spec (Classical.choose_spec (hF_gen ht))
    have htU : t ∈ U i γ := hspec.2
    set J := orderComp (U i γ) t
    have hJ : J.Nonempty := ⟨t, mem_orderComp_self htU⟩
    set a := compInf J hJ
    set b := compSup J hJ
    have himg : ∀ u ∈ Set.Icc a b, F u ∈ Set.range (inclPairThread hα i γ) := by
      have hint_sub : ∀ {s}, s ∈ U i γ → F s ∈ Set.range (inclPairThread hα i γ) := fun hs ↦ by
        obtain ⟨x, -, -, hx⟩ := (mem_pairThreadInterior_iff hα i γ).mp hs
        exact ⟨x, hx⟩
      intro u ⟨hau, hub⟩
      rcases eq_or_lt_of_le hau with rfl | hlt1
      · have hcl := (isCompact_range (isometry_inclPairThread hα i γ).continuous).isClosed
        have hmem_cl : F a ∈ closure (F '' J) :=
          image_closure_subset_closure_image hF.continuous ⟨a, compInf_mem_closure hJ, rfl⟩
        refine hcl.closure_subset_iff.mpr ?_ hmem_cl
        rintro _ ⟨s, hsJ, rfl⟩
        exact hint_sub (orderComp_subset hsJ)
      · rcases eq_or_lt_of_le hub with rfl | hlt2
        · have hcl := (isCompact_range (isometry_inclPairThread hα i γ).continuous).isClosed
          have hmem_cl : F b ∈ closure (F '' J) :=
            image_closure_subset_closure_image hF.continuous ⟨b, compSup_mem_closure hJ, rfl⟩
          refine hcl.closure_subset_iff.mpr ?_ hmem_cl
          rintro _ ⟨s, hsJ, rfl⟩
          exact hint_sub (orderComp_subset hsJ)
        · obtain ⟨s₁, hs₁, h1⟩ := exists_lt_in_comp_of_compInf_lt hJ hlt1
          obtain ⟨s₂, hs₂, h2⟩ := exists_gt_in_comp_of_lt_compSup hJ hlt2
          exact hint_sub (orderComp_subset (orderComp_convex hs₁ hs₂ h1.le h2.le))
    have ha_ball : F a ∈ openBallSet (skSub α) (1 / 8) := by
      by_cases haU : a ∈ U i γ
      · rcases eq_or_lt_of_le (cd.Tstar.zero_le a) with h0 | h0
        · rw [← h0]; exact hF0_ball
        · obtain ⟨a', hgap, ha'_not⟩ := orderComp_left_gap (hU_open i γ) htU haU h0
          obtain ⟨s, -, -, hs_eq⟩ := (mem_pairThreadInterior_iff hα i γ).mp haU
          have hmin : min (dist (F a) (skPairA hα i)) (dist (F a) (skPairB hα i)) ≤
              dist (F a) (F a') := by
            rw [← hs_eq]
            exact min_dist_pairAnchors_le_of_not_mem_pairThreadInterior hα (hF_sub a') ha'_not
          have hinf_eq : Metric.infDist (F a) (skSub α) =
              min (dist (F a) (skPairA hα i)) (dist (F a) (skPairB hα i)) := by
            rw [← hs_eq]; exact infDist_skSub_pairThread hα i γ s
          have hgap_lt : dist a' a < 1 / (16 * (K : ℝ)) :=
            gapLength_lt_of_skeinThread (cd.hγstar_small 0) hgap
          have hdist_le : dist (F a) (F a') ≤ (L : ℝ) * dist a' a := by
            rw [dist_comm a' a]; exact hF.dist_le_mul a a'
          have hL_le : (L : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hLL'.le.trans hL'
          change Metric.infDist (F a) (skSub α) < 1 / 8
          rw [hinf_eq]
          calc min (dist (F a) (skPairA hα i)) (dist (F a) (skPairB hα i))
              ≤ dist (F a) (F a') := hmin
            _ ≤ (L : ℝ) * dist a' a := hdist_le
            _ ≤ (2 * (K : ℝ)) * dist a' a := mul_le_mul_of_nonneg_right hL_le dist_nonneg
            _ < (2 * (K : ℝ)) * (1 / (16 * (K : ℝ))) :=
                mul_lt_mul_of_pos_left hgap_lt (by positivity)
            _ = 1 / 8 := by field_simp; ring
      · obtain ⟨s, hs⟩ := himg a ⟨le_rfl, (compInf_le hJ (mem_orderComp_self htU)).trans
          (le_compSup hJ (mem_orderComp_self htU))⟩
        have hmem_sk : F a ∈ skSub α := by
          by_contra hnot
          have hnot_end : s ≠ (pairThread i γ).zero ∧ s ≠ (pairThread i γ).endpoint := by
            refine ⟨fun h0 ↦ hnot ?_, fun h1 ↦ hnot ?_⟩
            · rw [← hs, h0, inclPairThread_zero]; exact skPairA_mem_skSub hα i
            · rw [← hs, h1, inclPairThread_endpoint]; exact skPairB_mem_skSub hα i
          exact haU ((mem_pairThreadInterior_iff hα i γ).mpr ⟨s, hnot_end.1, hnot_end.2, hs⟩)
        exact subset_openBallSet (by norm_num) hmem_sk
    have hb_ball : F b ∈ openBallSet (skSub α) (1 / 8) := by
      by_cases hbU : b ∈ U i γ
      · rcases eq_or_lt_of_le (cd.Tstar.le_endpoint b) with h1 | h1
        · rw [h1]; exact hF1_ball
        · obtain ⟨b', hgap, hb'_not⟩ := orderComp_right_gap (hU_open i γ) htU hbU h1
          obtain ⟨s, -, -, hs_eq⟩ := (mem_pairThreadInterior_iff hα i γ).mp hbU
          have hmin : min (dist (F b) (skPairA hα i)) (dist (F b) (skPairB hα i)) ≤
              dist (F b) (F b') := by
            rw [← hs_eq]
            exact min_dist_pairAnchors_le_of_not_mem_pairThreadInterior hα (hF_sub b') hb'_not
          have hinf_eq : Metric.infDist (F b) (skSub α) =
              min (dist (F b) (skPairA hα i)) (dist (F b) (skPairB hα i)) := by
            rw [← hs_eq]; exact infDist_skSub_pairThread hα i γ s
          have hgap_lt : dist b b' < 1 / (16 * (K : ℝ)) :=
            gapLength_lt_of_skeinThread (cd.hγstar_small 0) hgap
          have hdist_le : dist (F b) (F b') ≤ (L : ℝ) * dist b b' := hF.dist_le_mul b b'
          have hL_le : (L : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hLL'.le.trans hL'
          change Metric.infDist (F b) (skSub α) < 1 / 8
          rw [hinf_eq]
          calc min (dist (F b) (skPairA hα i)) (dist (F b) (skPairB hα i))
              ≤ dist (F b) (F b') := hmin
            _ ≤ (L : ℝ) * dist b b' := hdist_le
            _ ≤ (2 * (K : ℝ)) * dist b b' := mul_le_mul_of_nonneg_right hL_le dist_nonneg
            _ < (2 * (K : ℝ)) * (1 / (16 * (K : ℝ))) :=
                mul_lt_mul_of_pos_left hgap_lt (by positivity)
            _ = 1 / 8 := by field_simp; ring
      · obtain ⟨s, hs⟩ := himg b ⟨(compInf_le hJ (mem_orderComp_self htU)).trans
          (le_compSup hJ (mem_orderComp_self htU)), le_rfl⟩
        have hmem_sk : F b ∈ skSub α := by
          by_contra hnot
          have hnot_end : s ≠ (pairThread i γ).zero ∧ s ≠ (pairThread i γ).endpoint := by
            refine ⟨fun h0 ↦ hnot ?_, fun h1 ↦ hnot ?_⟩
            · rw [← hs, h0, inclPairThread_zero]; exact skPairA_mem_skSub hα i
            · rw [← hs, h1, inclPairThread_endpoint]; exact skPairB_mem_skSub hα i
          exact hbU ((mem_pairThreadInterior_iff hα i γ).mpr ⟨s, hnot_end.1, hnot_end.2, hs⟩)
        exact subset_openBallSet (by norm_num) hmem_sk
    exact ⟨hspec.1, himg, ha_ball, hb_ball⟩
  -- For any nonempty subset `J : Set cd.Tstar.Point` equal to some `compOf t ht`, define its
  -- canonical replacement function depending only on the set `J` (so equal components agree!).
  let IsComp (J : Set cd.Tstar.Point) : Prop :=
    ∃ (t : cd.Tstar.Point) (ht : F t ∉ skSub α), J = compOf t ht
  have hcomp_ne : ∀ {J}, IsComp J → J.Nonempty := by
    rintro J ⟨t, ht, rfl⟩
    exact ⟨t, mem_orderComp_self (Classical.choose_spec (Classical.choose_spec (hF_gen ht))).2⟩
  have hcomp_endpoints_ball : ∀ {J} (hJ : IsComp J),
      F (compInf J (hcomp_ne hJ)) ∈ openBallSet (skSub α) (1 / 8) ∧
      F (compSup J (hcomp_ne hJ)) ∈ openBallSet (skSub α) (1 / 8) := by
    rintro J ⟨t, ht, rfl⟩
    exact ⟨(hcomp_props t ht).2.2.1, (hcomp_props t ht).2.2.2⟩
  have hcomp_gap_ex : ∀ {J} (hJ : IsComp J),
      ancestor α (F (compInf J (hcomp_ne hJ))) ≠ ancestor α (F (compSup J (hcomp_ne hJ))) →
      ∃ c d : cd.Tstar.Point, cd.Tstar.IsGap c d ∧
        compInf J (hcomp_ne hJ) ≤ c ∧ d ≤ compSup J (hcomp_ne hJ) ∧
        dist (ancestor α (F (compInf J (hcomp_ne hJ))))
          (ancestor α (F (compSup J (hcomp_ne hJ)))) ≤ (L' : ℝ) * (d.val - c.val) := by
    rintro J ⟨t, ht, rfl⟩ hne
    set i := Classical.choose (hF_gen ht)
    set γ := Classical.choose (Classical.choose_spec (hF_gen ht))
    have ⟨hτ, himg, ha_ball, hb_ball⟩ := hcomp_props t ht
    have hJne := hcomp_ne ⟨t, ht, rfl⟩
    let a := compInf (compOf t ht) hJne
    let b := compSup (compOf t ht) hJne
    have hab : a < b := lt_of_le_of_ne
      ((compInf_le hJne (mem_orderComp_self
        (Classical.choose_spec (Classical.choose_spec (hF_gen ht))).2)).trans
        (le_compSup hJne (mem_orderComp_self
          (Classical.choose_spec (Classical.choose_spec (hF_gen ht))).2)))
      (fun heq ↦ hne (congrArg (fun x ↦ ancestor α (F x)) heq))
    obtain ⟨c, d, hcd_gap, hac, hdb, hdist⟩ :=
      cd.exists_large_gap_of_crossing hα hτ hLL' hL' hF hab himg ha_ball hb_ball hne
    obtain ⟨sa, hsa⟩ := himg a ⟨le_rfl, hab.le⟩
    obtain ⟨sb, hsb⟩ := himg b ⟨hab.le, le_rfl⟩
    have ha_anc := ancestor_pairThread_mem_anchors hα (hsa.symm ▸ ha_ball)
    have hb_anc := ancestor_pairThread_mem_anchors hα (hsb.symm ▸ hb_ball)
    rw [hsa] at ha_anc; rw [hsb] at hb_anc
    have hanc_dist : dist (ancestor α (F a)) (ancestor α (F b)) =
        dist (skPairA hα i) (skPairB hα i) := by
      rcases ha_anc with h1 | h1 <;> rcases hb_anc with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · rw [h1, h2]
      · rw [h1, h2, dist_comm]
      · exact (hne (h1.trans h2.symm)).elim
    exact ⟨c, d, hcd_gap, hac, hdb, hanc_dist.symm ▸ hdist⟩
  let repVal (J : Set cd.Tstar.Point) (hJ : IsComp J) (s : cd.Tstar.Point) : SkOmega1 :=
    let a := compInf J (hcomp_ne hJ)
    let b := compSup J (hcomp_ne hJ)
    if hne : ancestor α (F a) ≠ ancestor α (F b) then
      if s ≤ Classical.choose (hcomp_gap_ex hJ hne) then ancestor α (F a) else ancestor α (F b)
    else ancestor α (F a)
  have hrep_in_ancs : ∀ {J} (hJ : IsComp J) (s : cd.Tstar.Point),
      repVal J hJ s = ancestor α (F (compInf J (hcomp_ne hJ))) ∨
      repVal J hJ s = ancestor α (F (compSup J (hcomp_ne hJ))) := by
    intro J hJ s; dsimp only [repVal]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]
  have hrep_at_inf : ∀ {J} (hJ : IsComp J),
      repVal J hJ (compInf J (hcomp_ne hJ)) = ancestor α (F (compInf J (hcomp_ne hJ))) := by
    intro J hJ; dsimp only [repVal]
    split_ifs with hne hc
    · rfl
    · exact (hc (Classical.choose_spec (Classical.choose_spec (hcomp_gap_ex hJ hne))).2.1).elim
    · rfl
  have hrep_at_sup : ∀ {J} (hJ : IsComp J),
      repVal J hJ (compSup J (hcomp_ne hJ)) = ancestor α (F (compSup J (hcomp_ne hJ))) := by
    intro J hJ; dsimp only [repVal]
    split_ifs with hne hc
    · have hspec := Classical.choose_spec (Classical.choose_spec (hcomp_gap_ex hJ hne))
      exact (not_lt_of_ge hc (lt_of_lt_of_le hspec.1.1 hspec.2.2.1)).elim
    · rfl
    · exact not_ne_iff.mp hne
  have hrep_pair : ∀ {J} (hJ : IsComp J) {s₁ s₂ : cd.Tstar.Point}, s₁ ≤ s₂ →
      dist (repVal J hJ s₁) (repVal J hJ s₂) ≤ (L' : ℝ) * (s₂.val - s₁.val) := by
    intro J hJ s₁ s₂ hs12
    have hnonneg : (0 : ℝ) ≤ (L' : ℝ) * (s₂.val - s₁.val) :=
      mul_nonneg L'.coe_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp hs12))
    dsimp only [repVal]
    by_cases hne : ancestor α (F (compInf J (hcomp_ne hJ))) ≠
        ancestor α (F (compSup J (hcomp_ne hJ)))
    · rw [dite_eq_left hne, dite_eq_left hne]
      split_ifs with h1 h2 h2
      · rw [dist_self]; exact hnonneg
      · set c := Classical.choose (hcomp_gap_ex hJ hne)
        set d := Classical.choose (Classical.choose_spec (hcomp_gap_ex hJ hne))
        have hspec := Classical.choose_spec (Classical.choose_spec (hcomp_gap_ex hJ hne))
        have hds₂ : d ≤ s₂ :=
          ((cd.Tstar.isGap_iff c d).mp hspec.1).2 s₂ |>.resolve_left h2
        have hsub : d.val - c.val ≤ s₂.val - s₁.val := by
          have h1' : s₁.val ≤ c.val := h1
          have h2' : d.val ≤ s₂.val := hds₂
          linarith
        exact hspec.2.2.2.trans (mul_le_mul_of_nonneg_left hsub L'.coe_nonneg)
      · exact (h1 (hs12.trans h2)).elim
      · rw [dist_self]; exact hnonneg
    · rw [dite_eq_right hne, dite_eq_right hne, dist_self]
      exact hnonneg
  have hrep_to_sup : ∀ {J} (hJ : IsComp J) {s : cd.Tstar.Point} (hs : s ∈ J),
      dist (repVal J hJ s) (ancestor α (F (compSup J (hcomp_ne hJ)))) ≤
        (L' : ℝ) * ((compSup J (hcomp_ne hJ)).val - s.val) := by
    intro J hJ s hs
    rw [← hrep_at_sup hJ]
    exact hrep_pair hJ (le_compSup (hcomp_ne hJ) hs)
  have hrep_from_inf : ∀ {J} (hJ : IsComp J) {s : cd.Tstar.Point} (hs : s ∈ J),
      dist (ancestor α (F (compInf J (hcomp_ne hJ)))) (repVal J hJ s) ≤
        (L' : ℝ) * (s.val - (compInf J (hcomp_ne hJ)).val) := by
    intro J hJ s hs
    rw [← hrep_at_inf hJ]
    exact hrep_pair hJ (compInf_le (hcomp_ne hJ) hs)
  have hrep_eq : ∀ {A B : Set cd.Tstar.Point} (hA : IsComp A) (hB : IsComp B) (s : cd.Tstar.Point),
      A = B → repVal B hB s = repVal A hA s := by
    rintro A _ hA hB s rfl; rfl
  let F' : cd.Tstar.Point → SkOmega1 := fun s ↦
    if hs : F s ∈ skSub α then F s else repVal (compOf s hs) ⟨s, hs, rfl⟩ s
  have hF'_Shat : ∀ s, F' s ∈ cd.Shat := fun s ↦ by
    dsimp only [F']
    split_ifs with hs
    · exact hF_Shat s
    · rcases hrep_in_ancs ⟨s, hs, rfl⟩ s with heq | heq <;> rw [heq]
      · exact cd.hShat_anc _ (hF_Shat _) α hα (hcomp_endpoints_ball ⟨s, hs, rfl⟩).1
      · exact cd.hShat_anc _ (hF_Shat _) α hα (hcomp_endpoints_ball ⟨s, hs, rfl⟩).2
  have hF'_sub : ∀ s, F' s ∈ skSub α := fun s ↦ by
    dsimp only [F']
    split_ifs with hs
    · exact hs
    · rcases hrep_in_ancs ⟨s, hs, rfl⟩ s with heq | heq <;> rw [heq]
      · exact ancestor_mem_skSub
          (existsUnique_ancestor_of_mem_openBallSet hα (hcomp_endpoints_ball ⟨s, hs, rfl⟩).1).exists
      · exact ancestor_mem_skSub
          (existsUnique_ancestor_of_mem_openBallSet hα (hcomp_endpoints_ball ⟨s, hs, rfl⟩).2).exists
  have hF'0 : F' cd.Tstar.zero = ancestor α (F cd.Tstar.zero) := by
    dsimp only [F']
    split_ifs with h0
    · exact (ancestor_of_mem_skSub h0).symm
    · have hinf0 : compInf (compOf cd.Tstar.zero h0) (hcomp_ne ⟨cd.Tstar.zero, h0, rfl⟩) =
          cd.Tstar.zero :=
        le_antisymm (compInf_le _ (mem_orderComp_self
          (Classical.choose_spec (Classical.choose_spec (hF_gen h0))).2)) (cd.Tstar.zero_le _)
      have heq : repVal (compOf cd.Tstar.zero h0) ⟨cd.Tstar.zero, h0, rfl⟩ cd.Tstar.zero =
          repVal (compOf cd.Tstar.zero h0) ⟨cd.Tstar.zero, h0, rfl⟩
            (compInf (compOf cd.Tstar.zero h0) (hcomp_ne ⟨cd.Tstar.zero, h0, rfl⟩)) :=
        congrArg _ hinf0.symm
      rw [heq, hrep_at_inf ⟨cd.Tstar.zero, h0, rfl⟩, hinf0]
  have hF'1 : F' cd.Tstar.endpoint = ancestor α (F cd.Tstar.endpoint) := by
    dsimp only [F']
    split_ifs with h1
    · exact (ancestor_of_mem_skSub h1).symm
    · have hsup1 : compSup (compOf cd.Tstar.endpoint h1) (hcomp_ne ⟨cd.Tstar.endpoint, h1, rfl⟩) =
          cd.Tstar.endpoint :=
        le_antisymm (cd.Tstar.le_endpoint _)
          (le_compSup _ (mem_orderComp_self
            (Classical.choose_spec (Classical.choose_spec (hF_gen h1))).2))
      have heq :
          repVal (compOf cd.Tstar.endpoint h1) ⟨cd.Tstar.endpoint, h1, rfl⟩ cd.Tstar.endpoint =
          repVal (compOf cd.Tstar.endpoint h1) ⟨cd.Tstar.endpoint, h1, rfl⟩
            (compSup (compOf cd.Tstar.endpoint h1) (hcomp_ne ⟨cd.Tstar.endpoint, h1, rfl⟩)) :=
        congrArg _ hsup1.symm
      rw [heq, hrep_at_sup ⟨cd.Tstar.endpoint, h1, rfl⟩, hsup1]
  have hF'_lip_le : ∀ s₁ s₂ : cd.Tstar.Point, s₁ ≤ s₂ →
      dist (F' s₁) (F' s₂) ≤ (L' : ℝ) * (s₂.val - s₁.val) := by
    intro s₁ s₂ hs12
    have hL_le : (L : ℝ) ≤ (L' : ℝ) := NNReal.coe_le_coe.mpr hLL'.le
    by_cases h1 : F s₁ ∈ skSub α <;> by_cases h2 : F s₂ ∈ skSub α <;>
      simp only [F', h1, h2, ↓reduceDIte]
    · exact (hF.dist_le_mul s₁ s₂).trans ((mul_le_mul_of_nonneg_left
        (RThread.Point.dist_le_sub hs12) L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right hL_le (sub_nonneg.mpr (RThread.Point.le_iff.mp hs12))))
    · let J₂ := compOf s₂ h2
      have hJ₂ : IsComp J₂ := ⟨s₂, h2, rfl⟩
      have hs₂J₂ : s₂ ∈ J₂ := mem_orderComp_self
        (Classical.choose_spec (Classical.choose_spec (hF_gen h2))).2
      let a₂ := compInf J₂ (hcomp_ne hJ₂)
      have hs₁_le_a₂ : s₁ ≤ a₂ := by
        by_contra! hlt
        obtain ⟨x, hx₂, hxs₁⟩ := exists_lt_in_comp_of_compInf_lt (hcomp_ne hJ₂) hlt
        have hs₁_in : s₁ ∈ J₂ := orderComp_convex hx₂ hs₂J₂ hxs₁.le hs12
        have hgen1 : F s₁ ∈ skGen (Order.succ α) :=
          pairThreadInterior_subset_skGen hα _ _ (orderComp_subset hs₁_in)
        exact hgen1.2 (mem_iUnion.mpr ⟨⟨α, Order.lt_succ α⟩, h1⟩)
      have h12_anc : dist (F s₁) (ancestor α (F a₂)) ≤ (L : ℝ) * (a₂.val - s₁.val) := by
        rw [← ancestor_of_mem_skSub h1]
        exact (dist_ancestor_le_dist hα (subset_openBallSet (by norm_num) h1)
          (hcomp_endpoints_ball hJ₂).1).trans
          ((hF.dist_le_mul s₁ a₂).trans
            (mul_le_mul_of_nonneg_left (RThread.Point.dist_le_sub hs₁_le_a₂) L.coe_nonneg))
      have hstep1 : (L : ℝ) * (a₂.val - s₁.val) ≤ (L' : ℝ) * (a₂.val - s₁.val) :=
        mul_le_mul_of_nonneg_right hL_le (sub_nonneg.mpr (RThread.Point.le_iff.mp hs₁_le_a₂))
      calc dist (F s₁) (repVal J₂ hJ₂ s₂)
          ≤ dist (F s₁) (ancestor α (F a₂)) + dist (ancestor α (F a₂)) (repVal J₂ hJ₂ s₂) :=
            dist_triangle _ _ _
        _ ≤ (L' : ℝ) * (a₂.val - s₁.val) + (L' : ℝ) * (s₂.val - a₂.val) :=
            add_le_add (h12_anc.trans hstep1) (hrep_from_inf hJ₂ hs₂J₂)
        _ = (L' : ℝ) * (s₂.val - s₁.val) := by ring
    · let J₁ := compOf s₁ h1
      have hJ₁ : IsComp J₁ := ⟨s₁, h1, rfl⟩
      have hs₁J₁ : s₁ ∈ J₁ := mem_orderComp_self
        (Classical.choose_spec (Classical.choose_spec (hF_gen h1))).2
      let b₁ := compSup J₁ (hcomp_ne hJ₁)
      have hb₁_le_s₂ : b₁ ≤ s₂ := by
        by_contra! hlt
        obtain ⟨y, hy₁, hs₂y⟩ := exists_gt_in_comp_of_lt_compSup (hcomp_ne hJ₁) hlt
        have hs₂_in : s₂ ∈ J₁ := orderComp_convex hs₁J₁ hy₁ hs12 hs₂y.le
        have hgen2 : F s₂ ∈ skGen (Order.succ α) :=
          pairThreadInterior_subset_skGen hα _ _ (orderComp_subset hs₂_in)
        exact hgen2.2 (mem_iUnion.mpr ⟨⟨α, Order.lt_succ α⟩, h2⟩)
      have h12_anc : dist (ancestor α (F b₁)) (F s₂) ≤ (L : ℝ) * (s₂.val - b₁.val) := by
        rw [← ancestor_of_mem_skSub h2]
        exact (dist_ancestor_le_dist hα (hcomp_endpoints_ball hJ₁).2
          (subset_openBallSet (by norm_num) h2)).trans
          ((hF.dist_le_mul b₁ s₂).trans
            (mul_le_mul_of_nonneg_left (RThread.Point.dist_le_sub hb₁_le_s₂) L.coe_nonneg))
      have hstep2 : (L : ℝ) * (s₂.val - b₁.val) ≤ (L' : ℝ) * (s₂.val - b₁.val) :=
        mul_le_mul_of_nonneg_right hL_le (sub_nonneg.mpr (RThread.Point.le_iff.mp hb₁_le_s₂))
      calc dist (repVal J₁ hJ₁ s₁) (F s₂)
          ≤ dist (repVal J₁ hJ₁ s₁) (ancestor α (F b₁)) + dist (ancestor α (F b₁)) (F s₂) :=
            dist_triangle _ _ _
        _ ≤ (L' : ℝ) * (b₁.val - s₁.val) + (L' : ℝ) * (s₂.val - b₁.val) :=
            add_le_add (hrep_to_sup hJ₁ hs₁J₁) (h12_anc.trans hstep2)
        _ = (L' : ℝ) * (s₂.val - s₁.val) := by ring
    · let J₁ := compOf s₁ h1
      let J₂ := compOf s₂ h2
      have hJ₁ : IsComp J₁ := ⟨s₁, h1, rfl⟩
      have hJ₂ : IsComp J₂ := ⟨s₂, h2, rfl⟩
      by_cases hJeq : J₁ = J₂
      · rw [hrep_eq hJ₁ hJ₂ s₂ hJeq]; exact hrep_pair hJ₁ hs12
      · have hdisj : Disjoint J₁ J₂ := by
          rw [Set.disjoint_left]
          intro u hu₁ hu₂
          set i₁ := Classical.choose (hF_gen h1)
          set γ₁ := Classical.choose (Classical.choose_spec (hF_gen h1))
          set i₂ := Classical.choose (hF_gen h2)
          set γ₂ := Classical.choose (Classical.choose_spec (hF_gen h2))
          have hpair_eq : i₁ = i₂ ∧ γ₁ = γ₂ := by
            by_contra hne
            have hne' : i₁ ≠ i₂ ∨ γ₁ ≠ γ₂ := not_and_or.mp hne
            exact Set.disjoint_left.mp (disjoint_pairThreadInterior hα hne')
              (orderComp_subset hu₁) (orderComp_subset hu₂)
          have hU_eq : U i₁ γ₁ = U i₂ γ₂ := by rw [hpair_eq.1, hpair_eq.2]
          have hJeq' : J₁ = J₂ := by
            have h1u : J₁ = orderComp (U i₁ γ₁) u := orderComp_eq_of_mem hu₁
            have h2u : J₂ = orderComp (U i₂ γ₂) u := orderComp_eq_of_mem hu₂
            rw [h1u, h2u, hU_eq]
          exact hJeq hJeq'
        have hs₁J₁ : s₁ ∈ J₁ := mem_orderComp_self
          (Classical.choose_spec (Classical.choose_spec (hF_gen h1))).2
        have hs₂J₂ : s₂ ∈ J₂ := mem_orderComp_self
          (Classical.choose_spec (Classical.choose_spec (hF_gen h2))).2
        let b₁ := compSup J₁ (hcomp_ne hJ₁)
        let a₂ := compInf J₂ (hcomp_ne hJ₂)
        have hb₁_le_a₂ : b₁ ≤ a₂ :=
          disjoint_orderComp_sep
            (Classical.choose_spec (Classical.choose_spec (hF_gen h1))).2
            (Classical.choose_spec (Classical.choose_spec (hF_gen h2))).2
            hdisj hs₁J₁ hs₂J₂ hs12
        have hmid : dist (ancestor α (F b₁)) (ancestor α (F a₂)) ≤
            (L' : ℝ) * (a₂.val - b₁.val) :=
          (dist_ancestor_le_dist hα (hcomp_endpoints_ball hJ₁).2
            (hcomp_endpoints_ball hJ₂).1).trans
            ((hF.dist_le_mul b₁ a₂).trans
              ((mul_le_mul_of_nonneg_left (RThread.Point.dist_le_sub hb₁_le_a₂) L.coe_nonneg).trans
                (mul_le_mul_of_nonneg_right hL_le
                  (sub_nonneg.mpr (RThread.Point.le_iff.mp hb₁_le_a₂)))))
        calc dist (repVal J₁ hJ₁ s₁) (repVal J₂ hJ₂ s₂)
            ≤ dist (repVal J₁ hJ₁ s₁) (ancestor α (F b₁)) +
                dist (ancestor α (F b₁)) (ancestor α (F a₂)) +
                dist (ancestor α (F a₂)) (repVal J₂ hJ₂ s₂) := dist_triangle4 _ _ _ _
          _ ≤ (L' : ℝ) * (b₁.val - s₁.val) + (L' : ℝ) * (a₂.val - b₁.val) +
                (L' : ℝ) * (s₂.val - a₂.val) :=
              add_le_add (add_le_add (hrep_to_sup hJ₁ hs₁J₁) hmid) (hrep_from_inf hJ₂ hs₂J₂)
          _ = (L' : ℝ) * (s₂.val - s₁.val) := by ring
  have hF'_lip : LipschitzWith L' F' := by
    rw [lipschitzWith_iff_of_thread]
    refine ⟨?_, fun s₁ s₂ ↦ ?_⟩
    · rw [hF'0, hF'1]
      calc dist (ancestor α (F cd.Tstar.zero)) (ancestor α (F cd.Tstar.endpoint))
          ≤ dist (F cd.Tstar.zero) (F cd.Tstar.endpoint) :=
            dist_ancestor_le_dist hα hF0_ball hF1_ball
        _ ≤ (L : ℝ) * dist cd.Tstar.zero cd.Tstar.endpoint := hF.dist_le_mul _ _
        _ = (L : ℝ) * cd.Tstar.width := by rw [RThread.dist_zero_endpoint]
        _ ≤ (L' : ℝ) * cd.Tstar.width :=
            mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hLL'.le) cd.Tstar.width_pos.le
    · rcases le_total s₁ s₂ with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp h))]
        exact hF'_lip_le s₁ s₂ h
      · rw [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp h))]
        exact hF'_lip_le s₂ s₁ h
  exact ⟨F', hF'_lip, hF'_Shat, hF'_sub, hF'0, hF'1⟩

/-- **Claim `\label{reduceorderlemma}` (B)**: If `skOrdSet (Set.range F) = Order.succ α` and
`β < Order.succ α`, then for every `ε > 0` with `L + ε < 2 * K` there exists an
`(L + ε / 2)`-Lipschitz map `F' : cd.Tstar.Point → cd.Shat` keeping the same endpoints
`ancestor β p, ancestor β q` and lowering the skein order to `≤ α`. -/
theorem ConflictData.reduceOrder_succ_lt {S : Set SkOmega1} {K : ℝ≥0}
    (cd : ConflictData S K)
    {L ε : ℝ≥0} (hε : 0 < ε) (hLε : L + ε < 2 * K)
    {F : cd.Tstar.Point → SkOmega1} (hF : LipschitzWith L F)
    (hF_Shat : ∀ t, F t ∈ cd.Shat)
    {α β : Ordinal.{0}} (hα : α < omega1)
    (hord : skOrdSet (Set.range F) = Order.succ α)
    (hβ₀ : Order.succ cd.lam0 ≤ β) (hβα : β < Order.succ α)
    (hF0 : F cd.Tstar.zero = ancestor β cd.p)
    (hF1 : F cd.Tstar.endpoint = ancestor β cd.q) :
    ∃ (L' : ℝ≥0) (F' : cd.Tstar.Point → SkOmega1),
      L' < L + ε ∧ LipschitzWith L' F' ∧ (∀ t, F' t ∈ cd.Shat) ∧
      F' cd.Tstar.zero = ancestor β cd.p ∧ F' cd.Tstar.endpoint = ancestor β cd.q ∧
      skOrdSet (Set.range F') ≤ α := by
  have hβα_le : β ≤ α := Order.le_of_lt_succ hβα
  have hβ_lt : β < omega1 := hβα_le.trans_lt hα
  have hF_sub : ∀ t, F t ∈ skSub (Order.succ α) := fun t ↦
    hord ▸ subset_skSub_skOrdSet (Set.range F) ⟨t, rfl⟩
  have hF0_α : F cd.Tstar.zero ∈ skSub α := by
    rw [hF0]
    exact skSub_mono hβα_le (ancestor_mem_skSub
      (existsUnique_ancestor_of_mem_openBallSet hβ_lt
        (openBallSet_mono (skSub_nonempty _) (skSub_mono hβ₀) cd.hp_ball)).exists)
  have hF1_α : F cd.Tstar.endpoint ∈ skSub α := by
    rw [hF1]
    exact skSub_mono hβα_le (ancestor_mem_skSub
      (existsUnique_ancestor_of_mem_openBallSet hβ_lt
        (openBallSet_mono (skSub_nonempty _) (skSub_mono hβ₀) cd.hq_ball)).exists)
  let L' : ℝ≥0 := L + ε / 2
  have hLL' : L < L' := lt_add_of_pos_right L (half_pos hε)
  have hL'_lt : L' < L + ε := by dsimp only [L']; gcongr; exact NNReal.half_lt_self hε.ne'
  obtain ⟨F', hF'_lip, hF'_Shat, hF'_sub, hF'0, hF'1⟩ :=
    cd.reduceOrder_succ_unified hα hLL' (hL'_lt.trans hLε).le hF hF_Shat hF_sub
      (subset_openBallSet (by norm_num) hF0_α) (subset_openBallSet (by norm_num) hF1_α)
  rw [ancestor_of_mem_skSub hF0_α, hF0] at hF'0
  rw [ancestor_of_mem_skSub hF1_α, hF1] at hF'1
  refine ⟨L', F', hL'_lt, hF'_lip, hF'_Shat, hF'0, hF'1, skOrdSet_le_iff.mpr ?_⟩
  rintro _ ⟨t, rfl⟩; exact hF'_sub t

/-- **Claim `\label{reduceorderlemma}` (C)**: If `skOrdSet (Set.range F) = Order.succ α` and
`β = Order.succ α > Order.succ cd.lam0`, then for every `ε > 0` with `L + ε < 2 * K` there exists
an `(L + ε / 2)`-Lipschitz map `F' : cd.Tstar.Point → cd.Shat` sending the endpoints to
`ancestor α p, ancestor α q` and lowering the skein order to `≤ α`. -/
theorem ConflictData.reduceOrder_succ_eq {S : Set SkOmega1} {K : ℝ≥0}
    (cd : ConflictData S K)
    {L ε : ℝ≥0} (hε : 0 < ε) (hLε : L + ε < 2 * K)
    {F : cd.Tstar.Point → SkOmega1} (hF : LipschitzWith L F)
    (hF_Shat : ∀ t, F t ∈ cd.Shat)
    {α : Ordinal.{0}} (hα : α < omega1)
    (hord : skOrdSet (Set.range F) = Order.succ α)
    (hβ₀ : Order.succ cd.lam0 < Order.succ α)
    (hF0 : F cd.Tstar.zero = ancestor (Order.succ α) cd.p)
    (hF1 : F cd.Tstar.endpoint = ancestor (Order.succ α) cd.q) :
    ∃ (L' : ℝ≥0) (F' : cd.Tstar.Point → SkOmega1),
      L' < L + ε ∧ LipschitzWith L' F' ∧ (∀ t, F' t ∈ cd.Shat) ∧
      F' cd.Tstar.zero = ancestor α cd.p ∧ F' cd.Tstar.endpoint = ancestor α cd.q ∧
      skOrdSet (Set.range F') ≤ α := by
  have hlam_le_α : Order.succ cd.lam0 ≤ α := Order.le_of_lt_succ hβ₀
  have hsucc_lt : Order.succ α < omega1 := isSuccLimit_omega1.succ_lt hα
  have hp_α : cd.p ∈ openBallSet (skSub α) (1 / 8) :=
    openBallSet_mono (skSub_nonempty _) (skSub_mono hlam_le_α) cd.hp_ball
  have hq_α : cd.q ∈ openBallSet (skSub α) (1 / 8) :=
    openBallSet_mono (skSub_nonempty _) (skSub_mono hlam_le_α) cd.hq_ball
  have hF0_ball : F cd.Tstar.zero ∈ openBallSet (skSub α) (1 / 8) := by
    rw [hF0]; exact ancestor_mem_openBallSet (Order.le_succ α) hsucc_lt hp_α
  have hF1_ball : F cd.Tstar.endpoint ∈ openBallSet (skSub α) (1 / 8) := by
    rw [hF1]; exact ancestor_mem_openBallSet (Order.le_succ α) hsucc_lt hq_α
  have hF_sub : ∀ t, F t ∈ skSub (Order.succ α) := fun t ↦
    hord ▸ subset_skSub_skOrdSet (Set.range F) ⟨t, rfl⟩
  let L' : ℝ≥0 := L + ε / 2
  have hLL' : L < L' := lt_add_of_pos_right L (half_pos hε)
  have hL'_lt : L' < L + ε := by dsimp only [L']; gcongr; exact NNReal.half_lt_self hε.ne'
  obtain ⟨F', hF'_lip, hF'_Shat, hF'_sub, hF'0, hF'1⟩ :=
    cd.reduceOrder_succ_unified hα hLL' (hL'_lt.trans hLε).le hF hF_Shat hF_sub hF0_ball hF1_ball
  rw [hF0, ancestor_ancestor_eq (Order.le_succ α) hsucc_lt hp_α] at hF'0
  rw [hF1, ancestor_ancestor_eq (Order.le_succ α) hsucc_lt hq_α] at hF'1
  refine ⟨L', F', hL'_lt, hF'_lip, hF'_Shat, hF'0, hF'1, skOrdSet_le_iff.mpr ?_⟩
  rintro _ ⟨t, rfl⟩; exact hF'_sub t

end Papers.arxiv_2206_10279
