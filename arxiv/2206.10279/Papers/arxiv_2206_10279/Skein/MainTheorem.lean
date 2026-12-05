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

public import Papers.arxiv_2206_10279.Skein.ReductionClaim

/-!
# Main Theorem: A Complete Metric Space Without Non-Trivial Separable Lipschitz Retracts

This module completes Section 4.4 (Part 2, lines 1192–1209) and proves **Theorem A** of Petr
Hájek and Andrés Quilis, *A complete metric space without
non-trivial separable Lipschitz retracts* (`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`).

Given a hypothetical $K$-Lipschitz retraction $R$ from the $\omega_1$-skein $\mathrm{Sk}(\omega_1)$
onto a non-singleton separable subset $S$:

1. $S$ is automatically closed (as the fixed-point set of the continuous map $R$) and has no
   isolated points by `exists_ne_mem_ball_of_lipschitz_retraction` (Proposition
   `\label{firstreduction}`).
2. `exists_conflictData` supplies the conflict thread $T^*$ with anchors $p, q \in S$, ordinal
   $\beta_0 = \lambda_0 + 1 < \omega_1$, and ancestor-closed separable superset
   $\widehat{S} \supseteq S$.
3. Well-founded induction on the skein order $\mathrm{ord}(F(T^*)) < \omega_1$, applying
   `ConflictData.reduceOrder_limit` at limit ordinals and `ConflictData.reduceOrder_succ_lt` /
   `ConflictData.reduceOrder_succ_eq` at successor ordinals, shows that no Lipschitz map
   $F \colon T^* \to \widehat{S}$ with $\|F\|_{\mathrm{Lip}} < 2K$ and endpoints
   $P_\beta(p), P_\beta(q)$ ($\beta \ge \beta_0$) can exist — contradicting the restriction
   $F_0 = R|_{T^*}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `not_exists_lipschitz_retraction_skOmega1`: no non-singleton separable subset of `SkOmega1`
  admits a Lipschitz retraction `R : SkOmega1 → SkOmega1`.
- `not_exists_lipschitz_retraction_subtype_skOmega1`: equivalent subtype-codomain formulation
  `R : SkOmega1 → S`.
- `exists_complete_metric_space_no_nontrivial_separable_lipschitz_retract`: **Theorem A**,
  asserting the existence of a complete metric space `M` of cardinality
  continuum such that every non-singleton closed separable subset fails to be a Lipschitz retract.
- `exists_nontrivial_closed_separable_skOmega1`: non-vacuity witness showing `SkOmega1` admits
  non-singleton closed separable subsets (`skSub 0`).

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 1, Theorem A `\label{maintheorem}` (lines 77–81) and Section 4.4, Part 2
    (lines 1192–1209, 1344–1347): `not_exists_lipschitz_retraction_skOmega1`,
    `not_exists_lipschitz_retraction_subtype_skOmega1`,
    `exists_complete_metric_space_no_nontrivial_separable_lipschitz_retract`.
-/

public section

namespace Papers.arxiv_2206_10279

open Filter Metric Set
open scoped Cardinal NNReal Ordinal Topology

/-- Every non-singleton separable subset of the complete metric space `SkOmega1` fails to be a
Lipschitz retract of `SkOmega1` (endomorphism formulation; closedness of `S` follows automatically
from the existence of a continuous retraction). -/
theorem not_exists_lipschitz_retraction_skOmega1 {S : Set SkOmega1}
    (hS_sep : TopologicalSpace.IsSeparable S) (hS_nontriv : S.Nontrivial) :
    ¬ ∃ (K : ℝ≥0) (R : SkOmega1 → SkOmega1),
      LipschitzWith K R ∧ (∀ x, R x ∈ S) ∧ (∀ x ∈ S, R x = x) := by
  rintro ⟨K, R, hR_lip, hR_mem, hR_fix⟩
  have hS_eq : S = {x | R x = x} :=
    Set.ext fun x ↦ ⟨hR_fix x, fun hx ↦ hx ▸ hR_mem x⟩
  have hS_closed : IsClosed S :=
    hS_eq ▸ isClosed_eq hR_lip.continuous continuous_id
  have hK_pos : (0 : ℝ) < K := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hS_nontriv
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    have hle : dist x y ≤ (K : ℝ) * dist x y := by
      simpa only [hR_fix x hx, hR_fix y hy] using hR_lip.dist_le_mul x y
    nlinarith
  have hS_no_iso : ∀ p ∈ S, ∀ r > 0, ∃ q ∈ S, q ≠ p ∧ dist p q < r :=
    exists_ne_mem_ball_of_lipschitz_retraction hS_closed hS_nontriv hR_lip hR_mem hR_fix
  obtain ⟨cd⟩ := exists_conflictData hS_sep hS_nontriv.nonempty hS_no_iso hK_pos
  -- Transfinite descent on `γ = skOrdSet (Set.range F)` via Claim `\label{reduceorderlemma}`.
  have hno : ∀ (γ : Ordinal.{0}) (L : ℝ≥0) (β : Ordinal.{0}) (F : cd.Tstar.Point → SkOmega1),
      skOrdSet (Set.range F) = γ → L < 2 * K →
      Order.succ cd.lam0 ≤ β → β < omega1 →
      LipschitzWith L F → (∀ t, F t ∈ cd.Shat) →
      F cd.Tstar.zero = ancestor β cd.p →
      F cd.Tstar.endpoint = ancestor β cd.q → False := by
    intro γ
    induction γ using WellFoundedLT.induction with | ind γ ih =>
    intro L β F hord hL hβ₀ hβ_lt hF hF_Shat hF0 hF1
    have hγ_gt : Order.succ cd.lam0 < γ := by
      by_contra! hle
      have hsub : Set.range F ⊆ skSub (Order.succ cd.lam0) :=
        skOrdSet_le_iff.mp (hord.trans_le hle)
      have hF0_sub : F cd.Tstar.zero ∈ skSub (Order.succ cd.lam0) := hsub ⟨cd.Tstar.zero, rfl⟩
      have hF1_sub : F cd.Tstar.endpoint ∈ skSub (Order.succ cd.lam0) :=
        hsub ⟨cd.Tstar.endpoint, rfl⟩
      have hanc0 : ancestor (Order.succ cd.lam0) cd.p = F cd.Tstar.zero := by
        rw [← ancestor_ancestor_eq hβ₀ hβ_lt cd.hp_ball, ← hF0, ancestor_of_mem_skSub hF0_sub]
      have hanc1 : ancestor (Order.succ cd.lam0) cd.q = F cd.Tstar.endpoint := by
        rw [← ancestor_ancestor_eq hβ₀ hβ_lt cd.hq_ball, ← hF1, ancestor_of_mem_skSub hF1_sub]
      exact cd.hno_final ⟨F, hF.weaken hL.le, fun t ↦ hsub ⟨t, rfl⟩, hanc0.symm, hanc1.symm⟩
    have hγ_lt : γ < omega1 :=
      hord ▸ skOrdSet_lt_omega1_of_isSeparable (isCompact_range hF.continuous).isSeparable
    by_cases hlim : Order.IsSuccLimit γ
    · obtain ⟨β', F', hβ'₀, hβ'_lt, hF'_lip, hF'_Shat, hF'0, hF'1, hord_lt⟩ :=
        cd.reduceOrder_limit hL.le hF hF_Shat hβ₀ hβ_lt hF0 hF1 (hord.symm ▸ hlim)
      exact ih _ (hord ▸ hord_lt) L β' F' rfl hL hβ'₀ hβ'_lt hF'_lip hF'_Shat hF'0 hF'1
    · have hsucc : ∃ α : Ordinal.{0}, γ = Order.succ α := by
        by_contra hno_succ
        exact hlim (Order.isSuccLimit_iff_of_orderBot.mpr
          ⟨hγ_gt.ne_bot, Order.isSuccPrelimit_of_succ_ne fun α hα ↦ hno_succ ⟨α, hα.symm⟩⟩)
      obtain ⟨α, rfl⟩ := hsucc
      have hα_lt : α < omega1 := (Order.lt_succ α).trans hγ_lt
      have hlam_le_α : Order.succ cd.lam0 ≤ α := Order.le_of_lt_succ hγ_gt
      let ε : ℝ≥0 := (2 * K - L) / 2
      have hε_pos : 0 < ε := half_pos (tsub_pos_of_lt hL)
      have hLε : L + ε < 2 * K := by
        rw [← NNReal.coe_lt_coe]
        have hL_coe : (L : ℝ) < 2 * (K : ℝ) := by exact_mod_cast hL
        have hε_coe : (ε : ℝ) = (2 * (K : ℝ) - (L : ℝ)) / 2 := by
          dsimp only [ε]
          rw [NNReal.coe_div, NNReal.coe_sub hL.le]
          push_cast; rfl
        push_cast
        linarith
      -- Clamp `β` to `β₁ = min β (Order.succ α)` without changing `ancestor β₁ p` or `q`.
      let β₁ : Ordinal.{0} := min β (Order.succ α)
      have hβ₁_ge : Order.succ cd.lam0 ≤ β₁ := le_min hβ₀ hγ_gt.le
      have hF0' : F cd.Tstar.zero = ancestor β₁ cd.p := by
        dsimp only [β₁]
        rcases le_total β (Order.succ α) with hle | hle
        · rwa [min_eq_left hle]
        · rw [min_eq_right hle]
          have hp_ball_α : cd.p ∈ openBallSet (skSub (Order.succ α)) (1 / 8) :=
            openBallSet_mono (skSub_nonempty _) (skSub_mono hγ_gt.le) cd.hp_ball
          have hF0_sub : F cd.Tstar.zero ∈ skSub (Order.succ α) :=
            hord ▸ subset_skSub_skOrdSet (Set.range F) ⟨cd.Tstar.zero, rfl⟩
          rw [← ancestor_ancestor_eq hle hβ_lt hp_ball_α, ← hF0, ancestor_of_mem_skSub hF0_sub]
      have hF1' : F cd.Tstar.endpoint = ancestor β₁ cd.q := by
        dsimp only [β₁]
        rcases le_total β (Order.succ α) with hle | hle
        · rwa [min_eq_left hle]
        · rw [min_eq_right hle]
          have hq_ball_α : cd.q ∈ openBallSet (skSub (Order.succ α)) (1 / 8) :=
            openBallSet_mono (skSub_nonempty _) (skSub_mono hγ_gt.le) cd.hq_ball
          have hF1_sub : F cd.Tstar.endpoint ∈ skSub (Order.succ α) :=
            hord ▸ subset_skSub_skOrdSet (Set.range F) ⟨cd.Tstar.endpoint, rfl⟩
          rw [← ancestor_ancestor_eq hle hβ_lt hq_ball_α, ← hF1, ancestor_of_mem_skSub hF1_sub]
      rcases eq_or_lt_of_le (min_le_right β (Order.succ α)) with hβ₁_eq | hβ₁_lt
      · obtain ⟨L', F', hL'_lt, hF'_lip, hF'_Shat, hF'0, hF'1, hord'⟩ :=
          cd.reduceOrder_succ_eq hε_pos hLε hF hF_Shat hα_lt hord hγ_gt
            (hβ₁_eq ▸ hF0') (hβ₁_eq ▸ hF1')
        exact ih _ (hord'.trans_lt (Order.lt_succ α)) L' α F' rfl (hL'_lt.trans hLε)
          hlam_le_α hα_lt hF'_lip hF'_Shat hF'0 hF'1
      · obtain ⟨L', F', hL'_lt, hF'_lip, hF'_Shat, hF'0, hF'1, hord'⟩ :=
          cd.reduceOrder_succ_lt hε_pos hLε hF hF_Shat hα_lt hord hβ₁_ge hβ₁_lt hF0' hF1'
        exact ih _ (hord'.trans_lt (Order.lt_succ α)) L' β₁ F' rfl (hL'_lt.trans hLε)
          hβ₁_ge (hβ₁_lt.trans hγ_lt) hF'_lip hF'_Shat hF'0 hF'1
  -- Apply the transfinite descent to `F₀ = R ∘ cd.inclTstar`.
  let β₀ : Ordinal.{0} := max (Order.succ cd.lam0) (max (skOrd cd.p) (skOrd cd.q))
  have hβ₀_ge : Order.succ cd.lam0 ≤ β₀ := le_max_left _ _
  have hβ₀_lt : β₀ < omega1 := max_lt (isSuccLimit_omega1.succ_lt cd.hlam0)
    (max_lt (skOrd_lt_omega1 cd.p) (skOrd_lt_omega1 cd.q))
  have hp_mem : cd.p ∈ skSub β₀ :=
    skOrd_le_iff.mp ((le_max_left _ _).trans (le_max_right _ _))
  have hq_mem : cd.q ∈ skSub β₀ :=
    skOrd_le_iff.mp ((le_max_right _ _).trans (le_max_right _ _))
  let F₀ : cd.Tstar.Point → SkOmega1 := R ∘ cd.inclTstar
  have hF₀_lip : LipschitzWith K F₀ := by
    simpa only [mul_one] using hR_lip.comp
      (isometry_inclSkeinThread cd.p cd.q cd.hpq_pos cd.hpq_le cd.γstar).lipschitzWith
  have hK_lt_2K : K < 2 * K := by
    rw [← NNReal.coe_lt_coe]; push_cast; linarith
  have hF₀_zero : F₀ cd.Tstar.zero = ancestor β₀ cd.p := by
    change R (inclSkeinThread cd.p cd.q cd.hpq_pos cd.hpq_le cd.γstar cd.Tstar.zero) =
      ancestor β₀ cd.p
    rw [inclSkeinThread_zero, hR_fix cd.p cd.hp, ancestor_of_mem_skSub hp_mem]
  have hF₀_end : F₀ cd.Tstar.endpoint = ancestor β₀ cd.q := by
    change R (inclSkeinThread cd.p cd.q cd.hpq_pos cd.hpq_le cd.γstar cd.Tstar.endpoint) =
      ancestor β₀ cd.q
    rw [inclSkeinThread_endpoint, hR_fix cd.q cd.hq, ancestor_of_mem_skSub hq_mem]
  exact hno (skOrdSet (Set.range F₀)) K β₀ F₀ rfl hK_lt_2K hβ₀_ge hβ₀_lt hF₀_lip
    (fun t ↦ cd.hS_sub (hR_mem _)) hF₀_zero hF₀_end

/-- Subtype-codomain formulation of `not_exists_lipschitz_retraction_skOmega1`: no non-singleton
separable subset `S ⊆ SkOmega1` admits a Lipschitz retraction `R : SkOmega1 → S`. -/
theorem not_exists_lipschitz_retraction_subtype_skOmega1 {S : Set SkOmega1}
    (hS_sep : TopologicalSpace.IsSeparable S) (hS_nontriv : S.Nontrivial) :
    ¬ ∃ (K : ℝ≥0) (R : SkOmega1 → S), LipschitzWith K R ∧ ∀ x : S, R x = x := by
  rintro ⟨K, R, hR_lip, hR_fix⟩
  refine not_exists_lipschitz_retraction_skOmega1 hS_sep hS_nontriv
    ⟨K, Subtype.val ∘ R, ?_, fun x ↦ (R x).2, fun x hx ↦ congrArg Subtype.val (hR_fix ⟨x, hx⟩)⟩
  simpa only [one_mul] using isometry_subtype_coe.lipschitzWith.comp hR_lip

/-- **Theorem A**: There exists a complete metric space `M` of cardinality
continuum such that every non-singleton closed separable subset of `M` fails to be a Lipschitz
retract of `M`. -/
theorem exists_complete_metric_space_no_nontrivial_separable_lipschitz_retract :
    ∃ (M : Type) (_ : MetricSpace M),
      CompleteSpace M ∧ #M = Cardinal.continuum ∧
      ∀ (S : Set M), IsClosed S → TopologicalSpace.IsSeparable S → S.Nontrivial →
        ¬ ∃ (K : ℝ≥0) (R : M → S), LipschitzWith K R ∧ ∀ x : S, R x = x :=
  ⟨SkOmega1, inferInstance, inferInstance, card_skOmega1,
    fun _ _ hS_sep hS_nontriv ↦
      not_exists_lipschitz_retraction_subtype_skOmega1 hS_sep hS_nontriv⟩

/-- Non-vacuity witness for the universal quantifier over non-singleton closed separable subsets of
`SkOmega1`: the initial two-point anchor set `skSub 0 = {anchorA_sk, anchorB_sk}` is closed,
separable, and nontrivial. -/
theorem exists_nontrivial_closed_separable_skOmega1 :
    ∃ S : Set SkOmega1, IsClosed S ∧ TopologicalSpace.IsSeparable S ∧ S.Nontrivial :=
  ⟨skSub 0, isClosed_skSub bot_le,
    ((show (skSub 0).Countable by
      rw [skSub_zero]; exact (Set.countable_singleton _).insert _)).isSeparable,
    ⟨anchorA_sk, anchorA_sk_mem_skSub_zero, anchorB_sk, anchorB_sk_mem_skSub_zero,
      anchorA_sk_ne_anchorB_sk⟩⟩

end Papers.arxiv_2206_10279
