module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Aloisio, S. L. Carvalho, C. R. de
   Oliveira, E. Souza, "On spectral measures and convergence rates in von Neumann's Ergodic
   Theorem", arXiv:2209.05290, https://arxiv.org/abs/2209.05290, DOI:
   https://doi.org/10.1007/s00605-023-01928-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05290.PointwiseExponents
public import Papers.arxiv_2209_05290.TypicalRates

/-!
# Pointwise Scaling Exponents of Typical Irregular Observables

For any unitary operator `U` on a complex Hilbert space `H` and any vector
`ψ ∈ ergodicIrregularSet U hU`, this module proves that the deflated spectral measure
`(U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)` satisfies
`0 = lowerPointwiseExpAtOne ... < 2 ≤ upperPointwiseExpAtOne ...`. It also establishes the
un-squared slow-fluctuation `G_δ` and density companion for `K ^ ε * ‖ergodicAvgOp U K ψ - ψ*‖`,
and specializes the generic pointwise-exponent gap to Koopman operators on probability spaces and
unconditionally to the bilateral `(1 / 2, 1 / 2)` Bernoulli shift, all proved under standard Lean
axioms.

## Main declarations

- Un-squared slow-fluctuation set `G^+(ε)` and topological genericity:
  `unsquaredUpperFluctSet`, `unsquaredUpperFluctSet_def`, `mem_unsquaredUpperFluctSet_iff`,
  `unsquaredUpperFluctSet_eq_upperFluctSet`, `isGδ_unsquaredUpperFluctSet`,
  `dense_unsquaredUpperFluctSet`.
- Pointwise scaling exponent gap on `ergodicIrregularSet`:
  `lowerPointwiseExpAtOne_eq_zero_of_mem_ergodicIrregularSet`,
  `two_le_upperPointwiseExpAtOne_of_mem_ergodicIrregularSet`,
  `pointwiseExpAtOne_of_mem_ergodicIrregularSet`,
  `lowerPointwiseExpAtOne_lt_upperPointwiseExpAtOne_of_mem_ergodicIrregularSet`,
  `isGδ_and_dense_ergodicIrregularSet_and_pointwiseExpAtOne`.
- Koopman and bilateral Bernoulli shift specializations:
  `pointwiseExpAtOne_koopmanUnitary_of_mem_ergodicIrregularSet`,
  `isGδ_and_dense_koopmanUnitary_pointwiseExpAtOne`,
  `isGδ_and_dense_bilateralBernoulliShift_pointwiseExpAtOne`,
  `exists_bilateralBernoulliShift_pointwiseExpAtOne`.

## Source correspondence

Corresponds to M. Aloisio, S. L. de Carvalho, C. R. de Oliveira, and E. Souza, *On spectral
measures and convergence rates in von Neumann's Ergodic Theorem*
(`sn-article.tex`, `arXiv:2209.05290`):
- Section 3.2 Claim un-squared `G^+(ε)` companion (lines 501, 511):
  `unsquaredUpperFluctSet`, `unsquaredUpperFluctSet_eq_upperFluctSet`,
  `isGδ_unsquaredUpperFluctSet`, `dense_unsquaredUpperFluctSet`.
- Corollary 1 (`\label{corollaymain}`, lines 242–244 and 578–599):
  `lowerPointwiseExpAtOne_eq_zero_of_mem_ergodicIrregularSet`,
  `two_le_upperPointwiseExpAtOne_of_mem_ergodicIrregularSet`,
  `pointwiseExpAtOne_of_mem_ergodicIrregularSet`,
  `lowerPointwiseExpAtOne_lt_upperPointwiseExpAtOne_of_mem_ergodicIrregularSet`,
  `isGδ_and_dense_ergodicIrregularSet_and_pointwiseExpAtOne`.
- Section 2, Remark 6(ii) (lines 299–301):
  `pointwiseExpAtOne_koopmanUnitary_of_mem_ergodicIrregularSet`,
  `isGδ_and_dense_koopmanUnitary_pointwiseExpAtOne`,
  `isGδ_and_dense_bilateralBernoulliShift_pointwiseExpAtOne`,
  `exists_bilateralBernoulliShift_pointwiseExpAtOne`.

## Formalization Notes

In the proof of `\label{corollaymain}` (`sn-article.tex`, line 590), the deduction of
`2 ≤ d^+_{μ_{ψ - ψ^*}^U}(1)` cites `\eqref{eq0010}` of Theorem 3, whereas only the unconditional
upper bound `\eqref{eq0b}` (`limsup_log_ergodicAvgOp_le_upperPointwiseExpAtOne`) is needed; hence
`\label{corollaymain}` and Remark 6(ii) hold unconditionally as stated. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_05290

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal Real ContinuousLinearMap

/-! ### Un-squared slow-fluctuation companion `G^+(ε)` -/

private lemma limsup_ereal_eq_top_iff_forall_gt (u : ℕ → ℝ) :
    Filter.limsup (fun K : ℕ ↦ ((u K : ℝ) : EReal)) atTop = ⊤ ↔
      ∀ m l : ℕ, ∃ K ≥ max l 1, (m : ℝ) < u K := by
  refine ⟨fun h m l ↦ ?_, fun h ↦ eq_top_iff.2 ?_⟩
  · have hfreq : ∃ᶠ K : ℕ in atTop, ((m : ℝ) : EReal) < (u K : EReal) :=
      Filter.frequently_lt_of_lt_limsup (h := h ▸ EReal.coe_lt_top (m : ℝ))
    obtain ⟨K, hK, hlt⟩ := Filter.frequently_atTop.1 hfreq (max l 1)
    exact ⟨K, hK, EReal.coe_lt_coe_iff.1 hlt⟩
  · rw [Filter.le_limsup_iff]
    intro y hy
    rcases eq_or_ne y ⊥ with rfl | hy_bot
    · exact Filter.Eventually.frequently (Eventually.of_forall fun K ↦ EReal.bot_lt_coe (u K))
    · lift y to ℝ using ⟨hy.ne, hy_bot⟩
      obtain ⟨m, hm⟩ := exists_nat_ge y
      refine Filter.frequently_atTop.2 fun l ↦ ?_
      obtain ⟨K, hK, hlt⟩ := h m l
      exact ⟨K, (le_max_left l 1).trans hK, EReal.coe_lt_coe_iff.2 (hm.trans_lt hlt)⟩

section GeneralUnitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Un-squared slow-fluctuation set `G^+(ε)` of vectors `ψ : H` satisfying
`limsup_{K → ∞} K ^ ε * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ = ⊤`. -/
def unsquaredUpperFluctSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ε : ℝ) : Set H :=
  {ψ : H | Filter.limsup (fun K : ℕ ↦
    (((K : ℝ) ^ ε * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ : ℝ) : EReal)) atTop = ⊤}

/-- Definitional characterization of `unsquaredUpperFluctSet`. -/
theorem unsquaredUpperFluctSet_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ε : ℝ) :
    unsquaredUpperFluctSet U hU ε = {ψ : H | Filter.limsup (fun K : ℕ ↦
      (((K : ℝ) ^ ε * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ : ℝ) : EReal)) atTop = ⊤} :=
  (rfl)

/-- Membership characterization for `unsquaredUpperFluctSet U hU ε`. -/
@[simp, grind =] theorem mem_unsquaredUpperFluctSet_iff (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ε : ℝ) (ψ : H) :
    ψ ∈ unsquaredUpperFluctSet U hU ε ↔ Filter.limsup (fun K : ℕ ↦
      (((K : ℝ) ^ ε * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ : ℝ) : EReal)) atTop = ⊤ :=
  Iff.rfl

/-- Exact equality between the un-squared slow-fluctuation set at exponent `ε` and `upperFluctSet`
at exponent `2 * ε`. -/
theorem unsquaredUpperFluctSet_eq_upperFluctSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ε : ℝ) : unsquaredUpperFluctSet U hU ε = upperFluctSet U hU (2 * ε) := by
  ext ψ
  rw [mem_unsquaredUpperFluctSet_iff, mem_upperFluctSet_iff, limsup_ereal_eq_top_iff_forall_gt,
    limsup_ereal_eq_top_iff_forall_gt]
  have hsq_eq (K : ℕ) :
      ((K : ℝ) ^ ε * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖) ^ 2 =
        (K : ℝ) ^ (2 * ε) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ ε) 2, ← Real.rpow_mul (Nat.cast_nonneg K)]
    ring_nf
  refine ⟨fun h m l ↦ ?_, fun h m l ↦ ?_⟩
  · obtain ⟨K, hK, hlt⟩ := h (m + 1) l
    refine ⟨K, hK, ?_⟩
    rw [← hsq_eq K]
    push_cast at hlt
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · obtain ⟨K, hK, hlt⟩ := h (m ^ 2) l
    refine ⟨K, hK, ?_⟩
    rw [← hsq_eq K] at hlt
    push_cast at hlt
    have hnn : 0 ≤ (K : ℝ) ^ ε * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- For every unitary operator `U` and every `ε : ℝ`, `unsquaredUpperFluctSet U hU ε` is a `G_δ`
subset of `H`. -/
theorem isGδ_unsquaredUpperFluctSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ε : ℝ) :
    IsGδ (unsquaredUpperFluctSet U hU ε) := by
  rw [unsquaredUpperFluctSet_eq_upperFluctSet]
  exact isGδ_upperFluctSet U hU (2 * ε)

/-- When `1` is an accumulation point of `spectrum ℂ U` and `reducedUnitary U hU` decays to `0` in
the weak operator topology, `unsquaredUpperFluctSet U hU ε` is dense in `H` for every `0 < ε`. -/
theorem dense_unsquaredUpperFluctSet (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (hacc : AccPt (1 : ℂ) (𝓟 (spectrum ℂ U)))
    (hwot : ∀ ψ φ : H, Tendsto (fun j : ℕ ↦ ⟪((reducedUnitary U hU) ^ j) ψ, φ⟫_ℂ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Dense (unsquaredUpperFluctSet U hU ε) := by
  rw [unsquaredUpperFluctSet_eq_upperFluctSet]
  exact dense_upperFluctSet U hU hacc hwot (by positivity)

/-! ### Pointwise scaling exponents on `ergodicIrregularSet` -/

/-- For any unitary operator `U` and any irregular vector `ψ ∈ ergodicIrregularSet U hU`, the
lower pointwise scaling exponent of `(U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)` at
`1` vanishes. -/
theorem lowerPointwiseExpAtOne_eq_zero_of_mem_ergodicIrregularSet (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {ψ : H} (hψ : ψ ∈ ergodicIrregularSet U hU) :
    lowerPointwiseExpAtOne
      ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) = 0 := by
  let μ := (U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)
  change lowerPointwiseExpAtOne μ = 0
  refine le_antisymm ?_ lowerPointwiseExpAtOne_nonneg
  by_contra! hpos
  have hex : ∃ α : ℝ, 0 < α ∧ α < 2 ∧ (α : EReal) < lowerPointwiseExpAtOne μ := by
    rcases eq_or_ne (lowerPointwiseExpAtOne μ) ⊤ with htop | htop
    · exact ⟨1, zero_lt_one, one_lt_two, htop ▸ EReal.coe_lt_top 1⟩
    · lift (lowerPointwiseExpAtOne μ) to ℝ using
        ⟨htop, ne_of_gt ((EReal.bot_lt_coe 0).trans hpos)⟩ with d hd
      have hd₀ : 0 < d := EReal.coe_pos.1 hpos
      exact ⟨min (d / 2) 1, lt_min (half_pos hd₀) zero_lt_one,
        (min_le_right _ _).trans_lt one_lt_two,
        EReal.coe_lt_coe_iff.2 ((min_le_left _ _).trans_lt (half_lt_self hd₀))⟩
  obtain ⟨α, hα₀, hα₂, hα_lt⟩ := hex
  obtain ⟨C', _, hC'⟩ := exists_norm_sq_ergodicAvgOp_le_rpow_of_measure_halfOpenArc_le U hU ψ hα₂
    (exists_measure_halfOpenArc_le_rpow_of_lt_lowerPointwiseExpAtOne hα₀.le hα_lt)
  have hlim0 : Tendsto (fun K : ℕ ↦ ((C' / (K : ℝ) ^ (α / 2) : ℝ) : EReal)) atTop (𝓝 0) :=
    EReal.tendsto_coe.2 (tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (half_pos hα₀)).comp tendsto_natCast_atTop_atTop))
  have hsup_le : Filter.limsup (fun K : ℕ ↦
      (((K : ℝ) ^ (α / 2) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
      atTop ≤ 0 := by
    rw [← hlim0.limsup_eq]
    refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
    have hmul := mul_le_mul_of_nonneg_left (hC' K hK) (by positivity : 0 ≤ (K : ℝ) ^ (α / 2))
    have halg : (K : ℝ) ^ (α / 2) * (C' / (K : ℝ) ^ α) = C' / (K : ℝ) ^ (α / 2) := by
      have hpow : (K : ℝ) ^ α = (K : ℝ) ^ (α / 2) * (K : ℝ) ^ (α / 2) := by
        rw [← Real.rpow_add hK_pos, add_halves]
      rw [hpow]
      field_simp [(Real.rpow_pos_of_pos hK_pos (α / 2)).ne']
    exact EReal.coe_le_coe_iff.2 (hmul.trans_eq halg)
  rw [((mem_ergodicIrregularSet_iff U hU ψ).1 hψ (α / 2) (half_pos hα₀)).1] at hsup_le
  exact absurd hsup_le (by simp)

/-- For any unitary operator `U` and any irregular vector `ψ ∈ ergodicIrregularSet U hU`, the
upper pointwise scaling exponent of `(U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)` at
`1` is at least `2`. -/
theorem two_le_upperPointwiseExpAtOne_of_mem_ergodicIrregularSet (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {ψ : H} (hψ : ψ ∈ ergodicIrregularSet U hU) :
    (2 : EReal) ≤
      upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) := by
  let μ := (U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)
  change (2 : EReal) ≤ upperPointwiseExpAtOne μ
  by_contra! hlt
  have hlt_top :
      upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) < ⊤ :=
    hlt.trans (EReal.coe_lt_top 2)
  lift (upperPointwiseExpAtOne μ) to ℝ using
    ⟨hlt_top.ne, ne_of_gt ((EReal.bot_lt_coe 0).trans_le upperPointwiseExpAtOne_nonneg)⟩ with d hd
  have hd2 : d < 2 := EReal.coe_lt_coe_iff.1 hlt
  let δ : ℝ := 2 - d
  have hδ : 0 < δ := sub_pos.2 hd2
  have hsup_lt : Filter.limsup (fun K : ℕ ↦
      ((Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) /
        (-Real.log (K : ℝ))) : EReal)) atTop < ((d + δ / 3 : ℝ) : EReal) := by
    refine (limsup_log_ergodicAvgOp_le_upperPointwiseExpAtOne U hU ψ).trans_lt ?_
    change upperPointwiseExpAtOne μ < ((d + δ / 3 : ℝ) : EReal)
    rw [← hd]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hev_lb : ∀ᶠ K : ℕ in atTop,
      (K : ℝ) ^ (δ / 3) ≤
        (K : ℝ) ^ (2 - δ / 3) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 := by
    filter_upwards [eventually_ge_atTop 2, Filter.eventually_lt_of_limsup_lt hsup_lt] with K hK hq
    have hK1 : 1 ≤ K := le_trans (by decide : 1 ≤ 2) hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
    have hlogK_pos : 0 < Real.log (K : ℝ) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.2 hK))
    have hpos := norm_ergodicAvgOp_sub_invariantProj_pos_of_upperPointwiseExpAtOne_lt_top
      U hU hlt_top hK1
    have hsq_pos : 0 < ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 := by positivity
    have hlog_lt : Real.log ((K : ℝ) ^ (-d - δ / 3)) <
        Real.log (‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2) := by
      rw [Real.log_rpow hK_pos]
      linarith [(div_lt_iff_of_neg (neg_lt_zero.2 hlogK_pos)).1 (EReal.coe_lt_coe_iff.1 hq)]
    have hpow_le := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hK_pos _) hsq_pos).1 hlog_lt |>.le
    calc
      (K : ℝ) ^ (δ / 3) = (K : ℝ) ^ (2 - δ / 3) * (K : ℝ) ^ (-d - δ / 3) := by
        rw [← Real.rpow_add hK_pos]; congr 1; dsimp only [δ]; ring
      _ ≤ (K : ℝ) ^ (2 - δ / 3) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hlim_top : Filter.liminf (fun K : ℕ ↦ (((K : ℝ) ^ (δ / 3) : ℝ) : EReal)) atTop = ⊤ :=
    (EReal.tendsto_coe_nhds_top_iff.2 ((tendsto_rpow_atTop (by positivity : 0 < δ / 3)).comp
      tendsto_natCast_atTop_atTop)).liminf_eq
  have hinf_top : (⊤ : EReal) ≤ Filter.liminf (fun K : ℕ ↦
      (((K : ℝ) ^ (2 - δ / 3) * ‖ergodicAvgOp U K ψ - invariantProj U hU ψ‖ ^ 2 : ℝ) : EReal))
      atTop :=
    hlim_top ▸ Filter.liminf_le_liminf (hev_lb.mono fun _ h ↦ EReal.coe_le_coe_iff.2 h)
  rw [((mem_ergodicIrregularSet_iff U hU ψ).1 hψ (δ / 3) (by positivity)).2] at hinf_top
  exact absurd hinf_top (by simp)

/-- Combined pointwise scaling exponent inequalities on `ergodicIrregularSet`: for every
`ψ ∈ ergodicIrregularSet U hU`, `0 = d^-_{μ_{ψ - ψ*}}(1) < 2 ≤ d^+_{μ_{ψ - ψ*}}(1)`. -/
theorem pointwiseExpAtOne_of_mem_ergodicIrregularSet (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {ψ : H} (hψ : ψ ∈ ergodicIrregularSet U hU) :
    0 = lowerPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) ∧
      (0 : EReal) < 2 ∧
      (2 : EReal) ≤
        upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) :=
  ⟨(lowerPointwiseExpAtOne_eq_zero_of_mem_ergodicIrregularSet U hU hψ).symm,
    EReal.coe_lt_coe_iff.2 zero_lt_two,
    two_le_upperPointwiseExpAtOne_of_mem_ergodicIrregularSet U hU hψ⟩

/-- Strict gap between the lower and upper pointwise scaling exponents at `1` for every
`ψ ∈ ergodicIrregularSet U hU`. -/
theorem lowerPointwiseExpAtOne_lt_upperPointwiseExpAtOne_of_mem_ergodicIrregularSet
    (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) {ψ : H} (hψ : ψ ∈ ergodicIrregularSet U hU) :
    lowerPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) <
      upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) := by
  obtain ⟨h0, h02, h2⟩ := pointwiseExpAtOne_of_mem_ergodicIrregularSet U hU hψ
  exact h0 ▸ h02.trans_le h2

/-- Under accumulation of `spectrum ℂ U` at `1` and weak-operator decay of `reducedUnitary U hU`,
`ergodicIrregularSet U hU` is a dense `G_δ` subset of `H` on which every vector has lower
pointwise exponent `0` and upper pointwise exponent at least `2`. -/
theorem isGδ_and_dense_ergodicIrregularSet_and_pointwiseExpAtOne (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H))
    (hacc : AccPt (1 : ℂ) (𝓟 (spectrum ℂ U)))
    (hwot : ∀ ψ φ : H, Tendsto (fun j : ℕ ↦ ⟪((reducedUnitary U hU) ^ j) ψ, φ⟫_ℂ) atTop (𝓝 0)) :
    IsGδ (ergodicIrregularSet U hU) ∧ Dense (ergodicIrregularSet U hU) ∧
      ∀ ψ ∈ ergodicIrregularSet U hU,
        0 = lowerPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) ∧
        (2 : EReal) ≤
          upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) := by
  obtain ⟨hG, hD⟩ := isGδ_and_dense_ergodicIrregularSet U hU hacc hwot
  exact ⟨hG, hD, fun ψ hψ ↦
    ⟨(lowerPointwiseExpAtOne_eq_zero_of_mem_ergodicIrregularSet U hU hψ).symm,
      two_le_upperPointwiseExpAtOne_of_mem_ergodicIrregularSet U hU hψ⟩⟩

end GeneralUnitary

/-! ### Koopman and bilateral Bernoulli shift specializations -/

/-- Pointwise scaling exponent gap `d^- = 0` and `2 ≤ d^+` at `1` for every irregular `L²`
observable of a measure-preserving equivalence `T : X ≃ᵐ X`. -/
theorem pointwiseExpAtOne_koopmanUnitary_of_mem_ergodicIrregularSet {X : Type*}
    [MeasurableSpace X] {m : Measure X} (T : X ≃ᵐ X) (hT : MeasurePreserving T m m)
    {ψ : Lp ℂ 2 m}
    (hψ : ψ ∈ ergodicIrregularSet (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT)) :
    lowerPointwiseExpAtOne
        (((koopmanUnitary T hT).circleSpectralPVM (koopmanUnitary_mem_unitary T hT)).diag
          (ψ - invariantProj (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT) ψ)) = 0 ∧
      (2 : EReal) ≤ upperPointwiseExpAtOne
        (((koopmanUnitary T hT).circleSpectralPVM (koopmanUnitary_mem_unitary T hT)).diag
          (ψ - invariantProj (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT) ψ)) :=
  ⟨lowerPointwiseExpAtOne_eq_zero_of_mem_ergodicIrregularSet
      (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT) hψ,
    two_le_upperPointwiseExpAtOne_of_mem_ergodicIrregularSet
      (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT) hψ⟩

/-- For any measure-preserving measurable equivalence `T : X ≃ᵐ X` on a probability space `(X, m)`
with purely absolutely continuous Koopman spectrum on zero-mean `L²` observables and `1` an
accumulation point of `spectrum ℂ (koopmanUnitary T hT)`, a dense `G_δ` set of observables
`ψ : Lp ℂ 2 m` satisfies `d^-_{μ_{ψ - ψ*}^T}(1) = 0` and `2 ≤ d^+_{μ_{ψ - ψ*}^T}(1)`. -/
theorem isGδ_and_dense_koopmanUnitary_pointwiseExpAtOne {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] (T : X ≃ᵐ X) (hT : MeasurePreserving T m m)
    (hac : HasPurelyACKoopmanOnZeroMean T hT)
    (hacc : AccPt (1 : ℂ) (𝓟 (spectrum ℂ (koopmanUnitary T hT)))) :
    IsGδ (ergodicIrregularSet (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT)) ∧
      Dense (ergodicIrregularSet (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT)) ∧
      ∀ ψ ∈ ergodicIrregularSet (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT),
        lowerPointwiseExpAtOne
          (((koopmanUnitary T hT).circleSpectralPVM (koopmanUnitary_mem_unitary T hT)).diag
            (ψ - invariantProj (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT) ψ)) = 0 ∧
        (2 : EReal) ≤ upperPointwiseExpAtOne
          (((koopmanUnitary T hT).circleSpectralPVM (koopmanUnitary_mem_unitary T hT)).diag
            (ψ - invariantProj (koopmanUnitary T hT) (koopmanUnitary_mem_unitary T hT) ψ)) := by
  obtain ⟨hG, hD⟩ := isGδ_and_dense_ergodicIrregularSet_koopmanUnitary T hT hac hacc
  exact ⟨hG, hD, fun _ hψ ↦ pointwiseExpAtOne_koopmanUnitary_of_mem_ergodicIrregularSet T hT hψ⟩

/-- Unconditional dense `G_δ` pointwise-exponent gap `d^- = 0` and `2 ≤ d^+` for `L²` observables
of the bilateral `(1 / 2, 1 / 2)` Bernoulli shift. -/
theorem isGδ_and_dense_bilateralBernoulliShift_pointwiseExpAtOne :
    let U := koopmanUnitary bilateralBernoulliShift measurePreserving_bilateralBernoulliShift
    let hU := koopmanUnitary_mem_unitary bilateralBernoulliShift
      measurePreserving_bilateralBernoulliShift
    IsGδ (ergodicIrregularSet U hU) ∧ Dense (ergodicIrregularSet U hU) ∧
      ∀ ψ ∈ ergodicIrregularSet U hU,
        lowerPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) = 0 ∧
        (2 : EReal) ≤
          upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) :=
  isGδ_and_dense_koopmanUnitary_pointwiseExpAtOne bilateralBernoulliShift
    measurePreserving_bilateralBernoulliShift
    hasPurelyACKoopmanOnZeroMean_bilateralBernoulliShift
    accPt_one_spectrum_koopmanUnitary_bilateralBernoulliShift

/-- Unconditional existence of an `L²` observable of the bilateral `(1 / 2, 1 / 2)` Bernoulli
shift whose deflated spectral measure has `lowerPointwiseExpAtOne = 0` and
`2 ≤ upperPointwiseExpAtOne`. -/
theorem exists_bilateralBernoulliShift_pointwiseExpAtOne :
    let U := koopmanUnitary bilateralBernoulliShift measurePreserving_bilateralBernoulliShift
    let hU := koopmanUnitary_mem_unitary bilateralBernoulliShift
      measurePreserving_bilateralBernoulliShift
    ∃ ψ : Lp ℂ 2 bilateralBernoulliMeasure,
      ψ ∈ ergodicIrregularSet U hU ∧
      lowerPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) = 0 ∧
      (2 : EReal) ≤
        upperPointwiseExpAtOne ((U.circleSpectralPVM hU).diag (ψ - invariantProj U hU ψ)) := by
  obtain ⟨_, hD, hexp⟩ := isGδ_and_dense_bilateralBernoulliShift_pointwiseExpAtOne
  obtain ⟨ψ, hψ⟩ := hD.nonempty
  exact ⟨ψ, hψ, hexp ψ hψ⟩

end Papers.arxiv_2209_05290
