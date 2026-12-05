module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Mordechai Etkind, Nir Lev, "Functions
   tiling simultaneously with two arithmetic progressions", arXiv:2211.16058,
   https://arxiv.org/abs/2211.16058, DOI: https://doi.org/10.1112/plms.12570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16058.Tiling

import PaperLib.Dynamics.Ergodic.Coboundary

/-!
# Simultaneous Tiling by Functions of Bounded Support

Anosov's circle coboundary integral-vanishing lemma, level-proportionality necessity for
bounded-support simultaneous tiles, unboundedness of support for non-proportional level vectors,
and proportional-level compactly supported realizations for Etkind & Lev, *Functions tiling
simultaneously with two arithmetic progressions*.

As observed in the informal text, the circle-coboundary proof that bounded support forces `(p, q)`
to be proportional to `(β, α)` does not use rational independence of `α` and `β`; accordingly, the
theorems here are stated at their natural generality for all positive steps `0 < α` and `0 < β`.

## Main declarations

- Anosov's circle coboundary lemma:
  `Papers.arxiv_2211_16058.lemT5_2_of_aestronglyMeasurable`, `Papers.arxiv_2211_16058.lemT5_2`.
- Bounded-support level proportionality & unbounded-support contrapositive:
  `Papers.arxiv_2211_16058.SimultaneousTile.mul_eq_of_isBounded_support`,
  `Papers.arxiv_2211_16058.SimultaneousTile.isProportionalVec_of_isBounded_support`,
  `Papers.arxiv_2211_16058.thmS5_1`.
- Proportional-level bounded-support realization & characterization:
  `Papers.arxiv_2211_16058.exists_bounded_support_simultaneousTile_proportional`,
  `Papers.arxiv_2211_16058.exists_isBounded_support_simultaneousTile_iff`.

## Source correspondence

- : module overview
- : `Papers.arxiv_2211_16058.lemT5_2`,
  `Papers.arxiv_2211_16058.lemT5_2_of_aestronglyMeasurable`
- : `Papers.arxiv_2211_16058.thmS5_1`,
  `Papers.arxiv_2211_16058.SimultaneousTile.isProportionalVec_of_isBounded_support`,
  `Papers.arxiv_2211_16058.SimultaneousTile.mul_eq_of_isBounded_support`,
  `Papers.arxiv_2211_16058.exists_bounded_support_simultaneousTile_proportional`,
  `Papers.arxiv_2211_16058.exists_isBounded_support_simultaneousTile_iff`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2211_16058

section AnosovCoboundary

/-- Anosov's circle coboundary integral-vanishing lemma under `AEStronglyMeasurable`: if
`φ : AddCircle α → ℂ` is integrable and `ψ(x) - ψ(x + β) = φ(x)` almost everywhere on
`AddCircle α` for an a.e. strongly measurable transfer function `ψ`, then `∫ x, φ x = 0`. -/
theorem lemT5_2_of_aestronglyMeasurable {α : ℝ} [Fact (0 < α)] {φ ψ : AddCircle α → ℂ}
    (hφ : Integrable φ volume) (hψ : AEStronglyMeasurable ψ volume) (β : ℝ)
    (heq : ∀ᵐ x ∂volume, ψ x - ψ (x + (β : AddCircle α)) = φ x) :
    ∫ x : AddCircle α, φ x = 0 :=
  AddCircle.integral_eq_zero_of_ae_sub_add (β : AddCircle α) hφ hψ heq

/-- Anosov's circle coboundary integral-vanishing lemma: if `φ : AddCircle α → ℂ` is integrable
and `ψ(x) - ψ(x + β) = φ(x)` almost everywhere on `AddCircle α` for a measurable function
`ψ : AddCircle α → ℂ`, then `∫ x, φ x = 0`. -/
theorem lemT5_2 {α : ℝ} [Fact (0 < α)] {φ ψ : AddCircle α → ℂ}
    (hφ : Integrable φ volume) (hψ : Measurable ψ) (β : ℝ)
    (heq : ∀ᵐ x ∂volume, ψ x - ψ (x + (β : AddCircle α)) = φ x) :
    ∫ x : AddCircle α, φ x = 0 :=
  lemT5_2_of_aestronglyMeasurable hφ hψ.aestronglyMeasurable β heq

end AnosovCoboundary

section BoundedSupport

private lemma exists_shift_support_subset_Ico {f : ℝ → ℂ} {β : ℝ} (hβ : 0 < β)
    (hbdd : Bornology.IsBounded (Function.support f)) :
    ∃ (x₀ : ℝ) (n : ℕ), Function.support (fun x ↦ f (x - x₀)) ⊆ Ico 0 ((n : ℝ) * β) := by
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : ℝ)
  let R : ℝ := max r 0
  let n : ℕ := ⌊2 * R / β⌋₊ + 1
  have h2R_lt : 2 * R < (n : ℝ) * β := by
    have hdiv : 2 * R / β < (n : ℝ) := by
      simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * R / β)
    exact (div_lt_iff₀ hβ).mp hdiv
  refine ⟨R, n, fun x hx ↦ ?_⟩
  have hmem : x - R ∈ Metric.closedBall (0 : ℝ) r := hr hx
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hmem
  have hrR : r ≤ R := le_max_left r 0
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma sum_indicator_Ico_mul_eq {g : ℝ → ℂ} {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (hsupp : Function.support g ⊆ Ico 0 ((n : ℝ) * β)) :
    (∑ k ∈ Finset.range n, (Ico ((k : ℝ) * β) (((k : ℝ) + 1) * β)).indicator g) = g := by
  ext x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ Ico 0 ((n : ℝ) * β)
  · let k₀ : ℕ := ⌊x / β⌋₊
    have hk₀_le : (k₀ : ℝ) * β ≤ x :=
      (le_div_iff₀ hβ).mp (Nat.floor_le (div_nonneg hx.1 hβ.le))
    have hx_lt : x < ((k₀ : ℝ) + 1) * β :=
      (div_lt_iff₀ hβ).mp (Nat.lt_floor_add_one (x / β))
    have hk₀_lt_n : k₀ < n := by
      have hlt_r : (k₀ : ℝ) < (n : ℝ) :=
        lt_of_mul_lt_mul_right (hk₀_le.trans_lt hx.2) hβ.le
      exact_mod_cast hlt_r
    rw [Finset.sum_eq_single k₀]
    · exact indicator_of_mem (mem_Ico.mpr ⟨hk₀_le, hx_lt⟩) g
    · intro k _ hk_ne
      refine indicator_of_notMem (fun hk_mem ↦ ?_) g
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have h1 : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast Nat.add_one_le_of_lt hlt
        have h2 : ((k : ℝ) + 1) * β ≤ (k₀ : ℝ) * β := mul_le_mul_of_nonneg_right h1 hβ.le
        linarith [hk_mem.2]
      · have h1 : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast Nat.add_one_le_of_lt hgt
        have h2 : ((k₀ : ℝ) + 1) * β ≤ (k : ℝ) * β := mul_le_mul_of_nonneg_right h1 hβ.le
        linarith [hk_mem.1]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk₀_lt_n) hnot
  · have hg0 : g x = 0 := Function.notMem_support.mp fun hmem ↦ hx (hsupp hmem)
    rw [hg0]
    refine Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (fun hk_mem ↦ hx ?_) g
    have hk_le : (k : ℝ) + 1 ≤ n := by
      exact_mod_cast Nat.add_one_le_of_lt (Finset.mem_range.mp hk)
    have h1 : 0 ≤ (k : ℝ) * β := by positivity
    have h2 : ((k : ℝ) + 1) * β ≤ (n : ℝ) * β := mul_le_mul_of_nonneg_right hk_le hβ.le
    exact ⟨by linarith [hk_mem.1], by linarith [hk_mem.2]⟩

private lemma ae_sum_shifted_indicator_eq {g : ℝ → ℂ} {β : ℝ} (hβ : 0 < β) {n : ℕ} {q : ℂ}
    (hsupp : Function.support g ⊆ Ico 0 ((n : ℝ) * β)) (htile : TilesProgReal g β q) :
    (∑ k ∈ Finset.range n,
        fun x : ℝ ↦ (Ico ((k : ℝ) * β) (((k : ℝ) + 1) * β)).indicator g (x + (k : ℝ) * β))
      =ᵐ[volume] (Ico 0 β).indicator (fun _ ↦ q) := by
  filter_upwards [htile.ae_tsum_eq] with x hx_tsum
  rw [Finset.sum_apply]
  by_cases hx : x ∈ Ico 0 β
  · rw [indicator_of_mem hx]
    have hterm (k : ℕ) :
        (Ico ((k : ℝ) * β) (((k : ℝ) + 1) * β)).indicator g (x + (k : ℝ) * β) =
          g (x + (k : ℝ) * β) :=
      indicator_of_mem (mem_Ico.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) g
    simp_rw [hterm]
    rw [← hx_tsum, ← (Equiv.neg ℤ).tsum_eq]
    have htsum_eq :
        (∑' j : ℤ, g (x - (Equiv.neg ℤ j : ℝ) * β)) = ∑' j : ℤ, g (x + (j : ℝ) * β) :=
      tsum_congr fun j ↦ congrArg g
        (by simp only [Equiv.neg_apply, Int.cast_neg, neg_mul, sub_neg_eq_add])
    let s : Finset ℤ := (Finset.range n).image Nat.cast
    rw [htsum_eq, tsum_eq_sum (s := s)]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [Int.cast_natCast]
    · intro j hj
      by_contra hj_ne
      have hmem := hsupp hj_ne
      have hj_nonneg : 0 ≤ j := by
        by_contra hj_neg
        push Not at hj_neg
        have hle : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj_neg
        have hmul : (j : ℝ) * β ≤ -β := by nlinarith
        linarith [hmem.1, hx.2]
      have hj_lt : j < (n : ℤ) := by
        have hlt_r : (j : ℝ) < (n : ℝ) :=
          lt_of_mul_lt_mul_right (by linarith [hx.1, hmem.2] : (j : ℝ) * β < (n : ℝ) * β) hβ.le
        exact_mod_cast hlt_r
      apply hj
      rw [Finset.mem_image]
      refine ⟨j.toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg hj_nonneg⟩
      omega
  · rw [indicator_of_notMem hx]
    refine Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (fun hk_mem ↦ hx ?_) g
    exact ⟨by linarith [hk_mem.1], by linarith [hk_mem.2]⟩

private lemma coboundary_telescope_sum {α : ℝ} (ψ_part : ℕ → AddCircle α → ℂ)
    (b : AddCircle α) (n : ℕ) (θ : AddCircle α) :
    (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, ψ_part k (θ + j • b)) -
        (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, ψ_part k ((θ + b) + j • b)) =
      (∑ k ∈ Finset.range n, ψ_part k θ) - ∑ k ∈ Finset.range n, ψ_part k (θ + k • b) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  have hstep :
      (∑ j ∈ Finset.range k, (ψ_part k (θ + j • b) - ψ_part k ((θ + b) + j • b))) =
        ∑ j ∈ Finset.range k, (ψ_part k (θ + j • b) - ψ_part k (θ + (j + 1) • b)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_assoc, ← succ_nsmul']
  rw [hstep, Finset.sum_range_sub' (fun j ↦ ψ_part k (θ + j • b)) k, zero_nsmul, add_zero]

private lemma mul_eq_of_support_subset_Ico_mul {g : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} {p q : ℂ} (hg : Measurable g) (hsupp : Function.support g ⊆ Ico 0 ((n : ℝ) * β))
    (htile : SimultaneousTile g α β p q) :
    p * (α : ℂ) = q * (β : ℂ) := by
  have : Fact (0 < α) := ⟨hα⟩
  let g_part : ℕ → ℝ → ℂ := fun k ↦ (Ico ((k : ℝ) * β) (((k : ℝ) + 1) * β)).indicator g
  let ψ_part : ℕ → AddCircle α → ℂ := fun k ↦
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) (g_part k)
  have hg_supp_fin : volume (Function.support g) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (measure_mono hsupp)
  have hpart_supp_fin (k : ℕ) : volume (Function.support (g_part k)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.support_indicator_subset)
  have hψ_part_meas (k : ℕ) : AEStronglyMeasurable (ψ_part k) volume :=
    AddCircle.aestronglyMeasurable_automorphize_of_support_measure_ne_top (p := α)
      (hg.indicator measurableSet_Ico).aestronglyMeasurable (hpart_supp_fin k)
  have hsum_α :
      ∀ᵐ θ : AddCircle α, (∑ k ∈ Finset.range n, ψ_part k θ) = p := by
    have hauto_g :
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) g =ᵐ[volume]
          Function.const (AddCircle α) p :=
      (tilesProgReal_iff_automorphize_of_support_measure_ne_top hg_supp_fin).mp htile.left
    have hsum_eq : (∑ k ∈ Finset.range n, g_part k) = g := sum_indicator_Ico_mul_eq hβ hsupp
    have hauto_sum :
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α)
            (∑ k ∈ Finset.range n, g_part k) =ᵐ[volume]
          ∑ k ∈ Finset.range n, ψ_part k :=
      AddCircle.ae_automorphize_finset_sum_of_support_measure_ne_top (p := α) (Finset.range n)
        fun k _ ↦ hpart_supp_fin k
    rw [hsum_eq] at hauto_sum
    filter_upwards [hauto_sum.symm.trans hauto_g] with θ hθ
    simpa only [Finset.sum_apply, Function.const_apply] using hθ
  let b : AddCircle α := (β : AddCircle α)
  let ind_q : ℝ → ℂ := (Ico 0 β).indicator (fun _ ↦ q)
  have hsum_β :
      ∀ᵐ θ : AddCircle α,
        (∑ k ∈ Finset.range n, ψ_part k (θ + k • b)) =
          QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) ind_q θ := by
    let h_shift : ℕ → ℝ → ℂ := fun k x ↦ g_part k (x + (k : ℝ) * β)
    have hshift_supp_fin (k : ℕ) : volume (Function.support (h_shift k)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top : volume (Ico 0 β) ≠ ⊤)
        (measure_mono fun x hx ↦ ?_)
      have hmem : x + (k : ℝ) * β ∈ Ico ((k : ℝ) * β) (((k : ℝ) + 1) * β) :=
        Set.support_indicator_subset hx
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hae_real : (∑ k ∈ Finset.range n, h_shift k) =ᵐ[volume] ind_q :=
      ae_sum_shifted_indicator_eq hβ hsupp htile.right
    have hauto_eq := AddCircle.automorphize_ae_eq_of_ae_eq (p := α) hae_real
    have hauto_sum :=
      AddCircle.ae_automorphize_finset_sum_of_support_measure_ne_top (p := α) (Finset.range n)
        (f := h_shift) fun k _ ↦ hshift_supp_fin k
    have hcoe_mul (k : ℕ) : (((k : ℝ) * β : ℝ) : AddCircle α) = k • b := by
      rw [← nsmul_eq_mul]
      exact map_nsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples α)) k β
    filter_upwards [hauto_sum.symm.trans hauto_eq] with θ hθ
    rw [← hθ, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa only [h_shift, ψ_part, hcoe_mul k] using
      (QuotientAddGroup.automorphize_comp_add_right (g_part k) ((k : ℝ) * β) θ).symm
  let ψ : AddCircle α → ℂ := fun θ ↦
    ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, ψ_part k (θ + j • b)
  let φ : AddCircle α → ℂ := fun θ ↦
    p - QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) ind_q θ
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (hψ_part_meas k).comp_quasiMeasurePreserving
          (measurePreserving_add_right volume (j • b)).quasiMeasurePreserving
  have hIco_ne_top : volume (Ico 0 β) ≠ ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hint_ind : Integrable ind_q volume :=
    (integrableOn_const hIco_ne_top).integrable_indicator measurableSet_Ico
  have hint_auto :
      Integrable (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) ind_q) volume :=
    AddCircle.integrable_automorphize (p := α) hint_ind
  have hint_φ : Integrable φ volume := (integrable_const p).sub hint_auto
  have hcob_ae : ∀ᵐ θ : AddCircle α, ψ θ - ψ (θ + b) = φ θ := by
    filter_upwards [hsum_α, hsum_β] with θ hθα hθβ
    dsimp only [ψ, φ]
    rw [coboundary_telescope_sum ψ_part b n θ, hθα, hθβ]
  have hint_zero : ∫ θ : AddCircle α, φ θ = 0 :=
    lemT5_2_of_aestronglyMeasurable hint_φ hψ_meas β hcob_ae
  have hint_eval : ∫ θ : AddCircle α, φ θ = p * (α : ℂ) - q * (β : ℂ) := by
    dsimp only [φ]
    rw [integral_sub (integrable_const p) hint_auto]
    have hconst : (∫ _ : AddCircle α, p) = p * (α : ℂ) := by
      rw [integral_const, measureReal_def, AddCircle.measure_univ,
        ENNReal.toReal_ofReal hα.le, Complex.real_smul, mul_comm]
    have hind_int :
        (∫ θ : AddCircle α,
            QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) ind_q θ) =
          q * (β : ℂ) := by
      rw [AddCircle.integral_automorphize_indicator_Ico (p := α) hβ.le q, sub_zero,
        Complex.real_smul, mul_comm]
    rw [hconst, hind_int]
  exact sub_eq_zero.mp (hint_eval.symm.trans hint_zero)

/-- Cross-product level identity for bounded-support simultaneous tiles: if `0 < α`, `0 < β`, and
a measurable function `f : ℝ → ℂ` with bounded support tiles `ℝ` simultaneously along `αℤ` at
level `p` and `βℤ` at level `q`, then `p * α = q * β` (without requiring rational independence of
`α` and `β`). -/
theorem SimultaneousTile.mul_eq_of_isBounded_support {f : ℝ → ℂ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {p q : ℂ} (hf : Measurable f)
    (hbdd : Bornology.IsBounded (Function.support f))
    (htile : SimultaneousTile f α β p q) :
    p * (α : ℂ) = q * (β : ℂ) := by
  obtain ⟨x₀, n, hsupp⟩ := exists_shift_support_subset_Ico hβ hbdd
  exact mul_eq_of_support_subset_Ico_mul hα hβ
    (hf.comp (measurable_id.sub measurable_const)) hsupp (htile.comp_sub_right x₀)

/-- Direct level-proportionality form of the bounded-support theorem: if `0 < α`, `0 < β`, and a
measurable function `f : ℝ → ℂ` with bounded support satisfies `SimultaneousTile f α β p q`, then
the level vector `(p, q)` is proportional to `(β, α)`. This holds for all positive steps `α, β > 0`
without assuming rational independence. -/
theorem SimultaneousTile.isProportionalVec_of_isBounded_support {f : ℝ → ℂ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {p q : ℂ} (hf : Measurable f)
    (hbdd : Bornology.IsBounded (Function.support f))
    (htile : SimultaneousTile f α β p q) :
    IsProportionalVec (p, q) ((β : ℂ), (α : ℂ)) :=
  (isProportionalVec_real_pair_iff hα.ne').mpr
    (htile.mul_eq_of_isBounded_support hα hβ hf hbdd)

/-- Unboundedness of support for non-proportional simultaneous tiling levels: if `0 < α`, `0 < β`,
`f : ℝ → ℂ` is measurable, `SimultaneousTile f α β p q`, and `(p, q)` is not proportional to
`(β, α)`, then `Function.support f` is unbounded. Stated at its natural generality without
requiring rational independence of `α` and `β`. -/
theorem thmS5_1 {f : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p q : ℂ}
    (hf : Measurable f) (htile : SimultaneousTile f α β p q)
    (hprop : ¬ IsProportionalVec (p, q) ((β : ℂ), (α : ℂ))) :
    ¬ Bornology.IsBounded (Function.support f) :=
  fun hbdd ↦ hprop (htile.isProportionalVec_of_isBounded_support hα hβ hf hbdd)

end BoundedSupport

section ProportionalWitness

/-- Proportional-level converse witness: whenever `0 < α`, `0 < β`, and `(p, q)` is proportional
to `(β, α)`, there exists a continuous compactly supported (and hence bounded-support) function
`f : ℝ → ℂ` satisfying `SimultaneousTile f α β p q`, realized explicitly by scaling
`boxConv α β`. -/
theorem exists_bounded_support_simultaneousTile_proportional {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {p q : ℂ}
    (hprop : IsProportionalVec (p, q) ((β : ℂ), (α : ℂ))) :
    ∃ f : ℝ → ℂ, Continuous f ∧ HasCompactSupport f ∧
      Bornology.IsBounded (Function.support f) ∧ SimultaneousTile f α β p q := by
  obtain ⟨c, hc⟩ := isProportionalVec_iff.mp hprop
  have hp : p = c * (β : ℂ) := congrArg Prod.fst hc
  have hq : q = c * (α : ℂ) := congrArg Prod.snd hc
  obtain ⟨hcont, hcs, -, -, -, htile⟩ := simultaneousTile_boxConv hα hβ
  let f : ℝ → ℂ := c • boxConv α β
  have hf_cont : Continuous f := continuous_const.smul hcont
  have hf_cs : HasCompactSupport f := hcs.smul_left
  have hf_bdd : Bornology.IsBounded (Function.support f) :=
    hf_cs.isCompact.isBounded.subset (subset_tsupport f)
  have hf_tile : SimultaneousTile f α β p q := by
    rw [hp, hq]
    exact htile.smul c
  exact ⟨f, hf_cont, hf_cs, hf_bdd, hf_tile⟩

/-- Complete characterization of bounded-support simultaneous tiling levels: for any `0 < α`,
`0 < β`, and `p, q : ℂ`, there exists a measurable function `f : ℝ → ℂ` with bounded support
satisfying `SimultaneousTile f α β p q` if and only if `(p, q)` is proportional to `(β, α)`. -/
theorem exists_isBounded_support_simultaneousTile_iff {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {p q : ℂ} :
    (∃ f : ℝ → ℂ, Measurable f ∧ Bornology.IsBounded (Function.support f) ∧
        SimultaneousTile f α β p q) ↔
      IsProportionalVec (p, q) ((β : ℂ), (α : ℂ)) := by
  refine ⟨?_, fun hprop ↦ ?_⟩
  · rintro ⟨f, hf, hbdd, htile⟩
    exact htile.isProportionalVec_of_isBounded_support hα hβ hf hbdd
  · obtain ⟨f, hf_cont, -, hbdd, htile⟩ :=
      exists_bounded_support_simultaneousTile_proportional hα hβ hprop
    exact ⟨f, hf_cont.measurable, hbdd, htile⟩

end ProportionalWitness

end Papers.arxiv_2211_16058
end
