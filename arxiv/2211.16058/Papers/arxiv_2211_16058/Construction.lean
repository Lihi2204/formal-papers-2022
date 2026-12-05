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

public import PaperLib.LinearAlgebra.Matrix.DoublyStochasticExistence
public import Papers.arxiv_2211_16058.ElementaryLifting

/-!
# Small-Support Simultaneous Tilings for Incommensurable Progressions

Constructions of measurable functions simultaneously tiling `ℝ` along two incommensurable
arithmetic progressions `αℤ` and `βℤ` with arbitrarily small or sharp support measure,
corresponding to Section 4 of Etkind & Lev, *Functions tiling simultaneously with two arithmetic
progressions*, built upon `Papers.arxiv_2211_16058.ElementaryLifting`.

## Main declarations

- Incommensurable small-support simultaneous tilings:
  `Papers.arxiv_2211_16058.thmA3_1`, `Papers.arxiv_2211_16058.thmA2_6_upper`,
  `Papers.arxiv_2211_16058.thmA2_6_lower`, `Papers.arxiv_2211_16058.thmA2_6`,
  `Papers.arxiv_2211_16058.thmC1_6`, `Papers.arxiv_2211_16058.lemFN1_1`,
  `Papers.arxiv_2211_16058.lemFN1_2`, `Papers.arxiv_2211_16058.thmA2_5`.

## Source correspondence

- : module overview
- : `Papers.arxiv_2211_16058.thmA3_1`
- : `Papers.arxiv_2211_16058.thmA2_6_upper`,
  `Papers.arxiv_2211_16058.thmA2_6_lower`,
  `Papers.arxiv_2211_16058.thmA2_6`
- : `Matrix.doublyStochasticArray`
- : `Papers.arxiv_2211_16058.thmC1_6`
- : `Papers.arxiv_2211_16058.lemFN1_1`
- : `Papers.arxiv_2211_16058.lemFN1_2`
- : `Papers.arxiv_2211_16058.thmA2_5`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2211_16058

section IncommensurableSmallSupport

/-- For `0 < α, β` with `Irrational (α / β)`, any tiling levels `p q : ℂ`, and any `r : ℝ`, there
exist a closed measurable set `Ω ⊆ (r, ∞)` and measurable `f : ℝ → ℂ` supported in `Ω` with
`volume Ω ≤ ENNReal.ofReal (α + β)` and `SimultaneousTile f α β p q`. -/
theorem thmA3_1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β))
    (p q : ℂ) (r : ℝ) :
    ∃ (Ω : Set ℝ) (f : ℝ → ℂ),
      IsClosed Ω ∧ MeasurableSet Ω ∧ Ω ⊆ Ioi r ∧ Measurable f ∧ Function.support f ⊆ Ω ∧
      volume Ω ≤ ENNReal.ofReal (α + β) ∧ SimultaneousTile f α β p q := by
  have : Fact (0 < α) := ⟨hα⟩; have : Fact (0 < β) := ⟨hβ⟩
  obtain ⟨Ω, f, hΩ_cl, hΩ_meas, hΩ_sub, hf_meas, hf_supp, hΩ_vol, _, hae_A, _, hae_B⟩ :=
    lemFL1_2 hirr (isElementaryCircle_univ hα) (isElementaryCircle_univ hβ)
      (by rw [AddCircle.measure_univ]; exact ENNReal.ofReal_pos.mpr hα)
      (by rw [AddCircle.measure_univ]; exact ENNReal.ofReal_pos.mpr hβ)
      (measurable_const (a := p)) (measurable_const (a := q)) r
  have hΩ_eq : volume Ω = ENNReal.ofReal (α + β) := by
    rw [hΩ_vol, AddCircle.measure_univ, AddCircle.measure_univ, ← ENNReal.ofReal_add hα.le hβ.le]
  rw [Measure.restrict_univ] at hae_A hae_B
  exact ⟨Ω, f, hΩ_cl, hΩ_meas, hΩ_sub, hf_meas, hf_supp, hΩ_eq.le,
    (simultaneousTile_iff_automorphize_of_support_measure_ne_top (ne_top_of_le_ne_top
      (by rw [hΩ_eq]; exact ENNReal.ofReal_ne_top) (measure_mono hf_supp))).mpr ⟨hae_A, hae_B⟩⟩

/-- **Upper bound for `(p, q) = (1, 0)`**: for `0 < α, β` with `Irrational (α / β)`, `0 < ε`, and
`r : ℝ`, there exist closed measurable `Ω ⊆ (r, ∞)` and measurable `f : ℝ → ℂ` supported in `Ω`
with `volume Ω < ENNReal.ofReal (α + ε)` and `SimultaneousTile f α β 1 0`. -/
theorem thmA2_6_upper {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β))
    (hε : 0 < ε) (r : ℝ) :
    ∃ (Ω : Set ℝ) (f : ℝ → ℂ),
      IsClosed Ω ∧ MeasurableSet Ω ∧ Ω ⊆ Ioi r ∧ Measurable f ∧ Function.support f ⊆ Ω ∧
      volume Ω < ENNReal.ofReal (α + ε) ∧ SimultaneousTile f α β 1 0 := by
  have : Fact (0 < α) := ⟨hα⟩; have : Fact (0 < β) := ⟨hβ⟩
  let δ := min (β / 2) (ε / 2); have hδ_pos : 0 < δ := lt_min (half_pos hβ) (half_pos hε)
  have hδ_le_β : δ ≤ β := (min_le_left _ _).trans (half_le_self hβ.le)
  have hδ_lt_ε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  let B : Set (AddCircle β) := ((↑) : ℝ → AddCircle β) '' Icc 0 δ
  have hB_elem : IsElementaryCircle β B := isElementaryCircle_coe_image_Icc hδ_pos.le (by linarith)
  have hB_vol : volume B = ENNReal.ofReal δ := by
    simpa [B] using coe_image_Icc_volume (α := β) hδ_pos.le (by linarith)
  obtain ⟨Ω, f, hΩ_cl, hΩ_meas, hΩ_sub, hf_meas, hf_supp, hΩ_vol, _, hae_A, hΩ_B, hae_B⟩ :=
    lemFL1_2 hirr (isElementaryCircle_univ hα) hB_elem
      (by rw [AddCircle.measure_univ]; exact ENNReal.ofReal_pos.mpr hα)
      (by rw [hB_vol]; exact ENNReal.ofReal_pos.mpr hδ_pos)
      (measurable_const (a := (1 : ℂ))) (measurable_const (a := (0 : ℂ))) r
  have hΩ_lt : volume Ω < ENNReal.ofReal (α + ε) := by
    rw [hΩ_vol, AddCircle.measure_univ, hB_vol, ← ENNReal.ofReal_add hα.le hδ_pos.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hae_B_all : QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) f =ᵐ[volume]
      Function.const (AddCircle β) (0 : ℂ) := by
    rw [EventuallyEq, ae_iff]
    have hnull_in : volume ({θ : AddCircle β |
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) f θ ≠ 0} ∩ B) = 0 := by
      rw [← Measure.restrict_apply' hB_elem.measurableSet, ← ae_iff]; exact hae_B
    refine measure_mono_null (t := {θ : AddCircle β |
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) f θ ≠ 0} ∩ B)
      (fun θ hθ ↦ ⟨hθ, by_contra fun hθB ↦
        hθ (automorphize_zero_of_notMem_coe_image hf_supp hΩ_B hθB)⟩) hnull_in
  rw [Measure.restrict_univ] at hae_A
  exact ⟨Ω, f, hΩ_cl, hΩ_meas, hΩ_sub, hf_meas, hf_supp, hΩ_lt,
    (simultaneousTile_iff_automorphize_of_support_measure_ne_top (ne_top_of_le_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΩ_lt.le) (measure_mono hf_supp))).mpr
      ⟨hae_A, hae_B_all⟩⟩

/-- **Lower bound for `(p, q) = (1, 0)`**: for `0 < α, β` and measurable `f : ℝ → ℂ`
satisfying `SimultaneousTile f α β 1 0`, the support has measure strictly greater than `α`. -/
theorem thmA2_6_lower {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {f : ℝ → ℂ} (hf : Measurable f)
    (htile : SimultaneousTile f α β 1 0) :
    ENNReal.ofReal α < volume (Function.support f) := by
  have : Fact (0 < α) := ⟨hα⟩; have : Fact (0 < β) := ⟨hβ⟩
  let S := Function.support f
  have hS_meas : MeasurableSet S := hf (measurableSet_singleton 0).compl
  refine lt_of_le_of_ne (htile.1.le_volume_support hα hf one_ne_zero) fun heq ↦ ?_
  have hS_fin : volume S ≠ ⊤ := by rw [← heq]; exact ENNReal.ofReal_ne_top
  have hfib := (AddCircle.measure_coe_image_eq_iff hS_meas.nullMeasurableSet hS_fin).mp
    ((htile.1.volume_coe_image_support_eq hf one_ne_zero).trans heq)
  have hfib_all : ∀ᵐ θ : AddCircle α,
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α)
        (S.indicator (fun _ ↦ (1 : ℝ≥0∞))) θ = 1 := by
    rw [ae_iff, Measure.restrict_apply' (AddCircle.measurableSet_coe_image hS_meas)] at hfib
    rw [ae_iff]
    refine measure_mono_null (t := ({θ : AddCircle α |
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α)
          (S.indicator (fun _ ↦ (1 : ℝ≥0∞))) θ ≠ 1} ∩ ((↑) : ℝ → AddCircle α) '' S) ∪
        (((↑) : ℝ → AddCircle α) '' S)ᶜ)
      (fun θ hθ ↦ (em (θ ∈ ((↑) : ℝ → AddCircle α) '' S)).elim
        (fun hm ↦ Or.inl ⟨hθ, hm⟩) Or.inr)
      (measure_union_null hfib (htile.1.volume_compl_coe_image_support_eq_zero one_ne_zero))
  have hae_real : ∀ᵐ x : ℝ, {k : ℤ | x + (k : ℝ) * α ∈ S}.encard = 1 := by
    filter_upwards [AddCircle.ae_coe_iff.mpr hfib_all] with x hx
    rw [AddCircle.automorphize_indicator_one_coe_eq_encard] at hx
    exact ENat.toENNReal_inj.mp (by simpa using hx)
  have hf_ae : f =ᵐ[volume] S.indicator (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [hae_real, htile.1.ae_tsum_eq] with x hx_enc hx_sum
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]; rcases Set.encard_eq_one.mp hx_enc with ⟨k₀, hk₀⟩
      have h0_mem : (0 : ℤ) ∈ ({k : ℤ | x + (k : ℝ) * α ∈ S} : Set ℤ) := by simpa using hxS
      have hset0 : ({k : ℤ | x + (k : ℝ) * α ∈ S} : Set ℤ) = {0} :=
        (show (0 : ℤ) = k₀ by simpa [hk₀] using h0_mem) ▸ hk₀
      have htsum : (∑' k : ℤ, f (x - (k : ℝ) * α)) = f x :=
        (tsum_eq_single (0 : ℤ) fun k hk ↦ by_contra fun hne ↦ by
          have hmem : -k ∈ ({k : ℤ | x + (k : ℝ) * α ∈ S} : Set ℤ) := by
            change x + ((-k : ℤ) : ℝ) * α ∈ S
            simpa [S, Function.mem_support, sub_eq_add_neg] using hne
          rw [hset0, mem_singleton_iff] at hmem; exact hk (neg_eq_zero.mp hmem)).trans (by simp)
      rw [← htsum, hx_sum]
    · rw [indicator_of_notMem hxS]; exact Function.notMem_support.mp hxS
  have hf_int : Integrable f volume :=
    ((integrableOn_const hS_fin).integrable_indicator hS_meas).congr hf_ae.symm
  exact hα.ne' (Complex.ofReal_eq_zero.mp (by
    linear_combination htile.2.integral_eq hf_int - htile.1.integral_eq hf_int : (α : ℂ) = 0))

/-- For `0 < α, β` with `Irrational (α / β)` and `(p, q) = (1, 0)`, there exist closed measurable
`Ω ⊆ (r, ∞)` and measurable `f` supported in `Ω` with `volume Ω < ENNReal.ofReal (α + ε)` for
every `ε > 0`, while any measurable `f` with `SimultaneousTile f α β 1 0` has
`ENNReal.ofReal α < volume (Function.support f)`. -/
theorem thmA2_6 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β)) :
    (∀ {ε : ℝ}, 0 < ε → ∀ r : ℝ, ∃ (Ω : Set ℝ) (f : ℝ → ℂ),
      IsClosed Ω ∧ MeasurableSet Ω ∧ Ω ⊆ Ioi r ∧ Measurable f ∧ Function.support f ⊆ Ω ∧
      volume Ω < ENNReal.ofReal (α + ε) ∧ SimultaneousTile f α β 1 0) ∧
    (∀ {f : ℝ → ℂ}, Measurable f → SimultaneousTile f α β 1 0 →
      ENNReal.ofReal α < volume (Function.support f)) :=
  ⟨fun hε r ↦ thmA2_6_upper hα hβ hirr hε r, fun hf htile ↦ thmA2_6_lower hα hβ hf htile⟩

/-- **Doubly stochastic support minimum**: the minimal support cardinality of an `n × m` doubly
stochastic array with uniform marginals is `n + m - Nat.gcd n m`. -/
theorem thmC1_6 (n m : ℕ) :
    IsLeast
      {k : ℕ | ∃ A ∈ Matrix.doublyStochasticArray ℝ (Fin n) (Fin m), A.entrySupport.ncard = k}
      (n + m - Nat.gcd n m) := by
  simpa using Matrix.isLeast_ncard_entrySupport_doublyStochasticArray ℝ (Fin n) (Fin m)

private lemma coe_image_Icc_shift {δ a b c : ℝ} (hc : ((a - c : ℝ) : AddCircle δ) = 0) :
    ((↑) : ℝ → AddCircle δ) '' Icc a b = ((↑) : ℝ → AddCircle δ) '' Icc c (c + (b - a)) := by
  ext θ; simp only [mem_image, mem_Icc]
  refine ⟨fun ⟨x, hx, hxθ⟩ ↦ ⟨x - a + c, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩,
    fun ⟨y, hy, hyθ⟩ ↦ ⟨y - c + a, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩⟩
  · rw [← hxθ, show x - a + c = x - (a - c) by ring, AddCircle.coe_sub, hc, sub_zero]
  · rw [← hyθ, show y - c + a = y + (a - c) by ring, AddCircle.coe_add, hc, add_zero]

private noncomputable def gridGap {q : ℕ} (hq : 0 < q) (α γ : ℝ) (t : Fin q → ℝ) (k : Fin q) :
    ℝ × ℝ :=
  if h : k.1 + 1 < q then (t k + γ, t ⟨k.1 + 1, h⟩)
  else (t ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ + γ, t ⟨0, hq⟩ + α)

private lemma grid_circle_decomp {α γ : ℝ} [hα : Fact (0 < α)] {q : ℕ} (hq : 0 < q)
    (hγ : 0 < γ) (hγα : γ < α / q) {t : Fin q → ℝ}
    (ht : ∀ j : Fin q, (j.1 : ℝ) * (α / q) < t j ∧ t j + γ < ((j.1 : ℝ) + 1) * (α / q)) :
    let I : Fin q → Set (AddCircle α) := fun j ↦ ((↑) : ℝ → AddCircle α) '' Icc (t j) (t j + γ)
    let A₁ : Set (AddCircle α) := ⋃ j : Fin q, I j
    let A₂ : Set (AddCircle α) :=
      ⋃ k : Fin q, ((↑) : ℝ → AddCircle α) '' Icc (gridGap hq α γ t k).1 (gridGap hq α γ t k).2
    Pairwise (fun j₁ j₂ ↦ Disjoint (I j₁) (I j₂)) ∧
    IsElementaryCircle α A₁ ∧ volume A₁ = ENNReal.ofReal ((q : ℝ) * γ) ∧
    IsElementaryCircle α A₂ ∧ volume A₂ = ENNReal.ofReal (α - (q : ℝ) * γ) ∧
    A₁ ∪ A₂ = Set.univ ∧ volume (A₁ ∩ A₂) = 0 := by
  intro I A₁ A₂; let G := gridGap hq α γ t; have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hαq_nn : 0 ≤ α / q := div_nonneg hα.out.le hq0.le
  have ht_Ioo : ∀ j : Fin q, Icc (t j) (t j + γ) ⊆ Ioo 0 α := fun j x hx ↦ by
    have hj2 : ((j.1 : ℝ) + 1) * (α / q) ≤ α :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt j.2) hαq_nn).trans_eq
        (mul_div_cancel₀ α hq0.ne')
    exact ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hαq_nn) (lt_of_lt_of_le (ht j).1 hx.1),
      lt_of_le_of_lt hx.2 (lt_of_lt_of_le (ht j).2 hj2)⟩
  have ht_lt_step : ∀ {j₁ j₂ : Fin q}, j₁ < j₂ → t j₁ + γ < t j₂ := fun {j₁ j₂} hlt ↦ by
    have h2 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hlt : (j₁.1 : ℝ) + 1 ≤ j₂.1) hαq_nn
    linarith [(ht j₁).2, (ht j₂).1]
  have ht_mono : Monotone t := fun _ _ hle ↦
    eq_or_lt_of_le hle |>.elim (fun h ↦ h ▸ le_rfl) fun h ↦ by linarith [ht_lt_step h]
  have hI_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (I j₁) (I j₂)) := by
    suffices hlt : ∀ {j₁ j₂ : Fin q}, j₁ < j₂ → Disjoint (I j₁) (I j₂) from
      fun _ _ hne ↦ lt_or_gt_of_ne hne |>.elim hlt (fun h ↦ (hlt h).symm)
    intro j₁ j₂ hlt; rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx_eq⟩
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      ⟨(ht_Ioo j₁ hx₁).1.le, by simpa using (ht_Ioo j₁ hx₁).2⟩
      ⟨(ht_Ioo j₂ hx₂).1.le, by simpa using (ht_Ioo j₂ hx₂).2⟩).mp hx_eq.symm
    linarith [hx₁.2, hx₂.1, ht_lt_step hlt]
  have hγα' : γ ≤ α := hγα.le.trans (div_le_self hα.out.le
    (by exact_mod_cast Nat.succ_le_of_lt hq))
  have hG_pos : ∀ {k : Fin q} (hk : k.1 + 1 < q), G k = (t k + γ, t ⟨k.1 + 1, hk⟩) :=
    fun hk ↦ by simp [G, gridGap, hk]
  have hG_neg : ∀ {k : Fin q}, ¬ k.1 + 1 < q →
      G k = (t ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ + γ, t ⟨0, hq⟩ + α) :=
    fun hk ↦ by simp [G, gridGap, hk]
  have hG_len : ∀ k : Fin q, (G k).1 < (G k).2 ∧ (G k).2 - (G k).1 < α := fun k ↦ by
    by_cases hk : k.1 + 1 < q
    · rw [hG_pos hk]; have := (ht_Ioo k ⟨le_rfl, by linarith⟩).1
      have := (ht_Ioo ⟨k.1 + 1, hk⟩ ⟨le_rfl, by linarith⟩).2
      exact ⟨ht_lt_step (Nat.lt_succ_self k.1), by linarith⟩
    · rw [hG_neg hk]; have := (ht_Ioo ⟨0, hq⟩ ⟨le_rfl, by linarith⟩).1
      have := (ht_Ioo ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ ⟨by linarith, le_rfl⟩).2
      have h0q : t ⟨0, hq⟩ ≤ t ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ :=
        ht_mono (Fin.mk_le_mk.mpr (Nat.zero_le (q - 1)))
      exact ⟨by linarith, by linarith⟩
  have hG_disj : Pairwise (fun k₁ k₂ ↦
      Disjoint (((↑) : ℝ → AddCircle α) '' Icc (G k₁).1 (G k₁).2)
        (((↑) : ℝ → AddCircle α) '' Icc (G k₂).1 (G k₂).2)) := by
    suffices hlt : ∀ {k₁ k₂ : Fin q}, k₁ < k₂ →
        Disjoint (((↑) : ℝ → AddCircle α) '' Icc (G k₁).1 (G k₁).2)
          (((↑) : ℝ → AddCircle α) '' Icc (G k₂).1 (G k₂).2) from
      fun _ _ hne ↦ lt_or_gt_of_ne hne |>.elim hlt (fun h ↦ (hlt h).symm)
    intro k₁ k₂ hlt; rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx_eq⟩
    have hk₁_lt : k₁.1 + 1 < q := by omega
    rw [hG_pos hk₁_lt] at hx₁
    have h0_le : t ⟨0, hq⟩ ≤ t k₁ := ht_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hq1_le : t ⟨k₁.1 + 1, hk₁_lt⟩ ≤ t ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ :=
      ht_mono (Fin.mk_le_mk.mpr (by omega))
    have hx₁_sub : x₁ ∈ Ioo (t ⟨0, hq⟩) (t ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ + γ) :=
      ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
    have hx₁_ico : x₁ ∈ Ico 0 (0 + α) :=
      ⟨by linarith [(ht_Ioo ⟨0, hq⟩ ⟨le_rfl, by linarith⟩).1, hx₁_sub.1],
       by linarith [(ht_Ioo ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ ⟨by linarith, le_rfl⟩).2,
         hx₁_sub.2]⟩
    by_cases hk₂_lt : k₂.1 + 1 < q
    · rw [hG_pos hk₂_lt] at hx₂; dsimp only at hx₁ hx₂
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
        ⟨by linarith [(ht_Ioo k₂ ⟨le_rfl, by linarith [hγ]⟩).1, hx₂.1, hγ],
         by linarith [(ht_Ioo ⟨k₂.1 + 1, hk₂_lt⟩ ⟨le_rfl, by linarith [hγ]⟩).2, hx₂.2, hγ]⟩
        hx₁_ico).mp hx_eq
      have h12 : t ⟨k₁.1 + 1, hk₁_lt⟩ ≤ t k₂ := ht_mono (Fin.mk_le_mk.mpr (by omega))
      linarith [hx₁.2, hx₂.1, heq]
    · rw [hG_neg hk₂_lt] at hx₂; dsimp only at hx₂
      rcases lt_or_ge x₂ α with hx₂_lt | hx₂_ge
      · have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
          ⟨by linarith [(ht_Ioo ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ ⟨le_rfl, by linarith [hγ]⟩).1,
             hx₂.1, hγ], by simpa using hx₂_lt⟩ hx₁_ico).mp hx_eq
        linarith [hx₁_sub.2, hx₂.1, heq]
      · have hx₂_lt : x₂ - α < 0 + α := by
          linarith [hx₂.2, (ht_Ioo ⟨0, hq⟩ ⟨le_rfl, by linarith⟩).2]
        have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨by linarith, hx₂_lt⟩ hx₁_ico).mp
          (by rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero, hx_eq])
        linarith [hx₁_sub.1, hx₂.2, heq]
  have hA₁_vol : volume A₁ = ENNReal.ofReal ((q : ℝ) * γ) := by
    rw [show A₁ = ⋃ j ∈ (Finset.univ : Finset (Fin q)), I j by simp [A₁],
      measure_biUnion_finset (fun _ _ _ _ h ↦ hI_disj h) fun _ _ ↦
        (isCompact_Icc.image (AddCircle.continuous_mk' α)).measurableSet]
    simp_rw [show ∀ j : Fin q, volume (I j) = ENNReal.ofReal γ from fun j ↦
      (coe_image_Icc_volume (α := α) (le_add_of_nonneg_right hγ.le) (by linarith)).trans (by simp),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hA₂_elem : IsElementaryCircle α A₂ :=
    ⟨Finset.univ.image G, fun p hp ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp hp
      hk ▸ ⟨(hG_len k).1.le, (hG_len k).2.le⟩,
    fun p hp q' hq' hpq' ↦ let ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      let ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq')
      hk₁ ▸ hk₂ ▸ hG_disj fun h ↦ hpq' (by simp [← hk₁, ← hk₂, h]), by ext; simp [A₂, G]⟩
  have hA₂_vol : volume A₂ = ENNReal.ofReal (α - (q : ℝ) * γ) := by
    rw [show A₂ = ⋃ k ∈ (Finset.univ : Finset (Fin q)),
          ((↑) : ℝ → AddCircle α) '' Icc (G k).1 (G k).2 by simp [A₂, G],
      measure_biUnion_finset (fun _ _ _ _ h ↦ hG_disj h) fun _ _ ↦
        (isCompact_Icc.image (AddCircle.continuous_mk' α)).measurableSet]
    simp_rw [show ∀ k : Fin q, volume (((↑) : ℝ → AddCircle α) '' Icc (G k).1 (G k).2) =
        ENNReal.ofReal ((G k).2 - (G k).1) from
      fun k ↦ coe_image_Icc_volume (hG_len k).1.le (hG_len k).2.le,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sub_nonneg.mpr (hG_len k).1.le]
    congr 1; have : NeZero q := ⟨hq.ne'⟩
    have hterm : ∀ k : Fin q, (G k).2 - (G k).1 =
        (t (k + 1) - t k - γ) + (if k.1 + 1 < q then 0 else α) := fun k ↦ by
      by_cases hk : k.1 + 1 < q
      · rw [hG_pos hk]; simp only [hk, ↓reduceIte]
        rw [show k + 1 = ⟨k.1 + 1, hk⟩ from Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hk])]
        ring
      · rw [hG_neg hk]; simp only [hk, ↓reduceIte]
        rw [show k + 1 = ⟨0, hq⟩ from Fin.ext (by simp [Fin.val_add, show k.1 + 1 = q by omega]),
          show k = ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ from Fin.ext (by dsimp; omega)]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hα_sum : (∑ k : Fin q, if k.1 + 1 < q then (0 : ℝ) else α) = α :=
      (Finset.sum_eq_single ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩
        (fun k _ hk ↦ ite_eq_left_iff.mpr fun hnot ↦
          absurd (Fin.ext (show k.1 = q - 1 by have := k.2; omega)) hk)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans
        (ite_eq_right_iff.mpr fun hlt ↦ by dsimp at hlt; omega)
    rw [show (∑ k : Fin q, t (k + 1)) = ∑ k : Fin q, t k from
        Equiv.sum_comp (Equiv.addRight (1 : Fin q)) t,
      sub_self, zero_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hα_sum]; ring
  have huni : A₁ ∪ A₂ = Set.univ := eq_univ_iff_forall.mpr fun θ ↦ by
    let t0 := t ⟨0, hq⟩; let x := (AddCircle.equivIco α t0 θ).1
    have hx := (AddCircle.equivIco α t0 θ).2
    have hcoe : (x : AddCircle α) = θ := AddCircle.coe_equivIco
    by_cases h1 : ∃ j : Fin q, x ∈ Icc (t j) (t j + γ)
    · rcases h1 with ⟨j, hj⟩; exact Or.inl (mem_iUnion.mpr ⟨j, x, hj, hcoe⟩)
    · push Not at h1; let S : Finset (Fin q) := Finset.univ.filter fun j ↦ x < t j
      by_cases hS : S.Nonempty
      · let j := S.min' hS; have hj_lt := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ by
          have hj0 : j = ⟨0, hq⟩ := Fin.ext h0
          have hlt0 : x < t0 := by change x < t ⟨0, hq⟩; rw [← hj0]; exact hj_lt
          exact absurd hlt0 (not_lt_of_ge hx.1)
        let k : Fin q := ⟨j.1 - 1, by omega⟩
        have htk_le : t k ≤ x := not_lt.mp fun hlt ↦ by
          have := Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          change j.1 ≤ j.1 - 1 at this; omega
        have hG_eq : G k = (t k + γ, t j) := by
          rw [hG_pos (by dsimp [k]; omega)]; congr 2; exact Fin.ext (by dsimp [k]; omega)
        exact Or.inr (mem_iUnion.mpr ⟨k, x, show x ∈ Icc (G k).1 (G k).2 from
          hG_eq ▸ ⟨(lt_of_not_ge fun hle ↦ h1 k ⟨htk_le, hle⟩).le, hj_lt.le⟩, hcoe⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        let k : Fin q := ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩
        have htk_le : t k ≤ x := not_lt.mp fun hlt ↦ by
          have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩; simp [hS] at this
        exact Or.inr (mem_iUnion.mpr ⟨k, x, show x ∈ Icc (G k).1 (G k).2 from
          (hG_neg (show ¬ k.1 + 1 < q by dsimp [k]; omega)) ▸
            ⟨(lt_of_not_ge fun hle ↦ h1 k ⟨htk_le, hle⟩).le, hx.2.le⟩, hcoe⟩)
  refine ⟨hI_disj, ⟨Finset.univ.image (fun j : Fin q ↦ (t j, t j + γ)), fun p hp ↦
      let ⟨j, _, hj⟩ := Finset.mem_image.mp hp; hj ▸ ⟨by linarith, by linarith⟩,
    fun p hp q' hq' hpq' ↦ let ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      let ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq')
      hj₁ ▸ hj₂ ▸ hI_disj fun h ↦ hpq' (by simp [← hj₁, ← hj₂, h]), by ext; simp [A₁, I]⟩,
    hA₁_vol, hA₂_elem, hA₂_vol, huni, ?_⟩
  have hqγ : (q : ℝ) * γ < α := (lt_div_iff₀' hq0).mp hγα
  have hsum := measure_union_add_inter A₁ hA₂_elem.measurableSet
    (μ := (volume : Measure (AddCircle α)))
  rw [huni, AddCircle.measure_univ, hA₁_vol, hA₂_vol,
    ← ENNReal.ofReal_add (by positivity) (by linarith),
    show (q : ℝ) * γ + (α - (q : ℝ) * γ) = α by ring] at hsum
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp
    (by simpa [add_zero] using hsum.symm)).symm

private lemma grid_data_and_maps {α β : ℝ} [hα : Fact (0 < α)] [hβ : Fact (0 < β)]
    (hirr : Irrational (α / β)) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {γ : ℝ} (hγ : 0 < γ) (hγα : γ < α / q) (hγβ : γ < β / p) :
    ∃ (n : Fin p → ℕ) (m : Fin q → ℕ) (t : Fin q → ℝ) (s : Fin p → ℝ)
      (L : Fin p → Fin q → Set ℝ) (I : Fin q → Set (AddCircle α)) (J : Fin p → Set (AddCircle β))
      (A₂ : Set (AddCircle α)) (B₂ : Set (AddCircle β)),
      (∀ i j, L i j = Icc ((n i : ℝ) * α + (m j : ℝ) * β) ((n i : ℝ) * α + (m j : ℝ) * β + γ)) ∧
      (∀ j, I j = ((↑) : ℝ → AddCircle α) '' Icc (t j) (t j + γ) ∧
        ((m j : ℝ) * β : AddCircle α) = (t j : AddCircle α)) ∧
      (∀ i, J i = ((↑) : ℝ → AddCircle β) '' Icc (s i) (s i + γ) ∧
        ((n i : ℝ) * α : AddCircle β) = (s i : AddCircle β)) ∧
      (∀ i j, ((↑) : ℝ → AddCircle α) '' L i j = I j) ∧
      (∀ i j, ((↑) : ℝ → AddCircle β) '' L i j = J i) ∧
      Pairwise (fun a b : Fin p × Fin q ↦ Disjoint (L a.1 a.2) (L b.1 b.2)) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (I j₁) (I j₂)) ∧
      IsElementaryCircle α (⋃ j : Fin q, I j) ∧
      volume (⋃ j : Fin q, I j) = ENNReal.ofReal ((q : ℝ) * γ) ∧
      IsElementaryCircle α A₂ ∧ volume A₂ = ENNReal.ofReal (α - (q : ℝ) * γ) ∧
      (⋃ j : Fin q, I j) ∪ A₂ = Set.univ ∧ volume ((⋃ j : Fin q, I j) ∩ A₂) = 0 ∧
      Pairwise (fun i₁ i₂ ↦ Disjoint (J i₁) (J i₂)) ∧
      IsElementaryCircle β (⋃ i : Fin p, J i) ∧
      volume (⋃ i : Fin p, J i) = ENNReal.ofReal ((p : ℝ) * γ) ∧
      IsElementaryCircle β B₂ ∧ volume B₂ = ENNReal.ofReal (β - (p : ℝ) * γ) ∧
      (⋃ i : Fin p, J i) ∪ B₂ = Set.univ ∧ volume ((⋃ i : Fin p, J i) ∩ B₂) = 0 := by
  have hirr_inv : Irrational (β / α) := inv_div α β ▸ hirr.inv
  have hm_ex : ∀ j : Fin q, ∃ (m : ℕ) (t : ℝ),
      (j.1 : ℝ) * (α / q) < t ∧ t + γ < ((j.1 : ℝ) + 1) * (α / q) ∧
        ((m : ℝ) * β : AddCircle α) = (t : AddCircle α) := fun j ↦ by
    obtain ⟨m, t, -, ht, hcoe⟩ := exists_nat_ge_coe_mul_mem_coe_Ioo hα.out hirr_inv
      (show (j.1 : ℝ) * (α / q) < ((j.1 : ℝ) + 1) * (α / q) - γ by linarith) 0
    exact ⟨m, t, ht.1, by linarith [ht.2], hcoe⟩
  have hn_ex : ∀ i : Fin p, ∃ (n : ℕ) (s : ℝ),
      (i.1 : ℝ) * (β / p) < s ∧ s + γ < ((i.1 : ℝ) + 1) * (β / p) ∧
        ((n : ℝ) * α : AddCircle β) = (s : AddCircle β) := fun i ↦ by
    obtain ⟨n, s, -, hs, hcoe⟩ := exists_nat_ge_coe_mul_mem_coe_Ioo hβ.out hirr
      (show (i.1 : ℝ) * (β / p) < ((i.1 : ℝ) + 1) * (β / p) - γ by linarith) 0
    exact ⟨n, s, hs.1, by linarith [hs.2], hcoe⟩
  choose m t hm_prop using hm_ex; choose n s hn_prop using hn_ex
  have hα_dec := grid_circle_decomp (α := α) hq hγ hγα fun j ↦ ⟨(hm_prop j).1, (hm_prop j).2.1⟩
  have hβ_dec := grid_circle_decomp (α := β) hp hγ hγβ fun i ↦ ⟨(hn_prop i).1, (hn_prop i).2.1⟩
  let L : Fin p → Fin q → Set ℝ := fun i j ↦
    Icc ((n i : ℝ) * α + (m j : ℝ) * β) ((n i : ℝ) * α + (m j : ℝ) * β + γ)
  let I : Fin q → Set (AddCircle α) := fun j ↦ ((↑) : ℝ → AddCircle α) '' Icc (t j) (t j + γ)
  let J : Fin p → Set (AddCircle β) := fun i ↦ ((↑) : ℝ → AddCircle β) '' Icc (s i) (s i + γ)
  have hLI : ∀ i j, ((↑) : ℝ → AddCircle α) '' L i j = I j := fun i j ↦ by
    have hni : ((n i : ℝ) * α : AddCircle α) = 0 := by
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
    have hdiff : (((n i : ℝ) * α + (m j : ℝ) * β - t j : ℝ) : AddCircle α) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_add, hni, zero_add, (hm_prop j).2.2, sub_self]
    simpa [L, I, add_sub_cancel_left] using coe_image_Icc_shift (δ := α)
      (a := (n i : ℝ) * α + (m j : ℝ) * β) (b := (n i : ℝ) * α + (m j : ℝ) * β + γ)
      (c := t j) hdiff
  have hLJ : ∀ i j, ((↑) : ℝ → AddCircle β) '' L i j = J i := fun i j ↦ by
    have hmj : ((m j : ℝ) * β : AddCircle β) = 0 := by
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
    have hdiff : (((n i : ℝ) * α + (m j : ℝ) * β - s i : ℝ) : AddCircle β) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_add, hmj, add_zero, (hn_prop i).2.2, sub_self]
    simpa [L, J, add_sub_cancel_left] using coe_image_Icc_shift (δ := β)
      (a := (n i : ℝ) * α + (m j : ℝ) * β) (b := (n i : ℝ) * α + (m j : ℝ) * β + γ)
      (c := s i) hdiff
  refine ⟨n, m, t, s, L, I, J, _, _, fun _ _ ↦ rfl, fun j ↦ ⟨rfl, (hm_prop j).2.2⟩,
    fun i ↦ ⟨rfl, (hn_prop i).2.2⟩, hLI, hLJ, ?_, hα_dec.1, hα_dec.2.1, hα_dec.2.2.1,
    hα_dec.2.2.2.1, hα_dec.2.2.2.2.1, hα_dec.2.2.2.2.2.1, hα_dec.2.2.2.2.2.2,
    hβ_dec.1, hβ_dec.2.1, hβ_dec.2.2.1, hβ_dec.2.2.2.1, hβ_dec.2.2.2.2.1,
    hβ_dec.2.2.2.2.2.1, hβ_dec.2.2.2.2.2.2⟩
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hj_eq : j₁ = j₂ := by_contra fun hj ↦ (hα_dec.1 hj).le_bot
    ⟨by change (x : AddCircle α) ∈ I j₁; rw [← hLI i₁ j₁]; exact ⟨x, hx₁, rfl⟩,
     by change (x : AddCircle α) ∈ I j₂; rw [← hLI i₂ j₂]; exact ⟨x, hx₂, rfl⟩⟩
  have hi_eq : i₁ = i₂ := by_contra fun hi ↦ (hβ_dec.1 hi).le_bot
    ⟨by change (x : AddCircle β) ∈ J i₁; rw [← hLJ i₁ j₁]; exact ⟨x, hx₁, rfl⟩,
     by change (x : AddCircle β) ∈ J i₂; rw [← hLJ i₂ j₂]; exact ⟨x, hx₂, rfl⟩⟩
  exact hne (Prod.ext hi_eq hj_eq)

/-- **Interval-grid lemma**: for `0 < α, β` with `Irrational (α / β)`, positive integers `p, q`,
and `0 < γ < min (α / q) (β / p)`, there exists a `p × q` grid of pairwise disjoint closed intervals
`L i j = Icc a (a + γ) ⊆ ℝ` of length `γ` projecting onto pairwise disjoint closed circle intervals
`I j = (↑) '' Icc t (t + γ) ⊆ AddCircle α` and `J i = (↑) '' Icc s (s + γ) ⊆ AddCircle β`
independent of `i` and `j`, respectively. -/
theorem lemFN1_1 {α β : ℝ} [hα : Fact (0 < α)] [hβ : Fact (0 < β)] (hirr : Irrational (α / β))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {γ : ℝ} (hγ : 0 < γ)
    (hγα : γ < α / q) (hγβ : γ < β / p) :
    ∃ (L : Fin p → Fin q → Set ℝ) (I : Fin q → Set (AddCircle α))
      (J : Fin p → Set (AddCircle β)),
      (∀ i j, ∃ a : ℝ, L i j = Icc a (a + γ)) ∧
      (∀ i j, IsElementaryReal (L i j) ∧ volume (L i j) = ENNReal.ofReal γ) ∧
      Pairwise (fun a b : Fin p × Fin q ↦ Disjoint (L a.1 a.2) (L b.1 b.2)) ∧
      (∀ i j, ((↑) : ℝ → AddCircle α) '' L i j = I j) ∧
      (∀ i j, ((↑) : ℝ → AddCircle β) '' L i j = J i) ∧
      (∀ j, ∃ t : ℝ, I j = ((↑) : ℝ → AddCircle α) '' Icc t (t + γ)) ∧
      (∀ j, IsElementaryCircle α (I j) ∧ volume (I j) = ENNReal.ofReal γ) ∧
      (∀ i, ∃ s : ℝ, J i = ((↑) : ℝ → AddCircle β) '' Icc s (s + γ)) ∧
      (∀ i, IsElementaryCircle β (J i) ∧ volume (J i) = ENNReal.ofReal γ) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (I j₁) (I j₂)) ∧
      Pairwise (fun i₁ i₂ ↦ Disjoint (J i₁) (J i₂)) := by
  obtain ⟨n, m, t, s, L, I, J, _, _, hL_eq, hI_eq, hJ_eq, hLI, hLJ, hL_disj, hI_disj, -, -, -, -,
    -, -, hJ_disj, -⟩ := grid_data_and_maps hirr hp hq hγ hγα hγβ
  have hγα' : γ ≤ α := hγα.le.trans (div_le_self hα.out.le (by exact_mod_cast Nat.succ_le_of_lt hq))
  have hγβ' : γ ≤ β := hγβ.le.trans (div_le_self hβ.out.le (by exact_mod_cast Nat.succ_le_of_lt hp))
  refine ⟨L, I, J, fun i j ↦ ⟨(n i : ℝ) * α + (m j : ℝ) * β, hL_eq i j⟩,
    fun i j ↦ ⟨?_, ?_⟩, hL_disj, hLI, hLJ, fun j ↦ ⟨t j, (hI_eq j).1⟩, fun j ↦ ⟨?_, ?_⟩,
    fun i ↦ ⟨s i, (hJ_eq i).1⟩, fun i ↦ ⟨?_, ?_⟩, hI_disj, hJ_disj⟩
  · rw [hL_eq]; exact isElementaryReal_Icc (by linarith)
  · rw [hL_eq]; simp [Real.volume_Icc]
  · rw [(hI_eq j).1]; exact isElementaryCircle_coe_image_Icc (by linarith) (by linarith)
  · rw [(hI_eq j).1]
    exact (coe_image_Icc_volume (α := α) (by linarith) (by linarith)).trans (by simp)
  · rw [(hJ_eq i).1]; exact isElementaryCircle_coe_image_Icc (by linarith) (by linarith)
  · rw [(hJ_eq i).1]
    exact (coe_image_Icc_volume (α := β) (by linarith) (by linarith)).trans (by simp)

private lemma automorphize_grid_side {δ : ℝ} [hδ : Fact (0 < δ)] {p q c : ℕ} (hc : 0 < c)
    (L : Fin p → Fin q → Set ℝ) (I : Fin q → Set (AddCircle δ))
    (a : Fin p → Fin q → ℝ) (t : Fin q → ℝ) {len : ℝ} (hlen : len < δ)
    (hL_eq : ∀ i j, L i j = Icc (a i j) (a i j + len))
    (hI_eq : ∀ j, I j = ((↑) : ℝ → AddCircle δ) '' Icc (t j) (t j + len))
    (hI_disj : Pairwise fun j₁ j₂ ↦ Disjoint (I j₁) (I j₂))
    (hLI : ∀ i j, ((↑) : ℝ → AddCircle δ) '' L i j = I j)
    (ha_coe : ∀ i j, ((a i j : ℝ) : AddCircle δ) = (t j : AddCircle δ))
    (w : Fin p → Fin q → ℕ) (S : Finset (Fin p × Fin q))
    (hS : ∀ e, e ∈ S ↔ w e.1 e.2 ≠ 0) (hcol : ∀ j : Fin q, ∑ i : Fin p, w i j = c) :
    let f : ℝ → ℂ := ∑ e ∈ S, (L e.1 e.2).indicator (fun _ ↦ (w e.1 e.2 : ℂ))
    (∀ θ ∈ ⋃ j : Fin q, I j,
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) f θ = (c : ℂ)) ∧
    ((↑) : ℝ → AddCircle δ) '' (⋃ e ∈ S, L e.1 e.2) = ⋃ j : Fin q, I j := by
  intro f; refine ⟨fun θ hθ ↦ ?_, subset_antisymm ?_ fun θ hθ ↦ ?_⟩
  · rcases mem_iUnion.mp hθ with ⟨j₀, hj₀⟩; rw [hI_eq j₀] at hj₀; rcases hj₀ with ⟨x, hx, rfl⟩
    have hk_ex : ∀ i : Fin p, ∃ k : ℤ, a i j₀ - t j₀ = (k : ℝ) * δ := fun i ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (ha_coe i j₀))
      have hkd : (k : ℝ) * δ = -a i j₀ + t j₀ := by simpa [zsmul_eq_mul] using hk
      exact ⟨-k, by push_cast; linarith⟩
    choose k_of hk_of using hk_ex
    have huniq : ∀ (e : Fin p × Fin q) (k : ℤ),
        x + (k : ℝ) * δ ∈ L e.1 e.2 ↔ e.2 = j₀ ∧ k = k_of e.1 := fun ⟨i, j⟩ k ↦ by
      refine ⟨fun hmem ↦ ?_, by rintro ⟨rfl, rfl⟩; rw [hL_eq]; exact
        ⟨by linarith [hx.1, hk_of i], by linarith [hx.2, hk_of i]⟩⟩
      have hj : j = j₀ := by_contra fun hne ↦ (hI_disj hne).le_bot
        ⟨by rw [← hLI i j]; exact ⟨x + (k : ℝ) * δ, hmem, by
          rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
            smul_zero, add_zero]⟩, by rw [hI_eq j₀]; exact ⟨x, hx, rfl⟩⟩
      refine ⟨hj, ?_⟩; change k = k_of i; rcases hj with rfl; rw [hL_eq i j] at hmem
      have hdiff : ((k - k_of i : ℤ) : ℝ) * δ =
          (x + (k : ℝ) * δ - a i j) - (x - t j) := by push_cast; linarith [hk_of i]
      rcases lt_trichotomy (k - k_of i) 0 with hneg | _ | hpos
      · have : ((k - k_of i : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith [hmem.1, hx.2, hlen, hdiff, hδ.out]
      · omega
      · have : (1 : ℝ) ≤ ((k - k_of i : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
        nlinarith [hmem.2, hx.1, hlen, hdiff, hδ.out]
    rw [AddCircle.automorphize_finset_sum_of_summable S fun e _ ↦
      summable_of_ne_finset_zero (s := {k_of e.1}) fun k hk ↦ indicator_of_notMem
        (fun hmem ↦ hk (Finset.mem_singleton.mpr ((huniq e k).mp hmem).2)) _]
    have hterm : ∀ e ∈ S,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ)
          ((L e.1 e.2).indicator (fun _ ↦ (w e.1 e.2 : ℂ))) (x : AddCircle δ) =
          if e.2 = j₀ then (w e.1 e.2 : ℂ) else 0 := fun e _ ↦ by
      rw [AddCircle.automorphize_coe_eq_tsum_add_mul]
      by_cases he : e.2 = j₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
        refine (tsum_eq_single (k_of e.1) fun k hk ↦
          indicator_of_notMem (fun hmem ↦ hk ((huniq e k).mp hmem).2) _).trans ?_
        rw [indicator_of_mem ((huniq e _).mpr ⟨he, rfl⟩)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
        exact (tsum_congr fun k ↦
          indicator_of_notMem (fun hmem ↦ he ((huniq e k).mp hmem).1) _).trans tsum_zero
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      show (∑ e ∈ S.filter (fun e ↦ e.2 = j₀), (w e.1 e.2 : ℂ)) =
        ∑ i : Fin p, (w i j₀ : ℂ) from by
        symm
        rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin p ↦ w i j₀ ≠ 0) Finset.univ)
          fun i _ hi ↦ by simp [not_not.mp fun h ↦ hi (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h⟩)]]
        refine Finset.sum_bij (fun i _ ↦ (i, j₀)) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦
          (Prod.mk.inj h).1) (fun ⟨i, j⟩ hij ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_filter] at hi ⊢; exact ⟨(hS (i, j₀)).mpr hi.2, rfl⟩
        · rw [Finset.mem_filter] at hij; rcases hij with ⟨hiS, rfl⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS (i, j)).mp hiS⟩, rfl⟩]
    exact_mod_cast hcol j₀
  · rintro _ ⟨x, hx, rfl⟩; rcases mem_iUnion₂.mp hx with ⟨e, _, hxe⟩
    exact mem_iUnion.mpr ⟨e.2, hLI e.1 e.2 ▸ ⟨x, hxe, rfl⟩⟩
  · rcases mem_iUnion.mp hθ with ⟨j, hj⟩
    have hne_col : ∃ i : Fin p, w i j ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin p, w i j = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      have hcj := hcol j; rw [h0] at hcj; exact absurd hcj.symm hc.ne'
    rcases hne_col with ⟨i, hij⟩; rcases hLI i j ▸ hj with ⟨x, hxL, rfl⟩
    exact ⟨x, mem_iUnion₂.mpr ⟨(i, j), (hS (i, j)).mpr hij, hxL⟩, rfl⟩

private lemma lemFN1_2_aux {α β : ℝ} [hα : Fact (0 < α)] [hβ : Fact (0 < β)]
    (hirr : Irrational (α / β)) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    {γ : ℝ} (hγ : 0 < γ) (hγα : γ < α / q) (hγβ : γ < β / p) :
    ∃ (Ω : Set ℝ) (f : ℝ → ℂ) (A₁ A₂ : Set (AddCircle α)) (B₁ B₂ : Set (AddCircle β)),
      IsElementaryReal Ω ∧ Measurable f ∧ Function.support f ⊆ Ω ∧
      volume Ω = ENNReal.ofReal ((p + q - 1 : ℕ) * γ) ∧
      IsElementaryCircle α A₁ ∧ ((↑) : ℝ → AddCircle α) '' Ω = A₁ ∧
      volume A₁ = ENNReal.ofReal (q * γ) ∧
      IsElementaryCircle α A₂ ∧ volume A₂ = ENNReal.ofReal (α - q * γ) ∧
      A₁ ∪ A₂ = Set.univ ∧ volume (A₁ ∩ A₂) = 0 ∧
      IsElementaryCircle β B₁ ∧ ((↑) : ℝ → AddCircle β) '' Ω = B₁ ∧
      volume B₁ = ENNReal.ofReal (p * γ) ∧
      IsElementaryCircle β B₂ ∧ volume B₂ = ENNReal.ofReal (β - p * γ) ∧
      B₁ ∪ B₂ = Set.univ ∧ volume (B₁ ∩ B₂) = 0 ∧
      (∀ θ ∈ A₁, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f θ = (p : ℂ)) ∧
      (∀ θ ∈ B₁, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) f θ = (q : ℂ)) := by
  obtain ⟨n, m, t, s, L, I, J, A₂, B₂, hL_eq, hI_eq, hJ_eq, hLI, hLJ, hL_disj, hI_disj, hA₁_e,
    hA₁_v, hA₂_e, hA₂_v, hA_uni, hA_int, hJ_disj, hB₁_e, hB₁_v, hB₂_e, hB₂_v, hB_uni, hB_int⟩ :=
    grid_data_and_maps hirr hp hq hγ hγα hγβ
  obtain ⟨M, hM_dsa, hM_card⟩ :=
    Matrix.exists_nat_mem_doublyStochasticArray_ncard_entrySupport_eq (Fin p) (Fin q)
  rw [Fintype.card_fin, Fintype.card_fin, hcop.gcd_eq_one] at hM_card
  let S : Finset (Fin p × Fin q) := Finset.univ.filter fun e ↦ M e.1 e.2 ≠ 0
  have hS_iff : ∀ e, e ∈ S ↔ M e.1 e.2 ≠ 0 := fun e ↦ by simp [S]
  have hS_card : S.card = p + q - 1 := by
    rw [← Set.ncard_coe_finset S, show (S : Set (Fin p × Fin q)) = M.entrySupport from by
      ext ⟨i, j⟩; simp [S, Matrix.mem_entrySupport], hM_card]
  let ab : Fin p × Fin q → ℝ × ℝ := fun e ↦
    ((n e.1 : ℝ) * α + (m e.2 : ℝ) * β, (n e.1 : ℝ) * α + (m e.2 : ℝ) * β + γ)
  let Ω : Set ℝ := ⋃ e ∈ S, L e.1 e.2
  let f : ℝ → ℂ := ∑ e ∈ S, (L e.1 e.2).indicator (fun _ ↦ (M e.1 e.2 : ℂ))
  have hΩ_vol : volume Ω = ENNReal.ofReal ((p + q - 1 : ℕ) * γ) := by
    rw [measure_biUnion_finset (fun _ _ _ _ h ↦ hL_disj h)
      fun e _ ↦ by rw [hL_eq]; exact isClosed_Icc.measurableSet]
    simp_rw [show ∀ e : Fin p × Fin q, volume (L e.1 e.2) = ENNReal.ofReal γ from
      fun e ↦ by rw [hL_eq]; simp [Real.volume_Icc],
      Finset.sum_const, nsmul_eq_mul, hS_card, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hα_side := automorphize_grid_side hp L I (fun i j ↦ (n i : ℝ) * α + (m j : ℝ) * β) t
    (lt_of_lt_of_le hγα (div_le_self hα.out.le (by exact_mod_cast Nat.succ_le_of_lt hq)))
    hL_eq (fun j ↦ (hI_eq j).1) hI_disj hLI (fun i j ↦ by
      have hni : ((n i : ℝ) * α : AddCircle α) = 0 := by
        rw [← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
      rw [AddCircle.coe_add, hni, zero_add, (hI_eq j).2])
    M S hS_iff (fun j ↦ by simpa using hM_dsa.2.1 j)
  let S' : Finset (Fin q × Fin p) := S.map ⟨Prod.swap, Prod.swap_injective⟩
  have hβ_side := automorphize_grid_side hq (fun j i ↦ L i j) J
    (fun j i ↦ (n i : ℝ) * α + (m j : ℝ) * β) s
    (lt_of_lt_of_le hγβ (div_le_self hβ.out.le (by exact_mod_cast Nat.succ_le_of_lt hp)))
    (fun j i ↦ hL_eq i j) (fun i ↦ (hJ_eq i).1) hJ_disj (fun j i ↦ hLJ i j) (fun j i ↦ by
      have hmj : ((m j : ℝ) * β : AddCircle β) = 0 := by
        rw [← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
      rw [AddCircle.coe_add, hmj, add_zero, (hJ_eq i).2])
    (fun j i ↦ M i j) S' (fun ⟨j, i⟩ ↦ by simp [S', S, Prod.swap])
    (fun i ↦ by simpa using hM_dsa.2.2 i)
  rw [show (∑ e ∈ S', (L e.2 e.1).indicator (fun _ ↦ (M e.2 e.1 : ℂ))) = f from by
      simp only [S', Finset.sum_map, Function.Embedding.coeFn_mk, Prod.swap, f],
    show (⋃ e ∈ S', L e.2 e.1) = Ω from by
      ext x; simp only [Ω, S', mem_iUnion, Finset.mem_map, Function.Embedding.coeFn_mk, exists_prop]
      exact ⟨fun ⟨⟨j, i⟩, ⟨⟨a, b⟩, hab, hsw⟩, hx⟩ ↦ ⟨(a, b), hab, by cases hsw; exact hx⟩,
        fun ⟨⟨i, j⟩, hij, hx⟩ ↦ ⟨(j, i), ⟨(i, j), hij, rfl⟩, hx⟩⟩] at hβ_side
  refine ⟨Ω, f, ⋃ j : Fin q, I j, A₂, ⋃ i : Fin p, J i, B₂, ⟨S.image ab, fun r hr ↦ ?_,
      fun r₁ hr₁ r₂ hr₂ hne ↦ ?_, ?_⟩, ?_, fun x hx ↦ by_contra fun hxΩ ↦ hx ?_, hΩ_vol,
    hA₁_e, hα_side.2, hA₁_v, hA₂_e, hA₂_v, hA_uni, hA_int, hB₁_e, hβ_side.2, hB₁_v, hB₂_e, hB₂_v,
    hB_uni, hB_int, hα_side.1, hβ_side.1⟩
  · rcases Finset.mem_image.mp hr with ⟨e, _, rfl⟩; exact le_add_of_nonneg_right hγ.le
  · dsimp only [Function.onFun]
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hr₁) with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hr₂) with ⟨e₂, _, rfl⟩
    rw [← hL_eq e₁.1 e₁.2, ← hL_eq e₂.1 e₂.2]; exact hL_disj fun h ↦ hne (congrArg ab h)
  · ext x; simp only [Ω, mem_iUnion, exists_prop, Finset.mem_image]
    exact ⟨fun ⟨e, he, hx⟩ ↦ ⟨ab e, ⟨e, he, rfl⟩, hL_eq e.1 e.2 ▸ hx⟩,
      fun ⟨_, ⟨e, he, rfl⟩, hx⟩ ↦ ⟨e, he, (hL_eq e.1 e.2).symm ▸ hx⟩⟩
  · rw [show f = fun x ↦ ∑ e ∈ S, (L e.1 e.2).indicator (fun _ ↦ (M e.1 e.2 : ℂ)) x from
      funext fun _ ↦ Finset.sum_apply _ _ _]
    exact Finset.measurable_sum S fun e _ ↦
      measurable_const.indicator (by rw [hL_eq]; exact measurableSet_Icc)
  · simp only [f, Finset.sum_apply]
    exact Finset.sum_eq_zero fun e he ↦ indicator_of_notMem
      (fun hxe ↦ hxΩ (mem_iUnion₂.mpr ⟨e, he, hxe⟩)) _

/-- **Sparse-support grid lemma**: for `0 < α, β` with `Irrational (α / β)`, positive coprime
`p, q`, and `0 < γ < min (α / q) (β / p)`, there exist an elementary set `Ω ⊆ ℝ` of measure
`(p + q - 1) * γ` and measurable `f` supported in `Ω` such that
`A = ((↑) '' Ω : Set (AddCircle α))` has measure `q * γ`, `B = ((↑) '' Ω : Set (AddCircle β))`
has measure `p * γ`, `automorphize_α f = p` a.e. on `A`, and `automorphize_β f = q` a.e. on `B`. -/
theorem lemFN1_2 {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] (hirr : Irrational (α / β))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    {γ : ℝ} (hγ : 0 < γ) (hγα : γ < α / q) (hγβ : γ < β / p) :
    ∃ (Ω : Set ℝ) (f : ℝ → ℂ) (A : Set (AddCircle α)) (B : Set (AddCircle β)),
      IsElementaryReal Ω ∧ Measurable f ∧ Function.support f ⊆ Ω ∧
      volume Ω = ENNReal.ofReal ((p + q - 1 : ℕ) * γ) ∧
      IsElementaryCircle α A ∧ ((↑) : ℝ → AddCircle α) '' Ω = A ∧
      volume A = ENNReal.ofReal (q * γ) ∧
      IsElementaryCircle β B ∧ ((↑) : ℝ → AddCircle β) '' Ω = B ∧
      volume B = ENNReal.ofReal (p * γ) ∧
      (∀ᵐ θ ∂volume.restrict A,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f θ = (p : ℂ)) ∧
      (∀ᵐ θ ∂volume.restrict B,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) f θ = (q : ℂ)) := by
  obtain ⟨Ω, f, A₁, _, B₁, _, hΩ_e, hf_m, hf_s, hΩ_v, hA_e, hΩ_A, hA_v, _, _, _, _,
    hB_e, hΩ_B, hB_v, _, _, _, _, hf_α, hf_β⟩ := lemFN1_2_aux hirr hp hq hcop hγ hγα hγβ
  exact ⟨Ω, f, A₁, B₁, hΩ_e, hf_m, hf_s, hΩ_v, hA_e, hΩ_A, hA_v, hB_e, hΩ_B, hB_v,
    ae_restrict_of_forall_mem hA_e.measurableSet hf_α,
    ae_restrict_of_forall_mem hB_e.measurableSet hf_β⟩

/-- **Small-support simultaneous tiling**: for `0 < α, β` with `Irrational (α / β)`, positive
coprime `p, q`, and `ε > 0`, there exist a closed measurable set `Ω ⊆ ℝ` and a measurable function
`f : ℝ → ℂ` supported in `Ω` with `volume Ω < ENNReal.ofReal (α + β - min (α / q) (β / p) + ε)`
and `SimultaneousTile f α β p q`. -/
theorem thmA2_5 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Set ℝ) (f : ℝ → ℂ),
      IsClosed Ω ∧ MeasurableSet Ω ∧ Measurable f ∧ Function.support f ⊆ Ω ∧
      volume Ω < ENNReal.ofReal (α + β - min (α / q) (β / p) + ε) ∧
      SimultaneousTile f α β p q := by
  have : Fact (0 < α) := ⟨hα⟩; have : Fact (0 < β) := ⟨hβ⟩
  let σ := min (α / q) (β / p)
  have hσ_pos : 0 < σ :=
    lt_min (div_pos hα (Nat.cast_pos.mpr hq)) (div_pos hβ (Nat.cast_pos.mpr hp))
  let γ := max (σ / 2) (σ - ε / 2)
  have hγ_pos : 0 < γ := lt_of_lt_of_le (half_pos hσ_pos) (le_max_left _ _)
  have hγ_lt_σ : γ < σ := max_lt (half_lt_self hσ_pos) (by linarith)
  have hγα : γ < α / q := hγ_lt_σ.trans_le (min_le_left _ _)
  have hγβ : γ < β / p := hγ_lt_σ.trans_le (min_le_right _ _)
  obtain ⟨Ω₁, f₁, A₁, A₂, B₁, B₂, hΩ₁_e, hf₁_m, hf₁_s, hΩ₁_v, _, hΩ₁_A, _, hA₂_e, hA₂_v,
    hA_uni, hA_int, _, hΩ₁_B, _, hB₂_e, hB₂_v, hB_uni, hB_int, hf₁_α, hf₁_β⟩ :=
    lemFN1_2_aux hirr hp hq hcop hγ_pos hγα hγβ
  have hA₂_pos_r : 0 < α - (q : ℝ) * γ := by
    have : (q : ℝ) * γ < α := (lt_div_iff₀' (Nat.cast_pos.mpr hq)).mp hγα; linarith
  have hB₂_pos_r : 0 < β - (p : ℝ) * γ := by
    have : (p : ℝ) * γ < β := (lt_div_iff₀' (Nat.cast_pos.mpr hp)).mp hγβ; linarith
  obtain ⟨M₁, hM₁⟩ := hΩ₁_e.bddAbove
  obtain ⟨Ω₂, f₂, hΩ₂_cl, _, hΩ₂_sub, hf₂_m, hf₂_s, hΩ₂_v, hΩ₂_A, hae_A₂, hΩ₂_B, hae_B₂⟩ :=
    lemFL1_2 hirr hA₂_e hB₂_e (by rw [hA₂_v]; exact ENNReal.ofReal_pos.mpr hA₂_pos_r)
      (by rw [hB₂_v]; exact ENNReal.ofReal_pos.mpr hB₂_pos_r)
      (measurable_const (a := (p : ℂ))) (measurable_const (a := (q : ℂ))) M₁
  let Ω := Ω₁ ∪ Ω₂; let f := f₁ + f₂
  have hΩ_lt : volume Ω < ENNReal.ofReal (α + β - σ + ε) := by
    have hsum_r : ((p + q - 1 : ℕ) : ℝ) * γ + ((α - (q : ℝ) * γ) + (β - (p : ℝ) * γ)) =
        α + β - γ := by
      have hpq1 : 1 ≤ p + q := by omega
      rw [Nat.cast_sub hpq1, Nat.cast_add, Nat.cast_one]; ring
    have hσαβ : σ ≤ α + β := (min_le_left _ _).trans
      ((div_le_self hα.le (by exact_mod_cast Nat.succ_le_of_lt hq)).trans
        (le_add_of_nonneg_right hβ.le))
    rw [measure_union (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        not_lt_of_ge (hM₁ hx₁) (mem_Ioi.mp (hΩ₂_sub hx₂))) hΩ₂_cl.measurableSet,
      hΩ₁_v, hΩ₂_v, hA₂_v, hB₂_v, ← ENNReal.ofReal_add hA₂_pos_r.le hB₂_pos_r.le,
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hγ_pos.le) (by positivity), hsum_r]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
      (by linarith [le_max_right (σ / 2) (σ - ε / 2)])
  have hf₁_fin : volume (Function.support f₁) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hΩ₁_v]; exact ENNReal.ofReal_ne_top) (measure_mono hf₁_s)
  have hf₂_fin : volume (Function.support f₂) ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [hΩ₂_v, hA₂_v, hB₂_v]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    (measure_mono hf₂_s)
  have hf_fin : volume (Function.support f) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hf₁_fin, hf₂_fin⟩)
    ((measure_mono (Function.support_add f₁ f₂)).trans (measure_union_le _ _))
  have hae_tile : ∀ {δ : ℝ} [Fact (0 < δ)] {C₁ C₂ : Set (AddCircle δ)} {c : ℂ},
      IsElementaryCircle δ C₂ → C₁ ∪ C₂ = Set.univ → volume (C₁ ∩ C₂) = 0 →
      ((↑) : ℝ → AddCircle δ) '' Ω₁ = C₁ → ((↑) : ℝ → AddCircle δ) '' Ω₂ = C₂ →
      (∀ θ ∈ C₁, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) f₁ θ = c) →
      (∀ᵐ θ ∂volume.restrict C₂,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) f₂ θ = c) →
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) f =ᵐ[volume]
        Function.const (AddCircle δ) c := by
    intro δ _ C₁ C₂ c hC₂ huni hinter himg₁ himg₂ h1 h2; rw [EventuallyEq, ae_iff]
    have h2_null : volume ({θ : AddCircle δ |
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) f₂ θ ≠ c} ∩ C₂) = 0 := by
      rw [← Measure.restrict_apply' hC₂.measurableSet, ← ae_iff]; exact h2
    have h_diff_null : volume {θ : AddCircle δ |
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) f θ ≠
          QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) f₁ θ +
            QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) f₂ θ} = 0 := by
      simpa only [Pi.add_apply] using ae_iff.mp
        (AddCircle.ae_automorphize_add_of_support_measure_ne_top (p := δ) hf₁_fin hf₂_fin)
    refine measure_mono_null (fun θ hθ ↦ ?_)
      (measure_union_null (measure_union_null h_diff_null h2_null) hinter)
    by_cases hsplit : QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) f θ =
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) f₁ θ +
          QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) f₂ θ
    · by_cases hC₁m : θ ∈ C₁ <;> by_cases hC₂m : θ ∈ C₂
      · exact Or.inr ⟨hC₁m, hC₂m⟩
      · exfalso; apply hθ
        rw [hsplit, h1 θ hC₁m, automorphize_zero_of_notMem_coe_image hf₂_s himg₂ hC₂m, add_zero]
        rfl
      · refine Or.inl (Or.inr ⟨fun h2θ ↦ hθ ?_, hC₂m⟩)
        rw [hsplit, automorphize_zero_of_notMem_coe_image hf₁_s himg₁ hC₁m, zero_add, h2θ]
        rfl
      · exact absurd (huni ▸ mem_univ θ) (by simp [hC₁m, hC₂m])
    · exact Or.inl (Or.inl hsplit)
  exact ⟨Ω, f, hΩ₁_e.isClosed.union hΩ₂_cl, (hΩ₁_e.isClosed.union hΩ₂_cl).measurableSet,
    hf₁_m.add hf₂_m, (Function.support_add f₁ f₂).trans
      (union_subset (hf₁_s.trans subset_union_left) (hf₂_s.trans subset_union_right)),
    hΩ_lt, (simultaneousTile_iff_automorphize_of_support_measure_ne_top hf_fin).mpr
      ⟨hae_tile hA₂_e hA_uni hA_int hΩ₁_A hΩ₂_A hf₁_α hae_A₂,
       hae_tile hB₂_e hB_uni hB_int hΩ₁_B hΩ₂_B hf₁_β hae_B₂⟩⟩

end IncommensurableSmallSupport

end Papers.arxiv_2211_16058
end
