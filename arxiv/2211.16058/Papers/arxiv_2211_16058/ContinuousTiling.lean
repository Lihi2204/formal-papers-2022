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

public import Papers.arxiv_2211_16058.ElementaryLifting

/-!
# Continuous Simultaneous Tilings Vanishing at Infinity

Continuous lifting lemma (`lemFC1_1`) and construction of continuous simultaneous tilings
vanishing at infinity with arbitrary complex levels for rationally independent step lengths
(`thmR25_1`), corresponding to Section 6 (Kolountzakis's problem) of Etkind & Lev,
*Functions tiling simultaneously with two arithmetic progressions*.

## Main declarations

- Continuous lifting lemma: `Papers.arxiv_2211_16058.lemFC1_1`.
- Continuous simultaneous tiling vanishing at infinity: `Papers.arxiv_2211_16058.thmR25_1`.
- Non-integrability & infinite-support corollaries (slow decay for non-proportional levels) and
  concrete witnesses:
  `Papers.arxiv_2211_16058.SimultaneousTile.not_integrable_of_not_isProportionalVec`,
  `Papers.arxiv_2211_16058.SimultaneousTile.volume_support_eq_top_of_bound`,
  `Papers.arxiv_2211_16058.thmR25_1_not_integrable`,
  `Papers.arxiv_2211_16058.exists_continuous_tendsto_zero_simultaneousTile_sqrt_two`,
  `Papers.arxiv_2211_16058.lemFC1_1_witness_sqrt_two`.

## Source correspondence

- : module overview
- : `Papers.arxiv_2211_16058.lemFC1_1`
- : `Papers.arxiv_2211_16058.thmR25_1`
-  (Section 6 remarks):
  `Papers.arxiv_2211_16058.SimultaneousTile.not_integrable_of_not_isProportionalVec`,
  `Papers.arxiv_2211_16058.SimultaneousTile.volume_support_eq_top_of_bound`,
  `Papers.arxiv_2211_16058.thmR25_1_not_integrable`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2211_16058

section ContinuousHelpers

private lemma sub_le_of_injOn_Ioo {α : ℝ} (hα : 0 < α) {S : Set ℝ}
    (hS : Set.InjOn ((↑) : ℝ → AddCircle α) S) {a b : ℝ} (hsub : Ioo a b ⊆ S) :
    b - a ≤ α := by
  by_contra hlt
  push Not at hlt
  let t : ℝ := (b - a - α) / 2
  have hx₁ : a + t ∈ Ioo a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hx₂ : a + t + α ∈ Ioo a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hcoe : ((a + t + α : ℝ) : AddCircle α) = ((a + t : ℝ) : AddCircle α) := by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have heq := hS (hsub hx₂) (hsub hx₁) hcoe
  linarith

private lemma mem_Icc_floor_ceil_add {δ x a b : ℝ} (hδ : 0 < δ) {k : ℤ}
    (hy : x + (k : ℝ) * δ ∈ Icc a b) :
    k ∈ Finset.Icc ⌊(a - x) / δ⌋ ⌈(b - x) / δ⌉ := by
  have h1 : ((⌊(a - x) / δ⌋ : ℤ) : ℝ) ≤ (k : ℝ) :=
    (Int.floor_le ((a - x) / δ)).trans ((div_le_iff₀ hδ).mpr (by linarith [hy.1]))
  have h2_le : (k : ℝ) ≤ (b - x) / δ := (le_div_iff₀ hδ).mpr (by linarith [hy.2])
  exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp h1, Int.le_ceil_iff.mpr (by linarith)⟩

private lemma mem_Icc_floor_ceil_sub {δ x a b : ℝ} (hδ : 0 < δ) {k : ℤ}
    (hy : x - (k : ℝ) * δ ∈ Icc a b) :
    k ∈ Finset.Icc ⌊(x - b) / δ⌋ ⌈(x - a) / δ⌉ := by
  have h1 : ((⌊(x - b) / δ⌋ : ℤ) : ℝ) ≤ (k : ℝ) :=
    (Int.floor_le ((x - b) / δ)).trans ((div_le_iff₀ hδ).mpr (by linarith [hy.2]))
  have h2_le : (k : ℝ) ≤ (x - a) / δ := (le_div_iff₀ hδ).mpr (by linarith [hy.1])
  exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp h1, Int.le_ceil_iff.mpr (by linarith)⟩

private lemma continuous_automorphize_of_support_subset_Icc {α : ℝ} [hα : Fact (0 < α)]
    {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ} (hsupp : Function.support g ⊆ Icc a b) :
    Continuous (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) g) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples α)).continuous_iff,
    continuous_iff_continuousAt]
  intro x₀
  let F₀ : Finset ℤ := Finset.Icc ⌊(a - (x₀ + 1)) / α⌋ ⌈(b - (x₀ - 1)) / α⌉
  have hcont_sum : ContinuousAt (fun y : ℝ ↦ ∑ k ∈ F₀, g (y + (k : ℝ) * α)) x₀ :=
    (continuous_finsetSum F₀ fun k _ ↦ hg.comp (continuous_id.add continuous_const)).continuousAt
  refine hcont_sum.congr (eventually_of_mem (isOpen_Ioo.mem_nhds
    ⟨by linarith, by linarith⟩ : Ioo (x₀ - 1) (x₀ + 1) ∈ 𝓝 x₀) fun y hy ↦ ?_)
  dsimp only [Function.comp_def]
  rw [AddCircle.automorphize_coe_eq_tsum_add_mul, tsum_eq_sum]
  intro k hk
  by_contra hne
  have hmem := hsupp hne
  have h1 : ((⌊(a - (x₀ + 1)) / α⌋ : ℤ) : ℝ) ≤ (k : ℝ) :=
    (Int.floor_le _).trans ((div_le_iff₀ hα.out).mpr (by linarith [hy.2, hmem.1]))
  have h2_le : (k : ℝ) ≤ (b - (x₀ - 1)) / α :=
    (le_div_iff₀ hα.out).mpr (by linarith [hy.1, hmem.2])
  exact hk (Finset.mem_Icc.mpr ⟨Int.cast_le.mp h1, Int.le_ceil_iff.mpr (by linarith)⟩)

private lemma exists_pos_add_coe_mem_open_of_compact_subset {β : ℝ}
    {K O : Set (AddCircle β)} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ ∈ K, ∀ t ∈ Ioo (-ε) ε, θ + (t : AddCircle β) ∈ O := by
  let f : AddCircle β × ℝ → AddCircle β := fun p ↦ p.1 + (p.2 : AddCircle β)
  have hf : Continuous f := continuous_fst.add ((AddCircle.continuous_mk' β).comp continuous_snd)
  have hsub : K ×ˢ {(0 : ℝ)} ⊆ f ⁻¹' O := by
    rintro ⟨θ, t⟩ ⟨hθ, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    simpa [f] using hKO hθ
  obtain ⟨U, V, _, hV_open, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton (hO.preimage hf) hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V rfl)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  exact ⟨ε, hε, fun θ hθ t ht ↦ by change f (θ, t) ∈ O; exact hUV ⟨hKU hθ, hball ht⟩⟩

private lemma exists_shift_seq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β))
    {ε : ℝ} (hε : 0 < ε) (r B : ℝ) (hB : 0 ≤ B) :
    ∃ m : ℕ → ℕ,
      (∀ j, r < (m j : ℝ) * α) ∧
      (∀ j, (m j : ℝ) * α + B < (m (j + 1) : ℝ) * α) ∧
      (∀ j, ∃ t ∈ Ioo (-ε) ε, ((m j : ℝ) * α : AddCircle β) = (t : AddCircle β)) := by
  have step : ∀ bound : ℝ, ∃ m : ℕ, bound < (m : ℝ) * α ∧
      ∃ t ∈ Ioo (-ε) ε, ((m : ℝ) * α : AddCircle β) = (t : AddCircle β) := fun bound ↦ by
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (bound / α)
    obtain ⟨m, t, hk₀m, ht, hcoe⟩ :=
      exists_nat_ge_coe_mul_mem_coe_Ioo hβ hirr (neg_lt_self hε) k₀
    have hk₀m' : (k₀ : ℝ) ≤ m := Nat.cast_le.mpr hk₀m
    exact ⟨m, ((div_lt_iff₀ hα).mp hk₀).trans_le (mul_le_mul_of_nonneg_right hk₀m' hα.le),
      t, ht, hcoe⟩
  let seq : ℕ → { m : ℕ // ∃ t ∈ Ioo (-ε) ε, ((m : ℝ) * α : AddCircle β) = (t : AddCircle β) } :=
    Nat.rec ⟨Classical.choose (step r), (Classical.choose_spec (step r)).2⟩
      fun _ prev ↦ let next := step ((prev.1 : ℝ) * α + B)
        ⟨Classical.choose next, (Classical.choose_spec next).2⟩
  have hsucc : ∀ j : ℕ, ((seq j).1 : ℝ) * α + B < ((seq (j + 1)).1 : ℝ) * α := fun j ↦
    (Classical.choose_spec (step (((seq j).1 : ℝ) * α + B))).1
  have hgt_r : ∀ j : ℕ, r < ((seq j).1 : ℝ) * α := fun j ↦ by
    induction j with
    | zero => exact (Classical.choose_spec (step r)).1
    | succ j ih => linarith [hsucc j]
  exact ⟨fun j ↦ (seq j).1, hgt_r, hsucc, fun j ↦ (seq j).2⟩

private noncomputable def trapezoid (a b η x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - a) / η) ((b - x) / η)))

private lemma trapezoid_nonneg (a b η x : ℝ) : 0 ≤ trapezoid a b η x := le_max_left _ _

private lemma trapezoid_le_one (a b η x : ℝ) : trapezoid a b η x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trapezoid_eq_zero_of_notMem_Ioo {a b η : ℝ} (hη : 0 < η) {x : ℝ}
    (hx : x ∉ Ioo a b) : trapezoid a b η x = 0 := by
  dsimp only [trapezoid]
  rw [max_eq_left_iff]
  refine (min_le_right _ _).trans ?_
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  exact hx.elim
    (fun h ↦ (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hη.le))
    (fun h ↦ (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hη.le))

private lemma trapezoid_eq_one_of_mem_Icc {a b η : ℝ} (hη : 0 < η) {x : ℝ}
    (hx : x ∈ Icc (a + η) (b - η)) : trapezoid a b η x = 1 := by
  dsimp only [trapezoid]
  rw [min_eq_left (le_min ((one_le_div hη).mpr (by linarith [hx.1]))
    ((one_le_div hη).mpr (by linarith [hx.2]))), max_eq_right zero_le_one]

private lemma continuous_trapezoid (a b η : ℝ) : Continuous (trapezoid a b η) :=
  show Continuous (fun x : ℝ ↦ max 0 (min 1 (min ((x - a) / η) ((b - x) / η)))) from by fun_prop

private lemma continuous_trapezoid_mul {α : ℝ} {A : Set (AddCircle α)} {φ : AddCircle α → ℂ}
    (hφ : ContinuousOn φ A) {M₀ : ℝ} (hbound : ∀ θ ∈ A, ‖φ θ‖ ≤ M₀)
    {a b η : ℝ} (hη : 0 < η) (hsub : ((↑) : ℝ → AddCircle α) '' Icc a b ⊆ A) :
    Continuous (fun x : ℝ ↦ (trapezoid a b η x : ℂ) * φ (x : AddCircle α)) := by
  let g : ℝ → ℂ := fun x ↦ (trapezoid a b η x : ℂ) * φ (x : AddCircle α)
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx_int : x₀ ∈ Ioo a b
  · have hcomp : ContinuousOn (fun x : ℝ ↦ φ (x : AddCircle α)) (Ioo a b) :=
      hφ.comp (AddCircle.continuous_mk' α).continuousOn
        (fun x hx ↦ hsub ⟨x, Ioo_subset_Icc_self hx, rfl⟩)
    exact (Complex.continuous_ofReal.continuousAt.comp
      (continuous_trapezoid a b η).continuousAt).mul
      (hcomp.continuousAt (isOpen_Ioo.mem_nhds hx_int))
  · by_cases hx_cl : x₀ ∈ Icc a b
    · have hg0 : (trapezoid a b η x₀ : ℂ) * φ (x₀ : AddCircle α) = 0 := by
        simp [trapezoid_eq_zero_of_notMem_Ioo hη hx_int]
      have hnorm_le : ∀ x : ℝ, ‖g x‖ ≤ trapezoid a b η x * M₀ := fun x ↦ by
        by_cases hx : x ∈ Icc a b
        · rw [show ‖g x‖ = trapezoid a b η x * ‖φ (x : AddCircle α)‖ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (trapezoid_nonneg a b η x)]]
          exact mul_le_mul_of_nonneg_left (hbound _ (hsub ⟨x, hx, rfl⟩))
            (trapezoid_nonneg a b η x)
        · have hx_not_Ioo : x ∉ Ioo a b := fun h ↦ hx (Ioo_subset_Icc_self h)
          rw [show g x = 0 by simp [g, trapezoid_eq_zero_of_notMem_Ioo hη hx_not_Ioo],
            trapezoid_eq_zero_of_notMem_Ioo hη hx_not_Ioo, zero_mul, norm_zero]
      have htend_bound : Tendsto (fun x : ℝ ↦ trapezoid a b η x * M₀) (𝓝 x₀) (𝓝 0) := by
        simpa [trapezoid_eq_zero_of_notMem_Ioo hη hx_int] using
          (((continuous_trapezoid a b η).mul_const M₀).continuousAt (x := x₀)).tendsto
      rw [ContinuousAt, hg0, tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_bound
        (fun x ↦ norm_nonneg (g x)) hnorm_le
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) x₀).congr
        (eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx_cl) fun x hx ↦ ?_)
      simp [trapezoid_eq_zero_of_notMem_Ioo hη (fun h ↦ hx (Ioo_subset_Icc_self h))]

private lemma tsum_sub_mul_eq_sum_automorphize {δ : ℝ} [hδ : Fact (0 < δ)]
    {x B_max : ℝ} {s : Finset ℕ} {f_part : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hsupp : ∀ m ∈ s, Function.support (f_part m) ⊆ Icc 0 B_max)
    (heq : ∀ k : ℤ, f (x - (k : ℝ) * δ) = ∑ m ∈ s, f_part m (x - (k : ℝ) * δ)) :
    Summable (fun k : ℤ ↦ ‖f (x - (k : ℝ) * δ)‖) ∧
      (∑' k : ℤ, f (x - (k : ℝ) * δ)) =
        ∑ m ∈ s, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ)
          (f_part m) (x : AddCircle δ) := by
  let S : Finset ℤ := Finset.Icc ⌊(x - B_max) / δ⌋ ⌈x / δ⌉
  have hpart_zero : ∀ m ∈ s, ∀ k : ℤ, k ∉ S → f_part m (x - (k : ℝ) * δ) = 0 :=
    fun m hm k hk ↦ by_contra fun hne ↦
      hk (by simpa only [sub_zero] using mem_Icc_floor_ceil_sub hδ.out (hsupp m hm hne))
  have hf_zero : ∀ k : ℤ, k ∉ S → f (x - (k : ℝ) * δ) = 0 := fun k hk ↦
    (heq k).trans (Finset.sum_eq_zero fun m hm ↦ hpart_zero m hm k hk)
  refine ⟨summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hf_zero k hk], ?_⟩
  rw [tsum_eq_sum (s := S) fun k hk ↦ hf_zero k hk]
  simp_rw [heq, Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [AddCircle.automorphize_coe_eq_tsum_sub_mul]
  exact (tsum_eq_sum (s := S) fun k hk ↦ hpart_zero m hm k hk).symm

private lemma automorphize_add_of_support_subset_Icc {δ : ℝ} [hδ : Fact (0 < δ)]
    {x B_max : ℝ} {g h : ℝ → ℂ}
    (hg : Function.support g ⊆ Icc 0 B_max) (hh : Function.support h ⊆ Icc 0 B_max) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) (fun y ↦ g y + h y)
        (x : AddCircle δ) =
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) g (x : AddCircle δ) +
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) h (x : AddCircle δ) := by
  have hsumm : ∀ (u : ℝ → ℂ), Function.support u ⊆ Icc 0 B_max →
      Summable (fun k : ℤ ↦ u (x + (k : ℝ) * δ)) := fun u hu ↦
    summable_of_ne_finset_zero (s := Finset.Icc ⌊(0 - x) / δ⌋ ⌈(B_max - x) / δ⌉)
      fun k hk ↦ by_contra fun hne ↦ hk (mem_Icc_floor_ceil_add hδ.out (hu hne))
  rw [AddCircle.automorphize_coe_eq_tsum_add_mul, AddCircle.automorphize_coe_eq_tsum_add_mul,
    AddCircle.automorphize_coe_eq_tsum_add_mul]
  exact (hsumm g hg).tsum_add (hsumm h hh)

end ContinuousHelpers

section ContinuousLifting

private lemma exists_eta_shrink (J_pos : Finset (ℝ × ℝ))
    (hJ_pos : ∀ q ∈ J_pos, q.1 < q.2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ (∀ q ∈ J_pos, 2 * η < q.2 - q.1) ∧ 2 * (J_pos.card : ℝ) * η < δ := by
  by_cases hJne : J_pos.Nonempty
  · obtain ⟨q₀, hq₀, hq₀_eq⟩ := J_pos.exists_mem_eq_inf' hJne fun q ↦ q.2 - q.1
    let d_min : ℝ := J_pos.inf' hJne fun q ↦ q.2 - q.1
    have hd_pos : 0 < d_min := by
      dsimp [d_min]; rw [hq₀_eq]; exact sub_pos.mpr (hJ_pos q₀ hq₀)
    let η : ℝ := min (d_min / 4) (δ / (4 * ((J_pos.card : ℝ) + 1)))
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos hδ (by positivity))
    refine ⟨η, hη_pos, fun q hq ↦ ?_, ?_⟩
    · have hle : d_min ≤ q.2 - q.1 := J_pos.inf'_le (fun p ↦ p.2 - p.1) hq
      linarith [min_le_left (d_min / 4) (δ / (4 * ((J_pos.card : ℝ) + 1)))]
    · have h1 : 2 * (J_pos.card : ℝ) * η ≤
          2 * (J_pos.card : ℝ) * (δ / (4 * ((J_pos.card : ℝ) + 1))) := by
        gcongr; exact min_le_right _ _
      have h2 : 2 * (J_pos.card : ℝ) * (δ / (4 * ((J_pos.card : ℝ) + 1))) < δ := by
        rw [show 2 * (J_pos.card : ℝ) * (δ / (4 * ((J_pos.card : ℝ) + 1))) =
            δ * (2 * (J_pos.card : ℝ)) / (4 * ((J_pos.card : ℝ) + 1)) by ring,
          div_lt_iff₀ (by positivity)]
        nlinarith
      exact h1.trans_lt h2
  · refine ⟨δ / 2, half_pos hδ, fun q hq ↦ absurd ⟨q, hq⟩ hJne, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hJne]
    simpa using hδ

private lemma volume_biUnion_edge_lt {α : ℝ} [Fact (0 < α)] (J_pos : Finset (ℝ × ℝ))
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hsum : 2 * (J_pos.card : ℝ) * η < δ) :
    volume (((↑) : ℝ → AddCircle α) ''
        (⋃ q ∈ J_pos, (Icc q.1 (q.1 + η) ∪ Icc (q.2 - η) q.2))) < ENNReal.ofReal δ := by
  let S_edge : Set ℝ := ⋃ q ∈ J_pos, (Icc q.1 (q.1 + η) ∪ Icc (q.2 - η) q.2)
  calc volume (((↑) : ℝ → AddCircle α) '' S_edge)
      ≤ volume S_edge := AddCircle.measure_coe_image_le S_edge
    _ ≤ ∑ q ∈ J_pos, volume (Icc q.1 (q.1 + η) ∪ Icc (q.2 - η) q.2) :=
        measure_biUnion_finset_le J_pos _
    _ ≤ ∑ q ∈ J_pos, (volume (Icc q.1 (q.1 + η)) + volume (Icc (q.2 - η) q.2)) :=
        Finset.sum_le_sum fun _ _ ↦ measure_union_le _ _
    _ = ENNReal.ofReal (2 * (J_pos.card : ℝ) * η) := by
        simp only [Real.volume_Icc, Finset.sum_const, nsmul_eq_mul, add_sub_cancel_left,
          sub_sub_cancel]
        rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring
    _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hsum

private lemma lemFC1_1_base {α : ℝ} [hα : Fact (0 < α)] {A : Set (AddCircle α)}
    (hA : IsElementaryCircle α A) {φ : AddCircle α → ℂ} (hφ : ContinuousOn φ A)
    {δ : ℝ} (hδ : 0 < δ) {U₀ : Set ℝ} (hU₀_elem : IsElementaryReal U₀)
    (hU₀_img : ((↑) : ℝ → AddCircle α) '' U₀ = A)
    (hU₀_inj : Set.InjOn ((↑) : ℝ → AddCircle α) (interior U₀)) :
    ∃ (f₀ : ℝ → ℂ) (A' : Set (AddCircle α)) (M₀ : ℝ),
      0 < M₀ ∧ Continuous f₀ ∧ Function.support f₀ ⊆ interior U₀ ∧ (∀ x, ‖f₀ x‖ ≤ M₀) ∧
      IsElementaryCircle α A' ∧ A' ⊆ A ∧ volume (A \ A') < ENNReal.ofReal δ ∧
      (∀ θ ∈ A', QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f₀ θ = φ θ) := by
  obtain ⟨J, hJ_le, hJ_disj, hU₀_eq⟩ := (isElementaryReal_iff U₀).mp hU₀_elem
  have hU₀_int : interior U₀ = ⋃ q ∈ J, Ioo q.1 q.2 := by
    rw [hU₀_eq]; exact interior_biUnion_Icc_eq hJ_disj
  obtain ⟨R₀, hR₀⟩ := (hA.isCompact.image_of_continuousOn hφ).isBounded.subset_closedBall (0 : ℂ)
  let M₀ : ℝ := max R₀ 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hφ_bound : ∀ θ ∈ A, ‖φ θ‖ ≤ M₀ := fun θ hθ ↦ by
    have hmem : φ θ ∈ Metric.closedBall (0 : ℂ) R₀ := hR₀ ⟨θ, hθ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R₀ 1)
  let J_pos : Finset (ℝ × ℝ) := J.filter fun q ↦ q.1 < q.2
  obtain ⟨η, hη_pos, hη_len, hη_sum⟩ :=
    exists_eta_shrink J_pos (fun q hq ↦ (Finset.mem_filter.mp hq).2) hδ
  let g_term : (ℝ × ℝ) → ℝ → ℂ := fun q x ↦ (trapezoid q.1 q.2 η x : ℂ) * φ (x : AddCircle α)
  let f₀ : ℝ → ℂ := fun x ↦ ∑ q ∈ J_pos, g_term q x
  have hq_sub_A : ∀ q ∈ J, ((↑) : ℝ → AddCircle α) '' Icc q.1 q.2 ⊆ A := fun q hqJ ↦ by
    rw [← hU₀_img, hU₀_eq]
    exact image_mono (subset_biUnion_of_mem (u := fun p : ℝ × ℝ ↦ Icc p.1 p.2) hqJ)
  have hf₀_cont : Continuous f₀ := continuous_finsetSum J_pos fun q hq ↦
    continuous_trapezoid_mul hφ hφ_bound hη_pos (hq_sub_A q (Finset.mem_filter.mp hq).1)
  have hf₀_supp : Function.support f₀ ⊆ interior U₀ := fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_contra hx_not
    exact hx (Finset.sum_eq_zero fun q hq ↦ by
      have hx_not_Ioo : x ∉ Ioo q.1 q.2 := fun h ↦
        hx_not (hU₀_int ▸ mem_iUnion₂.mpr ⟨q, (Finset.mem_filter.mp hq).1, h⟩)
      simp [g_term, trapezoid_eq_zero_of_notMem_Ioo hη_pos hx_not_Ioo])
  have hf₀_bound : ∀ x : ℝ, ‖f₀ x‖ ≤ M₀ := fun x ↦ by
    by_cases hx : ∃ q₀ ∈ J_pos, x ∈ Ioo q₀.1 q₀.2
    · rcases hx with ⟨q₀, hq₀, hxq₀⟩
      have hq₀J : q₀ ∈ J := (Finset.mem_filter.mp hq₀).1
      have hfx : f₀ x = g_term q₀ x := Finset.sum_eq_single q₀
        (fun q hq hne ↦ by
          have hx_not_Ioo : x ∉ Ioo q.1 q.2 := fun h ↦
            (hJ_disj (Finset.mem_filter.mp hq).1 hq₀J hne).le_bot
              ⟨Ioo_subset_Icc_self h, Ioo_subset_Icc_self hxq₀⟩
          simp [g_term, trapezoid_eq_zero_of_notMem_Ioo hη_pos hx_not_Ioo])
        (fun h ↦ absurd hq₀ h)
      rw [hfx]
      calc ‖g_term q₀ x‖ = trapezoid q₀.1 q₀.2 η x * ‖φ (x : AddCircle α)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (trapezoid_nonneg _ _ _ _)]
        _ ≤ 1 * M₀ := mul_le_mul (trapezoid_le_one _ _ _ _)
            (hφ_bound _ (hq_sub_A q₀ hq₀J ⟨x, Ioo_subset_Icc_self hxq₀, rfl⟩))
            (norm_nonneg _) zero_le_one
        _ = M₀ := one_mul M₀
    · push Not at hx
      have hfx0 : f₀ x = 0 := Finset.sum_eq_zero fun q hq ↦ by
        simp [g_term, trapezoid_eq_zero_of_notMem_Ioo hη_pos (hx q hq)]
      rw [hfx0, norm_zero]
      exact hM₀_pos.le
  let U'₀ : Set ℝ := ⋃ q ∈ J_pos, Icc (q.1 + η) (q.2 - η)
  let A' : Set (AddCircle α) := ((↑) : ℝ → AddCircle α) '' U'₀
  have hU'₀_sub_int : U'₀ ⊆ interior U₀ := fun x hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨q, hq, hxq⟩
    exact hU₀_int ▸ mem_iUnion₂.mpr
      ⟨q, (Finset.mem_filter.mp hq).1, ⟨by linarith [hxq.1], by linarith [hxq.2]⟩⟩
  have hf₀_on_U'₀ : ∀ x ∈ U'₀, f₀ x = φ (x : AddCircle α) := fun x hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨q₀, hq₀, hxq₀⟩
    have hq₀J : q₀ ∈ J := (Finset.mem_filter.mp hq₀).1
    have hfx : f₀ x = g_term q₀ x := Finset.sum_eq_single q₀
      (fun q hq hne ↦ by
        have hx_not_Ioo : x ∉ Ioo q.1 q.2 := fun h ↦
          (hJ_disj (Finset.mem_filter.mp hq).1 hq₀J hne).le_bot
            ⟨Ioo_subset_Icc_self h, ⟨by linarith [hxq₀.1], by linarith [hxq₀.2]⟩⟩
        simp [g_term, trapezoid_eq_zero_of_notMem_Ioo hη_pos hx_not_Ioo])
      (fun h ↦ absurd hq₀ h)
    rw [hfx]
    simp [g_term, trapezoid_eq_one_of_mem_Icc hη_pos hxq₀]
  have hauto_f₀ : ∀ θ ∈ A',
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f₀ θ = φ θ := by
    rintro _ ⟨x, hxU'₀, rfl⟩
    rw [AddCircle.automorphize_coe_eq_tsum_add_mul]
    refine (tsum_eq_single (0 : ℤ) fun k hk ↦ by_contra fun hne ↦ ?_).trans
      (by simpa using hf₀_on_U'₀ x hxU'₀)
    have hcoe : ((x + (k : ℝ) * α : ℝ) : AddCircle α) = (x : AddCircle α) := by
      rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
        smul_zero, add_zero]
    have heq := hU₀_inj (hf₀_supp hne) (hU'₀_sub_int hxU'₀) hcoe
    exact hk (Int.cast_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hα.out.ne'))
  have hA'_elem : IsElementaryCircle α A' := by
    let shrink : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 + η, q.2 - η)
    refine (isElementaryCircle_iff α A').mpr ⟨J_pos.image shrink, fun p hp ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hq_len : q.2 - q.1 ≤ α := sub_le_of_injOn_Ioo hα.out hU₀_inj
        (fun _ hx ↦ hU₀_int ▸ mem_iUnion₂.mpr ⟨q, (Finset.mem_filter.mp hq).1, hx⟩)
      have h2η := hη_len q hq
      exact ⟨by linarith, by linarith⟩
    · intro p₁ hp₁ p₂ hp₂ hpne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨q₂, hq₂, rfl⟩
      have hq₁J : q₁ ∈ J := (Finset.mem_filter.mp hq₁).1
      have hq₂J : q₂ ∈ J := (Finset.mem_filter.mp hq₂).1
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx_eq⟩
      have hx₁_int : x₁ ∈ interior U₀ := hU₀_int ▸ mem_iUnion₂.mpr
        ⟨q₁, hq₁J, ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩⟩
      have hx₂_int : x₂ ∈ interior U₀ := hU₀_int ▸ mem_iUnion₂.mpr
        ⟨q₂, hq₂J, ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩⟩
      have hx_eq' := hU₀_inj hx₁_int hx₂_int hx_eq.symm
      exact (hJ_disj hq₁J hq₂J fun h ↦ hpne (congrArg shrink h)).le_bot
        ⟨⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩,
         ⟨by linarith [hx₂.1, hx_eq'], by linarith [hx₂.2, hx_eq']⟩⟩
    · ext θ
      simp only [A', U'₀, mem_image, mem_iUnion, exists_prop, Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨q, hq, hxq⟩, rfl⟩; exact ⟨shrink q, ⟨q, hq, rfl⟩, x, hxq, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, x, hxq, rfl⟩; exact ⟨x, ⟨q, hq, hxq⟩, rfl⟩
  have hdiff_lt : volume (A \ A') < ENNReal.ofReal δ := by
    let S_pt : Set (AddCircle α) := ⋃ q ∈ J \ J_pos, ({(q.1 : AddCircle α)} : Set (AddCircle α))
    let S_edge : Set ℝ := ⋃ q ∈ J_pos, (Icc q.1 (q.1 + η) ∪ Icc (q.2 - η) q.2)
    have hdiff_sub : A \ A' ⊆ S_pt ∪ ((↑) : ℝ → AddCircle α) '' S_edge := by
      rintro θ ⟨hθA, hθA'⟩
      rw [← hU₀_img, hU₀_eq] at hθA
      rcases hθA with ⟨x, hxU, rfl⟩
      rcases mem_iUnion₂.mp hxU with ⟨q, hqJ, hxq⟩
      by_cases hq_pos : q ∈ J_pos
      · refine Or.inr ⟨x, mem_iUnion₂.mpr ⟨q, hq_pos, ?_⟩, rfl⟩
        by_contra hnot
        simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at hnot
        exact hθA' ⟨x, mem_iUnion₂.mpr ⟨q, hq_pos,
          ⟨hnot.1.elim (fun _ ↦ by linarith [hxq.1]) le_of_lt,
           hnot.2.elim le_of_lt (fun _ ↦ by linarith [hxq.2])⟩⟩, rfl⟩
      · have hq_eq : q.1 = q.2 := le_antisymm (hJ_le q hqJ)
          (not_lt.mp fun hlt ↦ hq_pos (Finset.mem_filter.mpr ⟨hqJ, hlt⟩))
        exact Or.inl (mem_iUnion₂.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hqJ, hq_pos⟩,
          by simp [show x = q.1 by linarith [hxq.1, hxq.2, hq_eq]]⟩)
    have hS_pt0 : volume S_pt = 0 :=
      measure_finite_addCircle ((J \ J_pos).finite_toSet.biUnion fun _ _ ↦ finite_singleton _)
    calc volume (A \ A')
        ≤ volume (S_pt ∪ ((↑) : ℝ → AddCircle α) '' S_edge) := measure_mono hdiff_sub
      _ ≤ volume S_pt + volume (((↑) : ℝ → AddCircle α) '' S_edge) := measure_union_le _ _
      _ = volume (((↑) : ℝ → AddCircle α) '' S_edge) := by rw [hS_pt0, zero_add]
      _ < ENNReal.ofReal δ := volume_biUnion_edge_lt J_pos hη_pos hδ hη_sum
  exact ⟨f₀, A', M₀, hM₀_pos, hf₀_cont, hf₀_supp, hf₀_bound, hA'_elem,
    hU₀_img ▸ image_mono (hU'₀_sub_int.trans interior_subset), hdiff_lt, hauto_f₀⟩

/-- **Continuous lifting lemma**: for `0 < α, β` with `Irrational (α / β)`, any elementary set
`A ⊆ AddCircle α`, continuous function `φ` on `A`, `δ > 0`, nonempty open interval
`((↑) '' Ioo u v) ⊆ AddCircle β`, and `r : ℝ`, there exist an elementary set `U ⊆ (r, ∞)`, a
continuous function `f : ℝ → ℂ` supported in `U`, and an elementary subset `A' ⊆ A` such that
`((↑) '' U) = A`, `((↑) '' U : Set (AddCircle β)) ⊆ ((↑) '' Ioo u v)`, `‖f x‖ ≤ δ` everywhere,
`volume (A \ A') < ENNReal.ofReal δ`, and `QuotientAddGroup.automorphize f = φ` pointwise on
`A'`. -/
theorem lemFC1_1 {α β : ℝ} [hα : Fact (0 < α)] (hβ : 0 < β) (hirr : Irrational (α / β))
    {A : Set (AddCircle α)} (hA : IsElementaryCircle α A) {φ : AddCircle α → ℂ}
    (hφ : ContinuousOn φ A) {δ : ℝ} (hδ : 0 < δ) {u v : ℝ} (huv : u < v) (r : ℝ) :
    ∃ (U : Set ℝ) (f : ℝ → ℂ) (A' : Set (AddCircle α)),
      IsElementaryReal U ∧ U ⊆ Ioi r ∧
      ((↑) : ℝ → AddCircle α) '' U = A ∧
      ((↑) : ℝ → AddCircle β) '' U ⊆ ((↑) : ℝ → AddCircle β) '' Ioo u v ∧
      Continuous f ∧ Function.support f ⊆ U ∧ (∀ x, ‖f x‖ ≤ δ) ∧
      IsElementaryCircle α A' ∧ A' ⊆ A ∧ volume (A \ A') < ENNReal.ofReal δ ∧
      (∀ θ ∈ A', QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f θ = φ θ) := by
  obtain ⟨U₀, hU₀_elem, hU₀_sub, hU₀_img, hU₀_inj, hU₀_β⟩ := lemFL1_1 hα.out hβ hirr hA huv 0
  obtain ⟨f₀, A', M₀, _, hf₀_cont, hf₀_supp, hf₀_bound, hA'_elem, hA'_sub, hdiff_lt, hauto_f₀⟩ :=
    lemFC1_1_base hA hφ hδ hU₀_elem hU₀_img hU₀_inj
  obtain ⟨J, hJ_le, hJ_disj, hU₀_eq⟩ := (isElementaryReal_iff U₀).mp hU₀_elem
  let N : ℕ := ⌊M₀ / δ⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hM₀_le_Nδ : M₀ ≤ (N : ℝ) * δ :=
    ((div_lt_iff₀ hδ).mp (by simpa [N] using Nat.lt_floor_add_one (M₀ / δ))).le
  obtain ⟨ε, hε_pos, hε_shift⟩ := exists_pos_add_coe_mem_open_of_compact_subset
    (hU₀_elem.isCompact.image (AddCircle.continuous_mk' β))
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo) hU₀_β
  obtain ⟨B₀, hB₀⟩ := hU₀_elem.bddAbove
  let B : ℝ := max B₀ 1
  have hB_nonneg : 0 ≤ B := le_trans zero_le_one (le_max_right B₀ 1)
  obtain ⟨m, hm_gt, hm_step, hm_circle⟩ := exists_shift_seq hα.out hβ hirr hε_pos r B hB_nonneg
  let shiftPair : Fin N → ℝ × ℝ → ℝ × ℝ := fun j q ↦
    (q.1 + (m j.1 : ℝ) * α, q.2 + (m j.1 : ℝ) * α)
  let U_j : Fin N → Set ℝ := fun j ↦ (fun x ↦ x + (m j.1 : ℝ) * α) '' U₀
  let U : Set ℝ := ⋃ j : Fin N, U_j j
  have hm_lt : ∀ {a b : ℕ}, a < b → (m a : ℝ) * α + B < (m b : ℝ) * α := fun {a b} hab ↦
    Nat.le_induction (hm_step a) (fun k _ ih ↦ ih.trans (by linarith [hm_step k, hB_nonneg])) b
      (Nat.succ_le_of_lt hab)
  have hU_sep : ∀ {j₁ j₂ : Fin N}, j₁ < j₂ → ∀ x₁ ∈ U_j j₁, ∀ x₂ ∈ U_j j₂, x₁ < x₂ := by
    rintro j₁ j₂ hlt _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    have hy₁_le : y₁ ≤ B := (hB₀ hy₁).trans (le_max_left B₀ 1)
    have hy₂_pos : 0 < y₂ := mem_Ioi.mp (hU₀_sub hy₂)
    linarith [hm_lt hlt]
  have hU_elem : IsElementaryReal U := by
    let pairs : Finset (ℝ × ℝ) := (Finset.univ ×ˢ J).image fun e : Fin N × (ℝ × ℝ) ↦
      shiftPair e.1 e.2
    have hdisj_pairs : (pairs : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) := by
      intro p₁ hp₁ p₂ hp₂ hpne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨⟨j₁, q₁⟩, hjq₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨⟨j₂, q₂⟩, hjq₂, rfl⟩
      have hq₁J : q₁ ∈ J := (Finset.mem_product.mp hjq₁).2
      have hq₂J : q₂ ∈ J := (Finset.mem_product.mp hjq₂).2
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      dsimp only [shiftPair] at hx₁ hx₂
      by_cases hj_eq : j₁ = j₂
      · subst hj_eq
        have hq_ne : q₁ ≠ q₂ := fun h ↦ hpne (by dsimp only; rw [h])
        have hmem1 : x - (m j₁.1 : ℝ) * α ∈ Icc q₁.1 q₁.2 :=
          ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
        have hmem2 : x - (m j₁.1 : ℝ) * α ∈ Icc q₂.1 q₂.2 :=
          ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
        exact Set.disjoint_left.mp (hJ_disj hq₁J hq₂J hq_ne) hmem1 hmem2
      · have hx₁_mem : x ∈ U_j j₁ := ⟨x - (m j₁.1 : ℝ) * α,
          hU₀_eq ▸ mem_iUnion₂.mpr ⟨q₁, hq₁J, ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩⟩, by ring⟩
        have hx₂_mem : x ∈ U_j j₂ := ⟨x - (m j₂.1 : ℝ) * α,
          hU₀_eq ▸ mem_iUnion₂.mpr ⟨q₂, hq₂J, ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩⟩, by ring⟩
        exact lt_irrefl x ((lt_or_gt_of_ne hj_eq).elim
          (fun h ↦ hU_sep h x hx₁_mem x hx₂_mem) (fun h ↦ hU_sep h x hx₂_mem x hx₁_mem))
    refine (isElementaryReal_iff U).mpr ⟨pairs, fun p hp ↦ ?_, hdisj_pairs, ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨⟨j, q⟩, hjq, rfl⟩
      dsimp [shiftPair]; linarith [hJ_le q (Finset.mem_product.mp hjq).2]
    · ext x
      simp only [U, U_j, hU₀_eq, mem_iUnion, mem_image, exists_prop, pairs, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, y, ⟨q, hqJ, hyq⟩, rfl⟩
        exact ⟨shiftPair j q, ⟨⟨j, q⟩, hqJ, rfl⟩, ⟨by linarith [hyq.1], by linarith [hyq.2]⟩⟩
      · rintro ⟨_, ⟨⟨j, q⟩, hqJ, rfl⟩, hxq⟩
        exact ⟨j, x - (m j.1 : ℝ) * α, ⟨q, hqJ, ⟨by linarith [hxq.1], by linarith [hxq.2]⟩⟩,
          by ring⟩
  have hU_sub : U ⊆ Ioi r := fun x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨j, y, hyU₀, rfl⟩
    change r < y + (m j.1 : ℝ) * α
    linarith [hm_gt j.1, mem_Ioi.mp (hU₀_sub hyU₀)]
  have hU_img_α : ((↑) : ℝ → AddCircle α) '' U = A := by
    have hU_j_img : ∀ j : Fin N, ((↑) : ℝ → AddCircle α) '' U_j j = A := fun j ↦ by
      rw [← hU₀_img]; ext θ; simp only [U_j, mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by simp [← nsmul_eq_mul]⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨y + (m j.1 : ℝ) * α, ⟨y, hy, rfl⟩, by simp [← nsmul_eq_mul]⟩
    ext θ; simp only [U, mem_image, mem_iUnion]
    constructor
    · rintro ⟨x, ⟨j, hxj⟩, rfl⟩; exact (hU_j_img j) ▸ ⟨x, hxj, rfl⟩
    · intro hθ
      rcases (hU_j_img ⟨0, hN_pos⟩).symm ▸ hθ with ⟨x, hx0, rfl⟩
      exact ⟨x, ⟨⟨0, hN_pos⟩, hx0⟩, rfl⟩
  have hU_img_β : ((↑) : ℝ → AddCircle β) '' U ⊆ ((↑) : ℝ → AddCircle β) '' Ioo u v := by
    rintro _ ⟨x, hxU, rfl⟩
    rcases mem_iUnion.mp hxU with ⟨j, y, hyU₀, rfl⟩
    rcases hm_circle j.1 with ⟨t, ht, hcoe⟩
    rw [AddCircle.coe_add, hcoe]
    exact hε_shift (y : AddCircle β) ⟨y, hyU₀, rfl⟩ t ht
  let f : ℝ → ℂ := fun x ↦ (N : ℂ)⁻¹ * ∑ j : Fin N, f₀ (x - (m j.1 : ℝ) * α)
  have hf_cont : Continuous f := continuous_const.mul
    (continuous_finsetSum Finset.univ fun j _ ↦ hf₀_cont.comp (continuous_id.sub continuous_const))
  have hf_supp : Function.support f ⊆ U := fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_contra hxU
    apply hx
    simp only [f]
    rw [Finset.sum_eq_zero fun j _ ↦ by_contra fun hne ↦
        hxU (mem_iUnion.mpr ⟨j, x - (m j.1 : ℝ) * α, interior_subset (hf₀_supp hne), by ring⟩),
      mul_zero]
  have hf_bound : ∀ x : ℝ, ‖f x‖ ≤ δ := fun x ↦ by
    by_cases hx : ∃ j₀ : Fin N, x ∈ U_j j₀
    · rcases hx with ⟨j₀, hxj₀⟩
      have hsum_eq : (∑ j : Fin N, f₀ (x - (m j.1 : ℝ) * α)) = f₀ (x - (m j₀.1 : ℝ) * α) :=
        Finset.sum_eq_single j₀
          (fun j _ hne ↦ by_contra fun hne0 ↦
            have hxj : x ∈ U_j j := ⟨x - (m j.1 : ℝ) * α, interior_subset (hf₀_supp hne0), by ring⟩
            lt_irrefl x ((lt_or_gt_of_ne hne).elim
              (fun h ↦ hU_sep h x hxj x hxj₀) (fun h ↦ hU_sep h x hxj₀ x hxj)))
          (fun h ↦ absurd (Finset.mem_univ j₀) h)
      rw [show f x = (N : ℂ)⁻¹ * f₀ (x - (m j₀.1 : ℝ) * α) by simp [f, hsum_eq], norm_mul,
        norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖f₀ (x - (m j₀.1 : ℝ) * α)‖
          ≤ (N : ℝ)⁻¹ * M₀ := mul_le_mul_of_nonneg_left (hf₀_bound _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * δ) := mul_le_mul_of_nonneg_left hM₀_le_Nδ (by positivity)
        _ = δ := by field_simp [(Nat.cast_pos.mpr hN_pos).ne']
    · push Not at hx
      have hzero : ∀ j : Fin N, f₀ (x - (m j.1 : ℝ) * α) = 0 := fun j ↦ by_contra fun hne ↦
        hx j ⟨x - (m j.1 : ℝ) * α, interior_subset (hf₀_supp hne), by ring⟩
      simp [f, hzero, hδ.le]
  have hauto_f : ∀ θ ∈ A',
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f θ = φ θ := by
    intro θ hθ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    let term : Fin N → ℝ → ℂ := fun j y ↦ f₀ (y - (m j.1 : ℝ) * α)
    rw [show f = fun y ↦ (N : ℂ)⁻¹ * ∑ j : Fin N, term j y from rfl,
      QuotientAddGroup.automorphize_mul_comp_mk (fun _ ↦ (N : ℂ)⁻¹)
        (fun y ↦ ∑ j : Fin N, term j y)]
    have hterm_sum : ∀ j : Fin N, Summable (fun k : ℤ ↦ term j (x + (k : ℝ) * α)) := fun j ↦
      summable_of_ne_finset_zero
        (s := Finset.Icc ⌊(0 - (x - (m j.1 : ℝ) * α)) / α⌋
          ⌈(B - (x - (m j.1 : ℝ) * α)) / α⌉)
        fun k hk ↦ by_contra fun hne ↦ by
          have hmem := interior_subset (hf₀_supp hne)
          exact hk (mem_Icc_floor_ceil_add hα.out (by
            have h1 : 0 ≤ x + (k : ℝ) * α - (m j.1 : ℝ) * α := (mem_Ioi.mp (hU₀_sub hmem)).le
            have h2 : x + (k : ℝ) * α - (m j.1 : ℝ) * α ≤ B := (hB₀ hmem).trans (le_max_left B₀ 1)
            exact ⟨by linarith, by linarith⟩))
    rw [show (fun y ↦ ∑ j : Fin N, term j y) = ∑ j : Fin N, term j by ext y; simp,
      AddCircle.automorphize_finset_sum_of_summable Finset.univ fun j _ ↦ hterm_sum j]
    have hterm_auto : ∀ j : Fin N,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) (term j) (x : AddCircle α) =
          φ (x : AddCircle α) := fun j ↦ by
      have heq := congrFun (AddCircle.automorphize_comp_sub_int_mul α f₀ (m j.1 : ℤ))
        (x : AddCircle α)
      rw [show term j = fun y ↦ f₀ (y - ((m j.1 : ℤ) : ℝ) * α) from rfl, heq]
      exact hauto_f₀ (x : AddCircle α) hθ
    simp_rw [hterm_auto, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'), one_mul]
  exact ⟨U, f, A', hU_elem, hU_sub, hU_img_α, hU_img_β, hf_cont, hf_supp, hf_bound,
    hA'_elem, hA'_sub, hdiff_lt, hauto_f⟩

end ContinuousLifting

section GapFilling

private lemma isElementaryCircle_union_of_disjoint {α : ℝ} {A B : Set (AddCircle α)}
    (hA : IsElementaryCircle α A) (hB : IsElementaryCircle α B) (hdisj : Disjoint A B) :
    IsElementaryCircle α (A ∪ B) := by
  classical
  obtain ⟨I, hI_len, hI_disj, rfl⟩ := (isElementaryCircle_iff α A).mp hA
  obtain ⟨J, hJ_len, hJ_disj, rfl⟩ := (isElementaryCircle_iff α B).mp hB
  refine (isElementaryCircle_iff α _).mpr ⟨I ∪ J, fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_, ?_⟩
  · exact (Finset.mem_union.mp hp).elim (hI_len p) (hJ_len p)
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hpI | hpJ <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hqI | hqJ
    · exact hI_disj hpI hqI hpq
    · exact hdisj.mono
        (subset_biUnion_of_mem (u := fun r : ℝ × ℝ ↦ ((↑) : ℝ → AddCircle α) '' Icc r.1 r.2) hpI)
        (subset_biUnion_of_mem (u := fun r : ℝ × ℝ ↦ ((↑) : ℝ → AddCircle α) '' Icc r.1 r.2) hqJ)
    · exact hdisj.symm.mono
        (subset_biUnion_of_mem (u := fun r : ℝ × ℝ ↦ ((↑) : ℝ → AddCircle α) '' Icc r.1 r.2) hpJ)
        (subset_biUnion_of_mem (u := fun r : ℝ × ℝ ↦ ((↑) : ℝ → AddCircle α) '' Icc r.1 r.2) hqI)
    · exact hJ_disj hpJ hqJ hpq
  · ext θ; simp [or_and_right, exists_or]

private lemma exists_notMem_of_measure_lt {α : ℝ} [Fact (0 < α)] {C : Set (AddCircle α)}
    (hC : volume C < ENNReal.ofReal α) : ∃ t₀ : ℝ, (t₀ : AddCircle α) ∉ C := by
  by_contra hall
  push Not at hall
  have hC_univ : C = Set.univ := eq_univ_iff_forall.mpr fun θ ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ; exact hall t
  rw [hC_univ, AddCircle.measure_univ] at hC
  exact lt_irrefl _ hC

private lemma exists_Ioo_subset_compl_of_isElementaryCircle {β : ℝ} [Fact (0 < β)]
    {D : Set (AddCircle β)} (hD : IsElementaryCircle β D) (hD_lt : volume D < ENNReal.ofReal β) :
    ∃ u v : ℝ, u < v ∧ ((↑) : ℝ → AddCircle β) '' Ioo u v ⊆ Dᶜ := by
  obtain ⟨x₀, hx₀⟩ := exists_notMem_of_measure_lt hD_lt
  obtain ⟨r, _, hball⟩ := Metric.isOpen_iff.mp
    (hD.isClosed.isOpen_compl.preimage (AddCircle.continuous_mk' β)) x₀ hx₀
  rw [Real.ball_eq_Ioo] at hball
  exact ⟨x₀ - r, x₀ + r, by linarith, fun _ ⟨x, hx, h⟩ ↦ h ▸ hball hx⟩

private lemma list_pairwise_sep {R : ℝ × ℝ → ℝ × ℝ → Prop} :
    ∀ {K : List (ℝ × ℝ)}, K.Pairwise R → ∀ a ∈ K, ∀ b ∈ K, a ≠ b → R a b ∨ R b a
  | [], _, _, ha, _, _, _ => by simp at ha
  | _ :: _, hK, a, ha, b, hb, hne => by
    rw [List.pairwise_cons] at hK
    rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
    · exact absurd rfl hne
    · exact Or.inl (hK.1 b hbt)
    · exact Or.inr (hK.1 a hat)
    · exact list_pairwise_sep hK.2 a hat b hbt hne

private lemma insert_sorted_interval {lo hi : ℝ} (a : ℝ × ℝ)
    (ha : lo < a.1 ∧ a.1 ≤ a.2 ∧ a.2 < hi) :
    ∀ (L : List (ℝ × ℝ)),
      (∀ p ∈ L, lo < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < hi) →
      L.Pairwise (fun p q ↦ p.2 < q.1) →
      (∀ p ∈ L, Disjoint (Icc a.1 a.2) (Icc p.1 p.2)) →
      ∃ L' : List (ℝ × ℝ),
        (∀ p, p ∈ L' ↔ p = a ∨ p ∈ L) ∧
        (∀ p ∈ L', lo < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < hi) ∧
        L'.Pairwise (fun p q ↦ p.2 < q.1)
  | [], _, _, _ => ⟨[a], by simp, by simpa using ha, List.pairwise_singleton _ _⟩
  | b :: rest, hL_in, hL_pair, hL_disj => by
    have hb := hL_in b (by simp)
    have hab_disj := hL_disj b (by simp)
    rw [List.pairwise_cons] at hL_pair
    by_cases hle : a.1 ≤ b.1
    · have hab_lt : a.2 < b.1 := by_contra fun hnot ↦
        hab_disj.le_bot ⟨⟨hle, not_lt.mp hnot⟩, ⟨le_rfl, hb.2.1⟩⟩
      refine ⟨a :: b :: rest, fun p ↦ by simp, fun p hp ↦ ?_,
        List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, List.pairwise_cons.mpr hL_pair⟩⟩
      · exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ha) (fun h ↦ hL_in p h)
      · exact (List.mem_cons.mp hq).elim (fun h ↦ h ▸ hab_lt)
          (fun h ↦ hab_lt.trans (hb.2.1.trans_lt (hL_pair.1 q h)))
    · have hba_lt : b.2 < a.1 := by_contra fun hnot ↦
        hab_disj.le_bot ⟨⟨le_rfl, ha.2.1⟩, ⟨(not_le.mp hle).le, not_lt.mp hnot⟩⟩
      obtain ⟨rest', hmem', hin', hpair'⟩ := insert_sorted_interval a ha rest
        (fun p hp ↦ hL_in p (List.mem_cons_of_mem b hp)) hL_pair.2
        (fun p hp ↦ hL_disj p (List.mem_cons_of_mem b hp))
      refine ⟨b :: rest', fun p ↦ by simp [hmem', or_left_comm], fun p hp ↦ ?_,
        List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, hpair'⟩⟩
      · exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hb) (fun h ↦ hin' p h)
      · exact ((hmem' q).mp hq).elim (fun h ↦ h ▸ hba_lt) (fun h ↦ hL_pair.1 q h)

private lemma exists_sorted_intervals_of_pairwiseDisjoint {lo hi : ℝ} :
    ∀ (l : List (ℝ × ℝ)),
      (∀ p ∈ l, lo < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < hi) →
      l.Pairwise (fun p q ↦ Disjoint (Icc p.1 p.2) (Icc q.1 q.2)) →
      ∃ L : List (ℝ × ℝ),
        (∀ p, p ∈ L ↔ p ∈ l) ∧
        (∀ p ∈ L, lo < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < hi) ∧
        L.Pairwise (fun p q ↦ p.2 < q.1)
  | [], _, _ => ⟨[], by simp, by simp, List.Pairwise.nil⟩
  | a :: rest, hl_in, hl_pair => by
    rw [List.pairwise_cons] at hl_pair
    obtain ⟨L, hL_mem, hL_in, hL_pair⟩ := exists_sorted_intervals_of_pairwiseDisjoint rest
      (fun p hp ↦ hl_in p (List.mem_cons_of_mem a hp)) hl_pair.2
    obtain ⟨L', hL'_mem, hL'_in, hL'_pair⟩ := insert_sorted_interval a (hl_in a (by simp))
      L hL_in hL_pair (fun p hp ↦ hl_pair.1 p ((hL_mem p).mp hp))
    exact ⟨L', fun p ↦ by simp [hL'_mem, hL_mem], hL'_in, hL'_pair⟩

private def gapList (lo hi : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [(lo, hi)]
  | p :: rest => (lo, p.1) :: gapList p.2 hi rest

private lemma gapList_props {hi : ℝ} :
    ∀ (L : List (ℝ × ℝ)) (lo : ℝ), lo < hi →
      (∀ p ∈ L, lo < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < hi) →
      L.Pairwise (fun p q ↦ p.2 < q.1) →
      (∃ b : ℝ, (lo, b) ∈ gapList lo hi L) ∧
      (∀ g ∈ gapList lo hi L, lo ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ≤ hi) ∧
      (gapList lo hi L).Pairwise (fun g₁ g₂ ↦ g₁.2 ≤ g₂.1) ∧
      (Icc lo hi ⊆ (⋃ g ∈ gapList lo hi L, Icc g.1 g.2) ∪ (⋃ p ∈ L, Icc p.1 p.2)) ∧
      (∀ g ∈ gapList lo hi L, ∀ p ∈ L, Disjoint (Ioo g.1 g.2) (Icc p.1 p.2))
  | [], lo, hlo, _, _ => by
    refine ⟨⟨hi, by simp [gapList]⟩, fun g hg ↦ ?_, by simp [gapList], fun x hx ↦ ?_, by simp⟩
    · simp only [gapList, List.mem_singleton] at hg; subst hg; exact ⟨le_rfl, hlo, le_rfl⟩
    · exact Or.inl (mem_iUnion₂.mpr ⟨(lo, hi), by simp [gapList], hx⟩)
  | p :: rest, lo, hlo, hL_in, hL_pair => by
    have hp := hL_in p (by simp)
    rw [List.pairwise_cons] at hL_pair
    obtain ⟨_, hrec_bounds, hrec_pair, hrec_cov, hrec_disj⟩ :=
      gapList_props rest p.2 hp.2.2 (fun q hq ↦
        ⟨hL_pair.1 q hq, (hL_in q (List.mem_cons_of_mem p hq)).2⟩) hL_pair.2
    refine ⟨⟨p.1, by simp [gapList]⟩, fun g hg ↦ ?_, ?_, fun x hx ↦ ?_, fun g hg q hq ↦ ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg_rec
      · exact ⟨le_rfl, hp.1, hp.2.1.trans hp.2.2.le⟩
      · have hg' := hrec_bounds g hg_rec
        exact ⟨hp.1.le.trans (hp.2.1.trans hg'.1), hg'.2.1, hg'.2.2⟩
    · rw [gapList, List.pairwise_cons]
      exact ⟨fun g hg ↦ hp.2.1.trans (hrec_bounds g hg).1, hrec_pair⟩
    · by_cases hx1 : x ≤ p.1
      · exact Or.inl (mem_iUnion₂.mpr ⟨(lo, p.1), by simp [gapList], ⟨hx.1, hx1⟩⟩)
      · by_cases hx2 : x ≤ p.2
        · exact Or.inr (mem_iUnion₂.mpr ⟨p, by simp, ⟨(not_le.mp hx1).le, hx2⟩⟩)
        · rcases hrec_cov ⟨(not_le.mp hx2).le, hx.2⟩ with hgap | hrest
          · rcases mem_iUnion₂.mp hgap with ⟨g, hg, hxg⟩
            exact Or.inl (mem_iUnion₂.mpr ⟨g, List.mem_cons_of_mem _ hg, hxg⟩)
          · rcases mem_iUnion₂.mp hrest with ⟨q, hq, hxq⟩
            exact Or.inr (mem_iUnion₂.mpr ⟨q, List.mem_cons_of_mem _ hq, hxq⟩)
    · rcases List.mem_cons.mp hg with rfl | hg_rec <;>
        rcases List.mem_cons.mp hq with rfl | hq_rest
      · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
      · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦
          by linarith [hx1.2, hx2.1, hp.2.1, hL_pair.1 q hq_rest]
      · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦
          by linarith [hx1.1, hx2.2, (hrec_bounds g hg_rec).1]
      · exact hrec_disj g hg_rec q hq_rest

private lemma exists_isElementaryCircle_disjoint_compl_lt {α : ℝ} [hα : Fact (0 < α)]
    {C : Set (AddCircle α)} (hC : IsElementaryCircle α C) (hC_lt : volume C < ENNReal.ofReal α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set (AddCircle α),
      IsElementaryCircle α E ∧ Disjoint E C ∧ IsElementaryCircle α (C ∪ E) ∧
      volume (C ∪ E) < ENNReal.ofReal α ∧ volume ((C ∪ E)ᶜ) < ENNReal.ofReal ε := by
  obtain ⟨t₀, ht₀⟩ := exists_notMem_of_measure_lt hC_lt
  obtain ⟨I, hI_len, hI_disj, rfl⟩ := (isElementaryCircle_iff α C).mp hC
  let shiftOf : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (p.1 + (-⌊(p.1 - t₀) / α⌋ : ℤ) * α, p.2 + (-⌊(p.1 - t₀) / α⌋ : ℤ) * α)
  have hshift_img : ∀ p : ℝ × ℝ,
      ((↑) : ℝ → AddCircle α) '' Icc (shiftOf p).1 (shiftOf p).2 =
        ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2 := fun p ↦ by
    let k : ℤ := -⌊(p.1 - t₀) / α⌋
    ext θ; simp only [shiftOf, mem_image, mem_Icc]
    refine ⟨fun ⟨x, hx, hcoe⟩ ↦ ⟨x - (k : ℝ) * α, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩,
      fun ⟨y, hy, hcoe⟩ ↦ ⟨y + (k : ℝ) * α, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩⟩
    · rw [← hcoe, AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
        smul_zero, sub_zero]
    · rw [← hcoe, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
        smul_zero, add_zero]
  have hshift_in : ∀ p ∈ I,
      t₀ < (shiftOf p).1 ∧ (shiftOf p).1 ≤ (shiftOf p).2 ∧ (shiftOf p).2 < t₀ + α := by
    intro p hp
    have hp_len := hI_len p hp
    have h1 : t₀ ≤ (shiftOf p).1 := by
      have := (le_div_iff₀ hα.out).mp (Int.floor_le ((p.1 - t₀) / α))
      dsimp only [shiftOf]; push_cast; linarith
    have h2 : (shiftOf p).1 < t₀ + α := by
      have := (div_lt_iff₀ hα.out).mp (Int.lt_floor_add_one ((p.1 - t₀) / α))
      dsimp only [shiftOf]; push_cast; linarith
    have hle : (shiftOf p).1 ≤ (shiftOf p).2 := by dsimp only [shiftOf]; linarith [hp_len.1]
    have hsubC : ((↑) : ℝ → AddCircle α) '' Icc (shiftOf p).1 (shiftOf p).2 ⊆
        ⋃ q ∈ I, ((↑) : ℝ → AddCircle α) '' Icc q.1 q.2 :=
      hshift_img p ▸ subset_biUnion_of_mem
        (u := fun q : ℝ × ℝ ↦ ((↑) : ℝ → AddCircle α) '' Icc q.1 q.2) hp
    have h1' : t₀ < (shiftOf p).1 := lt_of_le_of_ne h1 fun heq ↦
      ht₀ (hsubC ⟨t₀, ⟨heq.symm.le, heq.le.trans hle⟩, rfl⟩)
    have h3 : (shiftOf p).2 < t₀ + α := by_contra fun hnot ↦ ht₀ (by
      have hmem := hsubC ⟨t₀ + α, ⟨h2.le, not_lt.mp hnot⟩, rfl⟩
      rwa [AddCircle.coe_add, AddCircle.coe_period, add_zero] at hmem)
    exact ⟨h1', hle, h3⟩
  let l₀ : List (ℝ × ℝ) := I.toList.map shiftOf
  have hl₀_pair : l₀.Pairwise (fun a b ↦ Disjoint (Icc a.1 a.2) (Icc b.1 b.2)) :=
    (List.pairwise_map).mpr ((I.nodup_toList).imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        (hI_disj (I.mem_toList.mp hp₁) (I.mem_toList.mp hp₂) hne).le_bot
          ⟨(hshift_img p₁).subset ⟨x, hx₁, rfl⟩, (hshift_img p₂).subset ⟨x, hx₂, rfl⟩⟩)
  obtain ⟨L, hL_mem, hL_in, hL_pair⟩ := exists_sorted_intervals_of_pairwiseDisjoint l₀
    (fun a ha ↦ let ⟨p, hp, hpa⟩ := List.mem_map.mp ha; hpa ▸ hshift_in p (I.mem_toList.mp hp))
    hl₀_pair
  let G : List (ℝ × ℝ) := gapList t₀ (t₀ + α) L
  obtain ⟨⟨b₀, hb₀⟩, hG_bounds, hG_pair, hG_cov, hG_disj⟩ :=
    gapList_props L t₀ (lt_add_of_pos_right t₀ hα.out) hL_in hL_pair
  obtain ⟨η, hη_pos, hη_len_fin, hη_sum⟩ := exists_eta_shrink G.toFinset
    (fun g hg ↦ (hG_bounds g (List.mem_toFinset.mp hg)).2.1) hε
  have hη_len : ∀ g ∈ G, 2 * η < g.2 - g.1 := fun g hg ↦ hη_len_fin g (List.mem_toFinset.mpr hg)
  let G' : List (ℝ × ℝ) := G.map fun g ↦ (g.1 + η, g.2 - η)
  have hG'_in : ∀ q ∈ G', t₀ < q.1 ∧ q.1 < q.2 ∧ q.2 < t₀ + α := fun q hq ↦ by
    rcases List.mem_map.mp hq with ⟨g, hg, rfl⟩
    have hgb := hG_bounds g hg; have h2η := hη_len g hg
    exact ⟨by linarith, by linarith, by linarith⟩
  have hG'_pair : G'.Pairwise (fun q₁ q₂ ↦ q₁.2 < q₂.1) :=
    List.pairwise_map.mpr (hG_pair.imp fun hle ↦ by dsimp only; linarith)
  let E : Set (AddCircle α) := ⋃ q ∈ G'.toFinset, ((↑) : ℝ → AddCircle α) '' Icc q.1 q.2
  have hE_elem : IsElementaryCircle α E := by
    refine (isElementaryCircle_iff α E).mpr ⟨G'.toFinset, fun q hq ↦ ?_, ?_, rfl⟩
    · have hqin := hG'_in q (List.mem_toFinset.mp hq); exact ⟨hqin.2.1.le, by linarith⟩
    · intro q₁ hq₁ q₂ hq₂ hqne
      have hq₁G' := List.mem_toFinset.mp (Finset.mem_coe.mp hq₁)
      have hq₂G' := List.mem_toFinset.mp (Finset.mem_coe.mp hq₂)
      have hsep := list_pairwise_sep hG'_pair q₁ hq₁G' q₂ hq₂G' hqne
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hcoe⟩
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
        ⟨(hG'_in q₁ hq₁G').1.le.trans hx₁.1, hx₁.2.trans_lt (hG'_in q₁ hq₁G').2.2⟩
        ⟨(hG'_in q₂ hq₂G').1.le.trans hx₂.1, hx₂.2.trans_lt (hG'_in q₂ hq₂G').2.2⟩).mp hcoe.symm
      rcases hsep with h | h <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
  have hE_disj : Disjoint E (⋃ p ∈ I, ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2) := by
    rw [Set.disjoint_left]
    rintro _ hθE hθC
    rcases mem_iUnion₂.mp hθE with ⟨q, hq, x₁, hx₁, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨g, hgG, rfl⟩
    rcases mem_iUnion₂.mp hθC with ⟨p, hpI, hmem_p⟩
    rw [← hshift_img p] at hmem_p
    rcases hmem_p with ⟨x₂, hx₂, hx_coe⟩
    have hpL : shiftOf p ∈ L :=
      (hL_mem (shiftOf p)).mpr (List.mem_map_of_mem (I.mem_toList.mpr hpI))
    have hgb := hG_bounds g hgG
    have hx₂_in := hL_in (shiftOf p) hpL
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      ⟨hgb.1.trans (by linarith [hx₁.1]), by linarith [hx₁.2, hgb.2.2]⟩
      ⟨hx₂_in.1.le.trans hx₂.1, hx₂.2.trans_lt hx₂_in.2.2⟩).mp hx_coe.symm
    exact (hG_disj g hgG (shiftOf p) hpL).le_bot
      ⟨⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩, heq ▸ hx₂⟩
  have hCE_elem : IsElementaryCircle α _ := isElementaryCircle_union_of_disjoint
    ((isElementaryCircle_iff α _).mpr ⟨I, hI_len, hI_disj, rfl⟩) hE_elem hE_disj.symm
  have hcompl_lt : volume (((⋃ p ∈ I, ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2) ∪ E)ᶜ) <
      ENNReal.ofReal ε := by
    let S_edge : Set ℝ := ⋃ g ∈ G.toFinset, (Icc g.1 (g.1 + η) ∪ Icc (g.2 - η) g.2)
    have hcompl_sub : ((⋃ p ∈ I, ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2) ∪ E)ᶜ ⊆
        ((↑) : ℝ → AddCircle α) '' S_edge := fun θ hθ ↦ by
      let x : ℝ := (AddCircle.equivIco α t₀ θ).1
      have hx_coe : (x : AddCircle α) = θ := AddCircle.coe_equivIco
      rcases hG_cov (Ico_subset_Icc_self (AddCircle.equivIco α t₀ θ).2) with hgap | hL_cov
      · rcases mem_iUnion₂.mp hgap with ⟨g, hgG, hxg⟩
        refine ⟨x, mem_iUnion₂.mpr ⟨g, List.mem_toFinset.mpr hgG, ?_⟩, hx_coe⟩
        by_contra hnot
        simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at hnot
        exact hθ (Or.inr (mem_iUnion₂.mpr ⟨(g.1 + η, g.2 - η),
          List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun p : ℝ × ℝ ↦ (p.1 + η, p.2 - η))
            hgG),
          x, ⟨hnot.1.elim (fun _ ↦ by linarith [hxg.1]) le_of_lt,
           hnot.2.elim le_of_lt (fun _ ↦ by linarith [hxg.2])⟩, hx_coe⟩))
      · rcases mem_iUnion₂.mp hL_cov with ⟨p, hpL, hxp⟩
        rcases List.mem_map.mp ((hL_mem p).mp hpL) with ⟨q, hqI, rfl⟩
        exact absurd (Or.inl (mem_iUnion₂.mpr ⟨q, I.mem_toList.mp hqI,
          (hshift_img q).subset ⟨x, hxp, hx_coe⟩⟩)) hθ
    exact (measure_mono hcompl_sub).trans_lt (volume_biUnion_edge_lt G.toFinset hη_pos hε hη_sum)
  have hCE_lt :
      volume ((⋃ p ∈ I, ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2) ∪ E) < ENNReal.ofReal α := by
    have hhole_sub : ((↑) : ℝ → AddCircle α) '' Icc (t₀ + η / 4) (t₀ + 3 * η / 4) ⊆
        ((⋃ p ∈ I, ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2) ∪ E)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ hmem
      have hx_Ioo : x ∈ Ioo t₀ b₀ := ⟨by linarith [hx.1],
        by have := hη_len (t₀, b₀) hb₀; dsimp only at this; linarith [hx.2]⟩
      have hx_Ico : x ∈ Ico t₀ (t₀ + α) :=
        ⟨hx_Ioo.1.le, hx_Ioo.2.trans_le (hG_bounds (t₀, b₀) hb₀).2.2⟩
      rcases hmem with hxC | hxE
      · rcases mem_iUnion₂.mp hxC with ⟨p, hpI, hmem_p⟩
        rw [← hshift_img p] at hmem_p
        rcases hmem_p with ⟨y, hy, hyx⟩
        have hpL : shiftOf p ∈ L :=
          (hL_mem (shiftOf p)).mpr (List.mem_map_of_mem (I.mem_toList.mpr hpI))
        have hy_in := hL_in (shiftOf p) hpL
        have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx_Ico
          ⟨hy_in.1.le.trans hy.1, hy.2.trans_lt hy_in.2.2⟩).mp hyx.symm
        exact (hG_disj (t₀, b₀) hb₀ (shiftOf p) hpL).le_bot ⟨hx_Ioo, heq ▸ hy⟩
      · rcases mem_iUnion₂.mp hxE with ⟨q, hq, y, hy, hyx⟩
        rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨g, hgG, rfl⟩
        have hgb := hG_bounds g hgG
        have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx_Ico
          ⟨hgb.1.trans (by linarith [hy.1]), by linarith [hy.2, hgb.2.2]⟩).mp hyx.symm
        have hle_b₀ : b₀ ≤ g.1 ∨ g = (t₀, b₀) := by
          by_cases heq_g : g = (t₀, b₀)
          · exact Or.inr heq_g
          · refine Or.inl ?_
            rcases list_pairwise_sep hG_pair (t₀, b₀) hb₀ g hgG (Ne.symm heq_g) with hle | hle
            · exact hle
            · linarith [(hG_bounds (t₀, b₀) hb₀).1]
        rcases hle_b₀ with hle | rfl <;> linarith [hx.2, hy.1, heq]
    have hhole_pos :
        0 < volume (((⋃ p ∈ I, ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2) ∪ E)ᶜ) := by
      have hlen_le : (t₀ + 3 * η / 4) - (t₀ + η / 4) ≤ α := by
        have := (hG_bounds (t₀, b₀) hb₀).2.2
        have := hη_len (t₀, b₀) hb₀; dsimp only at this; linarith
      calc 0 < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.mpr (half_pos hη_pos)
        _ = volume (((↑) : ℝ → AddCircle α) '' Icc (t₀ + η / 4) (t₀ + 3 * η / 4)) := by
            rw [coe_image_Icc_volume (by linarith) hlen_le]; congr 1; ring
        _ ≤ volume (((⋃ p ∈ I, ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2) ∪ E)ᶜ) :=
            measure_mono hhole_sub
    have hsum := measure_add_measure_compl hCE_elem.measurableSet
      (μ := (volume : Measure (AddCircle α)))
    rw [AddCircle.measure_univ] at hsum
    rw [← hsum]
    exact ENNReal.lt_add_right
      (ne_top_of_le_ne_top (by rw [AddCircle.measure_univ (T := α)]; exact ENNReal.ofReal_ne_top)
        (measure_mono (subset_univ _)))
      hhole_pos.ne'
  exact ⟨E, hE_elem, hE_disj, hCE_elem, hCE_lt, hcompl_lt⟩

end GapFilling

section MainTheorems

private structure ContLiftStage (α β : ℝ) where
  (r : ℝ)
  (C : Set (AddCircle α))
  (D : Set (AddCircle β))
  (φ : AddCircle α → ℂ)
  (ψ : AddCircle β → ℂ)

private structure ContAltStep (α β : ℝ) where
  (U : Set ℝ)
  (g : ℝ → ℂ)
  (A : Set (AddCircle α))
  (M' : ℝ)
  (V : Set ℝ)
  (h : ℝ → ℂ)
  (B : Set (AddCircle β))
  (M : ℝ)

private structure ContStageProp (α β : ℝ) [Fact (0 < α)] [Fact (0 < β)]
    (n : ℕ) (st : ContLiftStage α β) : Prop where
  (hr_n : (n : ℝ) ≤ st.r)
  (hr_nonneg : 0 ≤ st.r)
  (hC_elem : IsElementaryCircle α st.C)
  (hC_lt : volume st.C < ENNReal.ofReal α)
  (hC_compl : volume (st.Cᶜ) ≤ ENNReal.ofReal (α / 2 ^ n))
  (hD_elem : IsElementaryCircle β st.D)
  (hD_lt : volume st.D < ENNReal.ofReal β)
  (hD_compl : volume (st.Dᶜ) ≤ ENNReal.ofReal (β / 2 ^ n))
  (hφ_cont : Continuous st.φ)
  (hψ_cont : Continuous st.ψ)

private structure ContStepProp (α β : ℝ) [Fact (0 < α)] [Fact (0 < β)] (p q : ℂ) (n : ℕ)
    (st : ContLiftStage α β) (s : ContAltStep α β) : Prop where
  (hU_elem : IsElementaryReal s.U)
  (hU_sub : s.U ⊆ Ioi st.r)
  (hU_n : s.U ⊆ Ioi (n : ℝ))
  (hU_M' : ∀ x ∈ s.U, x < s.M')
  (hM'_ge : st.r + 1 ≤ s.M')
  (hg_cont : Continuous s.g)
  (hg_supp : Function.support s.g ⊆ s.U)
  (hg_bound : ∀ x, ‖s.g x‖ ≤ (1 / 2 : ℝ) ^ (n + 1))
  (hA_elem : IsElementaryCircle α s.A)
  (hA_disj : Disjoint s.A st.C)
  (hU_disj_α : Disjoint (((↑) : ℝ → AddCircle α) '' s.U) st.C)
  (hU_disj_β : Disjoint (((↑) : ℝ → AddCircle β) '' s.U) st.D)
  (hg_auto : ∀ θ ∈ s.A,
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) s.g θ = p - st.φ θ)
  (hV_elem : IsElementaryReal s.V)
  (hV_sub : s.V ⊆ Ioi s.M')
  (hV_M : ∀ x ∈ s.V, x < s.M)
  (hM_ge : s.M' + 1 ≤ s.M)
  (hh_cont : Continuous s.h)
  (hh_supp : Function.support s.h ⊆ s.V)
  (hh_bound : ∀ x, ‖s.h x‖ ≤ (1 / 2 : ℝ) ^ (n + 1))
  (hB_elem : IsElementaryCircle β s.B)
  (hB_disj : Disjoint s.B st.D)
  (hV_disj_β : Disjoint (((↑) : ℝ → AddCircle β) '' s.V) st.D)
  (hV_disj_α : Disjoint (((↑) : ℝ → AddCircle α) '' s.V) (st.C ∪ s.A))
  (hh_auto : ∀ θ ∈ s.B,
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) s.h θ =
      q - (st.ψ θ + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) s.g θ))
  (hnext : ContStageProp α β (n + 1)
    ⟨s.M, st.C ∪ s.A, st.D ∪ s.B,
      st.φ + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) s.g +
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) s.h,
      st.ψ + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) s.g +
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) s.h⟩)

private lemma halfStep_exists {α β : ℝ} [hα : Fact (0 < α)] [hβ : Fact (0 < β)]
    (hirr : Irrational (α / β)) {C : Set (AddCircle α)} (hC_elem : IsElementaryCircle α C)
    (hC_lt : volume C < ENNReal.ofReal α) {D : Set (AddCircle β)}
    (hD_elem : IsElementaryCircle β D) (hD_lt : volume D < ENNReal.ofReal β)
    {φ : AddCircle α → ℂ} (hφ : Continuous φ) (c : ℂ) (r : ℝ) (n : ℕ) :
    ∃ (U : Set ℝ) (g : ℝ → ℂ) (A : Set (AddCircle α)) (M' : ℝ),
      IsElementaryReal U ∧ U ⊆ Ioi r ∧ (∀ x ∈ U, x < M') ∧ r + 1 ≤ M' ∧
      Continuous g ∧ Function.support g ⊆ U ∧ (∀ x, ‖g x‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) ∧
      IsElementaryCircle α A ∧ Disjoint A C ∧
      Disjoint (((↑) : ℝ → AddCircle α) '' U) C ∧
      Disjoint (((↑) : ℝ → AddCircle β) '' U) D ∧
      IsElementaryCircle α (C ∪ A) ∧ volume (C ∪ A) < ENNReal.ofReal α ∧
      volume ((C ∪ A)ᶜ) ≤ ENNReal.ofReal (α / 2 ^ (n + 1)) ∧
      (∀ θ ∈ A, QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) g θ =
        c - φ θ) := by
  have hα_pos : 0 < α := hα.out
  have hε_pos : 0 < α / 2 ^ (n + 2) := by positivity
  obtain ⟨E, hE_elem, hE_disj, _, hCE_lt, hCE_compl⟩ :=
    exists_isElementaryCircle_disjoint_compl_lt hC_elem hC_lt hε_pos
  obtain ⟨u, v, huv, hJ_sub⟩ := exists_Ioo_subset_compl_of_isElementaryCircle hD_elem hD_lt
  let δ : ℝ := min ((1 / 2 : ℝ) ^ (n + 1)) (α / 2 ^ (n + 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) hε_pos
  obtain ⟨U, g, A, hU_elem, hU_sub, hU_img_α, hU_img_β, hg_cont, hg_supp, hg_bound,
      hA_elem, hA_sub, hA_diff, hg_auto⟩ :=
    lemFC1_1 hβ.out hirr hE_elem (continuous_const.sub hφ).continuousOn hδ_pos huv r
  have hA_disj : Disjoint A C := hE_disj.mono_left hA_sub
  have hU_disj_β : Disjoint (((↑) : ℝ → AddCircle β) '' U) D :=
    disjoint_compl_left.mono_left (hU_img_β.trans hJ_sub)
  have hCA_elem : IsElementaryCircle α (C ∪ A) :=
    isElementaryCircle_union_of_disjoint hC_elem hA_elem hA_disj.symm
  have hCA_lt : volume (C ∪ A) < ENNReal.ofReal α :=
    (measure_mono (union_subset_union_right C hA_sub)).trans_lt hCE_lt
  have hCA_compl : volume ((C ∪ A)ᶜ) ≤ ENNReal.ofReal (α / 2 ^ (n + 1)) := by
    have hsub : (C ∪ A)ᶜ ⊆ (C ∪ E)ᶜ ∪ (E \ A) := fun θ hθ ↦ by
      by_cases hθE : θ ∈ E
      · exact Or.inr ⟨hθE, fun hθA ↦ hθ (Or.inr hθA)⟩
      · exact Or.inl fun hmem ↦ hmem.elim (fun hC' ↦ hθ (Or.inl hC')) hθE
    have hadd_r : α / 2 ^ (n + 2) + α / 2 ^ (n + 2) = α / 2 ^ (n + 1) := by
      rw [pow_succ]; ring
    calc volume ((C ∪ A)ᶜ)
        ≤ volume ((C ∪ E)ᶜ ∪ (E \ A)) := measure_mono hsub
      _ ≤ volume ((C ∪ E)ᶜ) + volume (E \ A) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (α / 2 ^ (n + 2)) + ENNReal.ofReal δ :=
          add_le_add hCE_compl.le hA_diff.le
      _ ≤ ENNReal.ofReal (α / 2 ^ (n + 2)) + ENNReal.ofReal (α / 2 ^ (n + 2)) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      _ = ENNReal.ofReal (α / 2 ^ (n + 1)) := by
          rw [← ENNReal.ofReal_add hε_pos.le hε_pos.le, hadd_r]
  obtain ⟨M₁, hM₁⟩ := hU_elem.bddAbove
  let M' : ℝ := max (r + 1) (M₁ + 1)
  exact ⟨U, g, A, M', hU_elem, hU_sub,
    fun x hx ↦ (hM₁ hx).trans_lt (lt_of_lt_of_le (lt_add_one M₁) (le_max_right _ _)),
    le_max_left _ _, hg_cont, hg_supp, fun x ↦ (hg_bound x).trans (min_le_left _ _),
    hA_elem, hA_disj, hU_img_α ▸ hE_disj, hU_disj_β, hCA_elem, hCA_lt, hCA_compl, hg_auto⟩

private theorem contStep_exists {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hirr : Irrational (α / β)) (p q : ℂ) (n : ℕ) (st : ContLiftStage α β)
    (hst : ContStageProp α β n st) : ∃ s : ContAltStep α β, ContStepProp α β p q n st s := by
  have hirr_inv : Irrational (β / α) := inv_div α β ▸ hirr.inv
  rcases st with ⟨r, C, D, φ, ψ⟩
  obtain ⟨U, g, A, M', hU_elem, hU_sub, hU_M', hM'_ge, hg_cont, hg_supp, hg_bound,
      hA_elem, hA_disj, hU_disj_α, hU_disj_β, hCA_elem, hCA_lt, hCA_compl, hg_auto⟩ :=
    halfStep_exists hirr hst.hC_elem hst.hC_lt hst.hD_elem hst.hD_lt hst.hφ_cont p r n
  have hg_supp_Icc : Function.support g ⊆ Icc r M' := fun x hx ↦
    ⟨(mem_Ioi.mp (hU_sub (hg_supp hx))).le, (hU_M' x (hg_supp hx)).le⟩
  have hauto_g_β := continuous_automorphize_of_support_subset_Icc (α := β) hg_cont hg_supp_Icc
  have hauto_g_α := continuous_automorphize_of_support_subset_Icc (α := α) hg_cont hg_supp_Icc
  obtain ⟨V, h, B, M, hV_elem, hV_sub, hV_M, hM_ge, hh_cont, hh_supp, hh_bound,
      hB_elem, hB_disj, hV_disj_β, hV_disj_α, hDB_elem, hDB_lt, hDB_compl, hh_auto⟩ :=
    halfStep_exists hirr_inv hst.hD_elem hst.hD_lt hCA_elem hCA_lt
      (hst.hψ_cont.add hauto_g_β) q M' n
  have hh_supp_Icc : Function.support h ⊆ Icc M' M := fun x hx ↦
    ⟨(mem_Ioi.mp (hV_sub (hh_supp hx))).le, (hV_M x (hh_supp hx)).le⟩
  have hauto_h_α := continuous_automorphize_of_support_subset_Icc (α := α) hh_cont hh_supp_Icc
  have hauto_h_β := continuous_automorphize_of_support_subset_Icc (α := β) hh_cont hh_supp_Icc
  refine ⟨⟨U, g, A, M', V, h, B, M⟩, hU_elem, hU_sub,
    fun x hx ↦ lt_of_le_of_lt hst.hr_n (mem_Ioi.mp (hU_sub hx)),
    hU_M', hM'_ge, hg_cont, hg_supp, hg_bound, hA_elem, hA_disj, hU_disj_α, hU_disj_β, hg_auto,
    hV_elem, hV_sub, hV_M, hM_ge, hh_cont, hh_supp, hh_bound, hB_elem, hB_disj, hV_disj_β,
    hV_disj_α, hh_auto,
    ⟨by push_cast; linarith [hst.hr_n], by linarith [hst.hr_nonneg], hCA_elem, hCA_lt, hCA_compl,
      hDB_elem, hDB_lt, hDB_compl, (hst.hφ_cont.add hauto_g_α).add hauto_h_α,
      (hst.hψ_cont.add hauto_g_β).add hauto_h_β⟩⟩

private lemma full_iUnion_compl_null {γ : ℝ} [Fact (0 < γ)] (S_n : ℕ → Set (AddCircle γ))
    (hle_S : ∀ n, volume ((⋃ k ∈ Finset.range n, S_n k)ᶜ) ≤ ENNReal.ofReal (γ / 2 ^ n)) :
    volume ((⋃ n : ℕ, S_n n)ᶜ) = 0 := by
  have hpow0 : Tendsto (fun n : ℕ ↦ γ * (1 / 2 : ℝ) ^ n) atTop (𝓝 (γ * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hdiv0 : Tendsto (fun n : ℕ ↦ γ / 2 ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow0.congr fun n ↦ by simp [div_eq_mul_inv, inv_pow]
  have htend0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (γ / 2 ^ n)) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv0
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend0
    (Eventually.of_forall fun n ↦ (measure_mono (compl_subset_compl.mpr fun θ hθ ↦ ?_)).trans
      (hle_S n))) bot_le
  rcases mem_iUnion₂.mp hθ with ⟨k, _, hθk⟩
  exact mem_iUnion.mpr ⟨k, hθk⟩

/-- **Kolountzakis's problem**: for any `0 < α, β` with `Irrational (α / β)` and any complex
tiling levels `p, q : ℂ`, there exists a continuous function `f : ℝ → ℂ` vanishing at infinity
(`Tendsto f (cocompact ℝ) (𝓝 0)`) such that `SimultaneousTile f α β p q`. -/
theorem thmR25_1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β))
    (p q : ℂ) :
    ∃ f : ℝ → ℂ,
      Continuous f ∧ Tendsto f (cocompact ℝ) (𝓝 0) ∧ SimultaneousTile f α β p q := by
  have : Fact (0 < α) := ⟨hα⟩
  have : Fact (0 < β) := ⟨hβ⟩
  let state : (n : ℕ) → { st : ContLiftStage α β // ContStageProp α β n st } :=
    Nat.rec ⟨⟨0, ∅, ∅, 0, 0⟩, by
      refine ⟨by simp, le_rfl, isElementaryCircle_empty α, ?_, ?_,
        isElementaryCircle_empty β, ?_, ?_, continuous_zero, continuous_zero⟩
      · simpa using ENNReal.ofReal_pos.mpr hα
      · rw [compl_empty, AddCircle.measure_univ]; simp
      · simpa using ENNReal.ofReal_pos.mpr hβ
      · rw [compl_empty, AddCircle.measure_univ]; simp⟩
      fun n prev ↦
        let s := Classical.choose (contStep_exists hirr p q n prev.1 prev.2)
        ⟨⟨s.M, prev.1.C ∪ s.A, prev.1.D ∪ s.B,
            prev.1.φ + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) s.g +
              QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) s.h,
            prev.1.ψ + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) s.g +
              QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) s.h⟩,
          (Classical.choose_spec (contStep_exists hirr p q n prev.1 prev.2)).hnext⟩
  let seq (n : ℕ) : ContAltStep α β :=
    Classical.choose (contStep_exists hirr p q n (state n).1 (state n).2)
  have hseq (n : ℕ) : ContStepProp α β p q n (state n).1 (seq n) :=
    Classical.choose_spec (contStep_exists hirr p q n (state n).1 (state n).2)
  have hstate_C (n : ℕ) : (state n).1.C = ⋃ k ∈ Finset.range n, (seq k).A := by
    induction n with
    | zero => exact show (∅ : Set (AddCircle α)) = _ by simp [Finset.range_zero]
    | succ n ih =>
      change (state n).1.C ∪ (seq n).A = _
      rw [ih, Finset.range_add_one]
      ext θ; simp only [mem_union, mem_iUnion, Finset.mem_insert, exists_prop]
      exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hθ⟩ ↦ ⟨i, Or.inr hi, hθ⟩) (fun hθ ↦ ⟨n, Or.inl rfl, hθ⟩),
        fun ⟨i, hi, hθ⟩ ↦ hi.elim (fun h ↦ Or.inr (h ▸ hθ)) (fun hi' ↦ Or.inl ⟨i, hi', hθ⟩)⟩
  have hstate_D (n : ℕ) : (state n).1.D = ⋃ k ∈ Finset.range n, (seq k).B := by
    induction n with
    | zero => exact show (∅ : Set (AddCircle β)) = _ by simp [Finset.range_zero]
    | succ n ih =>
      change (state n).1.D ∪ (seq n).B = _
      rw [ih, Finset.range_add_one]
      ext θ; simp only [mem_union, mem_iUnion, Finset.mem_insert, exists_prop]
      exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hθ⟩ ↦ ⟨i, Or.inr hi, hθ⟩) (fun hθ ↦ ⟨n, Or.inl rfl, hθ⟩),
        fun ⟨i, hi, hθ⟩ ↦ hi.elim (fun h ↦ Or.inr (h ▸ hθ)) (fun hi' ↦ Or.inl ⟨i, hi', hθ⟩)⟩
  have hstate_φ (n : ℕ) : (state n).1.φ =
      ∑ k ∈ Finset.range n,
        (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) (seq k).g +
         QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) (seq k).h) := by
    induction n with
    | zero => exact show (0 : AddCircle α → ℂ) = _ by rw [Finset.range_zero, Finset.sum_empty]
    | succ n ih =>
      change (state n).1.φ + _ + _ = _
      rw [ih, Finset.sum_range_succ, add_assoc]
  have hstate_ψ (n : ℕ) : (state n).1.ψ =
      ∑ k ∈ Finset.range n,
        (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) (seq k).g +
         QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) (seq k).h) := by
    induction n with
    | zero => exact show (0 : AddCircle β → ℂ) = _ by rw [Finset.range_zero, Finset.sum_empty]
    | succ n ih =>
      change (state n).1.ψ + _ + _ = _
      rw [ih, Finset.sum_range_succ, add_assoc]
  have hstate_r_mono : ∀ {m n : ℕ}, m ≤ n → (state m).1.r ≤ (state n).1.r := fun hmn ↦ by
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih =>
      exact ih.trans (le_of_lt (by
        change (state k).1.r < (seq k).M; linarith [(hseq k).hM'_ge, (hseq k).hM_ge]))
  have hUV_disj : ∀ n, Disjoint (seq n).U (seq n).V := fun n ↦
    Set.disjoint_left.mpr fun x hxU hxV ↦
      by linarith [(hseq n).hU_M' x hxU, mem_Ioi.mp ((hseq n).hV_sub hxV)]
  have hUV_pair_disj : ∀ {m n : ℕ}, m ≠ n →
      Disjoint ((seq m).U ∪ (seq m).V) ((seq n).U ∪ (seq n).V) := by
    suffices hlt : ∀ {m n : ℕ}, m < n →
        Disjoint ((seq m).U ∪ (seq m).V) ((seq n).U ∪ (seq n).V) from
      fun _ _ hne ↦ (lt_or_gt_of_ne hne).elim hlt (fun h ↦ (hlt h).symm)
    intro m n hmn
    rw [Set.disjoint_left]
    intro x hxm hxn
    have hx_lt : x < (state (m + 1)).1.r := by
      change x < (seq m).M
      exact hxm.elim (fun h ↦ by linarith [(hseq m).hU_M' x h, (hseq m).hM_ge]) ((hseq m).hV_M x)
    have hx_gt : (state n).1.r < x := hxn.elim (fun h ↦ mem_Ioi.mp ((hseq n).hU_sub h))
      fun h ↦ by linarith [(hseq n).hM'_ge, mem_Ioi.mp ((hseq n).hV_sub h)]
    linarith [hstate_r_mono (Nat.succ_le_of_lt hmn)]
  let f : ℝ → ℂ := fun x ↦ ∑' n : ℕ, ((seq n).g x + (seq n).h x)
  have hf_term_zero : ∀ {m x}, x ∉ (seq m).U ∪ (seq m).V → (seq m).g x + (seq m).h x = 0 :=
    fun {m x} hm ↦ by
      have hg0 : (seq m).g x = 0 := by_contra fun h ↦ hm (Or.inl ((hseq m).hg_supp h))
      have hh0 : (seq m).h x = 0 := by_contra fun h ↦ hm (Or.inr ((hseq m).hh_supp h))
      simp [hg0, hh0]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨N, hN⟩ := exists_nat_gt x₀
    have hcont_sum : ContinuousAt
        (fun x : ℝ ↦ ∑ n ∈ Finset.range N, ((seq n).g x + (seq n).h x)) x₀ :=
      (continuous_finsetSum (Finset.range N) fun n _ ↦
        (hseq n).hg_cont.add (hseq n).hh_cont).continuousAt
    refine hcont_sum.congr (eventually_of_mem (isOpen_Iio.mem_nhds hN) fun y hy ↦ ?_)
    refine (tsum_eq_sum fun n hn ↦ hf_term_zero fun hyUV ↦ ?_).symm
    have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (not_lt.mp (by simpa using hn))
    rcases hyUV with hyU | hyV
    · linarith [mem_Ioi.mp ((hseq n).hU_n hyU), mem_Iio.mp hy]
    · linarith [mem_Ioi.mp ((hseq n).hV_sub hyV), (hseq n).hM'_ge, (state n).2.hr_n, mem_Iio.mp hy]
  have hf_tendsto : Tendsto f (cocompact ℝ) (𝓝 0) := by
    simp only [Metric.tendsto_nhds, dist_zero_right]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [(isCompact_Icc (a := (0 : ℝ))
      (b := (state (N + 1)).1.r)).compl_mem_cocompact] with x hx_out
    rcases not_and_or.mp hx_out with hx_lt0 | hx_gt
    · have hx_neg : x < 0 := not_le.mp hx_lt0
      have hterm0 : ∀ n : ℕ, (seq n).g x + (seq n).h x = 0 := fun n ↦ hf_term_zero fun hUV ↦ by
        rcases hUV with hxU | hxV
        · linarith [mem_Ioi.mp ((hseq n).hU_sub hxU), (state n).2.hr_nonneg]
        · linarith [mem_Ioi.mp ((hseq n).hV_sub hxV), (hseq n).hM'_ge, (state n).2.hr_nonneg]
      simp [f, hterm0, hε]
    · have hx_gt' : (state (N + 1)).1.r < x := not_le.mp hx_gt
      by_cases hmem : ∃ m : ℕ, x ∈ (seq m).U ∪ (seq m).V
      · rcases hmem with ⟨m, hm⟩
        have hm_gt : N < m := by_contra fun hle ↦ by
          have hm1 : (state (m + 1)).1.r ≤ (state (N + 1)).1.r :=
            hstate_r_mono (Nat.succ_le_succ (not_lt.mp hle))
          have hx_lt : x < (state (m + 1)).1.r := by
            change x < (seq m).M
            exact hm.elim (fun h ↦ by linarith [(hseq m).hU_M' x h, (hseq m).hM_ge])
              ((hseq m).hV_M x)
          linarith
        have hfx : f x = (seq m).g x + (seq m).h x :=
          tsum_eq_single m fun k hk ↦ hf_term_zero fun hxk ↦
            (hUV_pair_disj hk.symm).le_bot ⟨hm, hxk⟩
        have hpow : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [hfx]
        rcases hm with hxU | hxV
        · have hh0 : (seq m).h x = 0 :=
            by_contra fun h ↦ (hUV_disj m).le_bot ⟨hxU, (hseq m).hh_supp h⟩
          rw [hh0, add_zero]
          exact ((hseq m).hg_bound x).trans_lt (hpow.trans_lt hN)
        · have hg0 : (seq m).g x = 0 :=
            by_contra fun h ↦ (hUV_disj m).le_bot ⟨(hseq m).hg_supp h, hxV⟩
          rw [hg0, zero_add]
          exact ((hseq m).hh_bound x).trans_lt (hpow.trans_lt hN)
      · have hfx : f x = 0 :=
          (tsum_congr fun m ↦ hf_term_zero fun hm ↦ hmem ⟨m, hm⟩).trans tsum_zero
        simpa [hfx] using hε
  have hA_full : volume ((⋃ n : ℕ, (seq n).A)ᶜ) = 0 :=
    full_iUnion_compl_null (fun n ↦ (seq n).A) fun n ↦ by
      simpa [hstate_C n] using (state n).2.hC_compl
  have hB_full : volume ((⋃ n : ℕ, (seq n).B)ᶜ) = 0 :=
    full_iUnion_compl_null (fun n ↦ (seq n).B) fun n ↦ by
      simpa [hstate_D n] using (state n).2.hD_compl
  have hg_supp_Icc : ∀ {m B_max : ℕ}, m ≤ B_max →
      Function.support (seq m).g ⊆ Icc 0 (state (B_max + 1)).1.r := fun {m B_max} hm x hx ↦
    have hxU := (hseq m).hg_supp hx
    ⟨le_trans (state m).2.hr_nonneg (mem_Ioi.mp ((hseq m).hU_sub hxU)).le,
     (le_trans (by change x ≤ (seq m).M; linarith [(hseq m).hU_M' x hxU, (hseq m).hM_ge])
       (hstate_r_mono (Nat.succ_le_succ hm)))⟩
  have hh_supp_Icc : ∀ {m B_max : ℕ}, m ≤ B_max →
      Function.support (seq m).h ⊆ Icc 0 (state (B_max + 1)).1.r := fun {m B_max} hm x hx ↦
    have hxV := (hseq m).hh_supp hx
    ⟨le_trans (state m).2.hr_nonneg
        (by linarith [(hseq m).hM'_ge, mem_Ioi.mp ((hseq m).hV_sub hxV)]),
     (le_trans ((hseq m).hV_M x hxV).le (hstate_r_mono (Nat.succ_le_succ hm)))⟩
  have hcoe_sub : ∀ {γ : ℝ} (x : ℝ) (k : ℤ),
      ((x - (k : ℝ) * γ : ℝ) : AddCircle γ) = (x : AddCircle γ) := fun {γ} x k ↦ by
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
  have htile_α : TilesProgReal f α p := by
    rw [tilesProgReal_iff]
    have hae : ∀ᵐ x : ℝ, (x : AddCircle α) ∈ ⋃ n : ℕ, (seq n).A := by
      rw [AddCircle.ae_coe_iff (p := α), ae_iff]; exact hA_full
    filter_upwards [hae] with x hx
    rcases mem_iUnion.mp hx with ⟨n₀, hxn₀⟩
    have hfg_zero : ∀ k : ℤ, ∀ m : ℕ, n₀ < m → (seq m).g (x - (k : ℝ) * α) = 0 := fun k m hmn ↦
      by_contra fun hne ↦ Set.disjoint_left.mp (hseq m).hU_disj_α
        ⟨x - (k : ℝ) * α, (hseq m).hg_supp hne, hcoe_sub x k⟩
        (hstate_C m ▸ mem_iUnion₂.mpr ⟨n₀, Finset.mem_range.mpr hmn, hxn₀⟩)
    have hfh_zero : ∀ k : ℤ, ∀ m : ℕ, n₀ ≤ m → (seq m).h (x - (k : ℝ) * α) = 0 := fun k m hmn ↦
      by_contra fun hne ↦ Set.disjoint_left.mp (hseq m).hV_disj_α
        ⟨x - (k : ℝ) * α, (hseq m).hh_supp hne, hcoe_sub x k⟩
        ((eq_or_lt_of_le hmn).elim (fun h ↦ Or.inr (h ▸ hxn₀))
          (fun h ↦ Or.inl (hstate_C m ▸ mem_iUnion₂.mpr ⟨n₀, Finset.mem_range.mpr h, hxn₀⟩)))
    have hsplit := tsum_sub_mul_eq_sum_automorphize (δ := α) (x := x)
      (B_max := (state (n₀ + 1)).1.r) (s := Finset.range (n₀ + 1))
      (f_part := fun m y ↦ (seq m).g y + (seq m).h y) (f := f)
      (fun m hm ↦ (Function.support_add _ _).trans (union_subset
        (hg_supp_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
        (hh_supp_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))))
      (fun k ↦ tsum_eq_sum (s := Finset.range (n₀ + 1)) fun m hm ↦ by
        have hlt : n₀ < m := by simpa using hm
        rw [hfg_zero k m hlt, hfh_zero k m hlt.le, add_zero])
    refine ⟨hsplit.1, hsplit.2.trans ?_⟩
    have hauto_term : ∀ m ∈ Finset.range (n₀ + 1),
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α)
          (fun y ↦ (seq m).g y + (seq m).h y) (x : AddCircle α) =
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) (seq m).g (x : AddCircle α) +
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) (seq m).h
          (x : AddCircle α) := fun m hm ↦
      automorphize_add_of_support_subset_Icc
        (hg_supp_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
        (hh_supp_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    have hh_n0 : QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) (seq n₀).h
        (x : AddCircle α) = 0 := by
      rw [AddCircle.automorphize_coe_eq_tsum_add_mul]
      exact (tsum_congr fun k ↦ by
        simpa [sub_eq_add_neg, neg_mul] using hfh_zero (-k) n₀ le_rfl).trans tsum_zero
    have hacc : (∑ m ∈ Finset.range n₀,
          (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) (seq m).g
            (x : AddCircle α) +
           QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) (seq m).h
            (x : AddCircle α))) = (state n₀).1.φ (x : AddCircle α) := by
      rw [hstate_φ n₀]; simp [Finset.sum_apply]
    rw [Finset.sum_congr rfl hauto_term, Finset.sum_range_succ, hacc, hh_n0, add_zero,
      (hseq n₀).hg_auto (x : AddCircle α) hxn₀]
    ring
  have htile_β : TilesProgReal f β q := by
    rw [tilesProgReal_iff]
    have hae : ∀ᵐ x : ℝ, (x : AddCircle β) ∈ ⋃ n : ℕ, (seq n).B := by
      rw [AddCircle.ae_coe_iff (p := β), ae_iff]; exact hB_full
    filter_upwards [hae] with x hx
    rcases mem_iUnion.mp hx with ⟨n₀, hxn₀⟩
    have hfg_zero : ∀ k : ℤ, ∀ m : ℕ, n₀ < m → (seq m).g (x - (k : ℝ) * β) = 0 := fun k m hmn ↦
      by_contra fun hne ↦ Set.disjoint_left.mp (hseq m).hU_disj_β
        ⟨x - (k : ℝ) * β, (hseq m).hg_supp hne, hcoe_sub x k⟩
        (hstate_D m ▸ mem_iUnion₂.mpr ⟨n₀, Finset.mem_range.mpr hmn, hxn₀⟩)
    have hfh_zero : ∀ k : ℤ, ∀ m : ℕ, n₀ < m → (seq m).h (x - (k : ℝ) * β) = 0 := fun k m hmn ↦
      by_contra fun hne ↦ Set.disjoint_left.mp (hseq m).hV_disj_β
        ⟨x - (k : ℝ) * β, (hseq m).hh_supp hne, hcoe_sub x k⟩
        (hstate_D m ▸ mem_iUnion₂.mpr ⟨n₀, Finset.mem_range.mpr hmn, hxn₀⟩)
    have hsplit := tsum_sub_mul_eq_sum_automorphize (δ := β) (x := x)
      (B_max := (state (n₀ + 1)).1.r) (s := Finset.range (n₀ + 1))
      (f_part := fun m y ↦ (seq m).g y + (seq m).h y) (f := f)
      (fun m hm ↦ (Function.support_add _ _).trans (union_subset
        (hg_supp_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
        (hh_supp_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))))
      (fun k ↦ tsum_eq_sum (s := Finset.range (n₀ + 1)) fun m hm ↦ by
        have hlt : n₀ < m := by simpa using hm
        rw [hfg_zero k m hlt, hfh_zero k m hlt, add_zero])
    refine ⟨hsplit.1, hsplit.2.trans ?_⟩
    have hauto_term : ∀ m ∈ Finset.range (n₀ + 1),
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β)
          (fun y ↦ (seq m).g y + (seq m).h y) (x : AddCircle β) =
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) (seq m).g (x : AddCircle β) +
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) (seq m).h
          (x : AddCircle β) := fun m hm ↦
      automorphize_add_of_support_subset_Icc
        (hg_supp_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
        (hh_supp_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    have hacc : (∑ m ∈ Finset.range n₀,
          (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) (seq m).g
            (x : AddCircle β) +
           QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) (seq m).h
            (x : AddCircle β))) = (state n₀).1.ψ (x : AddCircle β) := by
      rw [hstate_ψ n₀]; simp [Finset.sum_apply]
    rw [Finset.sum_congr rfl hauto_term, Finset.sum_range_succ, hacc,
      (hseq n₀).hh_auto (x : AddCircle β) hxn₀]
    ring
  exact ⟨f, hf_cont, hf_tendsto, htile_α, htile_β⟩

end MainTheorems

section SlowDecayAndWitnesses

/-- Non-integrability for non-proportional levels: if `0 < α, β` and a measurable function
`f : ℝ → ℂ` satisfies `SimultaneousTile f α β p q` with `(p, q)` not proportional to `(β, α)`,
then `f` is not Lebesgue integrable on `ℝ`. -/
theorem SimultaneousTile.not_integrable_of_not_isProportionalVec {f : ℝ → ℂ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {p q : ℂ} (hf_meas : Measurable f)
    (htile : SimultaneousTile f α β p q)
    (hprop : ¬ IsProportionalVec (p, q) ((β : ℂ), (α : ℂ))) :
    ¬ Integrable f volume :=
  fun hf_int ↦ hprop (propA2_1 hα hβ hf_meas (Or.inl hf_int) htile)

/-- Infinite support measure for bounded non-proportional simultaneous tiles: if `0 < α, β` and a
bounded measurable function `f : ℝ → ℂ` satisfies `SimultaneousTile f α β p q` with `(p, q)` not
proportional to `(β, α)`, then `Function.support f` has infinite Lebesgue measure. -/
theorem SimultaneousTile.volume_support_eq_top_of_bound {f : ℝ → ℂ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {p q : ℂ} (hf_meas : Measurable f) {M : ℝ}
    (hbound : ∀ x, ‖f x‖ ≤ M) (htile : SimultaneousTile f α β p q)
    (hprop : ¬ IsProportionalVec (p, q) ((β : ℂ), (α : ℂ))) :
    volume (Function.support f) = ⊤ := by
  by_contra hne_top
  have hS_meas : MeasurableSet (Function.support f) := hf_meas (measurableSet_singleton 0).compl
  have hOn : IntegrableOn f (Function.support f) volume :=
    IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hne_top) hf_meas.aestronglyMeasurable M
      (Eventually.of_forall hbound)
  have hf_int : Integrable f volume := by
    rw [show f = (Function.support f).indicator f from indicator_support.symm]
    exact hOn.integrable_indicator hS_meas
  exact htile.not_integrable_of_not_isProportionalVec hα hβ hf_meas hprop hf_int

/-- Slow-decay realization for non-proportional levels: for `0 < α, β` with `Irrational (α / β)`
and `(p, q)` not proportional to `(β, α)`, there exists a continuous function `f : ℝ → ℂ` vanishing
at infinity satisfying `SimultaneousTile f α β p q` that is neither Lebesgue integrable nor
supported on a set of finite measure. -/
theorem thmR25_1_not_integrable {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β))
    {p q : ℂ} (hprop : ¬ IsProportionalVec (p, q) ((β : ℂ), (α : ℂ))) :
    ∃ f : ℝ → ℂ,
      Continuous f ∧ Tendsto f (cocompact ℝ) (𝓝 0) ∧ SimultaneousTile f α β p q ∧
      ¬ Integrable f volume ∧ volume (Function.support f) = ⊤ := by
  obtain ⟨f, hf_cont, hf_tend, htile⟩ := thmR25_1 hα hβ hirr p q
  have hf_bound : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M := by
    simp only [Metric.tendsto_nhds, dist_zero_right] at hf_tend
    obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp (hf_tend 1 zero_lt_one)
    obtain ⟨M₀, hM₀⟩ := (hK_comp.image hf_cont.norm).bddAbove
    refine ⟨max M₀ 1, fun x ↦ ?_⟩
    by_cases hxK : x ∈ K
    · exact (hM₀ ⟨x, hxK, rfl⟩).trans (le_max_left _ _)
    · exact (hK_sub hxK).le.trans (le_max_right _ _)
  rcases hf_bound with ⟨M, hM⟩
  exact ⟨f, hf_cont, hf_tend, htile,
    htile.not_integrable_of_not_isProportionalVec hα hβ hf_cont.measurable hprop,
    htile.volume_support_eq_top_of_bound hα hβ hf_cont.measurable hM hprop⟩

/-- Concrete non-vacuity witness for `thmR25_1` and slow decay: with `α = Real.sqrt 2`, `β = 1`,
and `(p, q) = (1, 0)`, there exists a continuous function vanishing at infinity simultaneously
tiling `ℝ` with `(Real.sqrt 2)ℤ` at level `1` and `ℤ` at level `0`, which is not integrable and
has infinite support measure. -/
theorem exists_continuous_tendsto_zero_simultaneousTile_sqrt_two :
    ∃ f : ℝ → ℂ,
      Continuous f ∧ Tendsto f (cocompact ℝ) (𝓝 0) ∧
      SimultaneousTile f (Real.sqrt 2) 1 1 0 ∧
      ¬ Integrable f volume ∧ volume (Function.support f) = ⊤ := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hirr : Irrational (Real.sqrt 2 / 1) := by simpa using irrational_sqrt_two
  have hprop : ¬ IsProportionalVec ((1 : ℂ), (0 : ℂ)) (((1 : ℝ) : ℂ), (Real.sqrt 2 : ℂ)) := by
    rw [isProportionalVec_real_pair_iff hsqrt_pos.ne']
    intro heq
    have hre := congrArg Complex.re heq
    simp at hre
  exact thmR25_1_not_integrable hsqrt_pos zero_lt_one hirr hprop

/-- Concrete non-vacuity witness for `lemFC1_1` on `AddCircle (Real.sqrt 2)` and `AddCircle 1`. -/
theorem lemFC1_1_witness_sqrt_two :
    let hfact : Fact (0 < Real.sqrt 2) := ⟨Real.sqrt_pos.mpr (by norm_num)⟩
    ∃ (U : Set ℝ) (f : ℝ → ℂ) (A' : Set (AddCircle (Real.sqrt 2))),
      IsElementaryReal U ∧ U ⊆ Ioi 0 ∧
      ((↑) : ℝ → AddCircle (Real.sqrt 2)) '' U = Set.univ ∧
      ((↑) : ℝ → AddCircle (1 : ℝ)) '' U ⊆ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo 0 1 ∧
      Continuous f ∧ Function.support f ⊆ U ∧ (∀ x, ‖f x‖ ≤ 1 / 2) ∧
      IsElementaryCircle (Real.sqrt 2) A' ∧
      volume (Set.univ \ A') < ENNReal.ofReal (1 / 2) ∧
      (∀ θ ∈ A', QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples (Real.sqrt 2)) f θ =
        (1 : ℂ)) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have : Fact (0 < Real.sqrt 2) := ⟨hsqrt_pos⟩
  obtain ⟨U, f, A', hU, hU_sub, hU_α, hU_β, hf_cont, hf_supp, hf_bd, hA', _, hvol, hauto⟩ :=
    lemFC1_1 zero_lt_one (by simpa using irrational_sqrt_two)
      (isElementaryCircle_univ hsqrt_pos)
      (continuousOn_const (c := (1 : ℂ))) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1) 0
  exact ⟨U, f, A', hU, hU_sub, hU_α, hU_β, hf_cont, hf_supp, hf_bd, hA', hvol, hauto⟩

end SlowDecayAndWitnesses

end Papers.arxiv_2211_16058
end
