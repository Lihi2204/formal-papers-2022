module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04406.PlotkinBound

import PaperLib.Geometry.Sphere.AsymptoticCovering
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2211_04406.Preliminaries

/-!
# Elias–Bassalygo Upper Bounds for Bounded and Unbounded Multiple Packings

This module formalizes Section 14.2 (`\label{sec:eb}`) of `arXiv:2211.04406` under standard Lean
axioms:

1. **Asymptotic spherical cap covering (`\label{lem:covering}`)**: bridge to
   `Metric.exists_sphericalCap_cover_asymp`, providing coverings of `S^{n-1}` by caps of angular
   radius `0 < α < π` with excess exponential rate vanishing as `n → ∞`.
2. **Bounded Elias–Bassalygo upper bound (`\label{thm:eb}`)**: combining asymptotic spherical cap
   coverings with the Plotkin-type cap bound (`plotkin_bound_sphericalCap`) gives the uniform
   spherical rate upper bound `elias_bassalygo_spherical_rate_le`, lifted to all ball codes via
   `reduction_ball_to_spherical` (with boundary `N / P = (L - 1) / L` handled by noise
   antitonicity).
3. **Large-`L` asymptotics and necessary list-size scaling (`\label{rk:ub-asymp}`)**: convergence
   of `(1 / 2) * log ((L - 1) * P / (L * N))` to `(1 / 2) * log (P / N)`, the necessary list-size
   condition `1 / (4 * ε) + 1 ≤ L` to approach capacity within `ε`, and the `L = 2` and
   Plotkin-point specializations.
4. **Translation-averaging unbounded-to-bounded reduction and unbounded Elias–Bassalygo bound
   (`\label{thm:eb-unbdd}`)**: averaging intersections of an unbounded multiple packing with
   translates of `Bⁿ(√(n P))` over `Bⁿ(r + √(n P))` relates `unboundedRate` to the supremum of
   bounded rates, yielding `unboundedCapacity N L ≤ (1 / 2) * log ((L - 1) / (L * 2πeN))`.

## Main declarations

- `Papers.«arxiv-2211.04406».spherical_cap_covering`: asymptotic spherical cap covering
  (`\label{lem:covering}`).
- `Papers.«arxiv-2211.04406».elias_bassalygo_spherical_rate_le`: uniform asymptotic rate upper
  bound for spherical `(P, N, L - 1)`-multiple packings.
- `Papers.«arxiv-2211.04406».elias_bassalygo_bounded`,
  `Papers.«arxiv-2211.04406».elias_bassalygo_bounded_avgRad`: bounded Elias–Bassalygo upper bounds
  (`\label{thm:eb}`).
- `Papers.«arxiv-2211.04406».tendsto_eb_bound_atTop`,
  `Papers.«arxiv-2211.04406».elias_bassalygo_large_L_necessary`: large-`L` convergence and
  necessary list-size bound `1 / (4 * ε) + 1 ≤ L` (`\label{rk:ub-asymp}`).
- `Papers.«arxiv-2211.04406».exists_boundedMultiplePacking_ncard_ge`,
  `Papers.«arxiv-2211.04406».unboundedRate_add_log_ball_volume_le_sSup_boundedRate`: translation
  averaging reduction from unbounded to bounded multiple packings.
- `Papers.«arxiv-2211.04406».elias_bassalygo_unbounded`,
  `Papers.«arxiv-2211.04406».elias_bassalygo_unbounded_avgRad`: unbounded Elias–Bassalygo upper
  bounds (`\label{thm:eb-unbdd}`).

## Source correspondence

Corresponds to Section 14.2 (`\label{sec:eb}`, `\label{lem:covering}`, `\label{thm:eb}`,
`\label{rk:ub-asymp}`, `\label{thm:eb-unbdd}`, and the remark following `\label{thm:eb-unbdd}`)
of `arXiv:2211.04406`.

-/

namespace Papers.arxiv_2211_04406

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Private Arithmetic, Cardinality, Integral, and `EReal` Helpers -/

private lemma ncard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hf : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hunion : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by ext x; simp
    rw [hunion, Finset.sum_insert ha]
    exact (Set.ncard_union_le (f a) (⋃ i ∈ t, f i)).trans
      (Nat.add_le_add_left (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

private lemma setIntegral_finset_sum_on {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {B : Set α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) B μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) B μ ∧
      ∫ x in B, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x in B, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : IntegrableOn (f a) B μ := hf a (Finset.mem_insert_self a t)
    obtain ⟨hft_int, hft_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_fn : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hsum_fn, Finset.sum_insert ha]
    exact ⟨hfa.add hft_int, (integral_add hfa hft_int).trans (by rw [hft_eq])⟩

private lemma ereal_le_of_forall_pos_add {a : EReal} {R : ℝ}
    (h : ∀ ε > 0, a ≤ ((R + ε : ℝ) : EReal)) : a ≤ (R : EReal) := by
  refine le_of_forall_gt fun b hb ↦ ?_
  induction b using EReal.rec with
  | bot => exact absurd hb (not_lt_of_ge bot_le)
  | top => exact (h 1 zero_lt_one).trans_lt (EReal.coe_lt_top _)
  | coe r =>
    have hRr : R < r := EReal.coe_lt_coe_iff.1 hb
    exact (h ((r - R) / 2) (half_pos (sub_pos.2 hRr))).trans_lt
      (EReal.coe_lt_coe_iff.2 (by linarith))

private lemma smul_closedBall_zero_one_eb {n : ℕ} {K : ℝ} (hK : 0 < K) :
    K • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) K := by
  ext x; simp only [Set.mem_smul_set, mem_closedBall_zero_iff]
  refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun hx ↦ ⟨K⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hK.ne',
    one_smul]⟩⟩
  · subst h; rw [norm_smul, Real.norm_of_nonneg hK.le]; nlinarith
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK.le), inv_mul_le_iff₀ hK]; simpa using hx

private lemma half_mul_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have hlog : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1x)
  rw [Real.log_inv] at hlog
  have hsub : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x.ne']; ring
  have hdiv : x / 2 ≤ x / (1 + x) := div_le_div_of_nonneg_left hx0 h1x (by linarith)
  linarith

public section

/-! ### 1. Asymptotic Spherical Cap Covering (`\label{lem:covering}`) -/

/-- Asymptotic spherical cap covering (`\label{lem:covering}`): for every angular radius
`0 < α < π`, there exists a sequence of finite collections `C n ⊆ S^{n - 1}` covering `S^{n - 1}`
for all `n ≥ 3` by closed spherical caps of angular radius `α` whose excess exponential rate
`max 0 ((1 / n) * log |C n| - log (1 / sin α))` converges to `0`. -/
theorem spherical_cap_covering {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) :
    ∃ C : ∀ n : ℕ, Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (∀ n, 3 ≤ n →
        (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
          ⋃ u ∈ C n, Metric.closedSphericalCap (u : EuclideanSpace ℝ (Fin n)) (Real.cos α)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          max 0 ((n : ℝ)⁻¹ * Real.log ((C n).card : ℝ) - Real.log (1 / Real.sin α)))
        Filter.atTop (nhds 0) :=
  Metric.exists_sphericalCap_cover_asymp hα0 hαπ

/-! ### 2. Bounded Elias–Bassalygo Upper Bound (`\label{thm:eb}`) -/

/-- Uniform asymptotic rate upper bound for spherical `(P, N, L - 1)`-multiple packings in the
interior regime `N / P < (L - 1) / L`. -/
theorem elias_bassalygo_spherical_rate_le {L : ℕ} (hL : 2 ≤ L) {P N : ℝ} (hP : 0 < P)
    (hN : 0 < N) (hNP : N / P < ((L : ℝ) - 1) / (L : ℝ)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C : Set (EuclideanSpace ℝ (Fin n)),
        IsSphericalCode n P C → IsBoundedMultiplePacking n P N L C →
          boundedRate n C ≤
            ((((1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) + ε : ℝ)) : EReal) := by
  intro ε hε
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  set R₀ : ℝ := (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N))
  set ρ : ℝ := Real.exp (ε / 2) - 1
  have hρ_pos : 0 < ρ := sub_pos.2 (Real.one_lt_exp_iff.2 (half_pos hε))
  have h1ρ : 1 + ρ = Real.exp (ε / 2) := by dsimp [ρ]; ring
  set q : ℝ := (L : ℝ) * N / (((L : ℝ) - 1) * P * (1 + ρ))
  have hq_pos : 0 < q := by positivity
  have hq_lt_one : q < 1 := by
    have hLN : (L : ℝ) * N < ((L : ℝ) - 1) * P := by
      have := (div_lt_div_iff₀ hP hLpos).1 hNP; linarith
    dsimp [q]; rw [div_lt_one (by positivity)]; nlinarith [mul_pos hL1pos hP]
  set α : ℝ := Real.arcsin (Real.sqrt q)
  have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.2 hq_pos
  have hs_lt_one : Real.sqrt q < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hq_pos.le hq_lt_one
  have hα0 : 0 < α := Real.arcsin_pos.2 hs_pos
  have hα_half : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hs_lt_one
  have hsin_sq : (Real.sin α) ^ 2 = q := by
    rw [Real.sin_arcsin (by linarith) hs_lt_one.le, Real.sq_sqrt hq_pos.le]
  have hNP_cap : ((L : ℝ) - 1) / (L : ℝ) * (Real.sin α) ^ 2 * (1 + ρ) ≤ N / P := by
    rw [hsin_sq]; dsimp [q]
    exact (show ((L : ℝ) - 1) / (L : ℝ) * ((L : ℝ) * N / (((L : ℝ) - 1) * P * (1 + ρ))) *
      (1 + ρ) = N / P by field_simp [hLpos.ne', hL1pos.ne', hP.ne', (by positivity : 1 + ρ ≠ 0)]).le
  have hlog_sin : Real.log (1 / Real.sin α) = R₀ + ε / 4 := by
    have hinv_sq : (1 / Real.sin α) ^ 2 = ((L : ℝ) - 1) * P * (1 + ρ) / ((L : ℝ) * N) := by
      rw [one_div, inv_pow, hsin_sq]; dsimp [q]; rw [inv_div]
    have h1 : Real.log (1 / Real.sin α) = (1 / 2 : ℝ) * Real.log ((1 / Real.sin α) ^ 2) := by
      rw [Real.log_pow]; push_cast; ring
    rw [h1, hinv_sq, mul_div_right_comm,
      Real.log_mul (by positivity) (by positivity), h1ρ, Real.log_exp]; dsimp [R₀]; ring
  set B : ℕ := plotkinCapBound L (ρ⁻¹ + 1)
  have hB_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((B : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (Real.log ((B : ℝ) + 1))
  filter_upwards [Filter.eventually_ge_atTop 1,
    Metric.exists_sphericalCap_cover_limsup_le hα0 (by linarith [Real.pi_pos]) (ε / 4)
      (by positivity),
    hB_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 2))]
      with n hn ⟨U, hU_cov, hU_card⟩ hBlog
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  intro C hC_sph hC_pack
  have hC_fin : C.Finite := hC_pack.finite hn hN
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · rw [boundedRate_empty hn]; exact bot_le
  · have hC_cover : C ⊆ ⋃ u ∈ U, (C ∩ sphericalCap n P α (u : EuclideanSpace ℝ (Fin n))) := by
      intro x hxC
      set r : ℝ := Real.sqrt ((n : ℝ) * P)
      have hr_pos : 0 < r := Real.sqrt_pos.2 (mul_pos hn_pos hP)
      have hx_sph : ‖x‖ = r := mem_sphere_zero_iff_norm.1 ((isSphericalCode_iff.1 hC_sph) hxC)
      have hunit : r⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
          hx_sph, inv_mul_cancel₀ hr_pos.ne']
      rcases Set.mem_iUnion₂.1 (hU_cov (Set.mem_univ ⟨r⁻¹ • x, hunit⟩)) with ⟨u, huU, hxu⟩
      refine Set.mem_iUnion₂.2 ⟨u, huU, hxC, ?_⟩
      rw [sphericalCap_eq_smul_closedSphericalCap hn hP α (u : EuclideanSpace ℝ (Fin n))]
      refine ⟨r⁻¹ • x, ⟨⟨r⁻¹ • x, hunit⟩, hxu, rfl⟩, ?_⟩
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hcap_bd : ∀ u ∈ U,
        (C ∩ sphericalCap n P α (u : EuclideanSpace ℝ (Fin n))).Finite ∧
        (C ∩ sphericalCap n P α (u : EuclideanSpace ℝ (Fin n))).ncard ≤ B := fun u _ ↦
      plotkin_bound_sphericalCap hn hL hP hN hα0 hα_half.le hρ_pos
        (mem_sphere_zero_iff_norm.1 u.2) hNP_cap Set.inter_subset_right
        (hC_pack.subset Set.inter_subset_left)
    have hcard_le : C.ncard ≤ U.card * B := by
      calc C.ncard
          ≤ (⋃ u ∈ U, (C ∩ sphericalCap n P α (u : EuclideanSpace ℝ (Fin n)))).ncard :=
            Set.ncard_le_ncard hC_cover (U.finite_toSet.biUnion fun u hu ↦ (hcap_bd u hu).1)
        _ ≤ ∑ u ∈ U, (C ∩ sphericalCap n P α (u : EuclideanSpace ℝ (Fin n))).ncard :=
            ncard_biUnion_finset_le U _ (fun u hu ↦ (hcap_bd u hu).1)
        _ ≤ ∑ _u ∈ U, B := Finset.sum_le_sum fun u hu ↦ (hcap_bd u hu).2
        _ = U.card * B := by rw [Finset.sum_const, smul_eq_mul]
    have hC_pos : 0 < C.ncard := (Set.ncard_pos hC_fin).2 hC_ne
    have hU_pos : 0 < U.card := by
      by_contra h0; have hU0 : U.card = 0 := by omega
      rw [hU0, zero_mul] at hcard_le; omega
    have hlog_card : Real.log (C.ncard : ℝ) ≤
        Real.log (U.card : ℝ) + Real.log ((B : ℝ) + 1) := by
      rw [← Real.log_mul (Nat.cast_pos.2 hU_pos).ne' (by positivity)]
      refine Real.log_le_log (Nat.cast_pos.2 hC_pos) ?_
      have h1 : (C.ncard : ℝ) ≤ (U.card : ℝ) * (B : ℝ) := by exact_mod_cast hcard_le
      nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
    have hlog_U : Real.log (U.card : ℝ) ≤ (n : ℝ) * (R₀ + ε / 2) := by
      have h1 := Real.log_le_log (Nat.cast_pos.2 hU_pos) hU_card
      rw [Real.log_exp, hlog_sin] at h1; linarith
    rw [boundedRate_eq_of_finite_nonempty hC_fin hC_ne, EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_left hlog_card (inv_nonneg.2 hn_pos.le)
    have hmulU := mul_le_mul_of_nonneg_left hlog_U (inv_nonneg.2 hn_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmulU
    rw [mul_add] at hmul; linarith

/-- Bounded Elias–Bassalygo upper bound (`\label{thm:eb}`): for `2 ≤ L`, `0 < P`, `0 < N`, and
`N / P ≤ (L - 1) / L`,
`boundedCapacity P N L ≤ (1 / 2) * log ((L - 1) * P / (L * N))`. -/
theorem elias_bassalygo_bounded {L : ℕ} (hL : 2 ≤ L) {P N : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hNP : N / P ≤ ((L : ℝ) - 1) / (L : ℝ)) :
    boundedCapacity P N L ≤
      (((1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) : ℝ) : EReal) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hinterior : ∀ {N₁ : ℝ}, 0 < N₁ → N₁ / P < ((L : ℝ) - 1) / (L : ℝ) →
      boundedCapacity P N₁ L ≤
        (((1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N₁)) : ℝ) : EReal) :=
    fun {N₁} hN₁ hN₁P ↦ boundedCapacity_le_of_eventually fun ε hε ↦ by
      set R₁ : ℝ := (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N₁))
      set N' : ℝ := N₁ * Real.exp (-(ε / 2))
      have hN'_pos : 0 < N' := by positivity
      have hN'_lt : N' < N₁ := by
        dsimp [N']; nlinarith [Real.exp_lt_one_iff.2 (show -(ε / 2) < 0 by linarith)]
      have hN'P : N' / P < ((L : ℝ) - 1) / (L : ℝ) :=
        lt_trans (div_lt_div_of_pos_right hN'_lt hP) hN₁P
      set R' : ℝ := (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N'))
      have hR'_eq : R' = R₁ + ε / 4 := by
        dsimp [R', R₁, N']
        have hdiv : ((L : ℝ) - 1) * P / ((L : ℝ) * (N₁ * Real.exp (-(ε / 2)))) =
            (((L : ℝ) - 1) * P / ((L : ℝ) * N₁)) * Real.exp (ε / 2) := by
          rw [Real.exp_neg]; field_simp [hLpos.ne', hN₁.ne', (Real.exp_pos (ε / 2)).ne']
        rw [hdiv, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
      have hratio_noise : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * N₁ / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (nhds N₁) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 - (((n + 1 : ℕ) : ℝ))⁻¹) * N₁)
            Filter.atTop (nhds N₁) := by
          have hinv := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).comp
            (tendsto_add_atTop_nat 1)
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const N₁
        refine h1.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
        push_cast; field_simp [hn1]; ring
      have hratio_rate : Filter.Tendsto
          (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (R' + ε / 3))
          Filter.atTop (nhds (R' + ε / 3)) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) * (R' + ε / 3))
            Filter.atTop (nhds (R' + ε / 3)) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)).mul_const
              (R' + ε / 3)
        refine h1.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        push_cast; field_simp [hn0]
      have hsph_ev := (tendsto_add_atTop_nat 1).eventually
        (elias_bassalygo_spherical_rate_le hL hP hN'_pos hN'P (ε / 3) (by positivity))
      filter_upwards [Filter.eventually_ge_atTop 1, hsph_ev,
        hratio_noise.eventually (Ioi_mem_nhds hN'_lt),
        hratio_rate.eventually (Iio_mem_nhds (by linarith : R' + ε / 3 < R₁ + ε))]
        with n hn hsph hnoise hscale
      intro C hC
      have hC_fin : C.Finite := hC.finite hn hN₁
      rcases C.eq_empty_or_nonempty with rfl | hC_ne
      · rw [boundedRate_empty hn]; exact bot_le
      · obtain ⟨hC'_sph, hC'_pack, hC'_card⟩ :=
          reduction_ball_to_spherical (by omega : 1 ≤ L) hP.le hN₁.le hC
        let C' := augmentToSphere n P '' C
        have hrate' : boundedRate (n + 1) C' ≤ ((R' + ε / 3 : ℝ) : EReal) :=
          hsph C' hC'_sph (hC'_pack.anti_noise hnoise.le)
        have hncard_eq : C'.ncard = C.ncard := by rw [Set.ncard_def, Set.ncard_def, hC'_card]
        rw [boundedRate_eq_of_finite_nonempty (hC_fin.image _) (hC_ne.image _),
          EReal.coe_le_coe_iff, hncard_eq] at hrate'
        rw [boundedRate_eq_of_finite_nonempty hC_fin hC_ne, EReal.coe_le_coe_iff]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
        have hrew : (n : ℝ)⁻¹ * Real.log (C.ncard : ℝ) =
            (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (C.ncard : ℝ)) := by
          field_simp [hn_pos.ne', hn1_pos.ne']
        rw [hrew]
        exact (mul_le_mul_of_nonneg_left hrate' (by positivity)).trans hscale.le
  rcases lt_or_eq_of_le hNP with hlt | heq
  · exact hinterior hN hlt
  · have harg_one : ((L : ℝ) - 1) * P / ((L : ℝ) * N) = 1 := by
      have h1 := (div_eq_div_iff hP.ne' hLpos.ne').1 heq
      rw [div_eq_one_iff_eq (mul_pos hLpos hN).ne']; linarith
    rw [harg_one, Real.log_one, mul_zero]
    refine ereal_le_of_forall_pos_add fun ε hε ↦ ?_
    set N₁ : ℝ := N * Real.exp (-(2 * ε))
    have hN₁_pos : 0 < N₁ := by positivity
    have hN₁_lt : N₁ < N := by
      dsimp [N₁]; nlinarith [Real.exp_lt_one_iff.2 (show -(2 * ε) < 0 by linarith)]
    have hle := (boundedCapacity_anti_noise hN₁_lt.le L).trans
      (hinterior hN₁_pos (by rw [← heq]; exact div_lt_div_of_pos_right hN₁_lt hP))
    have hval : (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N₁)) = 0 + ε := by
      have h1 : ((L : ℝ) - 1) * P = (L : ℝ) * N := by
        have := (div_eq_div_iff hP.ne' hLpos.ne').1 heq; linarith
      dsimp [N₁]
      have hdiv : ((L : ℝ) - 1) * P / ((L : ℝ) * (N * Real.exp (-(2 * ε)))) = Real.exp (2 * ε) := by
        rw [h1, Real.exp_neg]; field_simp [hLpos.ne', hN.ne', (Real.exp_pos (2 * ε)).ne']
      rw [hdiv, Real.log_exp]; ring
    rwa [hval] at hle

/-- Bounded average-radius Elias–Bassalygo upper bound (immediate from `elias_bassalygo_bounded`
via `boundedAvgRadCapacity_le_boundedCapacity`). -/
theorem elias_bassalygo_bounded_avgRad {L : ℕ} (hL : 2 ≤ L) {P N : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hNP : N / P ≤ ((L : ℝ) - 1) / (L : ℝ)) :
    boundedAvgRadCapacity P N L ≤
      (((1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) : ℝ) : EReal) :=
  (boundedAvgRadCapacity_le_boundedCapacity hN.le (by omega)).trans
    (elias_bassalygo_bounded hL hP hN hNP)

/-! ### 3. Large-`L` Asymptotics and Necessary List-Size Scaling (`\label{rk:ub-asymp}`) -/

/-- Large-`L` limit of the bounded Elias–Bassalygo upper bound (`\label{rk:ub-asymp}`): for
`0 < P` and `0 < N`, `(1 / 2) * log ((L - 1) * P / (L * N)) → (1 / 2) * log (P / N)` as
`L → ∞`. -/
theorem tendsto_eb_bound_atTop {P N : ℝ} (hP : 0 < P) (hN : 0 < N) :
    Filter.Tendsto
      (fun L : ℕ ↦ (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)))
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.log (P / N))) := by
  have hinv : Filter.Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have harg : Filter.Tendsto (fun L : ℕ ↦ (1 - (L : ℝ)⁻¹) * (P / N))
      Filter.atTop (nhds (P / N)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (P / N)
  have hlog :=
    ((Real.continuousAt_log (div_pos hP hN).ne').tendsto.comp harg).const_mul (1 / 2 : ℝ)
  refine hlog.congr' ((Filter.eventually_ge_atTop 1).mono fun L hL ↦ ?_)
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Function.comp_apply]; congr 2; field_simp [hLne, hN.ne']

/-- Necessary list-size lower bound from the Elias–Bassalygo bound (`\label{rk:ub-asymp}`):
for `2 ≤ L`, `0 < P`, `0 < N`, and `0 < ε`, if the Elias–Bassalygo upper bound is within `ε` of
`(1 / 2) * log (P / N)`, then `1 / (4 * ε) + 1 ≤ L`. -/
theorem elias_bassalygo_large_L_necessary {L : ℕ} (hL : 2 ≤ L) {P N ε : ℝ} (hP : 0 < P)
    (hN : 0 < N) (hε : 0 < ε)
    (h : (1 / 2 : ℝ) * Real.log (P / N) - ε ≤
      (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N))) :
    1 / (4 * ε) + 1 ≤ (L : ℝ) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1ge : (1 : ℝ) ≤ (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hsplit : (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) =
      (1 / 2 : ℝ) * Real.log (P / N) - (1 / 2 : ℝ) * Real.log (1 + 1 / ((L : ℝ) - 1)) := by
    have hfrac : ((L : ℝ) - 1) * P / ((L : ℝ) * N) = (P / N) / (1 + 1 / ((L : ℝ) - 1)) := by
      field_simp [hLpos.ne', hL1pos.ne', hN.ne']; ring
    rw [hfrac, Real.log_div (div_pos hP hN).ne' (by positivity)]; ring
  rw [hsplit] at h
  have hlog_ge : 1 / (4 * ((L : ℝ) - 1)) ≤ (1 / 2 : ℝ) * Real.log (1 + 1 / ((L : ℝ) - 1)) := by
    have h1 := half_mul_le_log_one_add (by positivity : (0 : ℝ) ≤ 1 / ((L : ℝ) - 1))
      ((div_le_one hL1pos).2 hL1ge)
    have h2 : 1 / (4 * ((L : ℝ) - 1)) = (1 / 2 : ℝ) * (1 / ((L : ℝ) - 1) / 2) := by
      field_simp [hL1pos.ne']; ring
    rw [h2]; linarith
  have hle_eps : 1 / (4 * ((L : ℝ) - 1)) ≤ ε := by linarith
  have h1 : 1 / (4 * ε) ≤ (L : ℝ) - 1 := by rw [div_le_iff₀ (by positivity)] at hle_eps ⊢; linarith
  linarith

/-- Specialization of the bounded Elias–Bassalygo upper bound at `L = 2` (`\label{rk:ub-asymp}`).
-/
theorem eb_bound_two_eq (P N : ℝ) :
    (1 / 2 : ℝ) * Real.log ((((2 : ℕ) : ℝ) - 1) * P / (((2 : ℕ) : ℝ) * N)) =
      (1 / 2 : ℝ) * Real.log (P / (2 * N)) := by
  congr 2; push_cast; ring

/-- At the Plotkin point `N = ((L - 1) / L) * P`, the bounded Elias–Bassalygo upper bound vanishes
(`\label{rk:ub-asymp}`). -/
theorem eb_bound_plotkin_point_eq_zero {L : ℕ} (hL : 2 ≤ L) {P : ℝ} (hP : 0 < P) :
    let N := ((L : ℝ) - 1) / (L : ℝ) * P
    (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) = 0 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  intro N
  have h1 : ((L : ℝ) - 1) * P / ((L : ℝ) * N) = 1 := by
    dsimp [N]; field_simp [hLpos.ne', hL1pos.ne', hP.ne']
  rw [h1, Real.log_one, mul_zero]

/-! ### 4. Translation-Averaging Unbounded-to-Bounded Reduction -/

/-- Every unbounded `(N, L - 1)`-multiple packing (`1 ≤ n`, `0 < N`) has finite intersection with
every closed ball `closedBall 0 r` (`0 ≤ r`). -/
theorem IsUnboundedMultiplePacking.finite_inter_closedBall {n L : ℕ} (hn : 1 ≤ n)
    {N r : ℝ} (hN : 0 < N) (hr : 0 ≤ r) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsUnboundedMultiplePacking n N L C) :
    (C ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) r).Finite := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Pr : ℝ := r ^ 2 / (n : ℝ)
  have hsqrt : Real.sqrt ((n : ℝ) * Pr) = r := by
    dsimp [Pr]; rw [mul_div_cancel₀ _ hn_pos.ne', Real.sqrt_sq hr]
  have hbdd : IsBoundedMultiplePacking n Pr N L (C ∩ closedBall 0 r) := by
    rw [isBoundedMultiplePacking_iff, hsqrt]
    exact ⟨Set.inter_subset_right, hC.subset Set.inter_subset_left⟩
  exact hbdd.finite hn hN

/-- Translation-averaging density extraction: for `1 ≤ n`, `0 < P`, `0 < N`, `0 ≤ r`, and any
unbounded `(N, L - 1)`-multiple packing `C ⊆ ℝⁿ`, there exists a bounded `(P, N, L - 1)`-multiple
packing `C' ⊆ Bⁿ(√(n P))` whose cardinality is at least
`|C ∩ Bⁿ(r)| * vol(Bⁿ(√(n P))) / vol(Bⁿ(r + √(n P)))`. -/
theorem exists_boundedMultiplePacking_ncard_ge {n L : ℕ} (hn : 1 ≤ n) {P N r : ℝ}
    (hP : 0 < P) (hN : 0 < N) (hr : 0 ≤ r) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsUnboundedMultiplePacking n N L C) :
    ∃ C' : Set (EuclideanSpace ℝ (Fin n)),
      IsBoundedMultiplePacking n P N L C' ∧ C'.Finite ∧
      ((C ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) r).ncard : ℝ) *
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P)))).toReal /
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + Real.sqrt ((n : ℝ) * P)))).toReal ≤
        (C'.ncard : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set R : ℝ := Real.sqrt ((n : ℝ) * P)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (mul_pos hn_pos hP)
  set S : Set (EuclideanSpace ℝ (Fin n)) := C ∩ closedBall 0 r
  have hS_fin : S.Finite := hC.finite_inter_closedBall hn hN hr
  let F := hS_fin.toFinset
  have hF_card : F.card = S.ncard := (Set.ncard_eq_toFinset_card S hS_fin).symm
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (r + R)
  have hB_pos : 0 < volume.real B := by
    rw [measureReal_def, volume_real_closedBall_eq n (by linarith) 0]
    exact mul_pos (pow_pos (by linarith) n) (Metric.unitBallVolume_pos n)
  have hB_lt_top : volume B < ⊤ := measure_closedBall_lt_top
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ∑ c ∈ F, Set.indicator (closedBall c R) (fun _ ↦ (1 : ℝ)) x
  have hf_eq_card : ∀ x, f x = ((F.filter fun c ↦ x ∈ closedBall c R).card : ℝ) := fun x ↦ by
    dsimp [f]; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by by_cases hx : x ∈ closedBall c R <;> simp [hx]
  have hint_ind : ∀ c ∈ F, IntegrableOn
      (Set.indicator (closedBall c R) (fun _ ↦ (1 : ℝ))) B volume := fun _ _ ↦
    (integrableOn_const (C := (1 : ℝ)) hB_lt_top.ne).indicator isClosed_closedBall.measurableSet
  obtain ⟨hf_int, hf_sum_eq⟩ := setIntegral_finset_sum_on F _ hint_ind
  have hf_integral : ∫ x in B, f x =
      (S.ncard : ℝ) * (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
    rw [hf_sum_eq]
    have hterm : ∀ c ∈ F, ∫ x in B, Set.indicator (closedBall c R) (fun _ ↦ (1 : ℝ)) x =
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := fun c hc ↦ by
      have hc_sub : closedBall c R ⊆ B := fun x hx ↦ mem_closedBall.2 <| by
        have := dist_triangle x c 0
        linarith [mem_closedBall.1 hx, mem_closedBall.1 (hS_fin.mem_toFinset.1 hc).2]
      rw [setIntegral_indicator isClosed_closedBall.measurableSet, Set.inter_eq_right.2 hc_sub,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        volume_real_closedBall_eq n hR_pos.le c, volume_real_closedBall_eq n hR_pos.le 0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hF_card]
  set M : ℝ := (S.ncard : ℝ) *
    (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal / volume.real B
  have hexists_x₀ : ∃ x₀ ∈ B, M ≤ f x₀ := by
    rcases Nat.eq_zero_or_pos S.ncard with hS0 | hSpos
    · refine ⟨0, mem_closedBall_self (by linarith), ?_⟩
      simp [M, hS0, hf_eq_card]
    · have hVR_pos : 0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
        rw [volume_real_closedBall_eq n hR_pos.le 0]
        exact mul_pos (pow_pos hR_pos n) (Metric.unitBallVolume_pos n)
      have hM_pos : 0 < M := div_pos (mul_pos (Nat.cast_pos.2 hSpos) hVR_pos) hB_pos
      set k : ℕ := Nat.ceil M
      have hk_pos : 0 < k := Nat.ceil_pos.2 hM_pos
      by_contra hnone; push Not at hnone
      have hint_le : ∫ x in B, f x ≤ ((k - 1 : ℕ) : ℝ) * volume.real B := by
        calc ∫ x in B, f x ≤ ∫ _x in B, ((k - 1 : ℕ) : ℝ) :=
              setIntegral_mono_on hf_int
                (integrableOn_const hB_lt_top.ne) isClosed_closedBall.measurableSet fun x hx ↦ by
                  have hlt := hnone x hx; rw [hf_eq_card] at hlt ⊢
                  exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_ceil.2 hlt)
          _ = ((k - 1 : ℕ) : ℝ) * volume.real B := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hk1_lt : ((k - 1 : ℕ) : ℝ) < M := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]; linarith [Nat.ceil_lt_add_one hM_pos.le]
      have hMB : M * volume.real B = ∫ x in B, f x := by
        rw [hf_integral]; dsimp [M]; exact div_mul_cancel₀ _ hB_pos.ne'
      linarith [mul_lt_mul_of_pos_right hk1_lt hB_pos]
  obtain ⟨x₀, _, hx₀⟩ := hexists_x₀
  let C' : Set (EuclideanSpace ℝ (Fin n)) := (· + (-x₀)) '' (S ∩ closedBall x₀ R)
  have hC'_sub : C' ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    rintro _ ⟨c, ⟨_, hcB⟩, rfl⟩
    dsimp only
    rw [mem_closedBall, dist_eq_norm, sub_zero, ← sub_eq_add_neg, ← dist_eq_norm]
    exact mem_closedBall.1 hcB
  have hC'_pack : IsBoundedMultiplePacking n P N L C' := isBoundedMultiplePacking_iff.2
    ⟨hC'_sub, (hC.subset (Set.inter_subset_left.trans Set.inter_subset_left)).add_const (-x₀)⟩
  have hC'_card : (C'.ncard : ℝ) = f x₀ := by
    have hfilt : ((F.filter fun c ↦ x₀ ∈ closedBall c R) : Set (EuclideanSpace ℝ (Fin n))) =
        S ∩ closedBall x₀ R := by
      ext c; simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, F,
        hS_fin.mem_toFinset, mem_closedBall, dist_comm]
    rw [Set.ncard_image_of_injective _ (add_left_injective (-x₀)), ← hfilt,
      Set.ncard_coe_finset, hf_eq_card]
  exact ⟨C', hC'_pack, (hS_fin.subset Set.inter_subset_left).image _, by rwa [hC'_card]⟩

/-- Unbounded-to-bounded rate inequality via translation averaging: for `1 ≤ n`, `2 ≤ L`,
`0 < P`, `0 < N`, and any unbounded `(N, L - 1)`-multiple packing `C ⊆ ℝⁿ`,
`unboundedRate n C + n⁻¹ * log vol(Bⁿ(√(n P))) ≤ sSup {boundedRate n C' | C' bounded packing}`.
-/
theorem unboundedRate_add_log_ball_volume_le_sSup_boundedRate {n L : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L)
    {P N : ℝ} (hP : 0 < P) (hN : 0 < N) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsUnboundedMultiplePacking n N L C) :
    unboundedRate n C +
        ((((n : ℝ)⁻¹ * Real.log
          (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P)))).toReal :
            ℝ)) : EReal) ≤
      sSup {r : EReal | ∃ C', IsBoundedMultiplePacking n P N L C' ∧ r = boundedRate n C'} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set R : ℝ := Real.sqrt ((n : ℝ) * P)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (mul_pos hn_pos hP)
  set V_P : ℝ := (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal
  have hVP_pos : 0 < V_P := by
    dsimp [V_P]; rw [volume_real_closedBall_eq n hR_pos.le 0]
    exact mul_pos (pow_pos hR_pos n) (Metric.unitBallVolume_pos n)
  set v_P : ℝ := (n : ℝ)⁻¹ * Real.log V_P
  set S_n : EReal :=
    sSup {r : EReal | ∃ C', IsBoundedMultiplePacking n P N L C' ∧ r = boundedRate n C'}
  have hS_nonneg : (0 : EReal) ≤ S_n :=
    le_sSup ⟨{0}, isBoundedMultiplePacking_singleton_zero hL, (boundedRate_singleton n 0).symm⟩
  induction hS : S_n using EReal.rec with
  | bot =>
    rw [hS] at hS_nonneg; exact absurd hS_nonneg (not_le_of_gt (by decide : (⊥ : EReal) < 0))
  | top => exact le_top
  | coe s =>
    have hub_le : unboundedRate n C ≤ ((s - v_P : ℝ) : EReal) := by
      refine ereal_le_of_forall_pos_add fun δ hδ ↦ ?_
      rw [unboundedRate_def, unboundedRateWith_def]
      refine Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ ?_
      have hlog_ratio : Filter.Tendsto (fun K : ℝ ↦ Real.log ((K + R) / K)) atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun K : ℝ ↦ 1 + R / K) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_const_nhds.div_atTop tendsto_id)
        have h2 : Filter.Tendsto (fun K : ℝ ↦ (K + R) / K) atTop (nhds 1) :=
          h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun K hK ↦ by field_simp [hK.ne'])
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp h2
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hlog_ratio.eventually (Iio_mem_nhds hδ)] with K hK hKδ
      rw [smul_closedBall_zero_one_eb hK]
      have hCK_fin : (C ∩ closedBall 0 K).Finite := hC.finite_inter_closedBall hn hN hK.le
      rcases (C ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) K).eq_empty_or_nonempty with
        hemp | hne
      · rw [hemp, Set.encard_empty, ENat.toENNReal_zero, ENNReal.zero_div, ENNReal.log_zero,
          EReal.coe_mul_bot_of_pos (inv_pos.2 hn_pos)]
        exact bot_le
      · obtain ⟨C', hC'_pack, hC'_fin, hC'_card⟩ :=
          exists_boundedMultiplePacking_ncard_ge hn hP hN hK.le hC
        have hCK_pos : 0 < (C ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) K).ncard :=
          (Set.ncard_pos hCK_fin).2 hne
        have hvol_KR_pos :
            0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + R))).toReal := by
          rw [volume_real_closedBall_eq n (by linarith) 0]
          exact mul_pos (pow_pos (by linarith) n) (Metric.unitBallVolume_pos n)
        have hvol_K_pos :
            0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)).toReal := by
          rw [volume_real_closedBall_eq n hK.le 0]
          exact mul_pos (pow_pos hK n) (Metric.unitBallVolume_pos n)
        have hC'_pos : (0 : ℝ) < (C'.ncard : ℝ) :=
          lt_of_lt_of_le (div_pos (mul_pos (Nat.cast_pos.2 hCK_pos) hVP_pos) hvol_KR_pos) hC'_card
        have hrate_C' : (n : ℝ)⁻¹ * Real.log (C'.ncard : ℝ) ≤ s := by
          have hle : boundedRate n C' ≤ (s : EReal) := by
            rw [← hS]; exact le_sSup ⟨C', hC'_pack, rfl⟩
          rwa [boundedRate_eq_of_finite_nonempty hC'_fin
            ((Set.ncard_pos hC'_fin).1 (Nat.cast_pos.1 hC'_pos)), EReal.coe_le_coe_iff] at hle
        have hcard_enn : ENat.toENNReal (C ∩ closedBall 0 K).encard =
            ENNReal.ofReal ((C ∩ closedBall 0 K).ncard : ℝ) := by
          rw [hCK_fin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card _ hCK_fin]
          simp [ENNReal.ofReal_natCast]
        rw [hcard_enn,
          ← ENNReal.ofReal_toReal (measure_closedBall_lt_top
            (x := (0 : EuclideanSpace ℝ (Fin n))) (r := K)).ne,
          ← ENNReal.ofReal_div_of_pos hvol_K_pos,
          ENNReal.log_ofReal_of_pos (div_pos (Nat.cast_pos.2 hCK_pos) hvol_K_pos),
          ← EReal.coe_mul, EReal.coe_le_coe_iff]
        have hdensity_le : ((C ∩ closedBall 0 K).ncard : ℝ) /
              (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)).toReal ≤
            (C'.ncard : ℝ) * ((K + R) / K) ^ n / V_P := by
          have hratio : (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + R))).toReal /
              (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)).toReal =
              ((K + R) / K) ^ n := by
            rw [volume_real_closedBall_eq n (by linarith) 0, volume_real_closedBall_eq n hK.le 0,
              div_pow]; field_simp [(Metric.unitBallVolume_pos n).ne', hK.ne']
          have h1 : ((C ∩ closedBall 0 K).ncard : ℝ) * V_P ≤
              (C'.ncard : ℝ) *
                (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + R))).toReal :=
            (div_le_iff₀ hvol_KR_pos).1 hC'_card
          rw [div_le_div_iff₀ hvol_K_pos hVP_pos, ← hratio]
          have h3 : (C'.ncard : ℝ) *
              ((volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + R))).toReal /
                (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)).toReal) *
              (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) K)).toReal =
              (C'.ncard : ℝ) *
                (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (K + R))).toReal :=
            by field_simp [hvol_K_pos.ne']
          linarith
        have hlog_le := Real.log_le_log (div_pos (Nat.cast_pos.2 hCK_pos) hvol_K_pos) hdensity_le
        rw [Real.log_div (by positivity) hVP_pos.ne',
          Real.log_mul hC'_pos.ne' (pow_ne_zero n (div_pos (by linarith) hK).ne'),
          Real.log_pow] at hlog_le
        have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 hn_pos.le)
        have halg : (n : ℝ)⁻¹ * (Real.log (C'.ncard : ℝ) +
              (n : ℝ) * Real.log ((K + R) / K) - Real.log V_P) =
            (n : ℝ)⁻¹ * Real.log (C'.ncard : ℝ) + Real.log ((K + R) / K) - v_P := by
          dsimp [v_P]; field_simp [hn_pos.ne']
        linarith
    have hadd := add_le_add_left hub_le (v_P : EReal)
    rwa [← EReal.coe_add, sub_add_cancel] at hadd

/-! ### 5. Unbounded Elias–Bassalygo Upper Bound (`\label{thm:eb-unbdd}`) -/

/-- Unbounded Elias–Bassalygo upper bound (`\label{thm:eb-unbdd}`): for `2 ≤ L` and `0 < N`,
`unboundedCapacity N L ≤ (1 / 2) * log ((L - 1) / (L * 2πeN))`. -/
theorem elias_bassalygo_unbounded {L : ℕ} (hL : 2 ≤ L) {N : ℝ} (hN : 0 < N) :
    unboundedCapacity N L ≤
      (((1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) / ((L : ℝ) * 2 * Real.pi * Real.exp 1 * N)) : ℝ) :
        EReal) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  set P : ℝ := 2 * (L : ℝ) * N / ((L : ℝ) - 1)
  have hP : 0 < P := by positivity
  have hNP : N / P ≤ ((L : ℝ) - 1) / (L : ℝ) := by
    dsimp [P]; rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hLpos]
    nlinarith [mul_pos (mul_pos hLpos hL1pos) hN]
  set R_bdd : ℝ := (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N))
  set R_vol : ℝ := (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * P)
  set R_unbdd : ℝ :=
    (1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) / ((L : ℝ) * 2 * Real.pi * Real.exp 1 * N))
  have hR_sub : R_bdd - R_vol = R_unbdd := by
    dsimp [R_bdd, R_vol, R_unbdd]
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp [hLpos.ne', hL1pos.ne', hP.ne', hN.ne', hpi.ne', he.ne']
  have heb_bdd : boundedCapacity P N L ≤ (R_bdd : EReal) := elias_bassalygo_bounded hL hP hN hNP
  rw [unboundedCapacity_def]
  refine unboundedCapacityWith_le_of_eventually fun ε hε ↦ ?_
  have hlimsup_lt :
      Filter.limsup
        (fun n : ℕ ↦
          sSup {r : EReal | ∃ C, IsBoundedMultiplePacking n P N L C ∧ r = boundedRate n C})
        Filter.atTop < ((R_bdd + ε / 2 : ℝ) : EReal) := by
    rw [← boundedCapacity_def]
    exact heb_bdd.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  have hev_vol := (tendsto_log_closedBall_volume hP).eventually
    (Ioi_mem_nhds (by linarith : R_vol - ε / 2 < R_vol))
  filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_lt_of_limsup_lt hlimsup_lt,
    hev_vol] with n hn hsup hvol
  intro C hC
  set v_P : ℝ := (n : ℝ)⁻¹ * Real.log
    (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P)))).toReal
  have htr : unboundedRate n C + (v_P : EReal) ≤ ((R_bdd + ε / 2 : ℝ) : EReal) :=
    (unboundedRate_add_log_ball_volume_le_sSup_boundedRate hn hL hP hN hC).trans hsup.le
  rw [← unboundedRate_def]
  induction hr : unboundedRate n C using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [hr, EReal.top_add_coe] at htr; exact absurd htr (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at htr
    rw [EReal.coe_le_coe_iff]; linarith

/-- Unbounded average-radius Elias–Bassalygo upper bound (immediate from
`elias_bassalygo_unbounded` via `unboundedAvgRadCapacity_le_unboundedCapacity`). -/
theorem elias_bassalygo_unbounded_avgRad {L : ℕ} (hL : 2 ≤ L) {N : ℝ} (hN : 0 < N) :
    unboundedAvgRadCapacity N L ≤
      (((1 / 2 : ℝ) * Real.log (((L : ℝ) - 1) / ((L : ℝ) * 2 * Real.pi * Real.exp 1 * N)) : ℝ) :
        EReal) :=
  (unboundedAvgRadCapacity_le_unboundedCapacity hN.le (by omega)).trans
    (elias_bassalygo_unbounded hL hN)

/-- Large-`L` limit of the unbounded Elias–Bassalygo upper bound (Section 14.2 Remark): for
`0 < N`, `(1 / 2) * log ((L - 1) / (L * 2πeN)) → (1 / 2) * log (1 / (2πeN))` as `L → ∞`. -/
theorem tendsto_eb_unbounded_bound_atTop {N : ℝ} (hN : 0 < N) :
    Filter.Tendsto
      (fun L : ℕ ↦ (1 / 2 : ℝ) *
        Real.log (((L : ℝ) - 1) / ((L : ℝ) * 2 * Real.pi * Real.exp 1 * N)))
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.log (1 / (2 * Real.pi * Real.exp 1 * N)))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : Filter.Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have harg : Filter.Tendsto
      (fun L : ℕ ↦ (1 - (L : ℝ)⁻¹) / (2 * Real.pi * Real.exp 1 * N))
      Filter.atTop (nhds (1 / (2 * Real.pi * Real.exp 1 * N))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div_const
      (2 * Real.pi * Real.exp 1 * N)
  have hlog := ((Real.continuousAt_log (by positivity)).tendsto.comp harg).const_mul (1 / 2 : ℝ)
  refine hlog.congr' ((Filter.eventually_ge_atTop 1).mono fun L hL ↦ ?_)
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Function.comp_apply]; congr 2; field_simp [hLne, hpi.ne', he.ne', hN.ne']

end

end Papers.arxiv_2211_04406
