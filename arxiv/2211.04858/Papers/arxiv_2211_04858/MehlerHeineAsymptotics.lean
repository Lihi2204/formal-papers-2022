module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_04858.MehlerHeineLimits
public import Papers.arxiv_2211_04858.MehlerHeineZeroEnum

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Polynomial.Order

/-!
# Mehler–Heine Zero Convergence for Type II and Multiple Laguerre Polynomials

Formalizes the smallest-zero convergence theorems of Section 3.4.1 ("Smallest zeros", lines
618–634) of Walter Van Assche and Thomas Wolfs, *"Multiple orthogonal polynomials associated with
the exponential integral"* (`arXiv:2211.04858`) under standard Lean axioms, building on
`MehlerHeineLimits` and `MehlerHeineZeroEnum`:

1. **General Hurwitz root convergence (`tendsto_scaled_real_roots_of_tendstoLocallyUniformlyOn`)**:
   deduces convergence of the `j`-th scaled simple positive root `(N k)² * zeros k j` to
   `posZeroWithMult₀F₂ a b c j` from locally uniform convergence on `ℂ`.
2. **Smallest zeros of `typeIIPoly` (Proposition, line 621)**: `tendsto_typeIIZero_mehlerHeine`.
3. **Multiple Laguerre Mehler–Heine limit and ratio limit (lines 630–634)**:
   `tendstoLocallyUniformlyOn_multiLaguerreII_mehlerHeine`,
   `tendsto_multiLaguerreIIZero_mehlerHeine`, and `tendsto_typeIIZero_div_multiLaguerreIIZero`.

## Main declarations

* `tendsto_typeIIZero_mehlerHeine`, `tendstoLocallyUniformlyOn_multiLaguerreII_mehlerHeine`,
  `tendsto_multiLaguerreIIZero_mehlerHeine`, `tendsto_typeIIZero_div_multiLaguerreIIZero`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3.4.1, Proposition (lines 618–628): `tendsto_typeIIZero_mehlerHeine`.
  - Section 3.4.1, lines 630–634: `tendstoLocallyUniformlyOn_multiLaguerreII_mehlerHeine`,
    `tendsto_multiLaguerreIIZero_mehlerHeine`, `tendsto_typeIIZero_div_multiLaguerreIIZero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Complex Filter Finset Metric Polynomial Set
open scoped Nat Topology

/-! ### 1. Zero Convergence for Type II and Multiple Laguerre Polynomials (Lines 621, 630–634) -/

section ZeroConvergence

private lemma card_filter_lt_of_strictMono {N : ℕ} {z : Fin N → ℝ} (hz : StrictMono z)
    {j : ℕ} (hj : j < N) {r₁ r₂ : ℝ}
    (hc₁ : (Finset.univ.filter fun i : Fin N ↦ z i < r₁).card ≤ j)
    (hc₂ : j + 1 ≤ (Finset.univ.filter fun i : Fin N ↦ z i < r₂).card) :
    r₁ ≤ z ⟨j, hj⟩ ∧ z ⟨j, hj⟩ < r₂ := by
  let j₀ : Fin N := ⟨j, hj⟩
  have hlow : r₁ ≤ z j₀ := by
    by_contra! hlt
    have hsub : Finset.Iic j₀ ⊆ Finset.univ.filter fun i : Fin N ↦ z i < r₁ := fun i hi ↦
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, (hz.monotone (Finset.mem_Iic.mp hi)).trans_lt hlt⟩
    have hcard : j + 1 ≤ j := by
      simpa [j₀, Fin.card_Iic] using
        ((Fin.card_Iic j₀).symm.trans_le (Finset.card_le_card hsub)).trans hc₁
    omega
  have hup : z j₀ < r₂ := by
    by_contra! hle
    have hsub : (Finset.univ.filter fun i : Fin N ↦ z i < r₂) ⊆ Finset.Iio j₀ := fun i hi ↦ by
      rw [Finset.mem_Iio]; by_contra! hij
      exact absurd (hle.trans (hz.monotone hij)) (not_le.mpr (Finset.mem_filter.mp hi).2)
    have hcard : j + 1 ≤ j := by
      simpa [j₀, Fin.card_Iio] using
        hc₂.trans ((Finset.card_le_card hsub).trans (Fin.card_Iio j₀).le)
    omega
  exact ⟨hlow, hup⟩

private lemma tendsto_scaled_real_roots_of_tendstoLocallyUniformlyOn
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {P : ℕ → ℝ[X]} {N : ℕ → ℕ} {scale : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hP_ne : ∀ᶠ k in atTop, P k ≠ 0)
    (hscale : ∀ᶠ k in atTop, scale k ≠ 0) {zeros : ∀ k, Fin (N k) → ℝ}
    (hzeros_mono : ∀ᶠ k in atTop, StrictMono (zeros k))
    (hzeros_pos : ∀ᶠ k in atTop, ∀ i, 0 < zeros k i)
    (hzeros_root : ∀ᶠ k in atTop, ∀ i, (P k).eval (zeros k i) = 0)
    (hP_splits : ∀ᶠ k in atTop, (P k).Splits)
    (hP_nodup : ∀ᶠ k in atTop, (P k).roots.Nodup)
    (hP_card : ∀ᶠ k in atTop, (P k).roots.card = N k)
    (hconv : TendstoLocallyUniformlyOn
      (fun k (z : ℂ) ↦
        (scale k : ℂ) * ((P k).map Complex.ofRealHom).eval (z / ((N k : ℂ) ^ 2)))
      (fun z ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * z)))
      atTop Set.univ) (j : ℕ) :
    Tendsto
      (fun k ↦ (N k : ℝ) ^ 2 * if h : j < N k then zeros k ⟨j, h⟩ else 0)
      atTop (𝓝 (posZeroWithMult₀F₂ a b c j)) := by
  classical
  let g : ℂ → ℂ := fun w ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))
  let F : ℕ → ℂ → ℂ := fun k z ↦
    (scale k : ℂ) * ((P k).map Complex.ofRealHom).eval (z / ((N k : ℂ) ^ 2))
  let x₀ := posZeroWithMult₀F₂ a b c j
  let S := {x : ℝ | 0 < x ∧ j + 1 ≤ ∑ᶠ z ∈ closedBall (0 : ℂ) x, analyticOrderNatAt g z}
  have hx₀_eq : x₀ = sInf S := by
    dsimp only [x₀, S, g]
    rw [posZeroWithMult₀F₂_def, ite_eq_left ⟨ha, hb, hc⟩]
  have hx₀_pos : 0 < x₀ := posZeroWithMult₀F₂_pos ha hb hc j
  have hS_ne : S.Nonempty := sInf_0F2_set_nonempty ha hb hc j
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.le⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r₁, r₂, hr₁_pos, hr₁_gt, hr₁_lt, hr₂_gt, hr₂_lt, _, hsph₁, hsph₂,
      hr₁_cb, hr₁_ball, hr₂_cb, hr₂_ball⟩ :=
    exists_separating_radii_0F2 ha hb hc hx₀_pos hε
  have hm₀_le : (∑ᶠ z ∈ ball (0 : ℂ) r₁, analyticOrderNatAt g z) ≤ j := by
    have hr₁_not : r₁ ∉ S := fun h ↦ not_lt.mpr (hx₀_eq ▸ csInf_le hS_bdd h) hr₁_lt
    have h1 : (∑ᶠ z ∈ closedBall (0 : ℂ) r₁, analyticOrderNatAt g z) ≤ j := by
      have : ¬ j + 1 ≤ ∑ᶠ z ∈ closedBall (0 : ℂ) r₁, analyticOrderNatAt g z :=
        fun h ↦ hr₁_not ⟨hr₁_pos, h⟩
      omega
    rwa [hr₁_cb, ← hr₁_ball] at h1
  have hm₁_ge : j + 1 ≤ ∑ᶠ z ∈ ball (0 : ℂ) r₂, analyticOrderNatAt g z := by
    obtain ⟨x, hxS, hxr₂⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (hx₀_eq ▸ hr₂_gt)
    rw [hr₂_ball, ← hr₂_cb x ⟨hx₀_eq ▸ csInf_le hS_bdd hxS, hxr₂.le⟩]
    exact hxS.2
  have hg_ana := analyticOnNhd_hgSeriesC_0F2_scaled (c := c) ha hb
  have hF_ana : ∀ k, AnalyticOnNhd ℂ (F k) Set.univ := fun k ↦
    analyticOnNhd_const.mul ((AnalyticOnNhd.eval_polynomial _).comp
      (analyticOnNhd_id.div_const) (fun _ _ ↦ mem_univ _))
  have hhur₁ := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
    (hg_ana.mono (subset_univ _)) (Eventually.of_forall fun k ↦ (hF_ana k).mono (subset_univ _))
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hconv
      (sphere 0 r₁) (subset_univ _) (isCompact_sphere 0 r₁)) hsph₁
  have hhur₂ := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
    (hg_ana.mono (subset_univ _)) (Eventually.of_forall fun k ↦ (hF_ana k).mono (subset_univ _))
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hconv
      (sphere 0 r₂) (subset_univ _) (isCompact_sphere 0 r₂)) hsph₂
  have hcount : ∀ᶠ k in atTop,
      (∀ r : ℝ, ∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt (F k) z =
        (Finset.univ.filter fun i : Fin (N k) ↦ (N k : ℝ) ^ 2 * zeros k i < r).card) := by
    filter_upwards [hN (eventually_ge_atTop 1), hP_ne, hscale, hzeros_mono, hzeros_pos,
      hzeros_root, hP_splits, hP_nodup, hP_card] with k hkN hkP hksc hkmono hkpos hkroot
      hksplits hknodup hkcard r
    have hkN1 : 1 ≤ N k := hkN
    let PC := (P k).map Complex.ofRealHom
    have hPC_ne : PC ≠ 0 := map_ne_zero hkP
    have hN_ne : (N k : ℂ) ≠ 0 := by exact_mod_cast (by omega : N k ≠ 0)
    have hN2_pos : (0 : ℝ) < (N k : ℝ) ^ 2 :=
      sq_pos_of_pos (by exact_mod_cast (by omega : 0 < N k))
    have hroots_eq : (P k).roots.toFinset = Finset.univ.image (zeros k) := by
      have hsub : Finset.univ.image (zeros k) ⊆ (P k).roots.toFinset := fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((mem_roots hkP).mpr (hkroot i))
      exact (eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ hkmono.injective, Finset.card_fin]
        exact (Multiset.toFinset_card_le _).trans hkcard.le)).symm
    have hPC_nodup : PC.roots.Nodup :=
      hksplits.roots_map Complex.ofRealHom ▸ hknodup.map Complex.ofReal_injective
    let sZ : Finset ℂ := Finset.univ.image fun i : Fin (N k) ↦ (((N k : ℝ) ^ 2 * zeros k i : ℝ) : ℂ)
    have hord_F : ∀ z : ℂ, analyticOrderNatAt (F k) z = if z ∈ sZ then 1 else 0 := fun z ↦ by
      have hmul : analyticOrderAt (F k) z =
          analyticOrderAt (fun w : ℂ ↦ PC.eval (w / ((N k : ℂ) ^ 2))) z := by
        have hF_eq : F k = (fun _ ↦ (scale k : ℂ)) * fun w ↦ PC.eval (w / ((N k : ℂ) ^ 2)) := rfl
        have hPC_ana : AnalyticAt ℂ (fun w ↦ PC.eval (w / ((N k : ℂ) ^ 2))) z :=
          ((AnalyticOnNhd.eval_polynomial PC).comp
            (analyticOnNhd_id.div_const) fun _ _ ↦ mem_univ _) z (mem_univ z)
        have hsc0 : analyticOrderAt (fun _ : ℂ ↦ (scale k : ℂ)) z = 0 :=
          analyticOrderAt_eq_zero.mpr (Or.inr (Complex.ofReal_ne_zero.mpr hksc))
        rw [hF_eq, analyticOrderAt_mul analyticAt_const hPC_ana, hsc0, zero_add]
      have hcomp : analyticOrderAt (fun w : ℂ ↦ PC.eval (w / ((N k : ℂ) ^ 2))) z =
          analyticOrderAt (fun u : ℂ ↦ PC.eval u) (z / ((N k : ℂ) ^ 2)) := by
        have hdiv : (fun w : ℂ ↦ PC.eval (w / ((N k : ℂ) ^ 2))) =
            (fun u : ℂ ↦ PC.eval u) ∘ fun w : ℂ ↦ ((N k : ℂ) ^ 2)⁻¹ * w := by
          funext w; simp [div_eq_inv_mul]
        have hd : deriv (fun w : ℂ ↦ ((N k : ℂ) ^ 2)⁻¹ * w) z ≠ 0 := by
          have h : HasDerivAt (fun w : ℂ ↦ ((N k : ℂ) ^ 2)⁻¹ * w) (((N k : ℂ) ^ 2)⁻¹) z := by
            simpa using (hasDerivAt_id z).const_mul (((N k : ℂ) ^ 2)⁻¹)
          rw [h.deriv]; exact inv_ne_zero (pow_ne_zero 2 hN_ne)
        rw [hdiv, analyticOrderAt_comp_of_deriv_ne_zero (analyticAt_const.mul analyticAt_id) hd,
          div_eq_inv_mul]
      rw [analyticOrderNatAt, hmul, hcomp, Polynomial.analyticOrderAt_eval hPC_ne,
        ENat.toNat_natCast, ← count_roots]
      by_cases hz : z ∈ sZ
      · rw [ite_eq_left hz]
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
        refine Multiset.count_eq_one_of_mem hPC_nodup ?_
        rw [hksplits.roots_map Complex.ofRealHom, Multiset.mem_map]
        refine ⟨zeros k i,
          Multiset.mem_toFinset.mp (hroots_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)),
          ?_⟩
        simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_natCast]
        exact (mul_div_cancel_left₀ (zeros k i : ℂ) (pow_ne_zero 2 hN_ne)).symm
      · rw [ite_eq_right hz]
        refine Multiset.count_eq_zero.mpr fun hmem ↦ hz ?_
        rw [hksplits.roots_map Complex.ofRealHom, Multiset.mem_map] at hmem
        obtain ⟨x, hx_mem, hx_eq⟩ := hmem
        obtain ⟨i, -, rfl⟩ :=
          Finset.mem_image.mp (hroots_eq ▸ Multiset.mem_toFinset.mpr hx_mem)
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        have hdiv : z / ((N k : ℂ) ^ 2) = (zeros k i : ℂ) := hx_eq.symm
        rw [div_eq_iff (pow_ne_zero 2 hN_ne)] at hdiv
        rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, hdiv, mul_comm]
    have hsum1 : (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt (F k) z) =
        ∑ z ∈ sZ with z ∈ ball (0 : ℂ) r, 1 := by
      have h1 : (∑ᶠ z ∈ ball (0 : ℂ) r, analyticOrderNatAt (F k) z) =
          ∑ z ∈ sZ with z ∈ ball (0 : ℂ) r, analyticOrderNatAt (F k) z :=
        finsum_mem_eq_sum_of_subset _ (fun z ⟨hzb, hzs⟩ ↦ by
          rw [Function.mem_support, hord_F] at hzs
          exact Finset.mem_filter.mpr ⟨by by_contra hnot; simp [hnot] at hzs, hzb⟩)
          (fun z hz ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2)
      rw [h1]
      exact Finset.sum_congr rfl fun z hz ↦ by rw [hord_F, ite_eq_left (Finset.mem_filter.mp hz).1]
    have hinj_sZ : ∀ i ∈ Finset.univ, ∀ i' ∈ Finset.univ,
        (((N k : ℝ) ^ 2 * zeros k i : ℝ) : ℂ) = (((N k : ℝ) ^ 2 * zeros k i' : ℝ) : ℂ) →
          i = i' :=
      fun i _ i' _ h ↦ hkmono.injective (mul_left_cancel₀ hN2_pos.ne' (Complex.ofReal_injective h))
    rw [hsum1, Finset.sum_filter, Finset.sum_image hinj_sZ, Finset.card_eq_sum_ones,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm : ‖(((N k : ℝ) ^ 2 * zeros k i : ℝ) : ℂ)‖ = (N k : ℝ) ^ 2 * zeros k i := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hN2_pos (hkpos i))]
    rw [mem_ball, dist_zero_right, hnorm]
  have hall := Filter.Eventually.and hhur₁ (Filter.Eventually.and hhur₂
    (Filter.Eventually.and (hN (eventually_ge_atTop (j + 1)))
      (Filter.Eventually.and hcount hzeros_mono)))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hall
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hball₁, hball₂, hkN, hkcount, hkmono⟩ := hK k hk
  have hkN1 : j + 1 ≤ N k := hkN
  have hjN : j < N k := by omega
  simp only [dite_eq_left hjN]
  have hscaled_mono : StrictMono (fun i : Fin (N k) ↦ (N k : ℝ) ^ 2 * zeros k i) := by
    have hN2 : (0 : ℝ) < (N k : ℝ) ^ 2 :=
      sq_pos_of_pos (by exact_mod_cast (by omega : 0 < N k))
    intro a b hab; exact mul_lt_mul_of_pos_left (hkmono hab) hN2
  obtain ⟨hlow, hup⟩ := card_filter_lt_of_strictMono hscaled_mono hjN
    (by rw [← hkcount r₁, hball₁]; exact hm₀_le) (by rw [← hkcount r₂, hball₂]; exact hm₁_ge)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Section 3.4.1 Proposition (second part, line 621)**: for `-1 < α`, `-1 < α + ν`, `0 < q₂`,
and `n₂ / (n₁ + n₂) → q₂`, `(n₁ + n₂)² * p_{j, n₁, n₂} →
posZeroWithMult₀F₂ (α + 1) (α + ν + 1) q₂ j`. -/
theorem tendsto_typeIIZero_mehlerHeine {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {q₂ : ℝ} (hq₂_pos : 0 < q₂) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    (hq₂ : Tendsto
      (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 q₂))
    (j : ℕ) :
    Tendsto
      (fun k ↦ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) ^ 2 *
        if h : j < (nSeq k).1 + (nSeq k).2 then
          typeIIZero α ν (nSeq k).1 (nSeq k).2 ⟨j, h⟩
        else 0)
      atTop (𝓝 (posZeroWithMult₀F₂ (α + 1) (α + ν + 1) q₂ j)) := by
  have hconv := tendstoLocallyUniformlyOn_typeIIPoly_mehlerHeine hα hαν nSeq hN hq₂
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_div] at hconv
  exact tendsto_scaled_real_roots_of_tendstoLocallyUniformlyOn (by linarith) (by linarith) hq₂_pos
    hN (Eventually.of_forall fun _ ↦ typeIIPoly_ne_zero hαν _ _)
    (Eventually.of_forall fun _ ↦ div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (mul_ne_zero (ascPochhammer_eval_pos_of_pos (by linarith) _).ne'
        (ascPochhammer_eval_pos_of_pos (by linarith) _).ne'))
    (Eventually.of_forall fun _ ↦ strictMono_typeIIZero hα hαν _ _)
    (Eventually.of_forall fun _ i ↦ typeIIZero_pos hα hαν _ _ i)
    (Eventually.of_forall fun _ i ↦ eval_typeIIPoly_typeIIZero hα hαν _ _ i)
    (Eventually.of_forall fun _ ↦ splits_typeIIPoly hα hαν _ _)
    (Eventually.of_forall fun _ ↦ nodup_roots_typeIIPoly hα hαν _ _)
    (Eventually.of_forall fun _ ↦ card_roots_typeIIPoly hα hαν _ _)
    hconv j

/-- **Section 3.4.1 (line 631)**: locally uniform Mehler–Heine convergence on `ℂ` for
`multiLaguerreII α β n₁ n₂` at `z / (n₁ + n₂)²` to `{}_0F_2(-; α + 1, β + 1; -(q₁ q₂) z)`. -/
theorem tendstoLocallyUniformlyOn_multiLaguerreII_mehlerHeine {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    {q₁ q₂ : ℝ}
    (hq₁ : Tendsto
      (fun k ↦ ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 q₁))
    (hq₂ : Tendsto
      (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 q₂)) :
    TendstoLocallyUniformlyOn
      (fun k (z : ℂ) ↦
        ((-1 : ℝ) ^ ((nSeq k).1 + (nSeq k).2) /
          ((ascPochhammer ℝ (nSeq k).1).eval (α + 1) *
            (ascPochhammer ℝ (nSeq k).2).eval (β + 1)) : ℂ) *
        ((multiLaguerreII α β (nSeq k).1 (nSeq k).2).map Complex.ofRealHom).eval
          (z / ((((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ) ^ 2)))
      (fun z ↦
        hgSeriesC ![] ![((α + 1 : ℝ) : ℂ), ((β + 1 : ℝ) : ℂ)] (-(((q₁ * q₂ : ℝ) : ℂ) * z)))
      atTop Set.univ := by
  let N : ℕ → ℕ := fun k ↦ (nSeq k).1 + (nSeq k).2
  let P : ℕ → ℝ[X] := fun k ↦ multiLaguerreII α β (nSeq k).1 (nSeq k).2
  let scale : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ (N k) /
      ((ascPochhammer ℝ (nSeq k).1).eval (α + 1) * (ascPochhammer ℝ (nSeq k).2).eval (β + 1))
  let summand : ℕ → ℕ → ℕ → ℝ := fun k r j ↦
    ((nSeq k).2.choose j : ℝ) * ((nSeq k).1.choose (r - j) : ℝ) *
      (ascPochhammer ℝ j).eval (α + ((nSeq k).1 : ℝ) + 1) /
      ((ascPochhammer ℝ j).eval (β + 1) * (N k : ℝ) ^ (2 * r))
  let coeffFn : ℕ → ℕ → ℝ := fun k r ↦
    ((-1 : ℝ) ^ r / (ascPochhammer ℝ r).eval (α + 1)) * ∑ j ∈ range (r + 1), summand k r j
  have ha1 : 0 < α + 1 := by linarith
  have hb1 : 0 < β + 1 := by linarith
  let mβ : ℝ := min (β + 1) 1
  have hmβ_pos : 0 < mβ := lt_min hb1 zero_lt_one
  let C₁ : ℝ := 2 + |α + 1|
  have hC₁_ge : 1 ≤ C₁ := by dsimp only [C₁]; linarith [abs_nonneg (α + 1)]
  have hN_real : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hq₁_nn : 0 ≤ q₁ := ge_of_tendsto hq₁ (Eventually.of_forall fun _ ↦ by positivity)
  have hq₂_nn : 0 ≤ q₂ := ge_of_tendsto hq₂ (Eventually.of_forall fun _ ↦ by positivity)
  have hq₁_le : q₁ ≤ 1 := le_of_tendsto hq₁ (by
    filter_upwards [hN (eventually_ge_atTop 1)] with k hk
    rw [div_le_one (by exact_mod_cast hk)]
    exact_mod_cast Nat.le_add_right (nSeq k).1 (nSeq k).2)
  have hq₂_le : q₂ ≤ 1 := le_of_tendsto hq₂ (by
    filter_upwards [hN (eventually_ge_atTop 1)] with k hk
    rw [div_le_one (by exact_mod_cast hk)]
    exact_mod_cast Nat.le_add_left (nSeq k).2 (nSeq k).1)
  have hsum_bound : ∀ {k r j : ℕ}, 1 ≤ N k → j ≤ r → r ≤ N k →
      0 ≤ summand k r j ∧
      summand k r j ≤ mβ⁻¹ * C₁ ^ r * (1 / ((j ! : ℝ) * ((r - j)! : ℝ))) *
        ((N k : ℝ) ^ (r - j))⁻¹ := by
    intro k r j hNk hjr hrN
    have hNpos : (0 : ℝ) < (N k : ℝ) := by exact_mod_cast hNk
    have hpoch_nn : 0 ≤ (ascPochhammer ℝ j).eval (α + ((nSeq k).1 : ℝ) + 1) :=
      (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (nSeq k).1]) j).le
    have hpoch_le : (ascPochhammer ℝ j).eval (α + ((nSeq k).1 : ℝ) + 1) ≤ (C₁ * (N k : ℝ)) ^ j := by
      rw [ascPochhammer_eval_eq_prod_range, show (C₁ * (N k : ℝ)) ^ j =
          ∏ _i ∈ range j, (C₁ * (N k : ℝ)) by simp]
      refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i hi ↦ ?_
      · linarith [Nat.cast_nonneg (α := ℝ) (nSeq k).1, Nat.cast_nonneg (α := ℝ) i]
      · have hiN : (i : ℝ) ≤ (N k : ℝ) := by
          exact_mod_cast (mem_range.mp hi).le.trans (hjr.trans hrN)
        have hn1_real : ((nSeq k).1 : ℝ) ≤ (N k : ℝ) := by
          exact_mod_cast Nat.le_add_right (nSeq k).1 (nSeq k).2
        have hN1 : (1 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hNk
        calc α + ((nSeq k).1 : ℝ) + 1 + (i : ℝ)
            ≤ |α + 1| + ((nSeq k).1 : ℝ) + (i : ℝ) := by linarith [le_abs_self (α + 1)]
          _ ≤ |α + 1| * (N k : ℝ) + (N k : ℝ) + (N k : ℝ) := by nlinarith [abs_nonneg (α + 1)]
          _ = C₁ * (N k : ℝ) := by dsimp only [C₁]; ring
    have hpow_N : (N k : ℝ) ^ j * (N k : ℝ) ^ (r - j) * (N k : ℝ) ^ j / (N k : ℝ) ^ (2 * r) =
        ((N k : ℝ) ^ (r - j))⁻¹ := by
      have h1 : j + (r - j) + j + (r - j) = 2 * r := by omega
      rw [div_eq_iff (pow_ne_zero _ hNpos.ne'), inv_mul_eq_div,
        eq_div_iff (pow_ne_zero _ hNpos.ne')]
      calc (N k : ℝ) ^ j * (N k : ℝ) ^ (r - j) * (N k : ℝ) ^ j * (N k : ℝ) ^ (r - j)
          = (N k : ℝ) ^ (j + (r - j) + j + (r - j)) := by simp only [pow_add]
        _ = (N k : ℝ) ^ (2 * r) := by rw [h1]
    have hc2 := choose_le_pow_div_factorial (j := j) (Nat.le_add_left (nSeq k).2 (nSeq k).1)
    have hc1 := choose_le_pow_div_factorial (j := r - j) (Nat.le_add_right (nSeq k).1 (nSeq k).2)
    have hC₁_pow := pow_le_pow_right₀ hC₁_ge hjr
    have hmβ_le : ((ascPochhammer ℝ j).eval (β + 1))⁻¹ ≤ mβ⁻¹ :=
      inv_anti₀ hmβ_pos (ascPochhammer_eval_ge_min hb1 j)
    have hpb_nn : 0 ≤ ((ascPochhammer ℝ j).eval (β + 1))⁻¹ :=
      inv_nonneg.mpr (ascPochhammer_eval_pos_of_pos hb1 j).le
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hpoch_nn)
      (mul_nonneg (ascPochhammer_eval_pos_of_pos hb1 j).le (by positivity)), ?_⟩
    dsimp only [summand]
    calc ((nSeq k).2.choose j : ℝ) * ((nSeq k).1.choose (r - j) : ℝ) *
          (ascPochhammer ℝ j).eval (α + ((nSeq k).1 : ℝ) + 1) /
          ((ascPochhammer ℝ j).eval (β + 1) * (N k : ℝ) ^ (2 * r))
        = ((nSeq k).2.choose j : ℝ) * ((nSeq k).1.choose (r - j) : ℝ) *
            (ascPochhammer ℝ j).eval (α + ((nSeq k).1 : ℝ) + 1) *
            ((ascPochhammer ℝ j).eval (β + 1))⁻¹ / (N k : ℝ) ^ (2 * r) := by ring
      _ ≤ ((N k : ℝ) ^ j / (j ! : ℝ)) * ((N k : ℝ) ^ (r - j) / ((r - j)! : ℝ)) *
            (C₁ * (N k : ℝ)) ^ j * mβ⁻¹ / (N k : ℝ) ^ (2 * r) := by gcongr
      _ = mβ⁻¹ * C₁ ^ j * (1 / ((j ! : ℝ) * ((r - j)! : ℝ))) * ((N k : ℝ) ^ (r - j))⁻¹ := by
            rw [← hpow_N, mul_pow]; ring
      _ ≤ mβ⁻¹ * C₁ ^ r * (1 / ((j ! : ℝ) * ((r - j)! : ℝ))) * ((N k : ℝ) ^ (r - j))⁻¹ := by
            gcongr
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  refine tendstoLocallyUniformlyOn_poly_mehlerHeine P N scale coeffFn hN
    (Eventually.of_forall fun k ↦ (natDegree_multiLaguerreII α β _ _).le)
    (Eventually.of_forall fun k r _ ↦ by
      dsimp only [scale, P, coeffFn, summand]
      rw [coeff_multiLaguerreII_normalized hα hβ (nSeq k).1 (nSeq k).2 r, mul_sum, div_eq_mul_inv,
        Finset.sum_mul, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      ring) ?_ ?_
  · intro r
    have htail_lim : ∀ j < r, Tendsto (fun k ↦ summand k r j) atTop (𝓝 0) := fun j hj ↦ by
      have hp : Tendsto (fun k ↦ ((N k : ℝ) ^ (r - j))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : r - j ≠ 0) |>.comp hN_real)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using
          hp.const_mul (mβ⁻¹ * C₁ ^ r * (1 / ((j ! : ℝ) * ((r - j)! : ℝ))))) ?_ ?_
      · filter_upwards [hN (eventually_ge_atTop (max 1 r))] with k hk
        have hk1 : max 1 r ≤ N k := hk
        exact (hsum_bound (le_trans (le_max_left _ _) hk1) hj.le
          (le_trans (le_max_right _ _) hk1)).1
      · filter_upwards [hN (eventually_ge_atTop (max 1 r))] with k hk
        have hk1 : max 1 r ≤ N k := hk
        exact (hsum_bound (le_trans (le_max_left _ _) hk1) hj.le
          (le_trans (le_max_right _ _) hk1)).2
    have hmain_lim : Tendsto (fun k ↦ summand k r r) atTop
        (𝓝 ((q₂ ^ r / (r ! : ℝ)) * q₁ ^ r / (ascPochhammer ℝ r).eval (β + 1))) := by
      have hc2_lim : Tendsto (fun k ↦ ((nSeq k).2.choose r : ℝ) / (N k : ℝ) ^ r) atTop
          (𝓝 (q₂ ^ r / (r ! : ℝ))) := by
        have hrew : ∀ᶠ k in atTop, ((nSeq k).2.choose r : ℝ) / (N k : ℝ) ^ r =
            (∏ i ∈ range r, ((nSeq k).2 / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) -
              (i : ℝ) / (N k : ℝ))) / (r ! : ℝ) := by
          filter_upwards [hN (eventually_ge_atTop 1)] with k hk
          have hk1 : 1 ≤ N k := hk
          have hNne : (N k : ℝ) ≠ 0 := by exact_mod_cast (by omega : N k ≠ 0)
          have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
          rw [eq_div_iff hrf, div_mul_eq_mul_div, choose_mul_factorial_eq_prod_range,
            show (N k : ℝ) ^ r = ∏ _i ∈ range r, (N k : ℝ) by simp, ← prod_div_distrib]
          refine prod_congr rfl fun i _ ↦ ?_
          dsimp only [N]
          field_simp [hNne]
        refine Tendsto.congr' (Filter.Eventually.mono hrew fun _ h ↦ h.symm) ?_
        have hprod : Tendsto (fun k ↦ ∏ i ∈ range r,
              ((nSeq k).2 / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) - (i : ℝ) / (N k : ℝ)))
            atTop (𝓝 (q₂ ^ r)) := by
          rw [show q₂ ^ r = ∏ _i ∈ range r, q₂ by simp]
          exact tendsto_finsetProd _ fun i _ ↦ by
            simpa using hq₂.sub ((tendsto_const_nhds (x := (i : ℝ))).div_atTop hN_real)
        exact hprod.div_const _
      have harg : Tendsto (fun k ↦ (α + ((nSeq k).1 : ℝ) + 1) / (N k : ℝ)) atTop (𝓝 q₁) := by
        have hrew : (fun k ↦ (α + ((nSeq k).1 : ℝ) + 1) / (N k : ℝ)) =
            fun k ↦ ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) +
              (α + 1) / (N k : ℝ) := funext fun k ↦ by dsimp only [N]; ring
        rw [hrew]; simpa using hq₁.add ((tendsto_const_nhds (x := α + 1)).div_atTop hN_real)
      refine ((hc2_lim.mul (ascPochhammer_eval_div_pow_tendsto hN harg r)).div_const
        ((ascPochhammer ℝ r).eval (β + 1))).congr' ?_
      filter_upwards [hN (eventually_ge_atTop 1)] with k _
      dsimp only [summand]
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
        show 2 * r = r + r by omega, pow_add]; ring
    have hsum_lim : Tendsto (fun k ↦ ∑ j ∈ range (r + 1), summand k r j) atTop
        (𝓝 ((q₂ ^ r / (r ! : ℝ)) * q₁ ^ r / (ascPochhammer ℝ r).eval (β + 1))) := by
      simp_rw [Finset.sum_range_succ]
      have hpre : Tendsto (fun k ↦ ∑ j ∈ range r, summand k r j) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _j ∈ range r, (0 : ℝ) by simp]
        exact tendsto_finsetSum _ fun j hj ↦ htail_lim j (mem_range.mp hj)
      simpa using hpre.add hmain_lim
    have hlim_eq : Hypergeometric.generalizedCoeff ![] ![α + 1, β + 1] (-(q₁ * q₂)) r =
        (-1 : ℝ) ^ r / (ascPochhammer ℝ r).eval (α + 1) *
          ((q₂ ^ r / (r ! : ℝ)) * q₁ ^ r / (ascPochhammer ℝ r).eval (β + 1)) := by
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        show (-(q₁ * q₂)) ^ r = (-1 : ℝ) ^ r * (q₁ ^ r * q₂ ^ r) by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow]]
      ring
    rw [hlim_eq]
    exact hsum_lim.const_mul ((-1 : ℝ) ^ r / (ascPochhammer ℝ r).eval (α + 1))
  · intro R hR
    let u : ℕ → ℝ := fun r ↦ mβ⁻¹ * Hypergeometric.generalizedCoeff ![] ![α + 1] (2 * C₁ * R) r
    have hu : Summable u := (summable_generalizedCoeff_of_le (by decide : 0 ≤ 1) (fun j k ↦ by
      fin_cases j; change (α + 1) + (k : ℝ) ≠ 0; linarith [Nat.cast_nonneg (α := ℝ) k])
      (2 * C₁ * R)).mul_left mβ⁻¹
    refine ⟨u, hu, ?_, ?_⟩
    · filter_upwards [hN (eventually_ge_atTop 1)] with k hk r hrN
      have hsum_le : |∑ j ∈ range (r + 1), summand k r j| ≤
          mβ⁻¹ * C₁ ^ r * ((2 : ℝ) ^ r / (r ! : ℝ)) := by
        rw [abs_of_nonneg (sum_nonneg fun j hj ↦
          (hsum_bound hk (Nat.lt_succ_iff.mp (mem_range.mp hj)) hrN).1)]
        calc ∑ j ∈ range (r + 1), summand k r j
            ≤ ∑ j ∈ range (r + 1), mβ⁻¹ * C₁ ^ r * (1 / ((j ! : ℝ) * ((r - j)! : ℝ))) * 1 :=
              sum_le_sum fun j hj ↦ by
                have hle := (hsum_bound hk (Nat.lt_succ_iff.mp (mem_range.mp hj)) hrN).2
                have hinv : ((N k : ℝ) ^ (r - j))⁻¹ ≤ 1 :=
                  inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hk))
                exact hle.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
          _ = mβ⁻¹ * C₁ ^ r * ∑ j ∈ range (r + 1), (1 / ((j ! : ℝ) * ((r - j)! : ℝ))) := by
              rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
          _ = mβ⁻¹ * C₁ ^ r * ((2 : ℝ) ^ r / (r ! : ℝ)) := by
              congr 1; rw [eq_div_iff (Nat.cast_ne_zero.mpr r.factorial_ne_zero), sum_mul]
              have hchoose : ∑ j ∈ range (r + 1), 1 / ((j ! : ℝ) * ((r - j)! : ℝ)) * (r ! : ℝ) =
                  ∑ j ∈ range (r + 1), (r.choose j : ℝ) := sum_congr rfl fun j hj ↦ by
                have hle : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
                have hbin : (r.choose j : ℝ) * (j ! : ℝ) * ((r - j)! : ℝ) = (r ! : ℝ) := by
                  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
                have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
                have hrjf : ((r - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r - j).factorial_ne_zero
                field_simp [hjf, hrjf]; linear_combination hbin.symm
              rw [hchoose]; exact_mod_cast Nat.sum_range_choose r
      have hpa := ascPochhammer_eval_pos_of_pos ha1 r
      dsimp only [coeffFn]
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hpa]
      calc (1 / (ascPochhammer ℝ r).eval (α + 1)) * |∑ j ∈ range (r + 1), summand k r j| * R ^ r
          ≤ (1 / (ascPochhammer ℝ r).eval (α + 1)) *
              (mβ⁻¹ * C₁ ^ r * ((2 : ℝ) ^ r / (r ! : ℝ))) * R ^ r := by gcongr
        _ = u r := by
            dsimp only [u]; rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero,
              Fin.prod_univ_one, Matrix.cons_val_zero, one_mul, mul_pow, mul_pow]; ring
    · intro r z hz
      have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
      dsimp only [u]
      rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
        Fin.prod_univ_zero, Fin.prod_univ_zero, Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, ← ofReal_ascPochhammer_eval]
      rw [norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hq₁_nn hq₂_nn), norm_mul, Complex.norm_natCast, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (ascPochhammer_eval_pos_of_pos ha1 r),
        abs_of_pos (ascPochhammer_eval_pos_of_pos hb1 r)]
      have hq12 : q₁ * q₂ ≤ 2 * C₁ := by
        have hq12_le : q₁ * q₂ ≤ 1 := (mul_le_of_le_one_left hq₂_nn hq₁_le).trans hq₂_le
        linarith [hq12_le, hC₁_ge]
      have hpow : (q₁ * q₂ * ‖z‖) ^ r ≤ (2 * C₁ * R) ^ r :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul hq12 hzR (norm_nonneg z) (by positivity)) r
      have hden_pos : 0 < (r ! : ℝ) * ((ascPochhammer ℝ r).eval (α + 1) * mβ) :=
        mul_pos (by positivity) (mul_pos (ascPochhammer_eval_pos_of_pos ha1 r) hmβ_pos)
      have hden_le : (r ! : ℝ) * ((ascPochhammer ℝ r).eval (α + 1) * mβ) ≤
          (r ! : ℝ) * ((ascPochhammer ℝ r).eval (α + 1) * (ascPochhammer ℝ r).eval (β + 1)) := by
        gcongr
        · exact (ascPochhammer_eval_pos_of_pos ha1 r).le
        · exact ascPochhammer_eval_ge_min hb1 r
      calc (q₁ * q₂ * ‖z‖) ^ r /
            ((r ! : ℝ) * ((ascPochhammer ℝ r).eval (α + 1) * (ascPochhammer ℝ r).eval (β + 1)))
          ≤ (2 * C₁ * R) ^ r /
              ((r ! : ℝ) *
                ((ascPochhammer ℝ r).eval (α + 1) * (ascPochhammer ℝ r).eval (β + 1))) :=
            div_le_div_of_nonneg_right hpow
              (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (ascPochhammer_eval_pos_of_pos ha1 r).le
                  (ascPochhammer_eval_pos_of_pos hb1 r).le))
        _ ≤ (2 * C₁ * R) ^ r / ((r ! : ℝ) * ((ascPochhammer ℝ r).eval (α + 1) * mβ)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        _ = mβ⁻¹ * ((2 * C₁ * R) ^ r / ((r ! : ℝ) * (ascPochhammer ℝ r).eval (α + 1))) := by
            ring

/-- **Section 3.4.1 (line 632)**: for `-1 < α`, `-1 < β`, `0 < q₁`, `0 < q₂`, `n₁ / N → q₁`,
and `n₂ / N → q₂`, `(n₁ + n₂)² * l_{j, n₁, n₂}^{(α, β)} →
posZeroWithMult₀F₂ (α + 1) (β + 1) (q₁ * q₂) j`. -/
theorem tendsto_multiLaguerreIIZero_mehlerHeine {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {q₁ q₂ : ℝ} (hq₁_pos : 0 < q₁) (hq₂_pos : 0 < q₂) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    (hq₁ : Tendsto
      (fun k ↦ ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 q₁))
    (hq₂ : Tendsto
      (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 q₂))
    (j : ℕ) :
    Tendsto
      (fun k ↦ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) ^ 2 *
        if h : j < (nSeq k).1 + (nSeq k).2 then
          multiLaguerreIIZero α β (nSeq k).1 (nSeq k).2 ⟨j, h⟩
        else 0)
      atTop (𝓝 (posZeroWithMult₀F₂ (α + 1) (β + 1) (q₁ * q₂) j)) := by
  have hconv := tendstoLocallyUniformlyOn_multiLaguerreII_mehlerHeine hα hβ nSeq hN hq₁ hq₂
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div] at hconv
  exact tendsto_scaled_real_roots_of_tendstoLocallyUniformlyOn (by linarith) (by linarith)
    (mul_pos hq₁_pos hq₂_pos) hN
    (Eventually.of_forall fun _ ↦ (multiLaguerreII_monic α β _ _).ne_zero)
    (Eventually.of_forall fun _ ↦ div_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
      (mul_ne_zero (ascPochhammer_eval_pos_of_pos (by linarith) _).ne'
        (ascPochhammer_eval_pos_of_pos (by linarith) _).ne'))
    (Eventually.of_forall fun _ ↦ strictMono_multiLaguerreIIZero hα hβ _ _)
    (Eventually.of_forall fun _ i ↦ multiLaguerreIIZero_pos hα hβ _ _ i)
    (Eventually.of_forall fun _ i ↦ eval_multiLaguerreIIZero hα hβ _ _ i)
    (Eventually.of_forall fun _ ↦ splits_multiLaguerreII hα hβ _ _)
    (Eventually.of_forall fun _ ↦ nodup_roots_multiLaguerreII hα hβ _ _)
    (Eventually.of_forall fun _ ↦ card_roots_multiLaguerreII hα hβ _ _)
    hconv j

/-- **Section 3.4.1 (line 633)**: the ratio `p_{j, n₁, n₂} / l_{j, n₁, n₂}^{(α, α + ν)}` of the
`j`-th smallest zeros converges to `q₁`. -/
theorem tendsto_typeIIZero_div_multiLaguerreIIZero {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {q₁ q₂ : ℝ} (hq₁_pos : 0 < q₁) (hq₂_pos : 0 < q₂) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    (hq₁ : Tendsto
      (fun k ↦ ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 q₁))
    (hq₂ : Tendsto
      (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 q₂))
    (j : ℕ) :
    Tendsto
      (fun k ↦
        (if h : j < (nSeq k).1 + (nSeq k).2 then
          typeIIZero α ν (nSeq k).1 (nSeq k).2 ⟨j, h⟩
        else 0) /
        (if h : j < (nSeq k).1 + (nSeq k).2 then
          multiLaguerreIIZero α (α + ν) (nSeq k).1 (nSeq k).2 ⟨j, h⟩
        else 0))
      atTop (𝓝 q₁) := by
  have hp := tendsto_typeIIZero_mehlerHeine hα hαν hq₂_pos nSeq hN hq₂ j
  have hl := tendsto_multiLaguerreIIZero_mehlerHeine hα hαν hq₁_pos hq₂_pos nSeq hN hq₁ hq₂ j
  have ha1 : 0 < α + 1 := by linarith
  have hb1 : 0 < α + ν + 1 := by linarith
  have hx1_pos : 0 < posZeroWithMult₀F₂ (α + 1) (α + ν + 1) 1 j :=
    posZeroWithMult₀F₂_pos ha1 hb1 one_pos j
  have hden_ne : posZeroWithMult₀F₂ (α + 1) (α + ν + 1) (q₁ * q₂) j ≠ 0 :=
    (posZeroWithMult₀F₂_pos ha1 hb1 (mul_pos hq₁_pos hq₂_pos) j).ne'
  have hratio : posZeroWithMult₀F₂ (α + 1) (α + ν + 1) q₂ j /
      posZeroWithMult₀F₂ (α + 1) (α + ν + 1) (q₁ * q₂) j = q₁ := by
    rw [posZeroWithMult₀F₂_eq_inv_mul ha1 hb1 hq₂_pos j,
      posZeroWithMult₀F₂_eq_inv_mul ha1 hb1 (mul_pos hq₁_pos hq₂_pos) j]
    field_simp [hq₁_pos.ne', hq₂_pos.ne', hx1_pos.ne']
  refine (hratio ▸ hp.div hl hden_ne).congr' ?_
  filter_upwards [hN (eventually_ge_atTop (max 1 (j + 1)))] with k hk
  have hk' : max 1 (j + 1) ≤ (nSeq k).1 + (nSeq k).2 := hk
  have hk1 : 1 ≤ (nSeq k).1 + (nSeq k).2 := le_trans (le_max_left _ _) hk'
  have hN2 : ((((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) ^ 2) ≠ 0 :=
    (sq_pos_of_pos (by exact_mod_cast hk1 : (0 : ℝ) < (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))).ne'
  dsimp only [Pi.div_apply]
  field_simp [hN2]

end ZeroConvergence

end Papers.arxiv_2211_04858

end
