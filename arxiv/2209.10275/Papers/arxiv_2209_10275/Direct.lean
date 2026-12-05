module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Takeuchi, Shun Watanabe, "Tight
   Exponential Strong Converse for Source Coding Problem With Encoded Side Information",
   arXiv:2209.10275, https://arxiv.org/abs/2209.10275, DOI:
   https://doi.org/10.1109/tit.2025.3529612. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10275.DirectCore

import PaperLib.InformationTheory.Coding.MethodOfTypes
import PaperLib.InformationTheory.Coding.SupportLemma
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Tight Strong Converse Exponent for the WAK Network (Theorem 2)

Formalization of the direct inequality $G(R_1, R_2 \mid P_{XY}) \le F(R_1, R_2 \mid P_{XY})$
(Section V-A) and the main theorem of Takeuchi–Watanabe (`arXiv:2209.10275`):
- Theorem 2 (Eq. (4), `main.tex:308`): $G(R_1, R_2 \mid P_{XY}) = F(R_1, R_2 \mid P_{XY})$.

## Main declarations

- `Papers.arxiv_2209_10275.tendsto_wakExponentN_wakStrongConverseExp`: convergence
  $\lim_{n \to \infty} G^{(n)}(R_1, R_2 \mid P_{X^n Y^n}) = F(R_1, R_2 \mid P_{XY})$.
- `Papers.arxiv_2209_10275.wakExponent_eq_wakStrongConverseExp`: Theorem 2
  $G(R_1, R_2 \mid P_{XY}) = F(R_1, R_2 \mid P_{XY})$.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Sections III, V-A):
  - Theorem 2 (Eq. (4), `main.tex:288, 308`):
    `tendsto_wakExponentN_wakStrongConverseExp`, `wakExponent_eq_wakStrongConverseExp`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2209_10275

section Theorem2Direct

private lemma toReal_map_apply_dir {α β : Type*} [Fintype α] [DecidableEq β]
    (Q : PMF α) (π : α → β) (b : β) :
    (Q.map π b).toReal = ∑ a : α, if π a = b then (Q a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ by
      split_ifs <;> [exact Q.apply_ne_top a; exact ENNReal.zero_ne_top])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : π a = b
  · simp [h]
  · have h' : b ≠ π a := Ne.symm h
    simp [h, h']

private lemma snd_supp_mono {U X Y : Type*}
    {Q PUXY : PMF (U × X × Y)} {P : PMF (X × Y)}
    (hQP : ∀ z, Q z ≠ 0 → PUXY z ≠ 0)
    (hsupp : ∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) :
    ∀ (x : X) (y : Y), (Q.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 := by
  classical
  intro x y hxy
  rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hxy
  push Not at hxy
  obtain ⟨z, hz⟩ := hxy
  split_ifs at hz with hp
  · refine hsupp x y ?_
    rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]
    push Not
    exact ⟨z, by simp [hp, hQP z hz]⟩
  · exact absurd rfl hz

private lemma eventually_wakExponentN_le_obj_of_strict {U X Y : Type*} [Fintype U] [Fintype X]
    [Fintype Y] [DecidableEq X] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (P : PMF (X × Y))
    (PUXY : PMF (U × X × Y))
    (hsupp : ∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0)
    (hR₁_strict : condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) < R₁)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∀ᶠ k in atTop, wakExponentN (k + 1) R₁ R₂ P ≤ wakStrongConverseObj PUXY P R₂ + ε₀ := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨z₀, hz₀⟩ := PUXY.support_nonempty
  have : Nonempty U := ⟨z₀.1⟩
  have : Nonempty X := ⟨z₀.2.1⟩
  have : Nonempty Y := ⟨z₀.2.2⟩
  let Q : ℕ → PMF (U × X × Y) := fun k ↦
    Classical.choose (exists_empiricalType_l1_le PUXY (n := k + 1) (by omega))
  have hQ_emp : ∀ k, IsEmpiricalType (k + 1) (Q k) := fun k ↦
    (Classical.choose_spec (exists_empiricalType_l1_le PUXY (n := k + 1) (by omega))).1
  have hQ_supp_P : ∀ k z, Q k z ≠ 0 → PUXY z ≠ 0 := fun k z hz ↦
    (Classical.choose_spec (exists_empiricalType_l1_le PUXY (n := k + 1) (by omega))).2.1 z hz
  have hQ_l1 : ∀ k, pmfL1Dist (Q k) PUXY ≤ (Fintype.card (U × X × Y) : ℝ) / ((k + 1 : ℕ) : ℝ) :=
    fun k ↦ (Classical.choose_spec (exists_empiricalType_l1_le PUXY (n := k + 1) (by omega))).2.2
  have hQ_supp : ∀ k (x : X) (y : Y), ((Q k).map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 :=
    fun k ↦ snd_supp_mono (hQ_supp_P k) hsupp
  have hpt : ∀ z : U × X × Y, Tendsto (fun k ↦ (Q k z).toReal) atTop (nhds (PUXY z).toReal) := by
    intro z
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (g := fun k : ℕ ↦ (Fintype.card (U × X × Y) : ℝ) / ((k + 1 : ℕ) : ℝ))
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)
    · rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)).trans (hQ_l1 k)
    · simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let πxu : U × X × Y → X × U := fun w ↦ (w.2.1, w.1)
  have hH_tendsto : Tendsto (fun k ↦ condEntropyBase2 ((Q k).map fun w ↦ (w.2.1, w.1))) atTop
      (nhds (condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)))) := by
    have heq : ∀ M : PMF (U × X × Y),
        condEntropyBase2 (M.map fun w ↦ (w.2.1, w.1)) =
          (pmfShannonEntropyReal (M.map πxu) -
            pmfShannonEntropyReal (M.map Prod.fst)) / Real.log 2 := fun M ↦ by
      have hm : (M.map fun w ↦ (w.2.1, w.1)).map Prod.snd = M.map Prod.fst := by
        rw [PMF.map_comp]; rfl
      rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
        pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
        ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, hm, sub_div]
    simp_rw [heq]
    have h1 := tendsto_pmfShannonEntropyReal_of_pointwise (fun k ↦ (Q k).map πxu)
      (PUXY.map πxu) (tendsto_map_pointwise Q PUXY πxu hpt)
    have h2 := tendsto_pmfShannonEntropyReal_of_pointwise (fun k ↦ (Q k).map Prod.fst)
      (PUXY.map Prod.fst) (tendsto_map_pointwise Q PUXY Prod.fst hpt)
    exact (h1.sub h2).div_const (Real.log 2)
  let ε := (R₁ - condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1))) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hR₁_strict)
  have hev_H : ∀ᶠ k in atTop,
      condEntropyBase2 ((Q k).map fun w ↦ (w.2.1, w.1)) ≤ R₁ - ε := by
    have hlt : condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) < R₁ - ε := by
      dsimp only [ε]; linarith
    filter_upwards [hH_tendsto (Iio_mem_nhds hlt)] with k hk
    exact hk.le
  let M₁ : ℕ → ℕ := fun k ↦ Nat.floor ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₁))
  let M₂ : ℕ → ℕ := fun k ↦ Nat.floor ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₂))
  have hM₁_pos : ∀ k, 1 ≤ M₁ k := fun k ↦
    Nat.le_floor (by simpa only [Nat.cast_one] using
      Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg (k + 1)) hR₁))
  have hM₂_pos : ∀ k, 1 ≤ M₂ k := fun k ↦
    Nat.le_floor (by simpa only [Nat.cast_one] using
      Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg (k + 1)) hR₂))
  have hM₁_rate : ∀ k, (M₁ k : ℝ) ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₁) := fun k ↦
    Nat.floor_le (Real.rpow_nonneg zero_le_two _)
  have hM₂_rate : ∀ k, (M₂ k : ℝ) ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₂) := fun k ↦
    Nat.floor_le (Real.rpow_nonneg zero_le_two _)
  have hM₁_half : ∀ k, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₁) / 2 ≤ (M₁ k : ℝ) := fun k ↦ by
    have h1 := Nat.lt_floor_add_one ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₁))
    have h2 : (1 : ℝ) ≤ (M₁ k : ℝ) := by exact_mod_cast hM₁_pos k
    linarith
  have hM₂_half : ∀ k, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₂) / 2 ≤ (M₂ k : ℝ) := fun k ↦ by
    have h1 := Nat.lt_floor_add_one ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₂))
    have h2 : (1 : ℝ) ≤ (M₂ k : ℝ) := by exact_mod_cast hM₂_pos k
    linarith
  have hev_bin : ∀ᶠ k in atTop,
      (((k + 1 : ℕ) : ℝ) + 1) ^ Fintype.card U *
        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * condEntropyBase2 ((Q k).map fun w ↦ (w.2.1, w.1))) /
        (M₁ k : ℝ) ≤ 1 / 2 := by
    have hlim0 : Tendsto (fun k : ℕ ↦
        ((((k + 1 : ℕ) : ℝ) + 1) ^ Fintype.card U) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * ε)))
        atTop (nhds 0) := by
      let d := Fintype.card U
      let c := Real.log 2 * ε
      have hc_pos : 0 < c := mul_pos hlog2_pos hε_pos
      have hdom : ∀ k : ℕ,
          ((((k + 1 : ℕ) : ℝ) + 1) ^ d) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * ε)) ≤
            ((2 : ℝ) ^ d * (Nat.factorial (d + 1) : ℝ) / c ^ (d + 1)) / ((k + 1 : ℕ) : ℝ) := by
        intro k
        let m : ℝ := ((k + 1 : ℕ) : ℝ)
        have hm_pos : 0 < m := by positivity
        have hm1_le : m + 1 ≤ 2 * m := by
          have : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 1 ≤ k + 1)
          linarith
        have hexp_sum := Real.sum_le_exp_of_nonneg (x := c * m) (by positivity) (d + 2)
        have hterm_le : (c * m) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) ≤ Real.exp (c * m) :=
          (Finset.single_le_sum (fun i _ ↦ by positivity)
            (Finset.mem_range.mpr (by omega : d + 1 < d + 2))).trans hexp_sum
        have hrpow_eq : (2 : ℝ) ^ (-(m * ε)) = (Real.exp (c * m))⁻¹ := by
          rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg]; congr 1; dsimp [c]; ring
        have hinv_le : (Real.exp (c * m))⁻¹ ≤ (Nat.factorial (d + 1) : ℝ) / (c * m) ^ (d + 1) := by
          rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
          exact hterm_le
        calc
          ((m + 1) ^ d) * (2 : ℝ) ^ (-(m * ε))
            = ((m + 1) ^ d) * (Real.exp (c * m))⁻¹ := by rw [hrpow_eq]
          _ ≤ ((2 * m) ^ d) * ((Nat.factorial (d + 1) : ℝ) / (c * m) ^ (d + 1)) :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) hm1_le d) hinv_le
                  (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ d * (Nat.factorial (d + 1) : ℝ) / c ^ (d + 1)) / m := by
                rw [mul_pow, mul_pow, pow_succ]
                field_simp [hm_pos.ne', hc_pos.ne']
                ring
      refine squeeze_zero (fun _ ↦ by positivity) hdom ?_
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    filter_upwards [hev_H, hlim0 (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with k hkH hklim
    have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hpow_le :
        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * condEntropyBase2 ((Q k).map fun w ↦ (w.2.1, w.1))) /
          (M₁ k : ℝ) ≤ 2 * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * ε)) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by have := hM₁_pos k; omega))]
      calc
        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * condEntropyBase2 ((Q k).map fun w ↦ (w.2.1, w.1)))
          ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (R₁ - ε)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two
                (mul_le_mul_of_nonneg_left hkH hn_pos.le)
        _ = (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * ε)) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₁) := by
              rw [← Real.rpow_add zero_lt_two]; congr 1; ring
        _ ≤ (2 * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * ε))) * (M₁ k : ℝ) := by
              linarith [mul_le_mul_of_nonneg_left (hM₁_half k)
                (Real.rpow_nonneg zero_le_two (-(((k + 1 : ℕ) : ℝ) * ε)))]
    calc
      (((k + 1 : ℕ) : ℝ) + 1) ^ Fintype.card U *
          (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * condEntropyBase2 ((Q k).map fun w ↦ (w.2.1, w.1))) /
          (M₁ k : ℝ)
        = (((k + 1 : ℕ) : ℝ) + 1) ^ Fintype.card U *
            ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * condEntropyBase2 ((Q k).map fun w ↦ (w.2.1, w.1))) /
              (M₁ k : ℝ)) := by ring
      _ ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ Fintype.card U *
            (2 * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * ε))) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = 2 * ((((k + 1 : ℕ) : ℝ) + 1) ^ Fintype.card U *
            (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * ε))) := by
            ring
      _ ≤ 1 / 2 := by
            have hk_le : (((k + 1 : ℕ) : ℝ) + 1) ^ Fintype.card U *
                (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * ε)) ≤ 1 / 4 := hklim
            linarith
  -- Upper bound wakExponentN (k + 1) R₁ R₂ P for sufficiently large k
  let δ_seq : ℕ → ℝ := fun k ↦
    ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) /
      ((k + 1 : ℕ) : ℝ)
  let poly_seq : ℕ → ℝ := fun k ↦
    (((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ) *
      Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)
  have hlog_over_n_zero : ∀ c : ℝ,
      Tendsto (fun k : ℕ ↦ c * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ))
        atTop (nhds 0) := by
    intro c
    have hrew : (fun k : ℕ ↦ c * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) =
        fun k : ℕ ↦ (c / Real.log 2) * (Real.log (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) := by
      ext k; rw [Real.logb]; ring
    rw [hrew]
    have hlog_le : ∀ k : ℕ, 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ∧
        Real.log (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ≤
          2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) := by
      intro k
      have hn1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      refine ⟨div_nonneg (Real.log_nonneg (by linarith)) (by positivity), ?_⟩
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hs_pos : 0 < Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
      have hlog_sq : Real.log (((k + 1 : ℕ) : ℝ) + 1) =
          2 * Real.log (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) := by
        rw [← Real.log_rpow hs_pos, Real.rpow_two, Real.sq_sqrt hn1_pos.le]
      have hsub := Real.log_le_sub_one_of_pos hs_pos
      linarith
    have hsqrt_zero : Tendsto (fun k : ℕ ↦
        2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero
        (g := fun k : ℕ ↦ (2 * Real.sqrt 2) / Real.sqrt ((k + 1 : ℕ) : ℝ))
        (fun _ ↦ by positivity) (fun k ↦ ?_) ?_
      · have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hn1_le : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
          linarith
        calc
          2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)
            ≤ 2 * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
                gcongr
          _ = (2 * Real.sqrt 2) / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
                rw [Real.sqrt_mul zero_le_two,
                  div_eq_div_iff hn_pos.ne' (Real.sqrt_pos.mpr hn_pos).ne']
                calc
                  2 * (Real.sqrt 2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
                      Real.sqrt ((k + 1 : ℕ) : ℝ)
                    = (2 * Real.sqrt 2) *
                        (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by ring
                  _ = (2 * Real.sqrt 2) * ((k + 1 : ℕ) : ℝ) := by
                        rw [Real.mul_self_sqrt hn_pos.le]
      · refine tendsto_const_nhds.div_atTop ?_
        exact Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using (squeeze_zero (fun k ↦ (hlog_le k).1) (fun k ↦ (hlog_le k).2) hsqrt_zero).const_mul
      (c / Real.log 2)
  have hev_exp : ∀ᶠ k in atTop,
      wakExponentN (k + 1) R₁ R₂ P ≤
        wakStrongConverseObj (Q k) P R₂ + δ_seq k + 1 / ((k + 1 : ℕ) : ℝ) +
          poly_seq k + 1 / ((k + 1 : ℕ) : ℝ) := by
    filter_upwards [hev_bin] with k hkbin
    have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨C, hC⟩ := exists_wakCode_typeCovering_bound (by omega : 1 ≤ k + 1)
      (hM₁_pos k) (hM₂_pos k) P (Q k) (hQ_emp k) (hQ_supp k)
    have hbin_half : (1 / 2 : ℝ) ≤ 1 - (((k + 1 : ℕ) : ℝ) + 1) ^ Fintype.card U *
        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * condEntropyBase2 ((Q k).map fun w ↦ (w.2.1, w.1))) /
        (M₁ k : ℝ) := by linarith
    have hM₂_log : R₂ - 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.logb 2 (M₂ k) / ((k + 1 : ℕ) : ℝ) := by
      have hM₂_rpos : (0 : ℝ) < (M₂ k : ℝ) := Nat.cast_pos.mpr (by have := hM₂_pos k; omega)
      have hlog1 : ((k + 1 : ℕ) : ℝ) * R₂ - 1 ≤ Real.logb 2 (M₂ k) := by
        calc
          ((k + 1 : ℕ) : ℝ) * R₂ - 1 = Real.logb 2 ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₂) / 2) := by
            rw [Real.logb_div (Real.rpow_pos_of_pos zero_lt_two _).ne' two_ne_zero,
              Real.logb_rpow zero_lt_two one_lt_two.ne', Real.logb_self_eq_one one_lt_two]
          _ ≤ Real.logb 2 (M₂ k) :=
            (Real.logb_le_logb one_lt_two
              (div_pos (Real.rpow_pos_of_pos zero_lt_two _) zero_lt_two) hM₂_rpos).mpr
              (hM₂_half k)
      have hmul : (R₂ - 1 / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * R₂ - 1 := by
        field_simp [hn_pos.ne']
      rw [le_div_iff₀ hn_pos, hmul]
      exact hlog1
    have hmax_le : max (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
        Real.logb 2 (M₂ k) / ((k + 1 : ℕ) : ℝ) + δ_seq k) 0 ≤
        max (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) - R₂) 0 +
          (δ_seq k + 1 / ((k + 1 : ℕ) : ℝ)) := by
      refine max_le ?_ ?_
      · have h1 := le_max_left (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) - R₂) 0
        linarith
      · have h1 := le_max_right (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) - R₂) 0
        have hδ_nonneg : 0 ≤ δ_seq k := by
          dsimp only [δ_seq]
          exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Real.logb_nonneg one_lt_two (by linarith))) hn_pos.le
        exact add_nonneg h1 (add_nonneg hδ_nonneg (by positivity))
    let E_tot := wakStrongConverseObj (Q k) P R₂ + δ_seq k + 1 / ((k + 1 : ℕ) : ℝ) +
      poly_seq k + 1 / ((k + 1 : ℕ) : ℝ)
    have hlow_rpow : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * E_tot)) ≤ wakCorrectProb P C := by
      have hexp1 : -(((k + 1 : ℕ) : ℝ) * E_tot) ≤
          -(((k + 1 : ℕ) : ℝ) * (poly_seq k + 1 / ((k + 1 : ℕ) : ℝ))) +
          -(((k + 1 : ℕ) : ℝ) *
            (klDivBase2 ((Q k).map Prod.snd) P + condMutualInfoBase2 (Q k) +
              max (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
                Real.logb 2 (M₂ k) / ((k + 1 : ℕ) : ℝ) + δ_seq k) 0)) := by
        dsimp only [E_tot]
        rw [wakStrongConverseObj_def,
          klDiv_joint_condMarg_eq_add_condMutualInfo (Q k) P (hQ_supp k)]
        nlinarith
      have hpoly_rpow :
          (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (poly_seq k + 1 / ((k + 1 : ℕ) : ℝ)))) =
            (((k + 1 : ℕ) : ℝ) + 1) ^
              (-(((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ)) *
            (1 / 2 : ℝ) := by
        have hn1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
        have hsplit : -(((k + 1 : ℕ) : ℝ) * (poly_seq k + 1 / ((k + 1 : ℕ) : ℝ))) =
            Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) *
              (-(((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ)) + (-1 : ℝ) := by
          dsimp only [poly_seq]; field_simp [hn_pos.ne']; ring
        rw [hsplit, Real.rpow_add zero_lt_two, Real.rpow_mul zero_lt_two.le,
          Real.rpow_logb zero_lt_two one_lt_two.ne' hn1_pos, Real.rpow_neg_one, one_div]
      calc
        (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * E_tot))
          ≤ (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (poly_seq k + 1 / ((k + 1 : ℕ) : ℝ))) +
              -(((k + 1 : ℕ) : ℝ) *
                (klDivBase2 ((Q k).map Prod.snd) P + condMutualInfoBase2 (Q k) +
                  max (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
                    Real.logb 2 (M₂ k) / ((k + 1 : ℕ) : ℝ) + δ_seq k) 0))) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hexp1
        _ = (((k + 1 : ℕ) : ℝ) + 1) ^
              (-(((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ)) *
              (1 / 2 : ℝ) *
              (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) *
                (klDivBase2 ((Q k).map Prod.snd) P + condMutualInfoBase2 (Q k) +
                  max (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
                    Real.logb 2 (M₂ k) / ((k + 1 : ℕ) : ℝ) + δ_seq k) 0))) := by
              rw [Real.rpow_add zero_lt_two, hpoly_rpow]
        _ ≤ wakCorrectProb P C := by
              have hmul := mul_le_mul_of_nonneg_left hbin_half
                (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1)
                  (-(((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ)))
              have hmul2 := mul_le_mul_of_nonneg_right hmul
                (Real.rpow_nonneg zero_le_two
                  (-(((k + 1 : ℕ) : ℝ) *
                    (klDivBase2 ((Q k).map Prod.snd) P + condMutualInfoBase2 (Q k) +
                      max (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
                        Real.logb 2 (M₂ k) / ((k + 1 : ℕ) : ℝ) + δ_seq k) 0))))
              rw [neg_mul] at hC
              exact hmul2.trans hC
    have hPc_pos : 0 < wakCorrectProb P C :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _) hlow_rpow
    have hlog_ge : -(((k + 1 : ℕ) : ℝ) * E_tot) ≤ Real.logb 2 (wakCorrectProb P C) := by
      calc
        -(((k + 1 : ℕ) : ℝ) * E_tot) =
            Real.logb 2 ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * E_tot))) :=
              (Real.logb_rpow zero_lt_two one_lt_two.ne').symm
        _ ≤ Real.logb 2 (wakCorrectProb P C) :=
              (Real.logb_le_logb one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) hPc_pos).mpr
                hlow_rpow
    have hobj_le : (-1 / ((k + 1 : ℕ) : ℝ)) * Real.logb 2 (wakCorrectProb P C) ≤ E_tot := by
      have h1 := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hn_pos.le)
      have hrew1 : ((k + 1 : ℕ) : ℝ)⁻¹ * (-(((k + 1 : ℕ) : ℝ) * E_tot)) = -E_tot := by
        field_simp [hn_pos.ne']
      have hrew2 : ((k + 1 : ℕ) : ℝ)⁻¹ * Real.logb 2 (wakCorrectProb P C) =
          -((-1 / ((k + 1 : ℕ) : ℝ)) * Real.logb 2 (wakCorrectProb P C)) := by ring
      linarith
    rw [wakExponentN_def]
    refine le_trans (csInf_le ?_ ?_) hobj_le
    · refine ⟨0, ?_⟩
      rintro v ⟨M₁', M₂', C', _, _, _, _, hPc', rfl⟩
      have hlog_nonpos : Real.logb 2 (wakCorrectProb P C') ≤ 0 :=
        Real.logb_nonpos one_lt_two hPc'.le (wakCorrectProb_le_one P C')
      exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn_pos.le) hlog_nonpos
    · exact ⟨M₁ k, M₂ k, C, by have := hM₁_pos k; omega,
        by have := hM₂_pos k; omega, hM₁_rate k, hM₂_rate k, hPc_pos, rfl⟩
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      wakStrongConverseObj (Q k) P R₂ + δ_seq k + 1 / ((k + 1 : ℕ) : ℝ) +
        poly_seq k + 1 / ((k + 1 : ℕ) : ℝ)) atTop
      (nhds (wakStrongConverseObj PUXY P R₂)) := by
    have hobj := tendsto_wakStrongConverseObj_of_pointwise Q PUXY P R₂ hQ_supp hsupp hpt
    have h1 := hlog_over_n_zero ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ)
    have h2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h3 := hlog_over_n_zero (((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ)
    simpa only [add_zero] using (((hobj.add h1).add h2).add h3).add h2
  filter_upwards [hev_exp, hlim_rhs (Iio_mem_nhds (by linarith :
    wakStrongConverseObj PUXY P R₂ < wakStrongConverseObj PUXY P R₂ + ε₀))] with k hk1 hk2
  exact hk1.trans hk2.le

private lemma eventually_wakExponentN_le_obj_of_zero_cond {U X Y : Type*} [Fintype U] [Fintype X]
    [Fintype Y] [DecidableEq X] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (P : PMF (X × Y))
    (PUXY : PMF (U × X × Y))
    (hsupp : ∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0)
    (hR₁_zero : condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) = 0)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∀ᶠ k in atTop, wakExponentN (k + 1) R₁ R₂ P ≤ wakStrongConverseObj PUXY P R₂ + ε₀ := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨z₀, hz₀⟩ := PUXY.support_nonempty
  have : Nonempty U := ⟨z₀.1⟩
  have : Nonempty X := ⟨z₀.2.1⟩
  have : Nonempty Y := ⟨z₀.2.2⟩
  let Q : ℕ → PMF (U × X × Y) := fun k ↦
    Classical.choose (exists_empiricalType_l1_le PUXY (n := k + 1) (by omega))
  have hQ_emp : ∀ k, IsEmpiricalType (k + 1) (Q k) := fun k ↦
    (Classical.choose_spec (exists_empiricalType_l1_le PUXY (n := k + 1) (by omega))).1
  have hQ_supp_P : ∀ k z, Q k z ≠ 0 → PUXY z ≠ 0 := fun k z hz ↦
    (Classical.choose_spec (exists_empiricalType_l1_le PUXY (n := k + 1) (by omega))).2.1 z hz
  have hQ_l1 : ∀ k, pmfL1Dist (Q k) PUXY ≤ (Fintype.card (U × X × Y) : ℝ) / ((k + 1 : ℕ) : ℝ) :=
    fun k ↦ (Classical.choose_spec (exists_empiricalType_l1_le PUXY (n := k + 1) (by omega))).2.2
  have hQ_supp : ∀ k (x : X) (y : Y), ((Q k).map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 :=
    fun k ↦ snd_supp_mono (hQ_supp_P k) hsupp
  -- When H(X | U) = 0 under PUXY, X is uniquely determined by U on PUXY.support
  -- hence also on (Q k).support
  have hdet : ∀ (u : U) (x₁ x₂ : X),
      (∃ y₁ : Y, PUXY (u, x₁, y₁) ≠ 0) → (∃ y₂ : Y, PUXY (u, x₂, y₂) ≠ 0) → x₁ = x₂ := by
    intro u x₁ x₂ ⟨y₁, h1⟩ ⟨y₂, h2⟩
    let _ : MeasurableSpace X := ⊤
    let _ : MeasurableSpace U := ⊤
    have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
    have hH0 : condEntropyReal (PUXY.map fun w ↦ (w.2.1, w.1)).toMeasure = 0 := by
      rw [condEntropyBase2_eq_condEntropyReal_div_log_two] at hR₁_zero
      exact (div_eq_zero_iff.mp hR₁_zero).resolve_right hlog2_pos.ne'
    let ρ := (PUXY.map fun w ↦ (w.2.1, w.1)).toMeasure
    have hρ_iff := (condEntropyReal_eq_zero_iff ρ).mp hH0
    have hsupp_xu : ∀ (x : X) (y : Y), PUXY (u, x, y) ≠ 0 → ρ {(x, u)} ≠ 0 := by
      intro x y hxy
      dsimp only [ρ]
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        ne_eq, PMF.map_apply, tsum_eq_zero_iff]
      push Not
      exact ⟨(u, x, y), by simp [hxy]⟩
    have hu_ne : ρ.snd {u} ≠ 0 := by
      intro hu0
      have hle : ρ {(x₁, u)} ≤ ρ.snd {u} := by
        rw [Measure.snd_apply (measurableSet_singleton u)]
        exact measure_mono fun p hp ↦ by
          simp only [Set.mem_singleton_iff] at hp; subst hp; rfl
      exact hsupp_xu x₁ y₁ h1 (le_antisymm (hle.trans_eq hu0) bot_le)
    obtain ⟨x, hx⟩ := hρ_iff u hu_ne
    have heq_x : ∀ (x' : X) (y' : Y), PUXY (u, x', y') ≠ 0 → x' = x := by
      intro x' y' hxy'
      by_contra hne
      have hdisj : Disjoint ({(x', u)} : Set (X × U)) {(x, u)} :=
        Set.disjoint_singleton.mpr (by simp [hne])
      have hsub : ({(x', u)} : Set (X × U)) ∪ {(x, u)} ⊆ Prod.snd ⁻¹' {u} := by
        intro p hp
        rcases hp with h | h <;> simp only [Set.mem_singleton_iff] at h <;> subst h <;> rfl
      have hsum_le : ρ {(x', u)} + ρ {(x, u)} ≤ ρ.snd {u} := by
        rw [← measure_union hdisj (measurableSet_singleton _),
          Measure.snd_apply (measurableSet_singleton u)]
        exact measure_mono hsub
      rw [← hx] at hsum_le
      have htr := ENNReal.toReal_mono (measure_ne_top ρ _) hsum_le
      rw [ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)] at htr
      have hpos : 0 < (ρ {(x', u)}).toReal :=
        ENNReal.toReal_pos (hsupp_xu x' y' hxy') (measure_ne_top ρ _)
      linarith
    exact (heq_x x₁ y₁ h1).trans (heq_x x₂ y₂ h2).symm
  -- Construct deterministic code with M₁ = 1 and type-covering quantization for M₂
  let M₂ : ℕ → ℕ := fun k ↦ Nat.floor ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₂))
  have hM₂_pos : ∀ k, 1 ≤ M₂ k := fun k ↦
    Nat.le_floor (by simpa only [Nat.cast_one] using
      Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg (k + 1)) hR₂))
  have hM₂_rate : ∀ k, (M₂ k : ℝ) ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₂) := fun k ↦
    Nat.floor_le (Real.rpow_nonneg zero_le_two _)
  have hM₂_half : ∀ k, (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₂) / 2 ≤ (M₂ k : ℝ) := fun k ↦ by
    have h1 := Nat.lt_floor_add_one ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * R₂))
    have h2 : (1 : ℝ) ≤ (M₂ k : ℝ) := by exact_mod_cast hM₂_pos k
    linarith
  let δ_seq : ℕ → ℝ := fun k ↦
    ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) /
      ((k + 1 : ℕ) : ℝ)
  let poly_seq : ℕ → ℝ := fun k ↦
    (((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ) *
      Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)
  have hev_exp : ∀ k : ℕ,
      wakExponentN (k + 1) R₁ R₂ P ≤
        wakStrongConverseObj (Q k) P R₂ + δ_seq k + 1 / ((k + 1 : ℕ) : ℝ) + poly_seq k := by
    intro k
    let n := k + 1
    have hn : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let PUY := (Q k).map fun w ↦ (w.1, w.2.2)
    let PU := PUY.map Prod.fst
    let PY := PUY.map Prod.snd
    let PXY := (Q k).map Prod.snd
    let PXUY := (Q k).map fun w ↦ (w.2.1, (w.1, w.2.2))
    have hPUY : IsEmpiricalType n PUY := isEmpiricalType_map (hQ_emp k) (fun w ↦ (w.1, w.2.2))
    have hPY : IsEmpiricalType n PY := isEmpiricalType_map hPUY Prod.snd
    have hPXY : IsEmpiricalType n PXY := isEmpiricalType_map (hQ_emp k) Prod.snd
    have hPXUY : IsEmpiricalType n PXUY :=
      isEmpiricalType_map (hQ_emp k) (fun w ↦ (w.2.1, (w.1, w.2.2)))
    obtain ⟨L, u_cb, hL_pos, hL_up, hu_cb_TU, hu_cb_cov⟩ := exists_typeCoveringCodebook hn PUY hPUY
    have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    let TY := typeClassFinset n PY
    let f : (Fin n → Y) → Fin L := fun y ↦
      if hy : y ∈ TY then Classical.choose (hu_cb_cov y hy) else ⟨0, hL_pos⟩
    have hf_cov : ∀ y ∈ TY, (fun j ↦ (u_cb (f y) j, y j)) ∈ typeClassFinset n PUY := fun y hy ↦ by
      dsimp only [f]; rw [dite_eq_left hy]
      exact Classical.choose_spec (hu_cb_cov y hy)
    let K := min L (M₂ k)
    have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by have := hM₂_pos k; omega)
    obtain ⟨I_top, hI_card, hI_sum⟩ := descending_top_sum_ge (Nat.min_le_left L (M₂ k))
      (fun i : Fin L ↦ ((TY.filter fun y ↦ f y = i).card : ℝ))
    let E₁ : Finset (Fin n → Y) := TY.filter fun y ↦ f y ∈ I_top
    let eI : Fin K ≃ I_top := (I_top.equivFin.trans (finCongr hI_card)).symm
    let enc₂ : (Fin n → Y) → Fin (M₂ k) := fun y ↦
      if hy : y ∈ E₁ then
        Fin.castLE (Nat.min_le_right L (M₂ k)) (eI.symm ⟨f y, (Finset.mem_filter.mp hy).2⟩)
      else ⟨0, hM₂_pos k⟩
    let u_hat : Fin (M₂ k) → (Fin n → U) := fun m₂ ↦
      if hm₂ : m₂.val < K then u_cb (eI ⟨m₂.val, hm₂⟩).1 else u_cb ⟨0, hL_pos⟩
    have hu_hat_eq : ∀ y ∈ E₁, u_hat (enc₂ y) = u_cb (f y) := fun y hy ↦ by
      have hm₂ : (enc₂ y).val < K := by
        dsimp only [enc₂]; rw [dite_eq_left hy]
        exact (eI.symm ⟨f y, (Finset.mem_filter.mp hy).2⟩).isLt
      have hsub : (⟨(enc₂ y).val, hm₂⟩ : Fin K) =
          eI.symm ⟨f y, (Finset.mem_filter.mp hy).2⟩ := by
        ext
        dsimp only [enc₂]
        rw [dite_eq_left hy]
        rfl
      dsimp only [u_hat]
      rw [dite_eq_left hm₂, hsub, eI.apply_symm_apply]
    -- Deterministic decoder from u_hat m₂ via hdet
    let φ_u : U → X := fun u ↦
      if h : ∃ x : X, ∃ y : Y, PUXY (u, x, y) ≠ 0 then Classical.choose h else z₀.2.1
    have hφ_u_eq : ∀ u x y, Q k (u, x, y) ≠ 0 → φ_u u = x := by
      intro u x y hq
      have hp : PUXY (u, x, y) ≠ 0 := hQ_supp_P k (u, x, y) hq
      have hex : ∃ x' : X, ∃ y' : Y, PUXY (u, x', y') ≠ 0 := ⟨x, y, hp⟩
      dsimp only [φ_u]; rw [dite_eq_left hex]
      exact hdet u _ x (Classical.choose_spec hex) ⟨y, hp⟩
    let C : WAKCode X Y n 1 (M₂ k) :=
      { enc₁ := fun _ ↦ ⟨0, Nat.one_pos⟩
        enc₂ := enc₂
        dec := fun m j ↦ φ_u (u_hat m.2 j) }
    let E₂ : (Fin n → Y) → Finset (Fin n → X) := fun y ↦
      condTypeClassFinset n PXUY (fun j ↦ (u_cb (f y) j, y j))
    have hE₂_in_corr : ∀ y ∈ E₁, ∀ x ∈ E₂ y, (x, y) ∈ wakCorrectSet C := by
      intro y hy x hx
      rw [wakCorrectSet_def, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [C]
      rw [hu_hat_eq y hy]
      have huxy : (fun j ↦ (u_cb (f y) j, x j, y j)) ∈ typeClassFinset n (Q k) :=
        (typeClassFinset_repack_uxy (Q k) (u_cb (f y)) x y).mp
          ((mem_condTypeClassFinset_iff).mp hx)
      ext j
      have hq_ne : Q k (u_cb (f y) j, x j, y j) ≠ 0 := by
        rw [mem_typeClassFinset_iff] at huxy
        have hj_mem : j ∈ Finset.univ.filter fun i : Fin n ↦
            (u_cb (f y) i, x i, y i) = (u_cb (f y) j, x j, y j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
        have hpos : (0 : ℝ) < (n : ℝ) * (Q k (u_cb (f y) j, x j, y j)).toReal := by
          rw [← huxy]
          exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj_mem⟩)
        intro h0; simp [h0] at hpos
      exact hφ_u_eq _ _ _ hq_ne
    -- Lower bound wakCorrectProb P C as in exists_wakCode_typeCovering_bound with c_bin = 1
    let p_seq : ℝ := Real.exp (-(n : ℝ) *
      (discreteKLDiv (fun a ↦ (PXY a).toReal) (fun a ↦ (P a).toReal) + pmfShannonEntropyReal PXY))
    let c_E₂ : ℝ := (((n + 1 : ℝ) ^ (Fintype.card X * (Fintype.card U * Fintype.card Y)))⁻¹) *
      Real.exp ((n : ℝ) * (pmfShannonEntropyReal PXUY - pmfShannonEntropyReal PUY))
    let e : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
      { toFun := fun z j ↦ (z.1 j, z.2 j)
        invFun := fun w ↦ (fun j ↦ (w j).1, fun j ↦ (w j).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hPc_ge : (E₁.card : ℝ) * c_E₂ * p_seq ≤ wakCorrectProb P C := by
      rw [wakCorrectProb_def]
      calc
        (E₁.card : ℝ) * c_E₂ * p_seq
          = ∑ _ ∈ E₁, c_E₂ * p_seq := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ y ∈ E₁, ∑ x ∈ E₂ y, p_seq := by
              refine Finset.sum_le_sum fun y hy ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
              have hlow := (card_condTypeClassFinset_bounds hn PXUY hPXUY
                (by
                  have h1 : PXUY.map Prod.snd = PUY := by
                    dsimp only [PXUY, PUY]; rw [PMF.map_comp]; rfl
                  rw [h1]
                  exact hf_cov y (Finset.mem_filter.mp hy).1)).1
              have h1 : PXUY.map Prod.snd = PUY := by
                dsimp only [PXUY, PUY]; rw [PMF.map_comp]; rfl
              rw [Fintype.card_prod U Y, h1] at hlow
              exact hlow
        _ = ∑ z ∈ E₁.biUnion fun y ↦ (E₂ y).image fun x ↦ (x, y),
              (PMF.pi (fun _ : Fin n ↦ P) (e z)).toReal := by
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun y hy ↦ ?_
                rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1)]
                refine Finset.sum_congr rfl fun x hx ↦ ?_
                have hxy_mem := typeClassFinset_proj_xy (Q k)
                  ((typeClassFinset_repack_uxy (Q k) (u_cb (f y)) x y).mp
                    ((mem_condTypeClassFinset_iff).mp hx))
                have hexy : e (x, y) = fun j ↦ (x j, y j) := rfl
                rw [hexy, pi_singleton_eq_exp_neg_klDiv P PXY hn
                  (fun a ha ↦ hQ_supp k a.1 a.2 ha) hxy_mem]
                dsimp only [p_seq]; rw [add_comm]
              · intro y₁ _ y₂ _ hne
                refine Finset.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
                rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
                exact (Prod.mk.inj h2').2.symm
        _ ≤ ∑ z ∈ wakCorrectSet C, (PMF.pi (fun _ : Fin n ↦ P) (e z)).toReal := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_)
                (fun _ _ _ ↦ ENNReal.toReal_nonneg)
              rcases Finset.mem_biUnion.mp hz with ⟨y, hy, hz'⟩
              rcases Finset.mem_image.mp hz' with ⟨x, hx, rfl⟩
              exact hE₂_in_corr y hy x hx
    have hE₁_card_ge : (K : ℝ) * (TY.card : ℝ) ≤ (L : ℝ) * (E₁.card : ℝ) := by
      have hsum_L : (∑ i : Fin L, ((TY.filter fun y ↦ f y = i).card : ℝ)) = (TY.card : ℝ) := by
        have hpart : TY = Finset.univ.biUnion fun i : Fin L ↦ TY.filter fun y ↦ f y = i := by
          ext y; simp
        have hcard : TY.card = ∑ i : Fin L, (TY.filter fun y ↦ f y = i).card := by
          conv_lhs => rw [hpart]
          rw [Finset.card_biUnion]
          intro i₁ _ i₂ _ hne
          exact Finset.disjoint_left.mpr fun y h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        exact_mod_cast hcard.symm
      have hsum_I : (∑ i ∈ I_top, ((TY.filter fun y ↦ f y = i).card : ℝ)) = (E₁.card : ℝ) := by
        have hpart : E₁ = I_top.biUnion fun i : Fin L ↦ TY.filter fun y ↦ f y = i := by
          ext y
          simp only [E₁, Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨f y, h2, h1, rfl⟩, fun ⟨_, hi, hy, heq⟩ ↦ ⟨hy, heq ▸ hi⟩⟩
        have hcard : E₁.card = ∑ i ∈ I_top, (TY.filter fun y ↦ f y = i).card := by
          conv_lhs => rw [hpart]
          rw [Finset.card_biUnion]
          intro i₁ _ i₂ _ hne
          exact Finset.disjoint_left.mpr fun y h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        exact_mod_cast hcard.symm
      rwa [hsum_L, hsum_I] at hI_sum
    have hM₂_log : R₂ - 1 / (n : ℝ) ≤ Real.logb 2 (M₂ k) / (n : ℝ) := by
      have hM₂_rpos : (0 : ℝ) < (M₂ k : ℝ) := Nat.cast_pos.mpr (by have := hM₂_pos k; omega)
      have hlog1 : (n : ℝ) * R₂ - 1 ≤ Real.logb 2 (M₂ k) := by
        calc
          (n : ℝ) * R₂ - 1 = Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * R₂) / 2) := by
            rw [Real.logb_div (Real.rpow_pos_of_pos zero_lt_two _).ne' two_ne_zero,
              Real.logb_rpow zero_lt_two one_lt_two.ne', Real.logb_self_eq_one one_lt_two]
          _ ≤ Real.logb 2 (M₂ k) :=
            (Real.logb_le_logb one_lt_two
              (div_pos (Real.rpow_pos_of_pos zero_lt_two _) zero_lt_two) hM₂_rpos).mpr
              (hM₂_half k)
      have hmul : (R₂ - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * R₂ - 1 := by
        field_simp [hn_pos.ne']
      rw [le_div_iff₀ hn_pos, hmul]
      exact hlog1
    let E_tot := wakStrongConverseObj (Q k) P R₂ + δ_seq k + 1 / (n : ℝ) + poly_seq k
    have hlow_rpow : (2 : ℝ) ^ (-(n : ℝ) * E_tot) ≤ (E₁.card : ℝ) * c_E₂ * p_seq := by
      have hKL_ratio : (2 : ℝ) ^ (-(n : ℝ) *
          max (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
            Real.logb 2 (M₂ k) / (n : ℝ) + δ_seq k) 0) ≤ (K : ℝ) / (L : ℝ) := by
        have hL_log : Real.logb 2 L ≤
            (n : ℝ) * (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) + δ_seq k) := by
          have h1 := Real.log_le_log hL_rpos hL_up
          rw [Real.log_exp] at h1
          have hmi_eq : pmfShannonEntropyReal (PUY.map Prod.fst) +
              pmfShannonEntropyReal (PUY.map Prod.snd) - pmfShannonEntropyReal PUY =
              jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) * Real.log 2 := by
            rw [jointMutualInfoBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
              jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
              Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
              ← pmfShannonEntropyReal_def]
            have hf : ((Q k).map fun w ↦ (w.1, w.2.2)).map Prod.fst = PUY.map Prod.fst := rfl
            have hs : ((Q k).map fun w ↦ (w.1, w.2.2)).map Prod.snd = PUY.map Prod.snd := rfl
            have hpu : ((Q k).map fun w ↦ (w.1, w.2.2)) = PUY := rfl
            rw [hf, hs, hpu]
            field_simp [hlog2_pos.ne']
          rw [hmi_eq] at h1
          rw [Real.logb, div_le_iff₀ hlog2_pos]
          have hrew :
              ((n : ℝ) * (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) + δ_seq k)) *
                Real.log 2 =
              (n : ℝ) * (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) * Real.log 2) +
                ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.log (n + 1) := by
            dsimp only [δ_seq, n]; rw [Real.logb]; field_simp [hn_pos.ne', hlog2_pos.ne']
          linarith
        rcases le_total (L : ℝ) (M₂ k : ℝ) with hLM | hML
        · have hK_eq : K = L := Nat.min_eq_left (by exact_mod_cast hLM)
          rw [hK_eq, div_self hL_rpos.ne']
          exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn_pos.le) (le_max_right _ _))
        · have hK_eq : K = M₂ k := Nat.min_eq_right (by exact_mod_cast hML)
          rw [hK_eq]
          have hM₂_rpos : (0 : ℝ) < (M₂ k : ℝ) := Nat.cast_pos.mpr (by have := hM₂_pos k; omega)
          have hpos : 0 ≤ jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
              Real.logb 2 (M₂ k) / (n : ℝ) + δ_seq k := by
            have hlog_ML : Real.logb 2 (M₂ k) ≤ Real.logb 2 L :=
              (Real.logb_le_logb one_lt_two hM₂_rpos hL_rpos).mpr hML
            have hdiv_ML : Real.logb 2 (M₂ k) / (n : ℝ) ≤ Real.logb 2 L / (n : ℝ) :=
              div_le_div_of_nonneg_right hlog_ML hn_pos.le
            have hdiv_L : Real.logb 2 L / (n : ℝ) ≤
                jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) + δ_seq k :=
              (div_le_iff₀ hn_pos).mpr (by linarith [hL_log])
            linarith
          rw [max_eq_left hpos]
          have hexp_le : -(n : ℝ) * (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
              Real.logb 2 (M₂ k) / (n : ℝ) + δ_seq k) ≤ Real.logb 2 ((M₂ k : ℝ) / (L : ℝ)) := by
            rw [Real.logb_div hM₂_rpos.ne' hL_rpos.ne']
            have h1 : -(n : ℝ) * (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
                Real.logb 2 (M₂ k) / (n : ℝ) + δ_seq k) =
                Real.logb 2 (M₂ k) -
                  (n : ℝ) * (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) + δ_seq k) := by
              field_simp [hn_pos.ne']; ring
            linarith
          calc
            (2 : ℝ) ^ (-(n : ℝ) * (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
                Real.logb 2 (M₂ k) / (n : ℝ) + δ_seq k))
              ≤ (2 : ℝ) ^ Real.logb 2 ((M₂ k : ℝ) / (L : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
            _ = (M₂ k : ℝ) / (L : ℝ) :=
                  Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos hM₂_rpos hL_rpos)
      have hTY_low := (card_typeClassFinset_bounds PY hn hPY).1
      have hE₁_ge : ((K : ℝ) / (L : ℝ)) * (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
          Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) ≤ (E₁.card : ℝ) := by
        have h1 : ((K : ℝ) / (L : ℝ)) * (TY.card : ℝ) ≤ (E₁.card : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hL_rpos]
          linarith [hE₁_card_ge]
        calc
          ((K : ℝ) / (L : ℝ)) * (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
              Real.exp ((n : ℝ) * pmfShannonEntropyReal PY)
            = ((K : ℝ) / (L : ℝ)) * ((((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
                Real.exp ((n : ℝ) * pmfShannonEntropyReal PY)) := by ring
          _ ≤ ((K : ℝ) / (L : ℝ)) * (TY.card : ℝ) :=
                mul_le_mul_of_nonneg_left hTY_low (by positivity)
          _ ≤ (E₁.card : ℝ) := h1
      have hpoly_eq : (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
          (((n + 1 : ℝ) ^ (Fintype.card X * (Fintype.card U * Fintype.card Y)))⁻¹) =
          (2 : ℝ) ^ (-(n : ℝ) * poly_seq k) := by
        have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have h1 : (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
            (((n + 1 : ℝ) ^ (Fintype.card X * (Fintype.card U * Fintype.card Y)))⁻¹) =
            ((n + 1 : ℝ) ^ ((Fintype.card U * Fintype.card X + 1) * Fintype.card Y))⁻¹ := by
          rw [← mul_inv, ← pow_add]; congr 2; ring
        rw [h1, ← Real.exp_log (inv_pos.mpr (pow_pos hn1_pos _)), Real.log_inv, Real.log_pow,
          Real.rpow_def_of_pos zero_lt_two]
        dsimp only [poly_seq, n]; rw [Real.logb]
        congr 1; field_simp [hn_pos.ne', hlog2_pos.ne']
      have hexp_eq : Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) *
          Real.exp ((n : ℝ) * (pmfShannonEntropyReal PXUY - pmfShannonEntropyReal PUY)) * p_seq =
          (2 : ℝ) ^ (-(n : ℝ) *
            (klDivBase2 ((Q k).map Prod.snd) P + condMutualInfoBase2 (Q k))) := by
        have hPXUY_ent : pmfShannonEntropyReal PXUY = pmfShannonEntropyReal (Q k) := by
          let e' : (U × X × Y) ≃ (X × (U × Y)) :=
            { toFun := fun w ↦ (w.2.1, (w.1, w.2.2))
              invFun := fun z ↦ (z.2.1, z.1, z.2.2)
              left_inv := fun ⟨_, _, _⟩ ↦ rfl
              right_inv := fun ⟨_, _, _⟩ ↦ rfl }
          rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
          refine (e'.sum_comp fun z ↦ Real.negMulLog (PXUY z).toReal).symm.trans ?_
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          congr 2; rw [PMF.map_apply, tsum_eq_single w]
          · simp [e']
          · intro w' hw'
            simp only [e', Equiv.coe_fn_mk, Prod.mk.injEq, ite_eq_right_iff, and_imp]
            intro h1 h2 h3
            exact absurd (Prod.ext h2.symm (Prod.ext h1.symm h3.symm)) hw'
        have hcmi_eq : condMutualInfoBase2 (Q k) =
            (pmfShannonEntropyReal PXY - pmfShannonEntropyReal PY -
              (pmfShannonEntropyReal (Q k) - pmfShannonEntropyReal PUY)) / Real.log 2 := by
          rw [condMutualInfoBase2_def, condEntropyBase2_def, condEntropyBase2_def,
            jointEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
            jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def,
            pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
            ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
            ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def]
          have h1 : (Q k).map (fun w ↦ (w.2.1, w.2.2)) = PXY := rfl
          have h2 : (Q k).map (fun w ↦ (w.2.1, (w.1, w.2.2))) = PXUY := rfl
          have h3 : ((Q k).map (fun w ↦ (w.2.1, w.2.2))).map Prod.snd = PY := by
            dsimp only [PY, PUY]; rw [PMF.map_comp, PMF.map_comp]; rfl
          have h4 : ((Q k).map (fun w ↦ (w.2.1, (w.1, w.2.2)))).map Prod.snd = PUY := by
            dsimp only [PUY]; rw [PMF.map_comp]; rfl
          rw [h1, h2, h3, h4, hPXUY_ent, sub_div, sub_div, sub_div]
        have hpxy : PXY = (Q k).map Prod.snd := rfl
        dsimp only [p_seq]
        rw [← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos zero_lt_two,
          klDivBase2_def, hcmi_eq, hpxy, hPXUY_ent]
        congr 1; field_simp [hlog2_pos.ne']; ring
      have hmax_le : max (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
          Real.logb 2 (M₂ k) / (n : ℝ) + δ_seq k) 0 ≤
          max (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) - R₂) 0 +
            (δ_seq k + 1 / (n : ℝ)) := by
        refine max_le ?_ ?_
        · have h1 := le_max_left (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) - R₂) 0
          linarith
        · have h1 := le_max_right (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) - R₂) 0
          have hδ_nonneg : 0 ≤ δ_seq k := by
            dsimp only [δ_seq, n]
            exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (Real.logb_nonneg one_lt_two (by linarith))) hn_pos.le
          have hinv : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          linarith
      calc
        (2 : ℝ) ^ (-(n : ℝ) * E_tot)
          ≤ (2 : ℝ) ^ (-(n : ℝ) * poly_seq k +
              -(n : ℝ) * (klDivBase2 ((Q k).map Prod.snd) P + condMutualInfoBase2 (Q k)) +
              -(n : ℝ) * max (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
                Real.logb 2 (M₂ k) / (n : ℝ) + δ_seq k) 0) := by
              refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
              dsimp only [E_tot]
              rw [wakStrongConverseObj_def,
                klDiv_joint_condMarg_eq_add_condMutualInfo (Q k) P (hQ_supp k)]
              nlinarith
        _ = (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
              (((n + 1 : ℝ) ^ (Fintype.card X * (Fintype.card U * Fintype.card Y)))⁻¹) *
              (Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) *
                Real.exp ((n : ℝ) *
                  (pmfShannonEntropyReal PXUY - pmfShannonEntropyReal PUY)) * p_seq) *
              (2 : ℝ) ^ (-(n : ℝ) * max (jointMutualInfoBase2 ((Q k).map fun w ↦ (w.1, w.2.2)) -
                Real.logb 2 (M₂ k) / (n : ℝ) + δ_seq k) 0) := by
              rw [Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, hpoly_eq, hexp_eq]
        _ ≤ (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
              (((n + 1 : ℝ) ^ (Fintype.card X * (Fintype.card U * Fintype.card Y)))⁻¹) *
              (Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) *
                Real.exp ((n : ℝ) *
                  (pmfShannonEntropyReal PXUY - pmfShannonEntropyReal PUY)) * p_seq) *
              ((K : ℝ) / (L : ℝ)) :=
              mul_le_mul_of_nonneg_left hKL_ratio (by dsimp only [p_seq]; positivity)
        _ = (((K : ℝ) / (L : ℝ)) * (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
                Real.exp ((n : ℝ) * pmfShannonEntropyReal PY)) * c_E₂ * p_seq := by
              dsimp only [c_E₂]; ring
        _ ≤ (E₁.card : ℝ) * c_E₂ * p_seq := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              refine mul_le_mul_of_nonneg_right hE₁_ge ?_
              exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity) _)) (Real.exp_pos _).le
    have hlow_tot : (2 : ℝ) ^ (-(n : ℝ) * E_tot) ≤ wakCorrectProb P C := hlow_rpow.trans hPc_ge
    have hPc_pos : 0 < wakCorrectProb P C :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _) hlow_tot
    have hlog_ge : -(n : ℝ) * E_tot ≤ Real.logb 2 (wakCorrectProb P C) := by
      calc
        -(n : ℝ) * E_tot = Real.logb 2 ((2 : ℝ) ^ (-(n : ℝ) * E_tot)) :=
          (Real.logb_rpow zero_lt_two one_lt_two.ne').symm
        _ ≤ Real.logb 2 (wakCorrectProb P C) :=
          (Real.logb_le_logb one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) hPc_pos).mpr hlow_tot
    have hobj_le : (-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C) ≤ E_tot := by
      have h1 := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hn_pos.le)
      have hrew1 : (n : ℝ)⁻¹ * (-(n : ℝ) * E_tot) = -E_tot := by field_simp [hn_pos.ne']
      have hrew2 : (n : ℝ)⁻¹ * Real.logb 2 (wakCorrectProb P C) =
          -((-1 / (n : ℝ)) * Real.logb 2 (wakCorrectProb P C)) := by ring
      linarith
    have hM₁_rate : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
      simpa using Real.one_le_rpow one_le_two (mul_nonneg hn_pos.le hR₁)
    rw [wakExponentN_def]
    refine le_trans (csInf_le ?_ ?_) hobj_le
    · refine ⟨0, ?_⟩
      rintro v ⟨M₁', M₂', C', _, _, _, _, hPc', rfl⟩
      exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn_pos.le)
        (Real.logb_nonpos one_lt_two hPc'.le (wakCorrectProb_le_one P C'))
    · exact ⟨1, M₂ k, C, Nat.one_pos,
        by have := hM₂_pos k; omega, hM₁_rate, hM₂_rate k, hPc_pos, rfl⟩
  have hpt : ∀ z : U × X × Y, Tendsto (fun k ↦ (Q k z).toReal) atTop (nhds (PUXY z).toReal) := by
    intro z
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (g := fun k : ℕ ↦ (Fintype.card (U × X × Y) : ℝ) / ((k + 1 : ℕ) : ℝ))
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)
    · rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)).trans (hQ_l1 k)
    · simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlog_over_n_zero : ∀ c : ℝ,
      Tendsto (fun k : ℕ ↦ c * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ))
        atTop (nhds 0) := by
    intro c
    have hrew : (fun k : ℕ ↦ c * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) =
        fun k : ℕ ↦ (c / Real.log 2) * (Real.log (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) := by
      ext k; rw [Real.logb]; ring
    rw [hrew]
    have hlog_le : ∀ k : ℕ, 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ∧
        Real.log (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ≤
          2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) := by
      intro k
      have hn1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      refine ⟨div_nonneg (Real.log_nonneg (by linarith)) (by positivity), ?_⟩
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hs_pos : 0 < Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
      have hlog_sq : Real.log (((k + 1 : ℕ) : ℝ) + 1) =
          2 * Real.log (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) := by
        rw [← Real.log_rpow hs_pos, Real.rpow_two, Real.sq_sqrt hn1_pos.le]
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    have hsqrt_zero : Tendsto (fun k : ℕ ↦
        2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero
        (g := fun k : ℕ ↦ (2 * Real.sqrt 2) / Real.sqrt ((k + 1 : ℕ) : ℝ))
        (fun _ ↦ by positivity) (fun k ↦ ?_) ?_
      · have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hn1_le : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
          linarith
        calc
          2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)
            ≤ 2 * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) := by gcongr
          _ = (2 * Real.sqrt 2) / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
                rw [Real.sqrt_mul zero_le_two,
                  div_eq_div_iff hn_pos.ne' (Real.sqrt_pos.mpr hn_pos).ne']
                calc
                  2 * (Real.sqrt 2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
                      Real.sqrt ((k + 1 : ℕ) : ℝ)
                    = (2 * Real.sqrt 2) *
                        (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by ring
                  _ = (2 * Real.sqrt 2) * ((k + 1 : ℕ) : ℝ) := by
                        rw [Real.mul_self_sqrt hn_pos.le]
      · refine tendsto_const_nhds.div_atTop ?_
        exact Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using (squeeze_zero (fun k ↦ (hlog_le k).1) (fun k ↦ (hlog_le k).2) hsqrt_zero).const_mul
      (c / Real.log 2)
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      wakStrongConverseObj (Q k) P R₂ + δ_seq k + 1 / ((k + 1 : ℕ) : ℝ) + poly_seq k) atTop
      (nhds (wakStrongConverseObj PUXY P R₂)) := by
    have hobj := tendsto_wakStrongConverseObj_of_pointwise Q PUXY P R₂ hQ_supp hsupp hpt
    have h1 := hlog_over_n_zero ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ)
    have h2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h3 := hlog_over_n_zero (((Fintype.card U * Fintype.card X + 1) * Fintype.card Y : ℕ) : ℝ)
    simpa only [add_zero] using ((hobj.add h1).add h2).add h3
  filter_upwards [eventually_atTop.mpr ⟨0, fun k _ ↦ hev_exp k⟩,
    hlim_rhs (Iio_mem_nhds (by linarith :
      wakStrongConverseObj PUXY P R₂ < wakStrongConverseObj PUXY P R₂ + ε₀))] with k hk1 hk2
  exact hk1.trans hk2.le

private lemma condEntropy_mix_option {U X Y : Type*} [Fintype U] [Fintype X] [Finite Y]
    (PUXY : PMF (U × X × Y)) (xy₀ : X × Y) (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    let PUXY' : PMF (Option U × X × Y) := PUXY.map fun w ↦ (some w.1, w.2)
    let P_det : PMF (Option U × X × Y) := PMF.pure (none, xy₀)
    let lam : ℝ≥0 := ⟨l, hl0⟩
    let mixP : PMF (Option U × X × Y) :=
      PMF.mix (tsub_add_cancel_of_le (show lam ≤ 1 from hl1) : (1 - lam) + lam = 1) PUXY' P_det
    condEntropyBase2 (mixP.map fun w ↦ (w.2.1, w.1)) =
      (1 - l) * condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  intro PUXY' P_det lam mixP
  have hPUXY'_some : ∀ u x y, (PUXY' (some u, x, y)).toReal = (PUXY (u, x, y)).toReal := by
    intro u x y
    dsimp only [PUXY']
    rw [PMF.map_apply, tsum_eq_single (u, x, y)]
    · simp
    · intro w hw
      simp [show (some u, (x, y)) ≠ (some w.1, w.2) by
        intro h; exact hw (Prod.ext (Option.some.inj (Prod.mk.inj h).1).symm
          (Prod.mk.inj h).2.symm)]
  have hPUXY'_none : ∀ x y, (PUXY' (none, x, y)).toReal = 0 := by
    intro x y; dsimp only [PUXY']; rw [PMF.map_apply]; simp
  have hmix_toReal : ∀ z, (mixP z).toReal =
      (1 - l) * (PUXY' z).toReal + l * (P_det z).toReal := fun z ↦ by
    dsimp only [mixP]
    rw [@PMF.mix_apply _ (1 - lam) lam _,
      ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
    simp only [lam, NNReal.coe_sub (show lam ≤ 1 from hl1), NNReal.coe_one]
    rfl
  have hnegMul : ∀ (a p : ℝ), 0 ≤ a → 0 ≤ p →
      Real.negMulLog (a * p) = a * Real.negMulLog p + Real.negMulLog a * p :=
    fun a p ha hp ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp
      · rcases eq_or_lt_of_le hp with rfl | hp_pos
        · simp
        · simp only [Real.negMulLog]; rw [Real.log_mul ha_pos.ne' hp_pos.ne']; ring
  have h_u_none : (mixP.map Prod.fst none).toReal = l := by
    rw [toReal_map_apply_dir, Fintype.sum_prod_type, Fintype.sum_option]
    simp only [hmix_toReal, hPUXY'_none, mul_zero, zero_add]
    have hsome0 : (∑ u : U, ∑ xy : X × Y,
        if (some u : Option U) = none then
          (1 - l) * (PUXY' (some u, xy)).toReal + l * (P_det (some u, xy)).toReal
        else 0) = 0 := by simp
    rw [hsome0, add_zero, Fintype.sum_prod_type]
    simp only [↓reduceIte, P_det, PMF.pure_apply]
    rw [Finset.sum_eq_single xy₀.1]
    · rw [Finset.sum_eq_single xy₀.2]
      · simp
      · intro y _ hy; simp [Prod.ext_iff, hy]
      · intro h; exact absurd (Finset.mem_univ xy₀.2) h
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [Prod.ext_iff, hx]
    · intro h; exact absurd (Finset.mem_univ xy₀.1) h
  have h_u_some : ∀ u : U,
      (mixP.map Prod.fst (some u)).toReal = (1 - l) * (PUXY.map Prod.fst u).toReal := fun u ↦ by
    rw [toReal_map_apply_dir, Fintype.sum_prod_type, Fintype.sum_option]
    have hnone0 : (∑ xy : X × Y,
        if (none : Option U) = some u then (mixP (none, xy)).toReal else 0) = 0 := by simp
    rw [hnone0, zero_add, Finset.sum_eq_single u]
    · simp only [↓reduceIte, hmix_toReal, hPUXY'_some]
      have hpdet0 : ∀ xy : X × Y, (P_det (some u, xy)).toReal = 0 := fun xy ↦ by
        simp [P_det, PMF.pure_apply]
      simp_rw [hpdet0, mul_zero, add_zero, ← Finset.mul_sum]
      congr 1
      rw [toReal_map_apply_dir]
      conv_rhs =>
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u
          (fun u' _ hu' ↦ by simp [hu']) (fun h ↦ absurd (Finset.mem_univ u) h)]
      simp
    · intro u' _ hu'; simp [hu']
    · intro h; exact absurd (Finset.mem_univ u) h
  have h_xu_none : ∀ x : X,
      ((mixP.map fun w ↦ (w.2.1, w.1)) (x, none)).toReal = if x = xy₀.1 then l else 0 :=
    fun x ↦ by
      rw [toReal_map_apply_dir, Fintype.sum_prod_type, Fintype.sum_option]
      have hsome0 : (∑ u : U, ∑ xy : X × Y,
          if (xy.1, (some u : Option U)) = (x, none) then
            (mixP (some u, xy)).toReal else 0) = 0 := by simp
      rw [hsome0, add_zero, Fintype.sum_prod_type]
      simp only [Prod.mk.injEq, and_true, hmix_toReal, hPUXY'_none, mul_zero, zero_add]
      by_cases hx : x = xy₀.1
      · subst hx
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single xy₀.1]
        · rw [Finset.sum_eq_single xy₀.2]
          · simp [P_det, PMF.pure_apply]
          · intro y _ hy; simp [P_det, PMF.pure_apply, Prod.ext_iff, hy]
          · intro h; exact absurd (Finset.mem_univ xy₀.2) h
        · intro x' _ hx'; simp [hx']
        · intro h; exact absurd (Finset.mem_univ xy₀.1) h
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hxx : x' = x
        · subst hxx; simp [P_det, PMF.pure_apply, Prod.ext_iff, hx]
        · simp [hxx]
  have h_xu_some : ∀ (x : X) (u : U),
      ((mixP.map fun w ↦ (w.2.1, w.1)) (x, some u)).toReal =
        (1 - l) * ((PUXY.map fun w ↦ (w.2.1, w.1)) (x, u)).toReal := fun x u ↦ by
    rw [toReal_map_apply_dir, Fintype.sum_prod_type, Fintype.sum_option]
    have hnone0 : (∑ xy : X × Y,
        if (xy.1, (none : Option U)) = (x, some u) then
          (mixP (none, xy)).toReal else 0) = 0 := by simp
    rw [hnone0, zero_add, Finset.sum_eq_single u]
    · simp only [Prod.mk.injEq, and_true, hmix_toReal, hPUXY'_some]
      have hpdet0 : ∀ xy : X × Y, (P_det (some u, xy)).toReal = 0 := fun xy ↦ by
        simp [P_det, PMF.pure_apply]
      simp_rw [hpdet0, mul_zero, add_zero, Fintype.sum_prod_type]
      have hmul : (∑ x' : X, ∑ y : Y,
          if x' = x then (1 - l) * (PUXY (u, x', y)).toReal else 0) =
          (1 - l) * ∑ y : Y, (PUXY (u, x, y)).toReal := by
        rw [Finset.sum_eq_single x]
        · simp [Finset.mul_sum]
        · intro x' _ hx'; simp [hx']
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hmul, toReal_map_apply_dir, Fintype.sum_prod_type, Finset.sum_eq_single u]
      · simp only [Prod.mk.injEq, and_true, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x]
        · simp
        · intro x' _ hx'; simp [hx']
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro u' _ hu'; simp [hu']
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro u' _ hu'; simp [hu']
    · intro h; exact absurd (Finset.mem_univ u) h
  have h_HU : pmfShannonEntropyReal (mixP.map Prod.fst) =
      Real.negMulLog l + Real.negMulLog (1 - l) +
        (1 - l) * pmfShannonEntropyReal (PUXY.map Prod.fst) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_option, h_u_none]
    simp_rw [h_u_some, hnegMul (1 - l) _ (sub_nonneg.mpr hl1) ENNReal.toReal_nonneg,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [PMF.sum_toReal_eq_one (PUXY.map Prod.fst), mul_one, pmfShannonEntropyReal_def]
    ring
  have h_HXU : pmfShannonEntropyReal (mixP.map fun w ↦ (w.2.1, w.1)) =
      Real.negMulLog l + Real.negMulLog (1 - l) +
        (1 - l) * pmfShannonEntropyReal (PUXY.map fun w ↦ (w.2.1, w.1)) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_option, h_xu_none, h_xu_some]
    rw [Finset.sum_add_distrib]
    have h_none_part :
        (∑ x : X, Real.negMulLog (if x = xy₀.1 then l else 0)) = Real.negMulLog l := by
      rw [Finset.sum_eq_single xy₀.1]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ xy₀.1) h
    have h_some_part :
        (∑ x : X, ∑ u : U,
          Real.negMulLog ((1 - l) * ((PUXY.map fun w ↦ (w.2.1, w.1)) (x, u)).toReal)) =
        (1 - l) * pmfShannonEntropyReal (PUXY.map fun w ↦ (w.2.1, w.1)) +
          Real.negMulLog (1 - l) := by
      rw [← Fintype.sum_prod_type (f := fun z : X × U ↦
        Real.negMulLog ((1 - l) * ((PUXY.map fun w ↦ (w.2.1, w.1)) z).toReal))]
      simp_rw [hnegMul (1 - l) _ (sub_nonneg.mpr hl1) ENNReal.toReal_nonneg,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [PMF.sum_toReal_eq_one (PUXY.map fun w ↦ (w.2.1, w.1)), mul_one,
        pmfShannonEntropyReal_def]
    rw [h_none_part, h_some_part]
    ring
  have hm_snd1 :
      (mixP.map fun w ↦ (w.2.1, w.1)).map Prod.snd = mixP.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have hm_snd2 : (PUXY.map fun w ↦ (w.2.1, w.1)).map Prod.snd = PUXY.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [condEntropyBase2_def, condEntropyBase2_def, hm_snd1, hm_snd2,
    jointEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
    jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, h_HXU, h_HU]
  ring

private lemma wakStrongConverseObj_map_some {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PUXY : PMF (U × X × Y)) (P : PMF (X × Y)) (R₂ : ℝ) :
    wakStrongConverseObj (PUXY.map fun w ↦ (some w.1, w.2)) P R₂ =
      wakStrongConverseObj PUXY P R₂ := by
  classical
  let PUXY' : PMF (Option U × X × Y) := PUXY.map fun w ↦ (some w.1, w.2)
  change wakStrongConverseObj PUXY' P R₂ = wakStrongConverseObj PUXY P R₂
  have hPUXY'_some : ∀ u x y, (PUXY' (some u, x, y)).toReal = (PUXY (u, x, y)).toReal := by
    intro u x y; dsimp only [PUXY']; rw [PMF.map_apply, tsum_eq_single (u, x, y)]
    · simp
    · intro w hw
      simp [show (some u, (x, y)) ≠ (some w.1, w.2) by
        intro h; exact hw (Prod.ext (Option.some.inj (Prod.mk.inj h).1).symm
          (Prod.mk.inj h).2.symm)]
  have hPUXY'_none : ∀ x y, (PUXY' (none, x, y)).toReal = 0 := by
    intro x y; dsimp only [PUXY']; rw [PMF.map_apply]; simp
  have h_uy_some : ∀ u y,
      ((PUXY'.map fun w ↦ (w.1, w.2.2)) (some u, y)).toReal =
        ((PUXY.map fun w ↦ (w.1, w.2.2)) (u, y)).toReal := fun u y ↦ by
    rw [toReal_map_apply_dir, toReal_map_apply_dir, Fintype.sum_prod_type, Fintype.sum_option]
    have hnone0 : (∑ xy : X × Y,
        if ((none : Option U), xy.2) = (some u, y) then
          (PUXY' (none, xy)).toReal else 0) = 0 := by simp
    rw [hnone0, zero_add, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun xy _ ↦ ?_
    rw [hPUXY'_some]
    simp [Prod.ext_iff]
  have h_uy_none : ∀ y, ((PUXY'.map fun w ↦ (w.1, w.2.2)) (none, y)).toReal = 0 := fun y ↦ by
    rw [toReal_map_apply_dir, Fintype.sum_prod_type, Fintype.sum_option]
    simp [hPUXY'_none]
  have h_y : PUXY'.map (fun w ↦ w.2.2) = PUXY.map fun w ↦ w.2.2 := by
    dsimp only [PUXY']; rw [PMF.map_comp]; rfl
  rw [wakStrongConverseObj_def, wakStrongConverseObj_def]
  have hsum1 : (∑ z : Option U × X × Y,
      (PUXY' z).toReal *
        Real.logb 2 ((PUXY' z).toReal * (PUXY'.map (fun w ↦ w.2.2) z.2.2).toReal /
          ((PUXY'.map (fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal * (P z.2).toReal))) =
      ∑ z : U × X × Y,
        (PUXY z).toReal *
          Real.logb 2 ((PUXY z).toReal * (PUXY.map (fun w ↦ w.2.2) z.2.2).toReal /
            ((PUXY.map (fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal * (P z.2).toReal)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    conv_rhs => rw [Fintype.sum_prod_type]
    have hnone0 : (∑ xy : X × Y, (PUXY' (none, xy)).toReal *
        Real.logb 2 ((PUXY' (none, xy)).toReal * (PUXY'.map (fun w ↦ w.2.2) xy.2).toReal /
          ((PUXY'.map (fun w ↦ (w.1, w.2.2)) (none, xy.2)).toReal * (P xy).toReal))) =
        0 := Finset.sum_eq_zero fun xy _ ↦ by rw [hPUXY'_none, zero_mul]
    rw [hnone0, zero_add]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun xy _ ↦ ?_
    rw [hPUXY'_some, h_y, h_uy_some]
  have h_mi : jointMutualInfoBase2 (PUXY'.map fun w ↦ (w.1, w.2.2)) =
      jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) := by
    have h_u_some : ∀ u,
        ((PUXY'.map fun w ↦ (w.1, w.2.2)).map Prod.fst (some u)).toReal =
          ((PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.fst u).toReal := fun u ↦ by
      rw [toReal_map_apply_dir, toReal_map_apply_dir, Fintype.sum_prod_type, Fintype.sum_option]
      have h0 : (∑ y : Y, if (none : Option U) = some u then
          ((PUXY'.map fun w ↦ (w.1, w.2.2)) (none, y)).toReal else 0) = 0 := by simp
      rw [h0, zero_add, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [h_uy_some]; simp
    have h_u_none :
        ((PUXY'.map fun w ↦ (w.1, w.2.2)).map Prod.fst none).toReal = 0 := by
      rw [toReal_map_apply_dir, Fintype.sum_prod_type, Fintype.sum_option]
      simp_rw [h_uy_none]; simp
    have h_y2 : (PUXY'.map fun w ↦ (w.1, w.2.2)).map Prod.snd =
        (PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.snd := by
      dsimp only [PUXY']; rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
    have hH1 : pmfShannonEntropyReal ((PUXY'.map fun w ↦ (w.1, w.2.2)).map Prod.fst) =
        pmfShannonEntropyReal ((PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.fst) := by
      rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, Fintype.sum_option,
        h_u_none, Real.negMulLog_zero, zero_add]
      refine Finset.sum_congr rfl fun u _ ↦ by rw [h_u_some]
    have hH2 : pmfShannonEntropyReal (PUXY'.map fun w ↦ (w.1, w.2.2)) =
        pmfShannonEntropyReal (PUXY.map fun w ↦ (w.1, w.2.2)) := by
      rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, Fintype.sum_prod_type,
        Fintype.sum_option, Fintype.sum_prod_type]
      have h0 : (∑ y : Y,
          Real.negMulLog ((PUXY'.map fun w ↦ (w.1, w.2.2)) (none, y)).toReal) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by rw [h_uy_none, Real.negMulLog_zero]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [h_uy_some]
    simp_rw [jointMutualInfoBase2_def, h_y2, jointEntropyBase2_def, pmfEntropyBase_def,
      Nat.cast_ofNat, ← pmfShannonEntropyReal_def, hH1, hH2]
  rw [hsum1, h_mi]

private lemma eventually_wakExponentN_le_wakStrongConverseExp_add {X Y : Type*} [Fintype X]
    [Fintype Y] [DecidableEq X] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (P : PMF (X × Y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      wakExponentN (k + 1) R₁ R₂ P ≤ wakStrongConverseExp R₁ R₂ P + ε := by
  classical
  let m := Fintype.card X * Fintype.card Y + 2
  have hm_pos : 0 < m := by omega
  obtain ⟨xy₀, hxy₀⟩ := P.support_nonempty
  have : Nonempty X := ⟨xy₀.1⟩
  have : Nonempty Y := ⟨xy₀.2⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let P_det0 : PMF (Fin m × X × Y) := PMF.pure (⟨0, hm_pos⟩, xy₀)
  have hne : {v : ℝ | ∃ (PUXY : PMF (Fin m × X × Y)),
      (∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
      v = wakStrongConverseObj PUXY P R₂}.Nonempty := by
    have hPsnd : P_det0.map Prod.snd = PMF.pure xy₀ := by
      dsimp only [P_det0]; rw [PMF.pure_map]
    refine ⟨_, P_det0, ?_, ?_, rfl⟩
    · intro x y hxy
      rw [hPsnd, PMF.pure_apply] at hxy
      split_ifs at hxy with hp
      · rw [hp]; exact hxy₀
      · exact absurd rfl hxy
    · have h0 : condEntropyBase2 (P_det0.map fun w ↦ (w.2.1, w.1)) ≤ 0 := by
        have hle := condEntropyBase2_le_fst (P_det0.map fun w ↦ (w.2.1, w.1))
        have hfst0 : jointEntropyBase2 ((P_det0.map fun w ↦ (w.2.1, w.1)).map Prod.fst) = 0 := by
          have hpure : ((P_det0.map fun w ↦ (w.2.1, w.1)).map Prod.fst) = PMF.pure xy₀.1 := by
            dsimp only [P_det0]; rw [PMF.map_comp, PMF.pure_map]; rfl
          rw [hpure]; exact jointEntropyBase2_pure xy₀.1
        linarith
      exact h0.trans hR₁
  have hlt : wakStrongConverseExp R₁ R₂ P < wakStrongConverseExp R₁ R₂ P + ε / 2 := by linarith
  have hlt_inf := hlt
  rw [wakStrongConverseExp_def] at hlt_inf
  obtain ⟨v, ⟨PUXY, hsupp, hR₁_le, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne hlt_inf
  rw [← wakStrongConverseExp_def] at hv_lt
  have hH_nonneg : 0 ≤ condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) :=
    condEntropyBase2_nonneg _
  rcases eq_or_lt_of_le hH_nonneg with hH0 | hH_pos
  · filter_upwards [eventually_wakExponentN_le_obj_of_zero_cond hR₁ hR₂ P PUXY hsupp hH0.symm
      (ε / 2) (half_pos hε)] with k hk
    linarith [hk, hv_lt]
  · rcases lt_or_eq_of_le hR₁_le with hR₁_lt | hR₁_eq
    · filter_upwards [eventually_wakExponentN_le_obj_of_strict hR₁ hR₂ P PUXY hsupp hR₁_lt
        (ε / 2) (half_pos hε)] with k hk
      linarith [hk, hv_lt]
    · let PUXY' : PMF (Option (Fin m) × X × Y) := PUXY.map fun w ↦ (some w.1, w.2)
      let P_det : PMF (Option (Fin m) × X × Y) := PMF.pure (none, xy₀)
      have hPUXY'_snd : PUXY'.map Prod.snd = PUXY.map Prod.snd := by
        dsimp only [PUXY']; rw [PMF.map_comp]; rfl
      have hsupp' : ∀ (x : X) (y : Y), (PUXY'.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 := by
        intro x y hxy; rw [hPUXY'_snd] at hxy; exact hsupp x y hxy
      let lam : ℕ → ℝ≥0 := fun k ↦ ⟨1 / ((k + 2 : ℕ) : ℝ), by positivity⟩
      have hlam_le : ∀ k, lam k ≤ 1 := fun k ↦ by
        change (1 / ((k + 2 : ℕ) : ℝ)) ≤ 1
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ k + 2)
      let oneSubLam : ℕ → ℝ≥0 := fun k ↦ 1 - lam k
      let mixP : ℕ → PMF (Option (Fin m) × X × Y) := fun k ↦
        PMF.mix (tsub_add_cancel_of_le (hlam_le k) : oneSubLam k + lam k = 1) PUXY' P_det
      have hmix_toReal : ∀ k z, (mixP k z).toReal =
          (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (PUXY' z).toReal +
            (1 / ((k + 2 : ℕ) : ℝ)) * (P_det z).toReal := fun k z ↦ by
        dsimp only [mixP]
        rw [@PMF.mix_apply _ (oneSubLam k) (lam k) _,
          ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
            (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
        simp only [oneSubLam, lam, NNReal.coe_sub (hlam_le k), NNReal.coe_one]
        rfl
      have hmix_supp : ∀ k (x : X) (y : Y),
          ((mixP k).map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 := by
        intro k x y hxy
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hxy
        push Not at hxy
        obtain ⟨z, hz⟩ := hxy
        split_ifs at hz with hp
        · have hpos : 0 < (mixP k z).toReal := ENNReal.toReal_pos hz (PMF.apply_ne_top _ _)
          rw [hmix_toReal] at hpos
          have h1 : (0 : ℝ) < 1 - 1 / ((k + 2 : ℕ) : ℝ) := by
            have : 1 / ((k + 2 : ℕ) : ℝ) < 1 := by
              rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < k + 2)
            linarith
          have h2 : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
          have hor : 0 < (PUXY' z).toReal ∨ 0 < (P_det z).toReal := by
            by_contra hall
            push Not at hall
            linarith [mul_nonpos_of_nonneg_of_nonpos h1.le hall.1,
              mul_nonpos_of_nonneg_of_nonpos h2.le hall.2]
          rcases hor with hp1 | hp2
          · refine hsupp' x y ?_
            rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]
            push Not
            have hp_ne : PUXY' z ≠ 0 := fun h0 ↦ hp1.ne' (by simp [h0])
            exact ⟨z, by simp [hp, hp_ne]⟩
          · have hzeq : z = (none, xy₀) := by
              dsimp only [P_det] at hp2
              rw [PMF.pure_apply] at hp2
              split_ifs at hp2 with hz0
              · exact hz0
              · simp at hp2
            have hxy_eq : (x, y) = xy₀ := by rw [hp, hzeq]
            rwa [hxy_eq]
        · exact absurd rfl hz
      have hmix_H_lt : ∀ k : ℕ,
          condEntropyBase2 ((mixP k).map fun w ↦ (w.2.1, w.1)) < R₁ := fun k ↦ by
        have hl0 : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by positivity
        have hl1 : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ k + 2)
        have hl_pos : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
        have h_eq := condEntropy_mix_option PUXY xy₀ (1 / ((k + 2 : ℕ) : ℝ)) hl0 hl1
        change condEntropyBase2 ((mixP k).map fun w ↦ (w.2.1, w.1)) =
          (1 - 1 / ((k + 2 : ℕ) : ℝ)) * condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) at h_eq
        rw [hR₁_eq] at hH_pos
        rw [h_eq, hR₁_eq]
        nlinarith [hl_pos, hH_pos]
      have hpt_mix : ∀ z : Option (Fin m) × X × Y,
          Tendsto (fun k ↦ (mixP k z).toReal) atTop (nhds (PUXY' z).toReal) := by
        intro z
        simp_rw [hmix_toReal]
        have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const (PUXY' z).toReal).add
          (h0.mul_const (P_det z).toReal)
      have hlim_obj :=
        tendsto_wakStrongConverseObj_of_pointwise mixP PUXY' P R₂ hmix_supp hsupp' hpt_mix
      have hobj_eq : wakStrongConverseObj PUXY' P R₂ = wakStrongConverseObj PUXY P R₂ :=
        wakStrongConverseObj_map_some PUXY P R₂
      have hev_mix : ∀ᶠ k in atTop,
          wakStrongConverseObj (mixP k) P R₂ < wakStrongConverseExp R₁ R₂ P + ε / 2 :=
        hlim_obj (Iio_mem_nhds (by linarith [hv_lt, hobj_eq] :
          wakStrongConverseObj PUXY' P R₂ < wakStrongConverseExp R₁ R₂ P + ε / 2))
      obtain ⟨k₀, hk₀⟩ := hev_mix.exists
      filter_upwards [eventually_wakExponentN_le_obj_of_strict hR₁ hR₂ P (mixP k₀) (hmix_supp k₀)
        (hmix_H_lt k₀) (ε / 2) (half_pos hε)] with k hk
      linarith [hk, hk₀]

/-- Theorem 2 convergence (Eq. (4), `main.tex:288, 308`): for all nonnegative rates
`0 ≤ R₁, 0 ≤ R₂` and any source distribution `P : PMF (X × Y)`,
$$\lim_{n \to \infty} G^{(n)}(R_1, R_2 \mid P_{X^n Y^n}) = F(R_1, R_2 \mid P_{XY}).$$ -/
theorem tendsto_wakExponentN_wakStrongConverseExp {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (P : PMF (X × Y)) :
    Filter.Tendsto (fun n ↦ wakExponentN (n + 1) R₁ R₂ P) Filter.atTop
      (nhds (wakStrongConverseExp R₁ R₂ P)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_wakExponentN_le_wakStrongConverseExp_add hR₁ hR₂ P (ε := ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlow : wakStrongConverseExp R₁ R₂ P ≤ wakExponentN (n + 1) R₁ R₂ P :=
    wakStrongConverseExp_le_wakExponentN (Nat.succ_pos n) hR₁ hR₂ P
  have hup : wakExponentN (n + 1) R₁ R₂ P ≤ wakStrongConverseExp R₁ R₂ P + ε / 2 := hN n hn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- Theorem 2 (Eq. (4), `main.tex:308`): for all nonnegative rates
`0 ≤ R₁, 0 ≤ R₂` and any source distribution `P : PMF (X × Y)`,
$$G(R_1, R_2 \mid P_{XY}) = F(R_1, R_2 \mid P_{XY}).$$ -/
theorem wakExponent_eq_wakStrongConverseExp {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (P : PMF (X × Y)) :
    wakExponent R₁ R₂ P = wakStrongConverseExp R₁ R₂ P := by
  rw [wakExponent_def]
  exact (tendsto_wakExponentN_wakStrongConverseExp hR₁ hR₂ P).limUnder_eq

end Theorem2Direct

end Papers.arxiv_2209_10275
