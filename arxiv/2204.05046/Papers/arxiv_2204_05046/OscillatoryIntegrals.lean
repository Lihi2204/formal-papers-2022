module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reuben Wheeler, "Root structures of
   polynomials with sparse exponents", arXiv:2204.05046, https://arxiv.org/abs/2204.05046.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05046.OscillatoryBase
public import Papers.arxiv_2204_05046.RefinedTierStructure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Refined Real and Complex Oscillatory Integral Estimates

Formalization under standard Lean axioms of the refined oscillatory integral theorems from
Reuben Wheeler, *Root structures of polynomials with sparse exponents*, `arXiv:2204.05046`:

1. Inductive `m`-ascent and unified Phong--Stein cluster radius bound
   (`exists_phongSteinClusterRadius_bound_fine`, `main.tex:1010--1014`).
2. Exponent-shift comparison (`exists_argmax_shifted_of_ge_one`) relating the `1 / k_j` and
   `1 / (k_j + 1)` maxima whenever the maximizing coefficient has norm at least `1`.
3. Refined real oscillatory integral estimates (`oscIntEstFine` and `oscIntEstFine_of_ge_one`,
   , `main.tex:157--161`).
4. Refined complex oscillatory integral estimates (`compOscIntEstFine` and
   `compOscIntEstFine_literal`, , `main.tex:165--172`).
5. Unconditional non-degenerate joint-hypothesis witnesses for `oscIntEstFine`,
   `compOscIntEstFine_literal`, and `oscIntEst_large_x`.
-/

public section

namespace Papers.arxiv_2204_05046

open Finset MeasureTheory Polynomial
open scoped Topology

/-! ### 1. Inductive `m`-Ascent and Unified Cluster Radius Bound -/

section ClusterRadiusFine

private lemma k_idx_pos {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) {j : Fin (L + 1)}
    (hj : 1 ≤ j.1) : 0 < k j := by
  have hlt : (0 : Fin (L + 1)) < j := Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega)
  have := hk hlt; omega

private lemma norm_rpow_le_one_of_norm_le_one {L : ℕ} {k : Fin (L + 1) → ℕ}
    {c : Fin (L + 1) → ℂ} {j : Fin (L + 1)} (hcj : ‖c j‖ ≤ 1) :
    ‖c j‖ ^ ((1 : ℝ) / (k j : ℝ)) ≤ 1 :=
  Real.rpow_le_one (norm_nonneg _) hcj (by positivity)

private lemma norm_le_one_of_norm_rpow_le_one {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} {j : Fin (L + 1)} (hj : 1 ≤ j.1)
    (h : ‖c j‖ ^ ((1 : ℝ) / (k j : ℝ)) ≤ 1) : ‖c j‖ ≤ 1 := by
  have hkpos : 0 < k j := k_idx_pos hk hj
  have hpow := pow_le_pow_left₀ (by positivity) h (k j)
  rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hkpos.ne', one_pow] at hpow
  exact hpow

private lemma pow_le_norm_of_le_rpow {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {m : Fin (L + 1)} (hm1 : 1 ≤ m.1) (hγm : γ ≤ ‖c m‖ ^ ((1 : ℝ) / (k m : ℝ))) :
    γ ^ k (Fin.last L) ≤ ‖c m‖ := by
  have hkpos : 0 < k m := k_idx_pos hk hm1
  have hpow : γ ^ k m ≤ ‖c m‖ := by
    have h1 := pow_le_pow_left₀ hγ0.le hγm (k m)
    rwa [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hkpos.ne'] at h1
  exact (pow_le_pow_of_le_one hγ0.le hγ1 (hk.monotone (Fin.le_last m))).trans hpow

private lemma tierStrucFine_cluster_step {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ R > 0, ∃ δ > 0, δ ≤ γ ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ (hmL : m ≤ L), L - m + 1 ≤ k ⟨m, by omega⟩ →
        ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
          (∀ j : Fin (L + 1), 1 ≤ j.1 → ‖c j‖ ^ ((1 : ℝ) / (k j : ℝ)) ≤ 1) →
          γ ≤ ‖c ⟨m, by omega⟩‖ ^ ((1 : ℝ) / (k ⟨m, by omega⟩ : ℝ)) →
          (∀ n : Fin (L + 1), m < n.1 → ‖c n‖ ^ ((1 : ℝ) / (k n : ℝ)) ≤ δ) →
          ∀ {z : Fin (k (Fin.last L)) → ℂ},
            IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
            phongSteinClusterRadius (c (Fin.last L)) z ≤ R := by
  obtain ⟨M_in, hMin, ε, hε0, hε1, _, _, _, _, δ_raw, hδ_raw, hfine⟩ :=
    tierStrucFine hL hk hk0 (S := 2) (by norm_num) hγ0 hγ1
  set δ : ℝ := min γ δ_raw
  have hδ0 : 0 < δ := lt_min hγ0 hδ_raw
  set R : ℝ := max 1 ((2 * M_in / ε) ^ k (Fin.last L) / γ ^ k (Fin.last L))
  refine ⟨R, zero_lt_one.trans_le (le_max_left _ _), δ, hδ0, min_le_left _ _,
    fun {m} hm1 hmL hkm {c} hc0 hcL hc_le1 hγm hc_tail {z} hz hanti ↦ ?_⟩
  obtain ⟨s, s₁, s₂, l, M_loc, _, _, _, hreg_Min, hs_eq, _, _, _, _, _, _, hroot_sep, hball, _,
    hsmall_sum⟩ :=
    hfine hm1 hmL hc0 hcL hc_le1 hγm
      (fun n hmn ↦ (hc_tail n hmn).trans (min_le_right _ _)) hz hanti
  have hs₁_le : s₁ ≤ s := by omega
  have hsmall_eq := sum_tierDegree_from_eq hk.monotone hk0 hreg_Min.sum_l hs₁_le
  have hsmall : k (Fin.last L) - k ⟨m, by omega⟩ ≤
      cumGapDeg k (tierPrefix l ⟨s₁, Nat.lt_succ_of_le hs₁_le⟩) := by omega
  have hlarge : ∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
      (Finset.univ.filter fun u ↦ dist (z u) (z i) < ε * ‖z i‖).card ≤ k ⟨m, by omega⟩ :=
    fun r hr i hi ↦ (hball r hr i hi).trans hkm
  exact phongSteinClusterRadius_le_of_tier_bound hk hk0 hcL hz hanti hreg_Min hroot_sep
    (m' := ⟨m, by omega⟩) hm1 hs₁_le hε0 hε1 hsmall hlarge (pow_pos hγ0 _)
    (pow_le_norm_of_le_rpow hk hγ0 hγ1 hm1 hγm)

private lemma exists_phongSteinClusterRadius_bound_fine_aux {L : ℕ} (hL : 1 ≤ L)
    {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0) :
    ∀ d : ℕ, ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 →
      ∃ R > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (hmL : m ≤ L), L - m ≤ d →
        L - m + 1 ≤ k ⟨m, by omega⟩ →
        ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
          (∀ j : Fin (L + 1), 1 ≤ j.1 → ‖c j‖ ^ ((1 : ℝ) / (k j : ℝ)) ≤ 1) →
          γ ≤ ‖c ⟨m, by omega⟩‖ ^ ((1 : ℝ) / (k ⟨m, by omega⟩ : ℝ)) →
          ∀ {z : Fin (k (Fin.last L)) → ℂ},
            IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
            phongSteinClusterRadius (c (Fin.last L)) z ≤ R := by
  intro d
  induction d with
  | zero =>
    intro γ hγ0 hγ1
    obtain ⟨R, hR, δ, _, _, hstep⟩ := tierStrucFine_cluster_step hL hk hk0 hγ0 hγ1
    refine ⟨R, hR, fun {m} hm1 hmL hmd hkm {c} hc0 hcL hc_le1 hγm {z} hz hanti ↦
      hstep hm1 hmL hkm hc0 hcL hc_le1 hγm (fun n hmn ↦ by omega) hz hanti⟩
  | succ d ih =>
    intro γ hγ0 hγ1
    obtain ⟨R₁, hR₁, δ, hδ0, hδγ, hstep⟩ := tierStrucFine_cluster_step hL hk hk0 hγ0 hγ1
    obtain ⟨R₂, hR₂, hih⟩ := ih hδ0 (hδγ.trans hγ1)
    refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _),
      fun {m} hm1 hmL hmd hkm {c} hc0 hcL hc_le1 hγm {z} hz hanti ↦ ?_⟩
    by_cases htail : ∀ n : Fin (L + 1), m < n.1 → ‖c n‖ ^ ((1 : ℝ) / (k n : ℝ)) ≤ δ
    · exact (hstep hm1 hmL hkm hc0 hcL hc_le1 hγm htail hz hanti).trans (le_max_left _ _)
    · push Not at htail
      obtain ⟨n, hmn, hδn⟩ := htail
      have hn1 : 1 ≤ n.1 := by omega
      have hnL : n.1 ≤ L := by omega
      have hnd : L - n.1 ≤ d := by omega
      have hkn : L - n.1 + 1 ≤ k ⟨n.1, by omega⟩ := by
        have hmono : k ⟨m, by omega⟩ ≤ k ⟨n.1, by omega⟩ :=
          hk.monotone (Fin.mk_le_mk.mpr (by omega))
        omega
      exact (hih hn1 hnL hnd hkn hc0 hcL hc_le1 hδn.le hz hanti).trans (le_max_right _ _)

/-- **Unified Phong--Stein cluster radius bound (`main.tex:1010--1014`)**:
For any strictly increasing exponent sequence `0 = k 0 < k 1 < ... < k L`, there exists a
constant `R_bound > 0` depending only on `k` such that for every `1 ≤ m ≤ L` with
`L - m + 1 ≤ k m`, every normalized coefficient tuple `c` with `‖c j‖ ≤ 1` (`1 ≤ j ≤ L`) and
`‖c m‖ = 1`, and every sorted root enumeration `z` of `sparsePoly k c`,
`phongSteinClusterRadius (c (Fin.last L)) z ≤ R_bound`. -/
theorem exists_phongSteinClusterRadius_bound_fine {L : ℕ} (hL : 1 ≤ L)
    {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0) :
    ∃ R_bound > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (hmL : m ≤ L), L - m + 1 ≤ k ⟨m, by omega⟩ →
      ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
        (∀ j : Fin (L + 1), 1 ≤ j.1 → ‖c j‖ ≤ 1) →
        ‖c ⟨m, by omega⟩‖ = 1 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ},
          IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
          phongSteinClusterRadius (c (Fin.last L)) z ≤ R_bound := by
  obtain ⟨R, hR, hbd⟩ :=
    exists_phongSteinClusterRadius_bound_fine_aux hL hk hk0 L zero_lt_one le_rfl
  refine ⟨R, hR, fun {m} hm1 hmL hkm {c} hc0 hcL hc_le1 hcm1 {z} hz hanti ↦
    hbd hm1 hmL (Nat.sub_le L m) hkm hc0 hcL
      (fun j hj ↦ norm_rpow_le_one_of_norm_le_one (hc_le1 j hj))
      (by rw [hcm1, Real.one_rpow]) hz hanti⟩

end ClusterRadiusFine

/-! ### 2. Exponent-Shift Lemma (`1 / k_j` to `1 / (k_j + 1)`) -/

section ExponentShift

/-- **Exponent-shift lemma**: if `1 ≤ ‖c m‖` and `‖c j‖ ^ (1 / k j) ≤ ‖c m‖ ^ (1 / k m)` for all
`1 ≤ j ≤ L`, then some index `m'` with `m ≤ m' ≤ L` maximizes `‖c j‖ ^ (1 / (k j + 1))`. -/
theorem exists_argmax_shifted_of_ge_one {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {m : ℕ} (hm1 : 1 ≤ m) (hmL : m ≤ L)
    {c : Fin (L + 1) → ℂ} (hcm1 : 1 ≤ ‖c ⟨m, by omega⟩‖)
    (hmax : ∀ j : Fin (L + 1), 1 ≤ j.1 →
      ‖c j‖ ^ ((1 : ℝ) / (k j : ℝ)) ≤
        ‖c ⟨m, by omega⟩‖ ^ ((1 : ℝ) / (k ⟨m, by omega⟩ : ℝ))) :
    ∃ m' : Fin (L + 1), m ≤ m'.1 ∧
      ∀ j : Fin (L + 1), 1 ≤ j.1 →
        ‖c j‖ ^ ((1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) ≤
          ‖c m'‖ ^ ((1 : ℝ) / ((k m' + 1 : ℕ) : ℝ)) := by
  obtain ⟨j₀, -, hj₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L))
    (fun j : Fin L ↦ ‖c j.succ‖ ^ ((1 : ℝ) / ((k j.succ + 1 : ℕ) : ℝ)))
    ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hj₀_all : ∀ j : Fin (L + 1), 1 ≤ j.1 →
      ‖c j‖ ^ ((1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) ≤
        ‖c j₀.succ‖ ^ ((1 : ℝ) / ((k j₀.succ + 1 : ℕ) : ℝ)) := fun j hj1 ↦ by
    have hj_eq : j = (⟨j.1 - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp; omega)
    rw [hj_eq]; exact hj₀_max _ (Finset.mem_univ _)
  by_cases hm_le : m ≤ j₀.succ.1
  · exact ⟨j₀.succ, hm_le, hj₀_all⟩
  · let mFin : Fin (L + 1) := ⟨m, by omega⟩
    have hkm_pos : (0 : ℝ) < (k mFin : ℝ) := Nat.cast_pos.mpr (k_idx_pos hk hm1)
    have hkj₀_pos : (0 : ℝ) < (k j₀.succ : ℝ) :=
      Nat.cast_pos.mpr (k_idx_pos hk (Nat.succ_le_succ (Nat.zero_le _)))
    set A : ℝ := ‖c mFin‖ ^ ((1 : ℝ) / (k mFin : ℝ))
    have hA1 : 1 ≤ A := Real.one_le_rpow hcm1 (by positivity)
    have hcm_eq : ‖c mFin‖ = A ^ (k mFin : ℝ) := by
      dsimp only [A]
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hkm_pos.ne', Real.rpow_one]
    have hcj₀_le : ‖c j₀.succ‖ ≤ A ^ (k j₀.succ : ℝ) := by
      have h1 := hmax j₀.succ (Nat.succ_le_succ (Nat.zero_le _))
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 hkj₀_pos.le
      rwa [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hkj₀_pos.ne', Real.rpow_one] at h2
    have hk_le : (k j₀.succ : ℝ) ≤ (k mFin : ℝ) :=
      Nat.cast_le.mpr (hk.monotone (Fin.le_def.mpr (Nat.le_of_not_ge hm_le)))
    have hexp_le : (k j₀.succ : ℝ) / ((k j₀.succ + 1 : ℕ) : ℝ) ≤
        (k mFin : ℝ) / ((k mFin + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    have hj₀_le_m : ‖c j₀.succ‖ ^ ((1 : ℝ) / ((k j₀.succ + 1 : ℕ) : ℝ)) ≤
        ‖c mFin‖ ^ ((1 : ℝ) / ((k mFin + 1 : ℕ) : ℝ)) :=
      calc ‖c j₀.succ‖ ^ ((1 : ℝ) / ((k j₀.succ + 1 : ℕ) : ℝ))
          ≤ (A ^ (k j₀.succ : ℝ)) ^ ((1 : ℝ) / ((k j₀.succ + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (norm_nonneg _) hcj₀_le (by positivity)
        _ = A ^ ((k j₀.succ : ℝ) / ((k j₀.succ + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul (zero_le_one.trans hA1), mul_one_div]
        _ ≤ A ^ ((k mFin : ℝ) / ((k mFin + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hA1 hexp_le
        _ = (A ^ (k mFin : ℝ)) ^ ((1 : ℝ) / ((k mFin + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul (zero_le_one.trans hA1), mul_one_div]
        _ = ‖c mFin‖ ^ ((1 : ℝ) / ((k mFin + 1 : ℕ) : ℝ)) := by rw [← hcm_eq]
    exact ⟨mFin, le_rfl, fun j hj1 ↦ (hj₀_all j hj1).trans hj₀_le_m⟩

end ExponentShift

/-! ### 3. Refined Real Oscillatory Integral Estimates (`thm:oscIntEstFine`) -/

section RealOscIntEstFine

private lemma oscScaleComplex_eq_of_argmax {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : m ≤ L) {c : Fin (L + 1) → ℂ}
    (hmax : ∀ j : Fin (L + 1), 1 ≤ j.1 →
      ‖c j‖ ^ ((1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) ≤
        ‖c ⟨m, by omega⟩‖ ^ ((1 : ℝ) / ((k ⟨m, by omega⟩ + 1 : ℕ) : ℝ))) :
    oscScaleComplex hL k c = ‖c ⟨m, by omega⟩‖ ^ ((1 : ℝ) / ((k ⟨m, by omega⟩ + 1 : ℕ) : ℝ)) := by
  rw [oscScaleComplex_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun j _ ↦ hmax j.succ (Nat.succ_le_succ (Nat.zero_le _))
  · have hm_eq : (⟨m, by omega⟩ : Fin (L + 1)) = (⟨m - 1, by omega⟩ : Fin L).succ :=
      Fin.ext (by simp; omega)
    rw [hm_eq]
    exact Finset.le_sup' (f := fun j : Fin L ↦ ‖c j.succ‖ ^ ((1 : ℝ) / ((k j.succ + 1 : ℕ) : ℝ)))
      (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin L))

private lemma norm_rescaled_argmax_eq_one {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : m ≤ L) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0)
    (hmax : ∀ j : Fin (L + 1), 1 ≤ j.1 →
      ‖c j‖ ^ ((1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) ≤
        ‖c ⟨m, by omega⟩‖ ^ ((1 : ℝ) / ((k ⟨m, by omega⟩ + 1 : ℕ) : ℝ))) :
    ‖c ⟨m, by omega⟩ / ((oscScaleComplex hL k c : ℂ) ^ (k ⟨m, by omega⟩ + 1))‖ = 1 := by
  set σ := oscScaleComplex hL k c
  have hσ_pos : 0 < σ := oscScaleComplex_pos hL k hcL
  have hσ_eq : σ = ‖c ⟨m, by omega⟩‖ ^ ((1 : ℝ) / ((k ⟨m, by omega⟩ + 1 : ℕ) : ℝ)) :=
    oscScaleComplex_eq_of_argmax hL hm1 hmL hmax
  have hpow : σ ^ (k ⟨m, by omega⟩ + 1) = ‖c ⟨m, by omega⟩‖ := by
    rw [hσ_eq, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (Nat.succ_ne_zero _)]
  rw [norm_div, norm_pow, Complex.norm_of_nonneg hσ_pos.le, hpow,
    div_self (hpow ▸ (pow_pos hσ_pos _).ne')]

/-- **Theorem `thm:oscIntEstFine` (`main.tex:157--161`, sharp scale-invariant form)**:
for `0 = k 0 < k 1 < ... < k L`, there exists `C > 0` depending only on `k` such that whenever
`1 ≤ m ≤ L` satisfies `L - m + 1 ≤ k m` and `|c m| ^ (1 / (k m + 1))` maximizes
`|c j| ^ (1 / (k j + 1))` over `1 ≤ j ≤ L`, both the finite-interval and improper oscillatory
integrals satisfy `≤ C * |c j| ^ (-1 / (k j + 1))` for every `1 ≤ j ≤ L` with `c j ≠ 0`. -/
theorem oscIntEstFine {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (hmL : m ≤ L), L - m + 1 ≤ k ⟨m, by omega⟩ →
      ∀ {c : Fin (L + 1) → ℝ}, c (Fin.last L) ≠ 0 →
        (∀ j : Fin (L + 1), 1 ≤ j.1 →
          |c j| ^ ((1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) ≤
            |c ⟨m, by omega⟩| ^ ((1 : ℝ) / ((k ⟨m, by omega⟩ + 1 : ℕ) : ℝ))) →
        (∀ a b : ℝ, ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
          ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ ≤
            C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) ∧
        (∃ I : ℂ,
          Filter.Tendsto
            (fun p : ℝ × ℝ ↦
              ∫ t in p.1..p.2,
                Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ)))
            (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
          ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
            ‖I‖ ≤ C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) := by
  have hkL : 1 ≤ k (Fin.last L) := k_idx_pos hk (by simpa using hL)
  obtain ⟨R, hR_pos, hR⟩ := exists_phongSteinClusterRadius_bound_fine hL hk hk0
  set C : ℝ := phongSteinClusterConst (k (Fin.last L)) * R
  have hC_pos : 0 < C := mul_pos (phongSteinClusterConst_pos hkL) hR_pos
  refine ⟨C, hC_pos, fun {m} hm1 hmL hkm {c} hcL hmax ↦ ?_⟩
  have hfin : ∀ a b : ℝ, ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
      ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ ≤
        C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := fun a b j hj1 hcj ↦ by
    refine norm_intervalIntegral_exp_I_sparsePhaseReal_le_of_ne_zero k c a b _ fun c' hc'0 hce ↦ ?_
    have hc'L : c' (Fin.last L) ≠ 0 := by have := hce (Fin.last L) (by simpa using hL); rwa [this]
    have hc'j : c' j = c j := hce j hj1
    set σ := oscScaleReal hL k c'
    have hσ_pos : 0 < σ := oscScaleReal_pos hL k hc'L
    let c'' : Fin (L + 1) → ℝ := fun i ↦ c' i / σ ^ (k i + 1)
    have hc''0 : (c'' 0 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero hc'0 (pow_ne_zero _ hσ_pos.ne'))
    have hc''L : c'' (Fin.last L) ≠ 0 := div_ne_zero hc'L (pow_ne_zero _ hσ_pos.ne')
    obtain ⟨z, hzC, hanti⟩ := exists_sorted_isRootEnumeration_sparsePoly hk
      (c := fun i ↦ (c'' i : ℂ)) (Complex.ofReal_ne_zero.mpr hc''L)
    have hste := stePho_interval hL hk hc''L
      ((isRootEnumeration_sparsePolyReal_iff k c'' z).mpr hzC) (σ * a) (σ * b)
    have hσeq : σ = oscScaleComplex hL k (fun i ↦ (c' i : ℂ)) :=
      oscScaleReal_eq_oscScaleComplex hL k c'
    have hmaxC : ∀ i : Fin (L + 1), 1 ≤ i.1 →
        ‖(c' i : ℂ)‖ ^ ((1 : ℝ) / ((k i + 1 : ℕ) : ℝ)) ≤
          ‖(c' ⟨m, by omega⟩ : ℂ)‖ ^ ((1 : ℝ) / ((k ⟨m, by omega⟩ + 1 : ℕ) : ℝ)) :=
      fun i hi1 ↦ by
        simp only [Complex.norm_real, Real.norm_eq_abs, hce i hi1, hce ⟨m, by omega⟩ hm1]
        exact hmax i hi1
    have hfun : ∀ i : Fin (L + 1), (c'' i : ℂ) =
        (c' i : ℂ) / ((oscScaleComplex hL k (fun r ↦ (c' r : ℂ)) : ℂ) ^ (k i + 1)) :=
      fun i ↦ by dsimp only [c'']; rw [hσeq]; push_cast; rfl
    have hc''_le1 : ∀ i : Fin (L + 1), 1 ≤ i.1 → ‖(c'' i : ℂ)‖ ≤ 1 := fun i hi1 ↦ by
      rw [hfun i]
      have hi_eq : i = (⟨i.1 - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp; omega)
      rw [hi_eq]
      exact norm_rescaled_le_one hL k (c := fun r ↦ (c' r : ℂ))
        (Complex.ofReal_ne_zero.mpr hc'L) _
    have hc''_m1 : ‖(c'' ⟨m, by omega⟩ : ℂ)‖ = 1 := by
      rw [hfun ⟨m, by omega⟩]
      exact norm_rescaled_argmax_eq_one hL hm1 hmL (c := fun r ↦ (c' r : ℂ))
        (Complex.ofReal_ne_zero.mpr hc'L) hmaxC
    have hrad : phongSteinClusterRadius (c'' (Fin.last L) : ℂ) z ≤ R :=
      hR hm1 hmL hkm hc''0 (Complex.ofReal_ne_zero.mpr hc''L) hc''_le1 hc''_m1 hzC hanti
    rw [norm_intervalIntegral_exp_I_sparsePhaseReal_rescale k c' hσ_pos a b]
    calc σ⁻¹ * ‖∫ s in (σ * a)..(σ * b),
            Complex.exp (Complex.I * (((sparsePhaseReal k c'').eval s : ℝ) : ℂ))‖
        ≤ σ⁻¹ * C := mul_le_mul_of_nonneg_left
            (hste.trans (mul_le_mul_of_nonneg_left hrad (phongSteinClusterConst_nonneg _)))
            (inv_pos.mpr hσ_pos).le
      _ = C * σ⁻¹ := mul_comm _ _
      _ ≤ C * |c' j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (inv_oscScaleReal_le hL k hj1 (hc'j.symm ▸ hcj)) hC_pos.le
      _ = C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := by rw [hc'j]
  refine ⟨hfin, ?_⟩
  obtain ⟨z, hzC, _⟩ := exists_sorted_isRootEnumeration_sparsePoly hk
    (c := fun i ↦ (c i : ℂ)) (Complex.ofReal_ne_zero.mpr hcL)
  obtain ⟨I, hI, _⟩ := stePho_improper hL hk hcL
    ((isRootEnumeration_sparsePolyReal_iff k c z).mpr hzC)
  exact ⟨I, hI, fun j hj1 hcj ↦ le_of_tendsto hI.norm
    (Filter.Eventually.of_forall fun p ↦ hfin p.1 p.2 j hj1 hcj)⟩

/-- **Theorem `thm:oscIntEstFine` (`main.tex:157--161`, literal `1 / k_j` hypothesis for
`1 ≤ |c m|`)**: whenever `1 ≤ |c m|` and `|c m| ^ (1 / k m)` maximizes `|c j| ^ (1 / k j)` over
`1 ≤ j ≤ L` with `L - m + 1 ≤ k m`, the uniform finite-interval and improper oscillatory integral
bounds hold. (The complementary `< 1` regime is refuted by `erratum_oscIntEstFine_unrescaled`.) -/
theorem oscIntEstFine_of_ge_one {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (hmL : m ≤ L), L - m + 1 ≤ k ⟨m, by omega⟩ →
      ∀ {c : Fin (L + 1) → ℝ}, c (Fin.last L) ≠ 0 →
        1 ≤ |c ⟨m, by omega⟩| →
        (∀ j : Fin (L + 1), 1 ≤ j.1 →
          |c j| ^ ((1 : ℝ) / (k j : ℝ)) ≤
            |c ⟨m, by omega⟩| ^ ((1 : ℝ) / (k ⟨m, by omega⟩ : ℝ))) →
        (∀ a b : ℝ, ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
          ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ ≤
            C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) ∧
        (∃ I : ℂ,
          Filter.Tendsto
            (fun p : ℝ × ℝ ↦
              ∫ t in p.1..p.2,
                Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ)))
            (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
          ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
            ‖I‖ ≤ C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) := by
  obtain ⟨C, hC_pos, hfine⟩ := oscIntEstFine hL hk hk0
  refine ⟨C, hC_pos, fun {m} hm1 hmL hkm {c} hcL hcm1 hmax ↦ ?_⟩
  obtain ⟨m', hm_le, hmax'⟩ := exists_argmax_shifted_of_ge_one hL hk hm1 hmL
    (c := fun i ↦ (c i : ℂ)) (by simpa [Complex.norm_real] using hcm1)
    (fun j hj1 ↦ by simpa [Complex.norm_real] using hmax j hj1)
  have hm'1 : 1 ≤ m'.1 := by omega
  have hm'L : m'.1 ≤ L := by omega
  have hkm' : L - m'.1 + 1 ≤ k ⟨m'.1, by omega⟩ := by
    have hmono : k ⟨m, by omega⟩ ≤ k ⟨m'.1, by omega⟩ :=
      hk.monotone (Fin.mk_le_mk.mpr hm_le)
    omega
  exact hfine hm'1 hm'L hkm' hcL fun j hj1 ↦ by
    simpa [Complex.norm_real] using hmax' j hj1

end RealOscIntEstFine

/-! ### 4. Refined Complex Oscillatory Integral Estimates (`eq:compOscIntBound`) -/

section ComplexOscIntEstFine

/-- **Complex oscillatory integral estimate (, `main.tex:165--172`,
scale-invariant form uniform in `φ`)**: for `0 = k 0 < k 1 < ... < k L`, there exists `C > 0`
depending only on `k` such that whenever `1 ≤ m ≤ L` satisfies `L - m + 1 ≤ k m` and
`‖c m‖ ^ (1 / (k m + 1))` maximizes `‖c j‖ ^ (1 / (k j + 1))` over `1 ≤ j ≤ L`, for every
`φ ∈ C_c^2(ℂ; ℂ)` and `1 ≤ j ≤ L` with `c j ≠ 0`,
`‖∫_ℂ exp(i (Re Φ + Im Φ)) φ‖ ≤ C * complexBumpNorm φ * ‖c j‖ ^ (-2 / (k j + 1))`. -/
theorem compOscIntEstFine {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (hmL : m ≤ L), L - m + 1 ≤ k ⟨m, by omega⟩ →
      ∀ {c : Fin (L + 1) → ℂ}, c (Fin.last L) ≠ 0 →
        (∀ j : Fin (L + 1), 1 ≤ j.1 →
          ‖c j‖ ^ ((1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) ≤
            ‖c ⟨m, by omega⟩‖ ^ ((1 : ℝ) / ((k ⟨m, by omega⟩ + 1 : ℕ) : ℝ))) →
        ∀ {φ : ℂ → ℂ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
          ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
            ‖∫ w : ℂ,
                Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c) w : ℂ)) *
                  φ w‖ ≤
              C * complexBumpNorm φ * ‖c j‖ ^ (-(2 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := by
  have hkL : 1 ≤ k (Fin.last L) := k_idx_pos hk (by simpa using hL)
  obtain ⟨R, hR_pos, hR⟩ := exists_phongSteinClusterRadius_bound_fine hL hk hk0
  set C : ℝ := phongSteinComplexClusterConst (k (Fin.last L)) * R ^ 2
  have hC_pos : 0 < C := mul_pos (phongSteinComplexClusterConst_pos hkL) (pow_pos hR_pos 2)
  refine ⟨C, hC_pos, fun {m} hm1 hmL hkm {c} hcL hmax {φ} hφ hsupp j hj1 hcj ↦ ?_⟩
  refine norm_integral_exp_I_complexOscPhase_le_of_ne_zero k c hφ hsupp _ fun c' hc'0 hce ↦ ?_
  have hc'L : c' (Fin.last L) ≠ 0 := by have := hce (Fin.last L) (by simpa using hL); rwa [this]
  have hc'j : c' j = c j := hce j hj1
  set σ := oscScaleComplex hL k c'
  have hσ_pos : 0 < σ := oscScaleComplex_pos hL k hc'L
  let c'' : Fin (L + 1) → ℂ := fun i ↦ c' i / ((σ : ℂ) ^ (k i + 1))
  have hc''0 : c'' 0 ≠ 0 :=
    div_ne_zero hc'0 (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'))
  have hc''L : c'' (Fin.last L) ≠ 0 :=
    div_ne_zero hc'L (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'))
  obtain ⟨z, hz, hanti⟩ := exists_sorted_isRootEnumeration_sparsePoly hk hc''L
  have hclust := norm_integral_exp_I_complexOscPhase_complex_polynomial_le_cluster hkL
    (natDegree_derivative_sparsePhaseComplex hk hc''L) (by rwa [derivative_sparsePhaseComplex])
    (contDiff_comp_smul_inv hφ σ) (hasCompactSupport_comp_smul_inv hsupp hσ_pos)
  rw [leadingCoeff_derivative_sparsePhaseComplex hk hc''L,
    complexBumpNorm_comp_smul_inv φ hσ_pos] at hclust
  have hmax' : ∀ i : Fin (L + 1), 1 ≤ i.1 →
      ‖c' i‖ ^ ((1 : ℝ) / ((k i + 1 : ℕ) : ℝ)) ≤
        ‖c' ⟨m, by omega⟩‖ ^ ((1 : ℝ) / ((k ⟨m, by omega⟩ + 1 : ℕ) : ℝ)) := fun i hi1 ↦ by
    rw [hce i hi1, hce ⟨m, by omega⟩ hm1]; exact hmax i hi1
  have hc''_le1 : ∀ i : Fin (L + 1), 1 ≤ i.1 → ‖c'' i‖ ≤ 1 := fun i hi1 ↦ by
    have hi_eq : i = (⟨i.1 - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp; omega)
    rw [hi_eq]; exact norm_rescaled_le_one hL k hc'L _
  have hc''_m1 : ‖c'' ⟨m, by omega⟩‖ = 1 :=
    norm_rescaled_argmax_eq_one hL hm1 hmL hc'L hmax'
  have hrad : phongSteinClusterRadius (c'' (Fin.last L)) z ≤ R :=
    hR hm1 hmL hkm hc''0 hc''L hc''_le1 hc''_m1 hz hanti
  have hscaled :
      ‖∫ w : ℂ, Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c'') w : ℂ)) *
          φ (σ⁻¹ • w)‖ ≤ C * complexBumpNorm φ :=
    hclust.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (phongSteinClusterRadius_nonneg _ _) hrad 2)
      (phongSteinComplexClusterConst_nonneg _)) (complexBumpNorm_nonneg φ))
  rw [norm_integral_exp_I_complexOscPhase_sparsePhaseComplex_rescale k c' hσ_pos φ]
  calc (σ ^ 2)⁻¹ *
        ‖∫ w : ℂ, Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c'') w : ℂ)) *
            φ (σ⁻¹ • w)‖
      ≤ (σ ^ 2)⁻¹ * (C * complexBumpNorm φ) := mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = C * complexBumpNorm φ * (σ ^ 2)⁻¹ := by ring
    _ ≤ C * complexBumpNorm φ * ‖c' j‖ ^ (-(2 : ℝ) / ((k j + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_sq_oscScaleComplex_le hL k hj1 (hc'j.symm ▸ hcj))
          (mul_nonneg hC_pos.le (complexBumpNorm_nonneg φ))
    _ = C * complexBumpNorm φ * ‖c j‖ ^ (-(2 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := by rw [hc'j]

/-- **Literal complex oscillatory integral estimate (,
`main.tex:165--172`)**: for fixed `φ ∈ C_c^2(ℂ; ℂ)`, there exists `C_φ > 0` depending only on `k`
and `φ` such that for all `1 ≤ m ≤ L` with `L - m + 1 ≤ k m` and all `c : Fin (L + 1) → ℂ` with
`c (Fin.last L) ≠ 0` and `∀ j ≥ 1, ‖c j‖ ^ (1 / k j) ≤ ‖c m‖ ^ (1 / k m)`,
`‖∫_ℂ exp(i (Re Φ + Im Φ)) φ‖ ≤ C_φ * ‖c j‖ ^ (-2 / (k j + 1))` for all `1 ≤ j ≤ L` with
`c j ≠ 0`. -/
theorem compOscIntEstFine_literal {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0)
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    ∃ C_φ > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (hmL : m ≤ L), L - m + 1 ≤ k ⟨m, by omega⟩ →
      ∀ {c : Fin (L + 1) → ℂ}, c (Fin.last L) ≠ 0 →
        (∀ j : Fin (L + 1), 1 ≤ j.1 →
          ‖c j‖ ^ ((1 : ℝ) / (k j : ℝ)) ≤
            ‖c ⟨m, by omega⟩‖ ^ ((1 : ℝ) / (k ⟨m, by omega⟩ : ℝ))) →
        ∀ j : Fin (L + 1), 1 ≤ j.1 → c j ≠ 0 →
          ‖∫ w : ℂ,
              Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c) w : ℂ)) *
                φ w‖ ≤
            C_φ * ‖c j‖ ^ (-(2 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hfine⟩ := compOscIntEstFine hL hk hk0
  set C_φ : ℝ := max 1 (max (C₀ * complexBumpNorm φ) (∫ w : ℂ, ‖φ w‖))
  have hC_pos : 0 < C_φ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C_φ, hC_pos, fun {m} hm1 hmL hkm {c} hcL hmax j hj1 hcj ↦ ?_⟩
  by_cases hcm : ‖c ⟨m, by omega⟩‖ ≤ 1
  · have hcj_le1 : ‖c j‖ ≤ 1 := norm_le_one_of_norm_rpow_le_one hk hj1
      ((hmax j hj1).trans (norm_rpow_le_one_of_norm_le_one hcm))
    have hrpow_ge1 : 1 ≤ ‖c j‖ ^ (-(2 : ℝ) / ((k j + 1 : ℕ) : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hcj) hcj_le1
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    have htri :
        ‖∫ w : ℂ,
            Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c) w : ℂ)) * φ w‖ ≤
          ∫ w : ℂ, ‖φ w‖ :=
      (MeasureTheory.norm_integral_le_integral_norm _).trans_eq <|
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
          dsimp only
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
    calc ‖∫ w : ℂ,
            Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c) w : ℂ)) * φ w‖
        ≤ ∫ w : ℂ, ‖φ w‖ := htri
      _ ≤ C_φ := (le_max_right _ _).trans (le_max_right _ _)
      _ = C_φ * 1 := (mul_one C_φ).symm
      _ ≤ C_φ * ‖c j‖ ^ (-(2 : ℝ) / ((k j + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_ge1 hC_pos.le
  · push Not at hcm
    obtain ⟨m', hm_le, hmax'⟩ := exists_argmax_shifted_of_ge_one hL hk hm1 hmL hcm.le hmax
    have hm'1 : 1 ≤ m'.1 := by omega
    have hm'L : m'.1 ≤ L := by omega
    have hkm' : L - m'.1 + 1 ≤ k ⟨m'.1, by omega⟩ := by
      have hmono : k ⟨m, by omega⟩ ≤ k ⟨m'.1, by omega⟩ :=
        hk.monotone (Fin.mk_le_mk.mpr hm_le)
      omega
    exact (hfine hm'1 hm'L hkm' hcL hmax' hφ hsupp j hj1 hcj).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (norm_nonneg _) _))

end ComplexOscIntEstFine

/-! ### 5. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `oscIntEstFine` (and
`oscIntEstFine_of_ge_one`) in the genuine refined regime `k_1 = 1 < L = 2` (`k = ![0, 1, 3]`,
`m = 2`, `c = ![1, 1, 2]`). -/
theorem oscIntEstFine_witness :
    let k : Fin 3 → ℕ := ![0, 1, 3]
    let c : Fin 3 → ℝ := ![1, 1, 2]
    ∃ C > 0, StrictMono k ∧ k 0 = 0 ∧ k ⟨1, by decide⟩ < 2 ∧
      2 - 2 + 1 ≤ k ⟨2, by decide⟩ ∧ c (Fin.last 2) ≠ 0 ∧ 1 ≤ |c ⟨2, by decide⟩| ∧
      (∀ j : Fin 3, 1 ≤ j.1 →
        |c j| ^ ((1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) ≤
          |c ⟨2, by decide⟩| ^ ((1 : ℝ) / ((k ⟨2, by decide⟩ + 1 : ℕ) : ℝ))) ∧
      (∀ a b : ℝ, ∀ j : Fin 3, 1 ≤ j.1 → c j ≠ 0 →
        ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ ≤
          C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) ∧
      (∃ I : ℂ,
        Filter.Tendsto
          (fun p : ℝ × ℝ ↦
            ∫ t in p.1..p.2,
              Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ)))
          (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
        ∀ j : Fin 3, 1 ≤ j.1 → c j ≠ 0 →
          ‖I‖ ≤ C * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) := by
  intro k c
  have hk : StrictMono k := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [k]
  have hcL : c (Fin.last 2) ≠ 0 := by norm_num [c, Fin.last]
  have hmax : ∀ j : Fin 3, 1 ≤ j.1 →
      |c j| ^ ((1 : ℝ) / ((k j + 1 : ℕ) : ℝ)) ≤
        |c ⟨2, by decide⟩| ^ ((1 : ℝ) / ((k ⟨2, by decide⟩ + 1 : ℕ) : ℝ)) := fun j hj1 ↦ by
    fin_cases j
    · simp at hj1
    · change |(1 : ℝ)| ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) ≤
        |(2 : ℝ)| ^ ((1 : ℝ) / ((3 + 1 : ℕ) : ℝ))
      rw [abs_one, Real.one_rpow, abs_of_pos (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by positivity)
    · exact le_rfl
  obtain ⟨C, hC_pos, hfine⟩ := oscIntEstFine (by decide : 1 ≤ 2) hk rfl
  obtain ⟨hfin, himp⟩ := hfine (by decide : 1 ≤ 2) le_rfl (by decide) hcL hmax
  exact ⟨C, hC_pos, hk, rfl, by decide, by decide, hcL, by norm_num [c], hmax, hfin, himp⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `compOscIntEstFine_literal` in the
genuine refined regime `k_1 = 1 < L = 2` (`k = ![0, 1, 3]`, `m = 2`, `c = ![1, 1, 2]`), with a
nontrivial smooth compactly supported test function `φ ∈ C_c^2(ℂ; ℂ)` satisfying
`0 < complexBumpNorm φ`. -/
theorem compOscIntEstFine_literal_witness :
    let k : Fin 3 → ℕ := ![0, 1, 3]
    let c : Fin 3 → ℂ := ![1, 1, 2]
    let φ : ℂ → ℂ := fun w ↦ 1 - complexClusterCutoff (![0]) 1 w
    ∃ C_φ > 0, StrictMono k ∧ k 0 = 0 ∧ 2 - 2 + 1 ≤ k ⟨2, by decide⟩ ∧
      ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ 0 < complexBumpNorm φ ∧
      c (Fin.last 2) ≠ 0 ∧
      (∀ j : Fin 3, 1 ≤ j.1 →
        ‖c j‖ ^ ((1 : ℝ) / (k j : ℝ)) ≤
          ‖c ⟨2, by decide⟩‖ ^ ((1 : ℝ) / (k ⟨2, by decide⟩ : ℝ))) ∧
      ∀ j : Fin 3, 1 ≤ j.1 → c j ≠ 0 →
        ‖∫ w : ℂ,
            Complex.exp (Complex.I * (complexOscPhase (sparsePhaseComplex k c) w : ℂ)) * φ w‖ ≤
          C_φ * ‖c j‖ ^ (-(2 : ℝ) / ((k j + 1 : ℕ) : ℝ)) := by
  intro k c φ
  have hk : StrictMono k := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [k]
  obtain ⟨hφ, hsupp, hnorm_pos, _⟩ := complexBumpNorm_smul_scaling_witness
  have hcL : c (Fin.last 2) ≠ 0 := by norm_num [c, Fin.last]
  have hmax : ∀ j : Fin 3, 1 ≤ j.1 →
      ‖c j‖ ^ ((1 : ℝ) / (k j : ℝ)) ≤
        ‖c ⟨2, by decide⟩‖ ^ ((1 : ℝ) / (k ⟨2, by decide⟩ : ℝ)) := fun j hj1 ↦ by
    fin_cases j
    · simp at hj1
    · change ‖(1 : ℂ)‖ ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) ≤ ‖(2 : ℂ)‖ ^ ((1 : ℝ) / ((3 : ℕ) : ℝ))
      rw [norm_one, Real.one_rpow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact Real.one_le_rpow (by norm_num) (by positivity)
    · exact le_rfl
  obtain ⟨C_φ, hC_pos, hlit⟩ := compOscIntEstFine_literal (by decide : 1 ≤ 2) hk rfl hφ hsupp
  exact ⟨C_φ, hC_pos, hk, rfl, by decide, hφ, hsupp, hnorm_pos, hcL, hmax,
    hlit (by decide : 1 ≤ 2) le_rfl (by decide) hcL hmax⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `oscIntEst_large_x` (`L = 2`,
`k = ![0, 2, 4]`, `c₀ = 1 / 2`, `ε = 1 / 2`, `c = ![M, 0, 1]`). -/
theorem oscIntEst_large_x_witness :
    let k : Fin 3 → ℕ := ![0, 2, 4]
    ∃ M > 0, ∃ c : Fin 3 → ℝ,
      StrictMono k ∧ k 0 = 0 ∧ 2 ≤ k (Fin.last 2) ∧ c (Fin.last 2) ≠ 0 ∧
      (1 / 2 : ℝ) * oscScaleReal (by decide : 1 ≤ 2) k c ≤
        |c (Fin.last 2)| ^ ((1 : ℝ) / ((k (Fin.last 2) + 1 : ℕ) : ℝ)) ∧
      M * oscScaleReal (by decide : 1 ≤ 2) k c ≤ |c 0| ∧
      (∀ a b : ℝ, ∀ j : Fin 3, 1 ≤ j.1 → c j ≠ 0 →
        ‖∫ t in a..b, Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ))‖ ≤
          (1 / 2 : ℝ) * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) ∧
      (∃ I : ℂ,
        Filter.Tendsto
          (fun p : ℝ × ℝ ↦
            ∫ t in p.1..p.2,
              Complex.exp (Complex.I * (((sparsePhaseReal k c).eval t : ℝ) : ℂ)))
          (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
        ∀ j : Fin 3, 1 ≤ j.1 → c j ≠ 0 →
          ‖I‖ ≤ (1 / 2 : ℝ) * |c j| ^ (-(1 : ℝ) / ((k j + 1 : ℕ) : ℝ))) := by
  intro k
  have hk : StrictMono k := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [k]
  obtain ⟨M, hM_pos, hlarge⟩ := oscIntEst_large_x (by decide : 1 ≤ 2) hk rfl (by decide)
    (c₀ := 1 / 2) (ε := 1 / 2) (by norm_num) (by norm_num)
  let c : Fin 3 → ℝ := ![M, 0, 1]
  have hcL : c (Fin.last 2) ≠ 0 := by norm_num [c, Fin.last]
  have hscale : oscScaleReal (by decide : 1 ≤ 2) k c = 1 := by
    rw [oscScaleReal_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j
      · change |(0 : ℝ)| ^ ((1 : ℝ) / ((2 + 1 : ℕ) : ℝ)) ≤ 1
        rw [abs_zero, Real.zero_rpow (by positivity)]; norm_num
      · change |(1 : ℝ)| ^ ((1 : ℝ) / ((4 + 1 : ℕ) : ℝ)) ≤ 1
        rw [abs_one, Real.one_rpow]
    · refine le_trans ?_ (Finset.le_sup' (f := fun j : Fin 2 ↦
        |c j.succ| ^ ((1 : ℝ) / ((k j.succ + 1 : ℕ) : ℝ))) (Finset.mem_univ (1 : Fin 2)))
      change (1 : ℝ) ≤ |(1 : ℝ)| ^ ((1 : ℝ) / ((4 + 1 : ℕ) : ℝ))
      rw [abs_one, Real.one_rpow]
  have hdom : (1 / 2 : ℝ) * oscScaleReal (by decide : 1 ≤ 2) k c ≤
      |c (Fin.last 2)| ^ ((1 : ℝ) / ((k (Fin.last 2) + 1 : ℕ) : ℝ)) := by
    rw [hscale]; change (1 / 2 : ℝ) * 1 ≤ |(1 : ℝ)| ^ ((1 : ℝ) / ((4 + 1 : ℕ) : ℝ))
    rw [abs_one, Real.one_rpow]; norm_num
  have hbig : M * oscScaleReal (by decide : 1 ≤ 2) k c ≤ |c 0| := by
    rw [hscale, mul_one]; change M ≤ |M|; exact le_abs_self M
  obtain ⟨hfin, himp⟩ := hlarge hcL hdom hbig
  exact ⟨M, hM_pos, c, hk, rfl, by decide, hcL, hdom, hbig, hfin, himp⟩

end NonVacuityWitnesses

end Papers.arxiv_2204_05046

end
