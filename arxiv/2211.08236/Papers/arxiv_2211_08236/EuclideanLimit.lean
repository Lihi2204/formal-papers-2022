module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Curtright, H Alshal, "Newtonian Gravity
   on an N-Sphere", arXiv:2211.08236 (v1), https://arxiv.org/abs/2211.08236. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08236.ShellTheorem

/-!
# Vanishing Force at Faraday Points and Euclidean Space Shell Theorem Limit

Formalizes the vanishing of the shell force at the antipodal Faraday points (`θ → 0⁺` and
`θ → π⁻`), nonvanishing elsewhere on `(0, ϑ) ∪ (ϑ, π)` for `Q ≠ 0`, and the $R \to \infty$
Euclidean space $\mathbb{E}_N$ shell theorem limit from Curtright and Alshal,
*Newtonian Gravity on an N-Sphere* (`arXiv:2211.08236v1`, Section "The Shell Theorem",
lines 234–237 and 265–277).

## Main declarations

* `tendsto_nsphereShellForce_zero`, `tendsto_nsphereShellForce_pi`: vanishing of the radial
  shell force `nsphereShellForce θ ϑ Q N` as the test particle approaches the north (`θ → 0⁺`)
  or south (`θ → π⁻`) Faraday point.
* `nsphereShellForce_ne_zero_of_mem_Ioo`: strict nonvanishing of `nsphereShellForce θ ϑ Q N` on
  `(0, ϑ) ∪ (ϑ, π)` whenever `Q ≠ 0`.
* `euclideanLimitForce_eq_of_lt`, `euclideanLimitForce_eq_of_gt`: exact finite-$R$ shell force
  identities in terms of $r = R \sin\theta$ and $r_0 = R \sin\vartheta$.
* `tendsto_euclidean_shell_force_interior`, `tendsto_euclidean_shell_force_exterior`:
  Euclidean space $\mathbb{E}_N$ shell theorem obtained as $R \to \infty$ with fixed shell
  radius $r_0$ and test-particle radius $r$ (zero interior force for $0 < r < r_0$, and
  inverse-$(N - 1)$-power point-charge force $Q / (A_{N-1} r^{N-1})$ for $0 < r_0 < r$).

## Source correspondence

* `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`):
  - Vanishing force at Faraday points (lines 234–237): `tendsto_nsphereShellForce_zero`,
    `tendsto_nsphereShellForce_pi`, `nsphereShellForce_ne_zero_of_mem_Ioo`.
  - Euclidean space limit $R \to \infty$ (lines 265–277): `euclideanLimitForce_eq_of_lt`,
    `euclideanLimitForce_eq_of_gt`, `tendsto_euclidean_shell_force_interior`,
    `tendsto_euclidean_shell_force_exterior`.

## Formalization Notes

None for this section.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2211_08236

/-! ### Vanishing Force at Faraday Points and Nonvanishing Elsewhere -/

/-- The shell force `nsphereShellForce θ ϑ Q N` vanishes at the north Faraday point (`θ → 0⁺`)
for every `N ≥ 1` and `ϑ ∈ (0, π)` (lines 234–237). -/
theorem tendsto_nsphereShellForce_zero {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) (Q : ℝ) {N : ℕ}
    (hN : 1 ≤ N) :
    Tendsto (fun θ ↦ nsphereShellForce θ ϑ Q N) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := |Q| / Metric.unitSphereArea (N + 1)
  have hbound : ∀ᶠ θ in 𝓝[>] 0, ‖nsphereShellForce θ ϑ Q N‖ ≤ c * θ := by
    have hmin : 0 < min ϑ (Real.pi / 2) := lt_min hϑ.1 (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hmin] with θ hθ
    have hθ_lt_ϑ : θ < ϑ := lt_of_lt_of_le hθ.2 (min_le_left _ _)
    have hθ_lt_pi2 : θ < Real.pi / 2 := lt_of_lt_of_le hθ.2 (min_le_right _ _)
    have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, lt_trans hθ_lt_ϑ hϑ.2⟩
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ_pi
    have hsin_pow_pos : 0 < (Real.sin θ) ^ (N - 1) := pow_pos hsin_pos (N - 1)
    have hAN_pos : 0 < Metric.unitSphereArea (N + 1) := Metric.unitSphereArea_pos (by omega)
    have hint_le : ∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1) ≤ θ * (Real.sin θ) ^ (N - 1) := by
      have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) :=
        Real.continuous_sin.pow (N - 1)
      have hmono : ∀ φ ∈ Icc 0 θ, (Real.sin φ) ^ (N - 1) ≤ (Real.sin θ) ^ (N - 1) := by
        intro φ hφ
        refine pow_le_pow_left₀
          (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, hθ_pi.2])) ?_ _
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hφ.1, Real.pi_pos])
          hθ_lt_pi2.le hφ.2
      calc
        (∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1))
            ≤ ∫ _φ in (0 : ℝ)..θ, (Real.sin θ) ^ (N - 1) :=
          intervalIntegral.integral_mono_on hθ.1.le (hcont.intervalIntegrable 0 θ)
            (Continuous.intervalIntegrable continuous_const 0 θ) hmono
        _ = θ * (Real.sin θ) ^ (N - 1) := by simp
    have hint_nonneg : 0 ≤ ∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1) := by
      refine intervalIntegral.integral_nonneg hθ.1.le fun φ hφ ↦ ?_
      exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, hθ_pi.2])) _
    rw [nsphereShellForce_eq_integral_of_lt hθ_pi hθ_lt_ϑ Q hN, Real.norm_eq_abs, abs_mul,
      abs_neg, abs_div, abs_of_pos (mul_pos hAN_pos hsin_pow_pos), abs_of_nonneg hint_nonneg]
    calc
      (|Q| / (Metric.unitSphereArea (N + 1) * (Real.sin θ) ^ (N - 1))) *
          (∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1))
          ≤ (|Q| / (Metric.unitSphereArea (N + 1) * (Real.sin θ) ^ (N - 1))) *
              (θ * (Real.sin θ) ^ (N - 1)) := by gcongr
      _ = c * θ := by
          dsimp only [c]
          field_simp [hAN_pos.ne', hsin_pow_pos.ne']
  have hlim : Tendsto (fun θ : ℝ ↦ c * θ) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun θ : ℝ ↦ c * θ) (𝓝 0) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

/-- The shell force `nsphereShellForce θ ϑ Q N` vanishes at the south Faraday point (`θ → π⁻`)
for every `N ≥ 1` and `ϑ ∈ (0, π)` (lines 234–237). -/
theorem tendsto_nsphereShellForce_pi {ϑ : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi) (Q : ℝ) {N : ℕ}
    (hN : 1 ≤ N) :
    Tendsto (fun θ ↦ nsphereShellForce θ ϑ Q N) (𝓝[<] Real.pi) (𝓝 0) := by
  let c : ℝ := |Q| / Metric.unitSphereArea (N + 1)
  have hbound : ∀ᶠ θ in 𝓝[<] Real.pi, ‖nsphereShellForce θ ϑ Q N‖ ≤ c * (Real.pi - θ) := by
    have hmax : max ϑ (Real.pi / 2) < Real.pi := max_lt hϑ.2 (by linarith [Real.pi_pos])
    filter_upwards [Ioo_mem_nhdsLT hmax] with θ hθ
    have hϑ_lt_θ : ϑ < θ := lt_of_le_of_lt (le_max_left _ _) hθ.1
    have hpi2_lt_θ : Real.pi / 2 < θ := lt_of_le_of_lt (le_max_right _ _) hθ.1
    have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨lt_trans hϑ.1 hϑ_lt_θ, hθ.2⟩
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ_pi
    have hsin_pow_pos : 0 < (Real.sin θ) ^ (N - 1) := pow_pos hsin_pos (N - 1)
    have hAN_pos : 0 < Metric.unitSphereArea (N + 1) := Metric.unitSphereArea_pos (by omega)
    have hint_le : ∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1) ≤
        (Real.pi - θ) * (Real.sin θ) ^ (N - 1) := by
      have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) :=
        Real.continuous_sin.pow (N - 1)
      have hmono : ∀ φ ∈ Icc θ Real.pi, (Real.sin φ) ^ (N - 1) ≤ (Real.sin θ) ^ (N - 1) := by
        intro φ hφ
        refine pow_le_pow_left₀
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ_pi.1, hφ.1]) hφ.2) ?_ _
        rw [← Real.sin_pi_sub φ, ← Real.sin_pi_sub θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hφ.2])
          (by linarith) (by linarith [hφ.1])
      calc
        (∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1))
            ≤ ∫ _φ in θ..Real.pi, (Real.sin θ) ^ (N - 1) :=
          intervalIntegral.integral_mono_on hθ.2.le (hcont.intervalIntegrable θ Real.pi)
            (Continuous.intervalIntegrable continuous_const θ Real.pi) hmono
        _ = (Real.pi - θ) * (Real.sin θ) ^ (N - 1) := by simp
    have hint_nonneg : 0 ≤ ∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1) := by
      refine intervalIntegral.integral_nonneg hθ.2.le fun φ hφ ↦ ?_
      exact pow_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ_pi.1, hφ.1]) hφ.2) _
    rw [nsphereShellForce_eq_integral_of_gt hθ_pi hϑ_lt_θ Q hN, Real.norm_eq_abs, abs_mul,
      abs_div, abs_of_pos (mul_pos hAN_pos hsin_pow_pos), abs_of_nonneg hint_nonneg]
    calc
      (|Q| / (Metric.unitSphereArea (N + 1) * (Real.sin θ) ^ (N - 1))) *
          (∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1))
          ≤ (|Q| / (Metric.unitSphereArea (N + 1) * (Real.sin θ) ^ (N - 1))) *
              ((Real.pi - θ) * (Real.sin θ) ^ (N - 1)) := by gcongr
      _ = c * (Real.pi - θ) := by
          dsimp only [c]
          field_simp [hAN_pos.ne', hsin_pow_pos.ne']
  have hlim : Tendsto (fun θ : ℝ ↦ c * (Real.pi - θ)) (𝓝[<] Real.pi) (𝓝 0) := by
    have ht : Tendsto (fun θ : ℝ ↦ c * (Real.pi - θ)) (𝓝 Real.pi)
        (𝓝 (c * (Real.pi - Real.pi))) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).tendsto Real.pi
    simpa using ht.mono_left (nhdsWithin_le_nhds (s := Iio Real.pi))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

/-- For nonzero shell charge `Q ≠ 0`, `nsphereShellForce θ ϑ Q N` is strictly nonzero at every
polar angle `θ ∈ (0, ϑ) ∪ (ϑ, π)` (lines 234–237). -/
theorem nsphereShellForce_ne_zero_of_mem_Ioo {ϑ Q : ℝ} (hϑ : ϑ ∈ Ioo 0 Real.pi)
    (hQ : Q ≠ 0) {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : θ ∈ Ioo 0 ϑ ∪ Ioo ϑ Real.pi) :
    nsphereShellForce θ ϑ Q N ≠ 0 := by
  have hAN_pos : 0 < Metric.unitSphereArea (N + 1) := Metric.unitSphereArea_pos (by omega)
  have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
  rcases hθ with hlt | hgt
  · have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨hlt.1, lt_trans hlt.2 hϑ.2⟩
    have hsin_pow_pos : 0 < (Real.sin θ) ^ (N - 1) :=
      pow_pos (Real.sin_pos_of_mem_Ioo hθ_pi) (N - 1)
    have hint_pos : 0 < ∫ φ in (0 : ℝ)..θ, (Real.sin φ) ^ (N - 1) := by
      refine intervalIntegral.integral_pos hlt.1 hcont.continuousOn
        (fun φ hφ ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le
          (by linarith [hφ.2, hθ_pi.2])) _)
        ⟨θ / 2, ⟨by linarith [hlt.1], by linarith [hlt.1]⟩,
          pow_pos (Real.sin_pos_of_mem_Ioo
            ⟨by linarith [hlt.1], by linarith [hlt.1, hθ_pi.2]⟩) _⟩
    rw [nsphereShellForce_eq_integral_of_lt hθ_pi hlt.2 Q hN]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hQ (mul_pos hAN_pos hsin_pow_pos).ne'))
      hint_pos.ne'
  · have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨lt_trans hϑ.1 hgt.1, hgt.2⟩
    have hsin_pow_pos : 0 < (Real.sin θ) ^ (N - 1) :=
      pow_pos (Real.sin_pos_of_mem_Ioo hθ_pi) (N - 1)
    have hint_pos : 0 < ∫ φ in θ..Real.pi, (Real.sin φ) ^ (N - 1) := by
      refine intervalIntegral.integral_pos hgt.2 hcont.continuousOn
        (fun φ hφ ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [hφ.1, hθ_pi.1]) hφ.2) _)
        ⟨(θ + Real.pi) / 2, ⟨by linarith [hgt.2], by linarith [hgt.2]⟩,
          pow_pos (Real.sin_pos_of_mem_Ioo
            ⟨by linarith [hθ_pi.1, hgt.2], by linarith [hgt.2]⟩) _⟩
    rw [nsphereShellForce_eq_integral_of_gt hθ_pi hgt.1 Q hN]
    exact mul_ne_zero (div_ne_zero hQ (mul_pos hAN_pos hsin_pow_pos).ne') hint_pos.ne'

/-! ### Euclidean Space Shell Theorem Limit (`R → ∞`) -/

private lemma integral_sin_pow_zero_pi_limit {N : ℕ} (hN : 1 ≤ N) :
    (∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (N - 1)) =
      Metric.unitSphereArea (N + 1) / Metric.unitSphereArea N := by
  have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
  have hsplit2 : (∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (N - 1)) =
      (∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin φ) ^ (N - 1)) +
        ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (N - 1) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hsym : (∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin φ) ^ (N - 1)) =
      ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (N - 1) := by
    have hrefl := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ (Real.sin x) ^ (N - 1)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    have hadd := intervalIntegral.integral_comp_add_right
      (fun x : ℝ ↦ (Real.sin x) ^ (N - 1)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    have hsin_eq : (fun x : ℝ ↦ (Real.sin (Real.pi / 2 - x)) ^ (N - 1)) =
        fun x : ℝ ↦ (Real.sin (x + Real.pi / 2)) ^ (N - 1) := by
      ext x; rw [Real.sin_pi_div_two_sub, Real.sin_add_pi_div_two]
    simp only [sub_zero, sub_self, zero_add] at hrefl hadd
    rw [hsin_eq] at hrefl
    have hpi2 : (∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (N - 1)) =
        ∫ φ in (Real.pi / 2)..(Real.pi / 2 + Real.pi / 2), (Real.sin φ) ^ (N - 1) := by
      congr 1; ring
    rw [hpi2, ← hadd, hrefl]
  rw [hsplit2, hsym, ← two_mul, ← sinPowIntegral_def, sinPowIntegral_pi_eq hN]
  have hAn_ne : Metric.unitSphereArea N ≠ 0 := (Metric.unitSphereArea_pos hN).ne'
  field_simp [hAn_ne]

/-- Exact finite-`R` shell force identity for an interior test particle (`0 < r < r₀`, `r₀ < R`):
all factors of `R` cancel out of `R ^ (1 - N)`, leaving
`-(Q / (A_N r^{N-1})) ∫_0^{arcsin(r/R)} sin^{N-1} φ dφ`. -/
theorem euclideanLimitForce_eq_of_lt {r r₀ R Q : ℝ} (hr : 0 < r) (hrr₀ : r < r₀) (hr₀R : r₀ < R)
    {N : ℕ} (hN : 1 ≤ N) :
    R ^ (1 - (N : ℤ)) * nsphereShellForce (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N =
      -(Q / (Metric.unitSphereArea (N + 1) * r ^ (N - 1))) *
        ∫ φ in (0 : ℝ)..(Real.arcsin (r / R)), (Real.sin φ) ^ (N - 1) := by
  have hR : 0 < R := by linarith
  have hr₀ : 0 < r₀ := by linarith
  have h1 : -1 ≤ r / R := by nlinarith [div_pos hr hR]
  have h2 : r / R ≤ 1 := (div_le_one hR).mpr (by linarith)
  have h3 : -1 ≤ r₀ / R := by nlinarith [div_pos hr₀ hR]
  have h4 : r₀ / R ≤ 1 := (div_le_one hR).mpr hr₀R.le
  have hθ_pos : 0 < Real.arcsin (r / R) := Real.arcsin_pos.mpr (div_pos hr hR)
  have hlt : Real.arcsin (r / R) < Real.arcsin (r₀ / R) :=
    Real.strictMonoOn_arcsin ⟨h1, h2⟩ ⟨h3, h4⟩ (div_lt_div_of_pos_right hrr₀ hR)
  have hθ_pi : Real.arcsin (r / R) ∈ Ioo 0 Real.pi :=
    ⟨hθ_pos, lt_of_le_of_lt (Real.arcsin_le_pi_div_two _) (by linarith [Real.pi_pos])⟩
  rw [nsphereShellForce_eq_integral_of_lt hθ_pi hlt Q hN, Real.sin_arcsin h1 h2, div_pow]
  have hAN_ne : Metric.unitSphereArea (N + 1) ≠ 0 := (Metric.unitSphereArea_pos (by omega)).ne'
  have hr_pow_ne : r ^ (N - 1) ≠ 0 := (pow_pos hr (N - 1)).ne'
  have hR_pow_ne : R ^ (N - 1) ≠ 0 := (pow_pos hR (N - 1)).ne'
  have hzpow : R ^ (1 - (N : ℤ)) = (R ^ (N - 1))⁻¹ := by
    have hexp : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by
      have : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Nat.cast_sub hN
      omega
    rw [hexp, zpow_neg, zpow_natCast]
  rw [hzpow]
  field_simp [hAN_ne, hr_pow_ne, hR_pow_ne]

/-- Exact finite-`R` shell force identity for an exterior test particle (`0 < r₀ < r`, `r < R`):
all factors of `R` cancel out of `R ^ (1 - N)`, leaving
`(Q / (A_N r^{N-1})) ∫_{arcsin(r/R)}^π sin^{N-1} φ dφ`. -/
theorem euclideanLimitForce_eq_of_gt {r r₀ R Q : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hrR : r < R)
    {N : ℕ} (hN : 1 ≤ N) :
    R ^ (1 - (N : ℤ)) * nsphereShellForce (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N =
      (Q / (Metric.unitSphereArea (N + 1) * r ^ (N - 1))) *
        ∫ φ in (Real.arcsin (r / R))..Real.pi, (Real.sin φ) ^ (N - 1) := by
  have hR : 0 < R := by linarith
  have hr : 0 < r := by linarith
  have h1 : -1 ≤ r / R := by nlinarith [div_pos hr hR]
  have h2 : r / R ≤ 1 := (div_le_one hR).mpr hrR.le
  have h3 : -1 ≤ r₀ / R := by nlinarith [div_pos hr₀ hR]
  have h4 : r₀ / R ≤ 1 := (div_le_one hR).mpr (by linarith)
  have hθ_pos : 0 < Real.arcsin (r / R) := Real.arcsin_pos.mpr (div_pos hr hR)
  have hgt : Real.arcsin (r₀ / R) < Real.arcsin (r / R) :=
    Real.strictMonoOn_arcsin ⟨h3, h4⟩ ⟨h1, h2⟩ (div_lt_div_of_pos_right hr₀r hR)
  have hθ_pi : Real.arcsin (r / R) ∈ Ioo 0 Real.pi :=
    ⟨hθ_pos, lt_of_le_of_lt (Real.arcsin_le_pi_div_two _) (by linarith [Real.pi_pos])⟩
  rw [nsphereShellForce_eq_integral_of_gt hθ_pi hgt Q hN, Real.sin_arcsin h1 h2, div_pow]
  have hAN_ne : Metric.unitSphereArea (N + 1) ≠ 0 := (Metric.unitSphereArea_pos (by omega)).ne'
  have hr_pow_ne : r ^ (N - 1) ≠ 0 := (pow_pos hr (N - 1)).ne'
  have hR_pow_ne : R ^ (N - 1) ≠ 0 := (pow_pos hR (N - 1)).ne'
  have hzpow : R ^ (1 - (N : ℤ)) = (R ^ (N - 1))⁻¹ := by
    have hexp : (1 - (N : ℤ)) = -((N - 1 : ℕ) : ℤ) := by
      have : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Nat.cast_sub hN
      omega
    rw [hexp, zpow_neg, zpow_natCast]
  rw [hzpow]
  field_simp [hAN_ne, hr_pow_ne, hR_pow_ne]

/-- **Euclidean Space Shell Theorem — Interior (`0 < r < r₀`)** (lines 269–277): as the
ambient sphere radius `R → ∞` while keeping the shell radius `r₀ = R sin ϑ` and test-particle
radius `r = R sin θ` fixed with `0 < r < r₀`, the radial force inside the spherical shell in
`\mathbb{E}_N` vanishes identically in the limit. -/
theorem tendsto_euclidean_shell_force_interior {r r₀ : ℝ} (hr : 0 < r) (hrr₀ : r < r₀) (Q : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    Tendsto
      (fun R ↦ R ^ (1 - (N : ℤ)) *
        nsphereShellForce (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N)
      atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun R ↦
    -(Q / (Metric.unitSphereArea (N + 1) * r ^ (N - 1))) *
      ∫ φ in (0 : ℝ)..(Real.arcsin (r / R)), (Real.sin φ) ^ (N - 1)
  have hev : (fun R ↦ R ^ (1 - (N : ℤ)) *
      nsphereShellForce (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N) =ᶠ[atTop] g := by
    filter_upwards [eventually_gt_atTop r₀] with R hR
    exact euclideanLimitForce_eq_of_lt hr hrr₀ hR hN
  refine (Filter.tendsto_congr' hev).mpr ?_
  have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
  have hint_cont : Continuous (fun t : ℝ ↦ ∫ φ in (0 : ℝ)..t, (Real.sin φ) ^ (N - 1)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).continuousAt
  have hdiv : Tendsto (fun R : ℝ ↦ r / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have harcsin : Tendsto (fun R : ℝ ↦ Real.arcsin (r / R)) atTop (𝓝 0) := by
    have ht := (Real.continuous_arcsin.tendsto 0).comp hdiv
    simpa [Function.comp_def, Real.arcsin_zero] using ht
  have hint : Tendsto
      (fun R : ℝ ↦ ∫ φ in (0 : ℝ)..(Real.arcsin (r / R)), (Real.sin φ) ^ (N - 1))
      atTop (𝓝 0) := by
    have ht := (hint_cont.tendsto 0).comp harcsin
    simpa [Function.comp_def] using ht
  simpa [g] using hint.const_mul (-(Q / (Metric.unitSphereArea (N + 1) * r ^ (N - 1))))

/-- **Euclidean Space Shell Theorem — Exterior (`0 < r₀ < r`)** (lines 266–269, 275–277): as
the ambient sphere radius `R → ∞` with `0 < r₀ < r` fixed, the radial force outside the
spherical shell converges to `Q / (A_{N-1} r^{N-1})`, the inverse-`(N - 1)`-power force of a
point charge `Q` concentrated at the center of the shell in `\mathbb{E}_N`. -/
theorem tendsto_euclidean_shell_force_exterior {r r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (Q : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    Tendsto
      (fun R ↦ R ^ (1 - (N : ℤ)) *
        nsphereShellForce (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N)
      atTop (𝓝 (Q / (Metric.unitSphereArea N * r ^ (N - 1)))) := by
  let g : ℝ → ℝ := fun R ↦
    (Q / (Metric.unitSphereArea (N + 1) * r ^ (N - 1))) *
      ∫ φ in (Real.arcsin (r / R))..Real.pi, (Real.sin φ) ^ (N - 1)
  have hev : (fun R ↦ R ^ (1 - (N : ℤ)) *
      nsphereShellForce (Real.arcsin (r / R)) (Real.arcsin (r₀ / R)) Q N) =ᶠ[atTop] g := by
    filter_upwards [eventually_gt_atTop r] with R hR
    exact euclideanLimitForce_eq_of_gt hr₀ hr₀r hR hN
  refine (Filter.tendsto_congr' hev).mpr ?_
  have hcont : Continuous (fun φ : ℝ ↦ (Real.sin φ) ^ (N - 1)) := Real.continuous_sin.pow (N - 1)
  have hint_cont : Continuous (fun t : ℝ ↦ ∫ φ in t..Real.pi, (Real.sin φ) ^ (N - 1)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (intervalIntegral.integral_hasDerivAt_left (hcont.intervalIntegrable t Real.pi)
        hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).continuousAt
  have hdiv : Tendsto (fun R : ℝ ↦ r / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have harcsin : Tendsto (fun R : ℝ ↦ Real.arcsin (r / R)) atTop (𝓝 0) := by
    have ht := (Real.continuous_arcsin.tendsto 0).comp hdiv
    simpa [Function.comp_def, Real.arcsin_zero] using ht
  have hint : Tendsto
      (fun R : ℝ ↦ ∫ φ in (Real.arcsin (r / R))..Real.pi, (Real.sin φ) ^ (N - 1))
      atTop (𝓝 (∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (N - 1))) :=
    (hint_cont.tendsto 0).comp harcsin
  have hr : 0 < r := by linarith
  have hAN_ne : Metric.unitSphereArea (N + 1) ≠ 0 := (Metric.unitSphereArea_pos (by omega)).ne'
  have hAn_ne : Metric.unitSphereArea N ≠ 0 := (Metric.unitSphereArea_pos hN).ne'
  have hr_pow_ne : r ^ (N - 1) ≠ 0 := (pow_pos hr (N - 1)).ne'
  have hlim_eq :
      (Q / (Metric.unitSphereArea (N + 1) * r ^ (N - 1))) *
        (∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (N - 1)) =
      Q / (Metric.unitSphereArea N * r ^ (N - 1)) := by
    rw [integral_sin_pow_zero_pi_limit hN]
    field_simp [hAN_ne, hAn_ne, hr_pow_ne]
  rw [← hlim_eq]
  exact hint.const_mul (Q / (Metric.unitSphereArea (N + 1) * r ^ (N - 1)))

end Papers.arxiv_2211_08236
