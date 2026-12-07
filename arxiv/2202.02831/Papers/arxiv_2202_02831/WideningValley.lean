module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Hans Kersting, Frank
   Proske, Francis Bach, Aurelien Lucchi, "Anticorrelated Noise Injection for Improved
   Generalization", arXiv:2202.02831 (v3), https://arxiv.org/abs/2202.02831. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02831.WideningValleyLandscape
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Anti-PGD Convergence, Hessian Trace Separation, and Linear Network Reduction

This module completes the formalization of Section 3 and Appendix C.2–C.3 of `arXiv:2202.02831v3`,
building on `Papers.arxiv_2202_02831.WideningValleyLandscape`: Theorem 3.1 Part 2
(dimension-free convergence of exact unclamped Anti-PGD), Corollary 3.1 (asymptotic Hessian trace
separation), Section 3.4 (one-hidden-unit linear network reduction), and a joint non-vacuity
witness.

## Main declarations

* `wvAntiPgd_second_moment_le`, `wvAntiPgd_limsup_le`: Theorem 3.1 Part 2 (unconditional Anti-PGD
  upper bound).
* `wvAntiPgd_hessian_trace_limsup_le`, `wvPgdClamped_hessian_trace_liminf_ge`: Corollary 3.1.
* `linearNetwork_oneHiddenUnit_loss_eq`: Section 3.4 reduction for a linear network with one
  hidden unit.
* `exists_wideningValley_witness`: concrete joint non-vacuity witness.

## Source correspondence

Corresponds to Section 3 (`sec:widevalley`, Theorem `thm:main_tube` item 2, Corollary
`corollary:main_tube`, Section `subsec:wv_sparse`, Eq. `eq:sparse_loss`) and Appendix C
(`app:proof_of_main_result`, `app:corollary_proof`) of `arXiv:2202.02831v3`.

## Formalization Notes

See `Papers/arxiv_2202_02831/ErrataCounterexamples.lean` and `README.md#formalization-notes`
for documented typographical errata in the `v`-contraction interval in the Anti-PGD proof
(`appendix.tex:458-460`) and the factor of `2` in `eq:sparse_loss` (`paper.tex:482,484`).
-/

open MeasureTheory ProbabilityTheory Topology Filter
open scoped InnerProductSpace RealInnerProductSpace Laplacian Gradient BigOperators

namespace Papers.arxiv_2202_02831

public section

/-! ### 4. Theorem 3.1 Part 2: Anti-PGD Unconditional Upper Bound -/

private theorem wvAntiPgdIterates_factor {d : ℕ} (η : ℝ) (u₀ : Euc d) (k : ℕ) :
    ∃ F : (Fin k → Euc (d + 1)) → Euc d × ℝ, Measurable F ∧
      ∀ ξ : ℕ → Euc (d + 1), wvAntiPgdIterates η u₀ ξ k = F (fun j ↦ ξ j.1) := by
  induction k with
  | zero => exact ⟨fun _ ↦ (u₀, 0), measurable_const, fun _ ↦ wvAntiPgdIterates_zero _ _ _⟩
  | succ k ih =>
    rcases ih with ⟨F, hFm, hFeq⟩
    cases k with
    | zero =>
      exact ⟨fun x ↦ (u₀ + noiseU (x 0), noiseV (x 0)),
        (measurable_const.add (measurable_noiseU.comp (measurable_pi_apply 0))).prodMk
          (measurable_noiseV.comp (measurable_pi_apply 0)),
        fun ξ ↦ by simp [wvAntiPgdIterates_succ]⟩
    | succ m =>
      let G : (Fin (m + 2) → Euc (d + 1)) → Euc d × ℝ := fun x ↦
        let p := F (fun j ↦ x j.castSucc)
        let ε := x (Fin.last (m + 1)) - x (Fin.castSucc (Fin.last m))
        ((1 - η * p.2 ^ 2) • p.1 + noiseU ε, (1 - η * ‖p.1‖ ^ 2) * p.2 + noiseV ε)
      refine ⟨G, ?_, fun ξ ↦ by rw [wvAntiPgdIterates_succ, hFeq ξ]; simp [G]⟩
      have hprev : Measurable (fun x : Fin (m + 2) → Euc (d + 1) ↦ F (fun j ↦ x j.castSucc)) :=
        hFm.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc)
      have hp1 := measurable_fst.comp hprev; have hp2 := measurable_snd.comp hprev
      have hε : Measurable (fun x : Fin (m + 2) → Euc (d + 1) ↦
          x (Fin.last (m + 1)) - x (Fin.castSucc (Fin.last m))) :=
        (measurable_pi_apply _).sub (measurable_pi_apply _)
      exact (((measurable_const.sub (measurable_const.mul (hp2.pow_const 2))).smul hp1).add
        (measurable_noiseU.comp hε)).prodMk
        (((measurable_const.sub (measurable_const.mul (hp1.norm.pow_const 2))).mul hp2).add
          (measurable_noiseV.comp hε))

private theorem norm_sq_convex_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (a b : E) :
    ‖ρ • a + (1 - ρ) • b‖ ^ 2 ≤ ρ * ‖a‖ ^ 2 + (1 - ρ) * ‖b‖ ^ 2 := by
  have h1 : ‖ρ • a + (1 - ρ) • b‖ ^ 2 + ρ * (1 - ρ) * ‖a - b‖ ^ 2 =
      ρ * ‖a‖ ^ 2 + (1 - ρ) * ‖b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hρ0, abs_of_nonneg (sub_nonneg.mpr hρ1),
      real_inner_smul_left, real_inner_smul_right]; ring
  have hnonneg : 0 ≤ ρ * (1 - ρ) * ‖a - b‖ ^ 2 := by
    have : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1; positivity
  linarith

private theorem wvAntiPgd_pointwise_invariant {d : ℕ} {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_v : σ ^ 2 ≤ D / (8 * α)) (hσ_u : (d : ℝ) * σ ^ 2 ≤ α * D / 2)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D) (ξ : ℕ → Euc (d + 1))
    (hξv : ∀ j, |noiseV (ξ j)| = |σ|) (hξu : ∀ j, ‖noiseU (ξ j)‖ ^ 2 = (d : ℝ) * σ ^ 2)
    (k : ℕ) :
    ‖(wvAntiPgdIterates η u₀ ξ (k + 1)).1 - noiseU (ξ k)‖ ^ 2 ≤ D ∧
      |(wvAntiPgdIterates η u₀ ξ (k + 1)).2 - noiseV (ξ k)| ≤ 3 * |σ| := by
  have hα0 : 0 < α := hα.1; have hα1 : α < 1 := hα.2
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  induction k with
  | zero =>
    simp only [wvAntiPgdIterates_succ, wvAntiPgdIterates_zero, antiNoiseIncrement_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, one_smul,
      add_sub_cancel_right, zero_add, sub_self, abs_zero]
    exact ⟨hu₀.le, by positivity⟩
  | succ k ih =>
    rcases ih with ⟨hz_le, hy_le⟩
    set u := (wvAntiPgdIterates η u₀ ξ (k + 1)).1
    set v := (wvAntiPgdIterates η u₀ ξ (k + 1)).2
    set z := u - noiseU (ξ k); set y := v - noiseV (ξ k)
    have hv_le : |v| ≤ 4 * |σ| := by
      rw [show v = y + noiseV (ξ k) by simp [y]]; linarith [abs_add_le y (noiseV (ξ k)), hξv k]
    have hv_sq : v ^ 2 ≤ 16 * σ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hv_le 2
      rw [sq_abs, mul_pow, sq_abs] at h1; nlinarith
    have hρ0 : 0 ≤ 1 - η * v ^ 2 := by
      have h1 : η * v ^ 2 ≤ 1 := by
        calc
          η * v ^ 2 ≤ η * (16 * σ ^ 2) := mul_le_mul_of_nonneg_left hv_sq hη0
          _ ≤ (α / (2 * D)) * (16 * (D / (8 * α))) := by rw [hη]; gcongr
          _ = 1 := by field_simp [hD.ne', hα0.ne']; ring
      linarith
    have hρ1 : 1 - η * v ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    have hu_sq : ‖u‖ ^ 2 ≤ 3 * D := by
      rw [show u = z + noiseU (ξ k) by simp [z]]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z (noiseU (ξ k))) 2
      have htri : ‖z + noiseU (ξ k)‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖noiseU (ξ k)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖z‖ - ‖noiseU (ξ k)‖)]
      rw [hξu k] at htri; nlinarith
    have hr_lo : -(1 / 2 : ℝ) ≤ 1 - η * ‖u‖ ^ 2 := by
      have h1 : η * ‖u‖ ^ 2 ≤ 3 / 2 := by
        calc
          η * ‖u‖ ^ 2 ≤ (α / (2 * D)) * (3 * D) := by
            rw [hη]; exact mul_le_mul_of_nonneg_left hu_sq (by positivity)
          _ = 3 * α / 2 := by field_simp [hD.ne']
          _ ≤ 3 / 2 := by linarith
      linarith
    have hr_hi : 1 - η * ‖u‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖u‖]
    have hz_next : (wvAntiPgdIterates η u₀ ξ (k + 2)).1 - noiseU (ξ (k + 1)) =
        (1 - η * v ^ 2) • z + (1 - (1 - η * v ^ 2)) • (-noiseU (ξ k)) := by
      rw [wvAntiPgdIterates_succ]; dsimp only
      rw [noiseU_antiNoiseIncrement, antiNoiseIncrement_succ]
      change (1 - η * v ^ 2) • u + (noiseU (ξ (k + 1)) - noiseU (ξ k)) - noiseU (ξ (k + 1)) =
        (1 - η * v ^ 2) • (u - noiseU (ξ k)) + (1 - (1 - η * v ^ 2)) • (-noiseU (ξ k))
      module
    have hy_next : (wvAntiPgdIterates η u₀ ξ (k + 2)).2 - noiseV (ξ (k + 1)) =
        (1 - η * ‖u‖ ^ 2) * y - (1 - (1 - η * ‖u‖ ^ 2)) * noiseV (ξ k) := by
      rw [wvAntiPgdIterates_succ]; dsimp only
      rw [noiseV_antiNoiseIncrement, antiNoiseIncrement_succ]
      change (1 - η * ‖u‖ ^ 2) * v + (noiseV (ξ (k + 1)) - noiseV (ξ k)) - noiseV (ξ (k + 1)) =
        (1 - η * ‖u‖ ^ 2) * (v - noiseV (ξ k)) - (1 - (1 - η * ‖u‖ ^ 2)) * noiseV (ξ k)
      ring
    refine ⟨?_, ?_⟩
    · rw [hz_next]
      have hconv := norm_sq_convex_le hρ0 hρ1 z (-noiseU (ξ k))
      rw [norm_neg, hξu k] at hconv
      have hd_le : (d : ℝ) * σ ^ 2 ≤ D := by nlinarith
      have h1m : 0 ≤ 1 - (1 - η * v ^ 2) := by linarith
      nlinarith
    · rw [hy_next]
      set r := 1 - η * ‖u‖ ^ 2; have h1mr : 0 ≤ 1 - r := by linarith
      have habs : |r * y - (1 - r) * noiseV (ξ k)| ≤ |r| * |y| + (1 - r) * |σ| := by
        calc
          |r * y - (1 - r) * noiseV (ξ k)|
              ≤ |r * y| + |(1 - r) * noiseV (ξ k)| := abs_sub _ _
          _ = |r| * |y| + (1 - r) * |σ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1mr, hξv k]
      by_cases hr0 : 0 ≤ r
      · rw [abs_of_nonneg hr0] at habs; nlinarith [abs_nonneg σ]
      · push Not at hr0; rw [abs_of_neg hr0] at habs; nlinarith [abs_nonneg σ]

private theorem wvAntiPgd_v_abs_le_pointwise {d : ℕ} {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_v : σ ^ 2 ≤ D / (8 * α)) (hσ_u : (d : ℝ) * σ ^ 2 ≤ α * D / 2)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D) (ξ : ℕ → Euc (d + 1))
    (hξv : ∀ j, |noiseV (ξ j)| = |σ|) (hξu : ∀ j, ‖noiseU (ξ j)‖ ^ 2 = (d : ℝ) * σ ^ 2)
    (k : ℕ) :
    |(wvAntiPgdIterates η u₀ ξ k).2| ≤ 4 * |σ| ∧
      0 ≤ 1 - η * (wvAntiPgdIterates η u₀ ξ k).2 ^ 2 ∧
      1 - η * (wvAntiPgdIterates η u₀ ξ k).2 ^ 2 ≤ 1 := by
  have hα0 : 0 < α := hα.1; have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hv_le : |(wvAntiPgdIterates η u₀ ξ k).2| ≤ 4 * |σ| := by
    cases k with
    | zero => simp [abs_nonneg]
    | succ k =>
      have hy := (wvAntiPgd_pointwise_invariant hD hα hη hσ_v hσ_u hu₀ ξ hξv hξu k).2
      rw [show (wvAntiPgdIterates η u₀ ξ (k + 1)).2 =
        ((wvAntiPgdIterates η u₀ ξ (k + 1)).2 - noiseV (ξ k)) + noiseV (ξ k) by ring]
      linarith [abs_add_le ((wvAntiPgdIterates η u₀ ξ (k + 1)).2 - noiseV (ξ k)) (noiseV (ξ k)),
        hξv k]
  refine ⟨hv_le, ?_, by nlinarith [sq_nonneg (wvAntiPgdIterates η u₀ ξ k).2]⟩
  have hv_sq : (wvAntiPgdIterates η u₀ ξ k).2 ^ 2 ≤ 16 * σ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hv_le 2
    rw [sq_abs, mul_pow, sq_abs] at h1; nlinarith
  have h1 : η * (wvAntiPgdIterates η u₀ ξ k).2 ^ 2 ≤ 1 := by
    calc
      η * (wvAntiPgdIterates η u₀ ξ k).2 ^ 2 ≤ η * (16 * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hv_sq hη0
      _ ≤ (α / (2 * D)) * (16 * (D / (8 * α))) := by rw [hη]; gcongr
      _ = 1 := by field_simp [hD.ne', hα0.ne']; ring
  linarith

private theorem wvAntiPgd_z_norm_sq_le_prod {d : ℕ} {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_v : σ ^ 2 ≤ D / (8 * α)) (hσ_u : (d : ℝ) * σ ^ 2 ≤ α * D / 2)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D) (ξ : ℕ → Euc (d + 1))
    (hξv : ∀ j, |noiseV (ξ j)| = |σ|) (hξu : ∀ j, ‖noiseU (ξ j)‖ ^ 2 = (d : ℝ) * σ ^ 2)
    (k : ℕ) :
    ‖(wvAntiPgdIterates η u₀ ξ (k + 1)).1 - noiseU (ξ k)‖ ^ 2 ≤
      (∏ j ∈ Finset.Icc 1 k, (1 - η * (wvAntiPgdIterates η u₀ ξ j).2 ^ 2)) * D +
        (d : ℝ) * σ ^ 2 := by
  induction k with
  | zero =>
    simp only [wvAntiPgdIterates_succ, wvAntiPgdIterates_zero, antiNoiseIncrement_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, one_smul,
      add_sub_cancel_right, hu₀, Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.prod_empty,
      one_mul]
    linarith [show 0 ≤ (d : ℝ) * σ ^ 2 by positivity]
  | succ k ih =>
    have hρ := wvAntiPgd_v_abs_le_pointwise hD hα hη hσ_v hσ_u hu₀ ξ hξv hξu (k + 1)
    set ρ := 1 - η * (wvAntiPgdIterates η u₀ ξ (k + 1)).2 ^ 2
    set u := (wvAntiPgdIterates η u₀ ξ (k + 1)).1; set z := u - noiseU (ξ k)
    have hz_next : (wvAntiPgdIterates η u₀ ξ (k + 2)).1 - noiseU (ξ (k + 1)) =
        ρ • z + (1 - ρ) • (-noiseU (ξ k)) := by
      rw [wvAntiPgdIterates_succ]; dsimp only
      rw [noiseU_antiNoiseIncrement, antiNoiseIncrement_succ]
      change ρ • u + (noiseU (ξ (k + 1)) - noiseU (ξ k)) - noiseU (ξ (k + 1)) =
        ρ • (u - noiseU (ξ k)) + (1 - ρ) • (-noiseU (ξ k))
      module
    have hconv := norm_sq_convex_le hρ.2.1 hρ.2.2 z (-noiseU (ξ k))
    rw [norm_neg, hξu k] at hconv
    have hprod : ∏ j ∈ Finset.Icc 1 (k + 1), (1 - η * (wvAntiPgdIterates η u₀ ξ j).2 ^ 2) =
        ρ * ∏ j ∈ Finset.Icc 1 k, (1 - η * (wvAntiPgdIterates η u₀ ξ j).2 ^ 2) := by
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.prod_insert (by simp)]
    rw [hz_next, hprod]; nlinarith [hρ.2.1, ih]

private theorem wvAntiPgd_prod_factor {d : ℕ} (η : ℝ) (u₀ : Euc d) (m : ℕ) :
    ∃ G : (Fin m → Euc (d + 1)) → ℝ, Measurable G ∧
      ∀ ζ : ℕ → Euc (d + 1),
        (∏ j ∈ Finset.Icc 1 m, (1 - η * (wvAntiPgdIterates η u₀ ζ j).2 ^ 2)) =
          G (fun i ↦ ζ i.1) := by
  choose F hFm hFeq using fun j : ℕ ↦ wvAntiPgdIterates_factor η u₀ j
  let G : (Fin m → Euc (d + 1)) → ℝ := fun x ↦
    ∏ j ∈ (Finset.Icc 1 m).attach,
      (1 - η * (F j.1 (fun i : Fin j.1 ↦
        x ⟨i.1, lt_of_lt_of_le i.2 (Finset.mem_Icc.mp j.2).2⟩)).2 ^ 2)
  refine ⟨G, Finset.measurable_prod _ fun j _ ↦ ?_, fun ζ ↦ ?_⟩
  · have hcomp : Measurable (fun x : Fin m → Euc (d + 1) ↦ F j.1 (fun i : Fin j.1 ↦
        x ⟨i.1, lt_of_lt_of_le i.2 (Finset.mem_Icc.mp j.2).2⟩)) :=
      (hFm j.1).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    exact measurable_const.sub (measurable_const.mul ((measurable_snd.comp hcomp).pow_const 2))
  · dsimp only [G]; rw [← Finset.prod_attach (Finset.Icc 1 m)]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [hFeq j.1 ζ]

private theorem wvAntiPgd_prod_ae_bounds {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {α D η σ : ℝ} (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_v : σ ^ 2 ≤ D / (8 * α)) (hσ_u : (d : ℝ) * σ ^ 2 ≤ α * D / 2)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D) {ξ : ℕ → Ω → Euc (d + 1)}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (m : ℕ) :
    ∀ᵐ ω ∂μ,
      0 ≤ (∏ j ∈ Finset.Icc 1 m,
          (1 - η * (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) j).2 ^ 2)) ∧
        (∏ j ∈ Finset.Icc 1 m,
          (1 - η * (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) j).2 ^ 2)) ≤ 1 := by
  have hae := (ae_all_iff.mpr fun j ↦ noiseV_ae_abs hξ j).and
    (ae_all_iff.mpr fun j ↦ (noiseU_isSymmetricBernoulliNoise hξ).ae_norm_sq j)
  filter_upwards [hae] with ω ⟨hv, hu⟩
  exact ⟨Finset.prod_nonneg fun j _ ↦
      (wvAntiPgd_v_abs_le_pointwise hD hα hη hσ_v hσ_u hu₀ (fun i ↦ ξ i ω) hv hu j).2.1,
    Finset.prod_le_one₀
      (fun j _ ↦ (wvAntiPgd_v_abs_le_pointwise hD hα hη hσ_v hσ_u hu₀
        (fun i ↦ ξ i ω) hv hu j).2.1)
      (fun j _ ↦ (wvAntiPgd_v_abs_le_pointwise hD hα hη hσ_v hσ_u hu₀
        (fun i ↦ ξ i ω) hv hu j).2.2)⟩

private theorem wvAntiPgd_prod_integral_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_v : σ ^ 2 ≤ D / (8 * α)) (hσ_u : (d : ℝ) * σ ^ 2 ≤ α * D / 2)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) (k : ℕ) :
    ∫ ω, (∏ j ∈ Finset.Icc 1 k, (1 - η * (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) j).2 ^ 2)) ∂μ ≤
      (1 - η * σ ^ 2) ^ k := by
  have hα0 : 0 < α := hα.1; have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hae_good := (ae_all_iff.mpr fun j ↦ noiseV_ae_abs hξ j).and
    (ae_all_iff.mpr fun j ↦ (noiseU_isSymmetricBernoulliNoise hξ).ae_norm_sq j)
  have h1mησ : 0 ≤ 1 - η * σ ^ 2 := by
    have h1 : η * σ ^ 2 ≤ 1 / 16 := by
      calc
        η * σ ^ 2 ≤ (α / (2 * D)) * (D / (8 * α)) := by rw [hη]; gcongr
        _ = 1 / 16 := by field_simp [hD.ne', hα0.ne']; ring
    linarith
  have hP_bounds := wvAntiPgd_prod_ae_bounds hD hα hη hσ_v hσ_u hu₀ hξ
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      have hae : ∀ᵐ ω ∂μ,
          (∏ j ∈ Finset.Icc 1 1, (1 - η * (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) j).2 ^ 2)) =
            1 - η * σ ^ 2 := by
        filter_upwards [noiseV_ae_sq hξ 0] with ω hω
        rw [Finset.Icc_self, Finset.prod_singleton, wvAntiPgdIterates_succ, wvAntiPgdIterates_zero,
          antiNoiseIncrement_zero]
        simp only [mul_zero, zero_add, hω]
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, pow_one]
    | succ m =>
      set k := m + 1
      let P : ℕ → Ω → ℝ := fun n ω ↦
        ∏ j ∈ Finset.Icc 1 n, (1 - η * (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) j).2 ^ 2)
      let yNext : Ω → ℝ := fun ω ↦
        (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) (k + 1)).2 - noiseV (ξ k ω)
      rcases wvAntiPgd_prod_factor η u₀ k with ⟨GP, hGPm, hGPeq⟩
      rcases wvAntiPgd_prod_factor η u₀ (k + 1) with ⟨GP1, hGP1m, hGP1eq⟩
      rcases wvAntiPgdIterates_factor η u₀ k with ⟨Fk, hFkm, hFkeq⟩
      have hP_meas : Measurable (P k) := by
        rw [show P k = GP ∘ (fun ω (i : Fin k) ↦ ξ i.1 ω) by funext ω; exact hGPeq (fun i ↦ ξ i ω)]
        exact hGPm.comp (measurable_pi_iff.mpr fun i ↦ hξ.measurable_vec i.1)
      have hPnext_meas : Measurable (P (k + 1)) := by
        rw [show P (k + 1) = GP1 ∘ (fun ω (i : Fin (k + 1)) ↦ ξ i.1 ω) by
          funext ω; exact hGP1eq (fun i ↦ ξ i ω)]
        exact hGP1m.comp (measurable_pi_iff.mpr fun i ↦ hξ.measurable_vec i.1)
      let Gy : (Fin k → Euc (d + 1)) → ℝ := fun x ↦
        (1 - η * ‖(Fk x).1‖ ^ 2) * (Fk x).2 - noiseV (x (Fin.last m))
      have hGym : Measurable Gy :=
        ((measurable_const.sub (measurable_const.mul
          ((measurable_fst.comp hFkm).norm.pow_const 2))).mul (measurable_snd.comp hFkm)).sub
          (measurable_noiseV.comp (measurable_pi_apply (Fin.last m)))
      have hGyeq : ∀ ζ : ℕ → Euc (d + 1),
          (wvAntiPgdIterates η u₀ ζ (k + 1)).2 - noiseV (ζ k) = Gy (fun i ↦ ζ i.1) := fun ζ ↦ by
        rw [wvAntiPgdIterates_succ, hFkeq ζ]; dsimp only [Gy, k]
        rw [noiseV_antiNoiseIncrement, antiNoiseIncrement_succ, Fin.val_last]; ring
      have hy_meas : Measurable yNext := by
        rw [show yNext = Gy ∘ (fun ω (i : Fin k) ↦ ξ i.1 ω) by
          funext ω; exact hGyeq (fun i ↦ ξ i ω)]
        exact hGym.comp (measurable_pi_iff.mpr fun i ↦ hξ.measurable_vec i.1)
      have hPy_ind : IndepFun (fun ω ↦ P k ω * yNext ω) (fun ω ↦ noiseV (ξ k ω)) μ := by
        rw [show (fun ω ↦ P k ω * yNext ω) =
            (fun x ↦ GP x * Gy x) ∘ (fun ω (i : Fin k) ↦ ξ i.1 ω) by
          funext ω; dsimp only [Function.comp_apply, P, yNext]; rw [hGPeq, hGyeq]]
        exact (hξ.indepFun_past_vec k).comp (hGPm.mul hGym) measurable_noiseV
      have hP_int : Integrable (P k) μ :=
        Integrable.of_bound hP_meas.aestronglyMeasurable 1 (by
          filter_upwards [hP_bounds k] with ω ⟨h0, h1⟩
          rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
      have hPnext_int : Integrable (P (k + 1)) μ :=
        Integrable.of_bound hPnext_meas.aestronglyMeasurable 1 (by
          filter_upwards [hP_bounds (k + 1)] with ω ⟨h0, h1⟩
          rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
      have hcross_int : Integrable (fun ω ↦ (2 * η) * ((P k ω * yNext ω) * noiseV (ξ k ω))) μ :=
        Integrable.of_bound (measurable_const.mul ((hP_meas.mul hy_meas).mul
          (noiseV_measurable hξ k))).aestronglyMeasurable ((2 * η) * (1 * (3 * |σ|) * |σ|)) (by
          filter_upwards [hae_good, hP_bounds k] with ω ⟨hv, hu⟩ ⟨hP0, hP1⟩
          have hyb := (wvAntiPgd_pointwise_invariant hD hα hη hσ_v hσ_u hu₀
            (fun i ↦ ξ i ω) hv hu k).2
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * η),
            abs_mul, abs_mul, abs_of_nonneg hP0, hv k]; gcongr)
      have hcross_zero : ∫ ω, (2 * η) * ((P k ω * yNext ω) * noiseV (ξ k ω)) ∂μ = 0 := by
        rw [integral_const_mul]
        have hmul := hPy_ind.integral_mul_eq_mul_integral
          (hP_meas.mul hy_meas).aestronglyMeasurable (noiseV_measurable hξ k).aestronglyMeasurable
        change (2 * η) * ∫ ω, ((fun ω ↦ P k ω * yNext ω) * (fun ω ↦ noiseV (ξ k ω))) ω ∂μ = 0
        rw [hmul, noiseV_integral_eq_zero hξ k, mul_zero, mul_zero]
      have hstep : ∫ ω, P (k + 1) ω ∂μ ≤ (1 - η * σ ^ 2) * ∫ ω, P k ω ∂μ := by
        have hmono : ∫ ω, P (k + 1) ω ∂μ ≤
            ∫ ω, ((1 - η * σ ^ 2) * P k ω -
              (2 * η) * ((P k ω * yNext ω) * noiseV (ξ k ω))) ∂μ := by
          refine integral_mono_ae hPnext_int ((hP_int.const_mul (1 - η * σ ^ 2)).sub hcross_int) ?_
          filter_upwards [hP_bounds k, noiseV_ae_sq hξ k] with ω ⟨hP0, _⟩ hvk2
          have hP0' : 0 ≤ P k ω := hP0
          have hprod : P (k + 1) ω =
              P k ω * (1 - η * (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) (k + 1)).2 ^ 2) := by
            dsimp only [P]
            rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.prod_insert (by simp), mul_comm]
          rw [hprod, show (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) (k + 1)).2 =
            yNext ω + noiseV (ξ k ω) by simp [yNext]]
          have hnonneg : 0 ≤ P k ω * (η * yNext ω ^ 2) := by positivity
          have hexp_alg : P k ω * (1 - η * (yNext ω + noiseV (ξ k ω)) ^ 2) +
              P k ω * (η * yNext ω ^ 2) =
              (1 - η * noiseV (ξ k ω) ^ 2) * P k ω -
                2 * η * (P k ω * yNext ω * noiseV (ξ k ω)) := by ring
          rw [hvk2] at hexp_alg; linarith
        rw [integral_sub (hP_int.const_mul (1 - η * σ ^ 2)) hcross_int,
          integral_const_mul, hcross_zero, sub_zero] at hmono
        exact hmono
      calc
        ∫ ω, P (k + 1) ω ∂μ ≤ (1 - η * σ ^ 2) * ∫ ω, P k ω ∂μ := hstep
        _ ≤ (1 - η * σ ^ 2) * (1 - η * σ ^ 2) ^ k := mul_le_mul_of_nonneg_left ih h1mησ
        _ = (1 - η * σ ^ 2) ^ (k + 1) := by ring

/-- **Theorem 3.1 Part 2 — Finite-time upper bound for exact unclamped Anti-PGD**:
for every `k : ℕ`, `𝔼[‖u_{k+1}‖ ^ 2] ≤ (1 - η σ ^ 2) ^ k * D + 2 * d * σ ^ 2`. -/
theorem wvAntiPgd_second_moment_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_v : σ ^ 2 ≤ D / (8 * α)) (hσ_u : (d : ℝ) * σ ^ 2 ≤ α * D / 2)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) (k : ℕ) :
    ∫ ω, ‖(wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) (k + 1)).1‖ ^ 2 ∂μ ≤
      (1 - η * σ ^ 2) ^ k * D + 2 * (d : ℝ) * σ ^ 2 := by
  have hξU := noiseU_isSymmetricBernoulliNoise hξ
  have hae_good := (ae_all_iff.mpr fun j ↦ noiseV_ae_abs hξ j).and
    (ae_all_iff.mpr fun j ↦ hξU.ae_norm_sq j)
  let Z : Ω → Euc d := fun ω ↦
    (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) (k + 1)).1 - noiseU (ξ k ω)
  have hZ_factor : ∃ Gz : (Fin k → Euc (d + 1)) → Euc d,
      Measurable Gz ∧ ∀ ζ : ℕ → Euc (d + 1),
        (wvAntiPgdIterates η u₀ ζ (k + 1)).1 - noiseU (ζ k) = Gz (fun i ↦ ζ i.1) := by
    cases k with
    | zero => exact ⟨fun _ ↦ u₀, measurable_const, fun ζ ↦ by simp [wvAntiPgdIterates_succ]⟩
    | succ m =>
      rcases wvAntiPgdIterates_factor η u₀ (m + 1) with ⟨Fk, hFkm, hFkeq⟩
      let Gz : (Fin (m + 1) → Euc (d + 1)) → Euc d := fun x ↦
        (1 - η * (Fk x).2 ^ 2) • (Fk x).1 - noiseU (x (Fin.last m))
      refine ⟨Gz, ((measurable_const.sub (measurable_const.mul
          ((measurable_snd.comp hFkm).pow_const 2))).smul (measurable_fst.comp hFkm)).sub
          (measurable_noiseU.comp (measurable_pi_apply (Fin.last m))), fun ζ ↦ ?_⟩
      rw [wvAntiPgdIterates_succ, hFkeq ζ]; dsimp only [Gz]
      rw [noiseU_antiNoiseIncrement, antiNoiseIncrement_succ, Fin.val_last]; abel
  rcases hZ_factor with ⟨Gz, hGzm, hGzeq⟩
  have hZ_meas : Measurable Z := by
    rw [show Z = Gz ∘ (fun ω (i : Fin k) ↦ ξ i.1 ω) by funext ω; exact hGzeq (fun i ↦ ξ i ω)]
    exact hGzm.comp (measurable_pi_iff.mpr fun i ↦ hξ.measurable_vec i.1)
  have hZ_bound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ Real.sqrt D := by
    filter_upwards [hae_good] with ω ⟨hv, hu⟩
    exact Real.le_sqrt_of_sq_le
      (wvAntiPgd_pointwise_invariant hD hα hη hσ_v hσ_u hu₀ (fun j ↦ ξ j ω) hv hu k).1
  have hZ_int : Integrable Z μ :=
    Integrable.of_bound hZ_meas.aestronglyMeasurable (Real.sqrt D) hZ_bound
  have hZ_sq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ :=
    Integrable.of_bound (hZ_meas.norm.pow_const 2).aestronglyMeasurable D (by
      filter_upwards [hae_good] with ω ⟨hv, hu⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (wvAntiPgd_pointwise_invariant hD hα hη hσ_v hσ_u hu₀ (fun j ↦ ξ j ω) hv hu k).1)
  have hnu_sq_int : Integrable (fun ω ↦ ‖noiseU (ξ k ω)‖ ^ 2) μ :=
    Integrable.of_bound ((hξU.measurable_vec k).norm.pow_const 2).aestronglyMeasurable
      ((d : ℝ) * σ ^ 2) (by
      filter_upwards [hξU.ae_norm_sq k] with ω hω
      rw [Real.norm_eq_abs, hω, abs_of_nonneg (by positivity)])
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪Z ω, noiseU (ξ k ω)⟫_ℝ) μ :=
    Integrable.of_bound (measurable_const.mul (continuous_inner.measurable.comp
        (hZ_meas.prodMk (hξU.measurable_vec k)))).aestronglyMeasurable
      (2 * Real.sqrt D * (Real.sqrt d * |σ|)) (by
      filter_upwards [hZ_bound, hξU.ae_norm k] with ω hzb hnu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hcs := abs_real_inner_le_norm (Z ω) (noiseU (ξ k ω)); rw [hnu] at hcs
      have hmul := mul_le_mul_of_nonneg_right hzb
        (mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (abs_nonneg σ))
      nlinarith)
  have hZ_ind : IndepFun Z (fun ω ↦ noiseU (ξ k ω)) μ := by
    rw [show Z = Gz ∘ (fun ω (i : Fin k) ↦ ξ i.1 ω) by funext ω; exact hGzeq (fun i ↦ ξ i ω)]
    exact (hξ.indepFun_past_vec k).comp hGzm measurable_noiseU
  have hcross_zero : ∫ ω, 2 * ⟪Z ω, noiseU (ξ k ω)⟫_ℝ ∂μ = 0 := by
    rw [integral_const_mul, hξU.integral_inner_eq_zero_of_indepFun hZ_meas hZ_int hZ_ind, mul_zero]
  have hexp : ∀ ω, ‖(wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) (k + 1)).1‖ ^ 2 =
      ‖Z ω‖ ^ 2 + ‖noiseU (ξ k ω)‖ ^ 2 + 2 * ⟪Z ω, noiseU (ξ k ω)⟫_ℝ := fun ω ↦ by
    rw [show (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) (k + 1)).1 = Z ω + noiseU (ξ k ω) by simp [Z],
      norm_add_sq_real]; ring
  rcases wvAntiPgd_prod_factor η u₀ k with ⟨GP, hGPm, hGPeq⟩
  have hPm : Measurable (fun ω ↦
      ∏ j ∈ Finset.Icc 1 k, (1 - η * (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) j).2 ^ 2)) := by
    rw [show (fun ω ↦ ∏ j ∈ Finset.Icc 1 k,
          (1 - η * (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) j).2 ^ 2)) =
        GP ∘ (fun ω (i : Fin k) ↦ ξ i.1 ω) by funext ω; exact hGPeq (fun i ↦ ξ i ω)]
    exact hGPm.comp (measurable_pi_iff.mpr fun i ↦ hξ.measurable_vec i.1)
  have hP0_int : Integrable (fun ω ↦
      (∏ j ∈ Finset.Icc 1 k, (1 - η * (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) j).2 ^ 2)) * D) μ :=
    Integrable.of_bound (hPm.mul_const D).aestronglyMeasurable D (by
      filter_upwards [wvAntiPgd_prod_ae_bounds hD hα hη hσ_v hσ_u hu₀ hξ k] with ω ⟨h0, h1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; nlinarith)
  have hZ_le : ∫ ω, ‖Z ω‖ ^ 2 ∂μ ≤ (1 - η * σ ^ 2) ^ k * D + (d : ℝ) * σ ^ 2 := by
    have hmono : ∫ ω, ‖Z ω‖ ^ 2 ∂μ ≤ ∫ ω, ((∏ j ∈ Finset.Icc 1 k,
        (1 - η * (wvAntiPgdIterates η u₀ (fun i ↦ ξ i ω) j).2 ^ 2)) * D + (d : ℝ) * σ ^ 2) ∂μ := by
      refine integral_mono_ae hZ_sq_int (hP0_int.add (integrable_const _)) ?_
      filter_upwards [hae_good] with ω ⟨hv, hu⟩
      exact wvAntiPgd_z_norm_sq_le_prod hD hα hη hσ_v hσ_u hu₀ (fun j ↦ ξ j ω) hv hu k
    rw [integral_add hP0_int (integrable_const _), integral_mul_const, integral_const,
      probReal_univ, one_smul] at hmono
    nlinarith [wvAntiPgd_prod_integral_le hD hα hη hσ_v hσ_u hu₀ hξ k]
  have hsum_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2 + ‖noiseU (ξ k ω)‖ ^ 2) μ :=
    hZ_sq_int.add hnu_sq_int
  simp_rw [hexp]
  rw [integral_add hsum_int hcross_int, integral_add hZ_sq_int hnu_sq_int,
    hcross_zero, add_zero, hξU.integral_norm_sq k]
  linarith

/-- **Theorem 3.1 Part 2 — Asymptotic Anti-PGD upper bound** (`thm:main_tube` item 2,
`eq:thm_wv_antiPGD`): for the exact unclamped Anti-PGD dynamics,
`limsup 𝔼[‖u_k‖ ^ 2] ≤ 2 * d * σ ^ 2 ≤ α * D`. -/
theorem wvAntiPgd_limsup_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_pos : 0 < σ ^ 2) (hσ_v : σ ^ 2 ≤ D / (8 * α)) (hσ_u : (d : ℝ) * σ ^ 2 ≤ α * D / 2)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) :
    Filter.limsup (fun k ↦ ∫ ω, ‖(wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ)
        Filter.atTop ≤ 2 * (d : ℝ) * σ ^ 2 ∧
      Filter.limsup (fun k ↦ ∫ ω, ‖(wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ)
        Filter.atTop ≤ α * D := by
  have hα0 : 0 < α := hα.1; have hη_pos : 0 < η := by rw [hη]; positivity
  have h1m0 : 0 ≤ 1 - η * σ ^ 2 := by
    have h1 : η * σ ^ 2 ≤ 1 / 16 := by
      calc
        η * σ ^ 2 ≤ (α / (2 * D)) * (D / (8 * α)) := by rw [hη]; gcongr
        _ = 1 / 16 := by field_simp [hD.ne', hα0.ne']; ring
    linarith
  let U : ℕ → ℝ := fun k ↦ (1 - η * σ ^ 2) ^ (k - 1) * D + 2 * (d : ℝ) * σ ^ 2
  have hU_tendsto : Tendsto U atTop (𝓝 (2 * (d : ℝ) * σ ^ 2)) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h1m0 (by nlinarith [mul_pos hη_pos hσ_pos])
    simpa [U] using ((hpow.comp (tendsto_sub_atTop_nat 1)).mul_const D).add tendsto_const_nhds
  have hev : ∀ᶠ k in atTop,
      ∫ ω, ‖(wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ ≤ U k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa [U] using wvAntiPgd_second_moment_le hD hα hη hσ_v hσ_u hu₀ hξ m
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ ∫ ω, ‖(wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ) :=
    Filter.isCoboundedUnder_le_of_le atTop fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hle1 : Filter.limsup (fun k ↦ ∫ ω, ‖(wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ)
      atTop ≤ 2 * (d : ℝ) * σ ^ 2 := by
    have h := Filter.limsup_le_limsup hev hcob hU_tendsto.isBoundedUnder_le
    rwa [hU_tendsto.limsup_eq] at h
  exact ⟨hle1, hle1.trans (by linarith)⟩

/-! ### 5. Corollary 3.1: Trace of the Hessian -/

/-- **Corollary 3.1 Part 1 — Anti-PGD Hessian trace upper bound** (`corollary:main_tube`):
`limsup 𝔼[Δ L(w^anti_k)] ≤ 18 * d * σ ^ 2 ≤ 9 * α * D ≤ 16 * α * D`, which is strictly smaller
than the initial Hessian trace `Δ L(u₀, 0) = D` whenever `α < 1 / 16`. -/
theorem wvAntiPgd_hessian_trace_limsup_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_pos : 0 < σ ^ 2) (hσ_v : σ ^ 2 ≤ D / (8 * α)) (hσ_u : (d : ℝ) * σ ^ 2 ≤ α * D / 2)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) :
    Filter.limsup (fun k ↦ ∫ ω,
        Δ wideningValleyLoss (WithLp.toLp 2 (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k)) ∂μ)
        Filter.atTop ≤ 18 * (d : ℝ) * σ ^ 2 ∧
      Filter.limsup (fun k ↦ ∫ ω,
        Δ wideningValleyLoss (WithLp.toLp 2 (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k)) ∂μ)
        Filter.atTop ≤ 16 * α * D ∧
      (α < 1 / 16 →
        Filter.limsup (fun k ↦ ∫ ω,
          Δ wideningValleyLoss (WithLp.toLp 2 (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k)) ∂μ)
          Filter.atTop < Δ wideningValleyLoss (WithLp.toLp 2 (u₀, (0 : ℝ)))) := by
  have hα0 : 0 < α := hα.1; have hη_pos : 0 < η := by rw [hη]; positivity
  have hae_good := (ae_all_iff.mpr fun j ↦ noiseV_ae_abs hξ j).and
    (ae_all_iff.mpr fun j ↦ (noiseU_isSymmetricBernoulliNoise hξ).ae_norm_sq j)
  have h1m0 : 0 ≤ 1 - η * σ ^ 2 := by
    have h1 : η * σ ^ 2 ≤ 1 / 16 := by
      calc
        η * σ ^ 2 ≤ (α / (2 * D)) * (D / (8 * α)) := by rw [hη]; gcongr
        _ = 1 / 16 := by field_simp [hD.ne', hα0.ne']; ring
    linarith
  let U : ℕ → ℝ := fun k ↦ (1 - η * σ ^ 2) ^ (k - 1) * D + 18 * (d : ℝ) * σ ^ 2
  have hU_tendsto : Tendsto U atTop (𝓝 (18 * (d : ℝ) * σ ^ 2)) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h1m0 (by nlinarith [mul_pos hη_pos hσ_pos])
    simpa [U] using ((hpow.comp (tendsto_sub_atTop_nat 1)).mul_const D).add tendsto_const_nhds
  have hev : ∀ᶠ k in atTop,
      ∫ ω, Δ wideningValleyLoss (WithLp.toLp 2 (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k)) ∂μ ≤
        U k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rcases wvAntiPgdIterates_factor η u₀ (m + 1) with ⟨Fk, hFkm, hFkeq⟩
    have hp_meas : Measurable (fun ω ↦ wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) (m + 1)) := by
      rw [show (fun ω ↦ wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) (m + 1)) =
        Fk ∘ (fun ω (i : Fin (m + 1)) ↦ ξ i.1 ω) by funext ω; exact hFkeq (fun i ↦ ξ i ω)]
      exact hFkm.comp (measurable_pi_iff.mpr fun i ↦ hξ.measurable_vec i.1)
    have hv_ae : ∀ᵐ ω ∂μ, (d : ℝ) * (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) (m + 1)).2 ^ 2 ≤
        16 * (d : ℝ) * σ ^ 2 := by
      filter_upwards [hae_good] with ω ⟨hv, hu⟩
      have h1 := pow_le_pow_left₀ (abs_nonneg _)
        (wvAntiPgd_v_abs_le_pointwise hD hα hη hσ_v hσ_u hu₀ (fun j ↦ ξ j ω) hv hu (m + 1)).1 2
      rw [sq_abs, mul_pow, sq_abs] at h1; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hv_int : Integrable (fun ω ↦
        (d : ℝ) * (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) (m + 1)).2 ^ 2) μ :=
      Integrable.of_bound
        (measurable_const.mul ((measurable_snd.comp hp_meas).pow_const 2)).aestronglyMeasurable
        (16 * (d : ℝ) * σ ^ 2) (by
          filter_upwards [hv_ae] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hω)
    have hu_int : Integrable (fun ω ↦
        ‖(wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) (m + 1)).1‖ ^ 2) μ :=
      Integrable.of_bound
        ((measurable_fst.comp hp_meas).norm.pow_const 2).aestronglyMeasurable (3 * D) (by
          filter_upwards [hae_good] with ω ⟨hv, hu⟩
          set u := (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) (m + 1)).1
          set z := u - noiseU (ξ m ω)
          have hz : ‖z‖ ^ 2 ≤ D := (wvAntiPgd_pointwise_invariant hD hα hη hσ_v hσ_u hu₀
            (fun j ↦ ξ j ω) hv hu m).1
          have htri : ‖u‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖noiseU (ξ m ω)‖ ^ 2 := by
            rw [show u = z + noiseU (ξ m ω) by simp [z]]
            have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z (noiseU (ξ m ω))) 2
            nlinarith [sq_nonneg (‖z‖ - ‖noiseU (ξ m ω)‖)]
          rw [hu m] at htri; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hα.2])
    have hv_le : ∫ ω, (d : ℝ) * (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) (m + 1)).2 ^ 2 ∂μ ≤
        16 * (d : ℝ) * σ ^ 2 :=
      (integral_mono_ae hv_int (integrable_const _) hv_ae).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    simp_rw [wideningValley_laplacian_eq]; rw [integral_add hv_int hu_int]
    have hu_le := wvAntiPgd_second_moment_le hD hα hη hσ_v hσ_u hu₀ hξ m
    dsimp only [U]; simp only [Nat.add_sub_cancel]; linarith
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ ∫ ω,
        Δ wideningValleyLoss (WithLp.toLp 2 (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k)) ∂μ) :=
    Filter.isCoboundedUnder_le_of_le atTop fun k ↦ by
      simp_rw [wideningValley_laplacian_eq]; exact integral_nonneg fun ω ↦ by positivity
  have hle1 : Filter.limsup (fun k ↦ ∫ ω,
      Δ wideningValleyLoss (WithLp.toLp 2 (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k)) ∂μ)
      atTop ≤ 18 * (d : ℝ) * σ ^ 2 := by
    have h := Filter.limsup_le_limsup hev hcob hU_tendsto.isBoundedUnder_le
    rwa [hU_tendsto.limsup_eq] at h
  have hle2 : Filter.limsup (fun k ↦ ∫ ω,
      Δ wideningValleyLoss (WithLp.toLp 2 (wvAntiPgdIterates η u₀ (fun j ↦ ξ j ω) k)) ∂μ)
      atTop ≤ 16 * α * D := hle1.trans (by nlinarith)
  refine ⟨hle1, hle2, fun hα16 ↦ ?_⟩
  rw [wideningValley_laplacian_eq]; change Filter.limsup _ _ < (d : ℝ) * (0 : ℝ) ^ 2 + ‖u₀‖ ^ 2
  rw [hu₀]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  nlinarith

/-- **Corollary 3.1 Part 2 — Clamped PGD Hessian trace lower bound** (`corollary:main_tube`):
when `4 / α ^ 4 ≤ d`, `liminf 𝔼[Δ L(w^pgd_clamped_k)] ≥ D / α > D = Δ L(u₀, 0)`. -/
theorem wvPgdClamped_hessian_trace_liminf_ge {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α D η σ : ℝ}
    (hD : 0 < D) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η = α / (2 * D))
    (hσ_pos : 0 < σ ^ 2) (hσ_hi : σ ^ 2 ≤ α ^ 3 * D / 2) (hd : (4 : ℝ) / α ^ 4 ≤ d)
    {u₀ : Euc d} (hu₀ : ‖u₀‖ ^ 2 = D)
    {ξ : ℕ → Ω → Euc (d + 1)} (hξ : IsSymmetricBernoulliNoise μ σ ξ) :
    D / α ≤ Filter.liminf (fun k ↦ ∫ ω,
        Δ wideningValleyLoss (WithLp.toLp 2 (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k)) ∂μ)
        Filter.atTop ∧
      Δ wideningValleyLoss (WithLp.toLp 2 (u₀, (0 : ℝ))) < Filter.liminf (fun k ↦ ∫ ω,
        Δ wideningValleyLoss (WithLp.toLp 2 (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k)) ∂μ)
        Filter.atTop := by
  have hα0 : 0 < α := hα.1; have hα1 : α < 1 := hα.2
  have hae_v := ae_all_iff.mpr fun j ↦ noiseV_ae_abs hξ j
  rcases wvPgdClamped_second_moment_le_const hD hα hη hσ_pos hσ_hi hu₀ hξ with ⟨M, hM⟩
  have hstep_le : ∀ k,
      ∫ ω, ‖(wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).1‖ ^ 2 ∂μ ≤
        ∫ ω, Δ wideningValleyLoss
          (WithLp.toLp 2 (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k)) ∂μ := fun k ↦ by
    rcases wvPgdClamped_step_identity hD hα hη hσ_hi u₀ hξ k with ⟨_, _, hu_int, _, hv_int, _⟩
    simp_rw [wideningValley_laplacian_eq]; rw [integral_add hv_int hu_int]
    have hv0 : 0 ≤ ∫ ω, (d : ℝ) * (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).2 ^ 2 ∂μ :=
      integral_nonneg fun ω ↦ by positivity
    linarith
  have htr_le : ∀ k,
      ∫ ω, Δ wideningValleyLoss
        (WithLp.toLp 2 (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k)) ∂μ ≤
        (d : ℝ) * (2 * |σ| / α ^ 2) ^ 2 + M := fun k ↦ by
    rcases wvPgdClamped_step_identity hD hα hη hσ_hi u₀ hξ k with ⟨_, _, hu_int, _, hv_int, _⟩
    simp_rw [wideningValley_laplacian_eq]; rw [integral_add hv_int hu_int]
    have hv_le : ∫ ω, (d : ℝ) * (wvPgdClampedIterates α η u₀ (fun j ↦ ξ j ω) k).2 ^ 2 ∂μ ≤
        (d : ℝ) * (2 * |σ| / α ^ 2) ^ 2 :=
      (integral_mono_ae hv_int (integrable_const _) (by
        filter_upwards [hae_v] with ω hv
        have h1 := pow_le_pow_left₀ (abs_nonneg _)
          (wvPgdClamped_v_abs_le_pointwise hα u₀ (fun j ↦ ξ j ω) hv k (η := η)) 2
        rw [sq_abs] at h1; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d))).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    linarith [hM k]
  have hlim_le := Filter.liminf_le_liminf (Eventually.of_forall hstep_le)
    (Filter.isBoundedUnder_of ⟨0, fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _⟩)
    (Filter.isCoboundedUnder_ge_of_le atTop htr_le)
  have hgt := lt_of_lt_of_le (wvPgdClamped_liminf_gt hD hα hη hσ_pos hσ_hi hd hu₀ hξ) hlim_le
  refine ⟨hgt.le, ?_⟩
  rw [wideningValley_laplacian_eq]; change (d : ℝ) * (0 : ℝ) ^ 2 + ‖u₀‖ ^ 2 < _
  rw [hu₀]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  exact lt_trans (by rw [lt_div_iff₀ hα0]; nlinarith) hgt

/-! ### 6. Section 3.4: Linear Network with One Hidden Unit -/

/-- **Section 3.4 — Linear network with one hidden unit** (`subsec:wv_sparse`, `eq:sparse_loss`,
with the exact coefficient `-v` on the cross-term): under isotropic empirical covariance
`(1 / M) ∑_i x^i_a x^i_b = δ_{ab}` and uncorrelated spurious features
`(1 / M) ∑_i y^i x^i_{m+j} = 0`, the squared loss decomposes into the target-variance constant,
a linear interaction over the relevant features `0 .. m - 1`, and the widening valley term
`(1 / 2) * v ^ 2 * ‖u‖ ^ 2`. -/
theorem linearNetwork_oneHiddenUnit_loss_eq {M m d : ℕ} (hM : 0 < M)
    (x : Fin M → Euc (m + d)) (y : Fin M → ℝ) (u : Euc (m + d)) (v : ℝ)
    (hiso : ∀ a b : Fin (m + d),
      (1 / (M : ℝ)) * ∑ i : Fin M, x i a * x i b = if a = b then 1 else 0)
    (hsparse : ∀ j : Fin d,
      (1 / (M : ℝ)) * ∑ i : Fin M, y i * x i (Fin.natAdd m j) = 0) :
    (1 / (2 * (M : ℝ))) * ∑ i : Fin M, (y i - v * ⟪u, x i⟫_ℝ) ^ 2 =
      (1 / (2 * (M : ℝ))) * ∑ i : Fin M, (y i) ^ 2 -
        v * (∑ j : Fin m, u (Fin.castAdd d j) *
          ((1 / (M : ℝ)) * ∑ i : Fin M, y i * x i (Fin.castAdd d j))) +
        (1 / 2 : ℝ) * v ^ 2 * ‖u‖ ^ 2 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hinner : ∀ i : Fin M, ⟪u, x i⟫_ℝ = ∑ a : Fin (m + d), u a * x i a := fun i ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
  have hcross : (1 / (M : ℝ)) * ∑ i : Fin M, y i * ⟪u, x i⟫_ℝ =
      ∑ j : Fin m, u (Fin.castAdd d j) *
        ((1 / (M : ℝ)) * ∑ i : Fin M, y i * x i (Fin.castAdd d j)) := by
    have h1 : ∑ i : Fin M, y i * ⟪u, x i⟫_ℝ =
        ∑ a : Fin (m + d), ∑ i : Fin M, y i * (u a * x i a) := by
      simp_rw [show ∀ i : Fin M, y i * ⟪u, x i⟫_ℝ = ∑ a : Fin (m + d), y i * (u a * x i a) from
        fun i ↦ by rw [hinner i, Finset.mul_sum]]
      exact Finset.sum_comm
    rw [h1, Finset.mul_sum, Fin.sum_univ_add]
    have hzero : ∑ j : Fin d, (1 / (M : ℝ)) *
        ∑ i : Fin M, y i * (u (Fin.natAdd m j) * x i (Fin.natAdd m j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [show ∑ i : Fin M, y i * (u (Fin.natAdd m j) * x i (Fin.natAdd m j)) =
          u (Fin.natAdd m j) * ∑ i : Fin M, y i * x i (Fin.natAdd m j) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
          ← mul_assoc, mul_comm (1 / (M : ℝ)), mul_assoc, hsparse j, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ∑ i : Fin M, y i * (u (Fin.castAdd d j) * x i (Fin.castAdd d j)) =
      u (Fin.castAdd d j) * ∑ i : Fin M, y i * x i (Fin.castAdd d j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    ring
  have hquad : (1 / (M : ℝ)) * ∑ i : Fin M, ⟪u, x i⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
    have hsq : ∀ i : Fin M, ⟪u, x i⟫_ℝ ^ 2 =
        ∑ a : Fin (m + d), ∑ b : Fin (m + d), (u a * u b) * (x i a * x i b) := fun i ↦ by
      rw [hinner i, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hswap : ∑ i : Fin M, ⟪u, x i⟫_ℝ ^ 2 =
        ∑ a : Fin (m + d), ∑ b : Fin (m + d), ∑ i : Fin M, (u a * u b) * (x i a * x i b) := by
      simp_rw [hsq]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ a : Fin (m + d),
        (1 / (M : ℝ)) * ∑ b : Fin (m + d), ∑ i : Fin M, (u a * u b) * (x i a * x i b) =
          u a ^ 2 := fun a ↦ by
      rw [Finset.mul_sum]
      simp_rw [show ∀ b : Fin (m + d),
          (1 / (M : ℝ)) * ∑ i : Fin M, (u a * u b) * (x i a * x i b) =
            if a = b then u a ^ 2 else 0 from fun b ↦ by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (M : ℝ)), mul_assoc, hiso a b]
        split_ifs with hab
        · subst hab; ring
        · ring]
      simp
    simp_rw [hterm]; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hexpand : ∑ i : Fin M, (y i - v * ⟪u, x i⟫_ℝ) ^ 2 =
      (∑ i : Fin M, y i ^ 2) - 2 * v * (∑ i : Fin M, y i * ⟪u, x i⟫_ℝ) +
        v ^ 2 * (∑ i : Fin M, ⟪u, x i⟫_ℝ ^ 2) := by
    simp_rw [show ∀ i : Fin M, (y i - v * ⟪u, x i⟫_ℝ) ^ 2 =
        y i ^ 2 - (2 * v) * (y i * ⟪u, x i⟫_ℝ) + v ^ 2 * ⟪u, x i⟫_ℝ ^ 2 from fun i ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, show (1 / (2 * (M : ℝ))) * ((∑ i : Fin M, y i ^ 2) -
      2 * v * (∑ i : Fin M, y i * ⟪u, x i⟫_ℝ) + v ^ 2 * (∑ i : Fin M, ⟪u, x i⟫_ℝ ^ 2)) =
      (1 / (2 * (M : ℝ))) * (∑ i : Fin M, y i ^ 2) -
        v * ((1 / (M : ℝ)) * ∑ i : Fin M, y i * ⟪u, x i⟫_ℝ) +
        (1 / 2 : ℝ) * v ^ 2 * ((1 / (M : ℝ)) * ∑ i : Fin M, ⟪u, x i⟫_ℝ ^ 2) by
    field_simp [hM0], hcross, hquad]

/-! ### 7. Joint Non-Vacuity Witness -/

/-- **Joint non-vacuity witness**: all hypotheses of Theorem 3.1 (Parts 1 and 2) and Corollary 3.1
are jointly satisfied by `d = 64`, `α = 1 / 2`, `D = 1`, `η = 1 / 4`, `σ = 1 / 32`,
`u₀ = EuclideanSpace.single 0 1`, and the canonical Bernoulli probability space
`canonicalBernoulliMeasure (64 + 1)`. -/
theorem exists_wideningValley_witness :
    ∃ (d : ℕ) (α D η σ : ℝ) (u₀ : Euc d),
      0 < D ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ η = α / (2 * D) ∧ 0 < σ ^ 2 ∧
      σ ^ 2 ≤ α ^ 3 * D / 2 ∧ σ ^ 2 ≤ D / (8 * α) ∧
      (d : ℝ) * σ ^ 2 ≤ α * D / 2 ∧ (4 : ℝ) / α ^ 4 ≤ d ∧ ‖u₀‖ ^ 2 = D ∧
      IsSymmetricBernoulliNoise (canonicalBernoulliMeasure (d + 1)) σ
        (canonicalBernoulliNoise (d + 1) σ) := by
  refine ⟨64, 1 / 2, 1, 1 / 4, 1 / 32, EuclideanSpace.single 0 1, ?_, ⟨by norm_num, by norm_num⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, by simp, isSymmetricBernoulliNoise_canonical (64 + 1) (1 / 32)⟩ <;>
    norm_num

end

end Papers.arxiv_2202_02831
