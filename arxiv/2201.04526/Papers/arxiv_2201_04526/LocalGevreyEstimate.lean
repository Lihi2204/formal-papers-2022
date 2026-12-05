module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Papers.arxiv_2201_04526.FormalComposition
public import Papers.arxiv_2201_04526.GevreyResummation
import PaperLib.Analysis.Asymptotics.GevreyBorel.AnalyticBorelTransform
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Shrinking-Domain Uniform Gevrey-1 Estimates for Normalised Systems

Formalizes Step 2 of the proof of Theorem 2 (`project.tex`, lines 630–712) of `arXiv:2201.04526v4`
together with the recursive formal-solution structure of a normalised system (`project.tex`,
lines 427–450, 521–523, 667–670):

- `exists_lipschitz_of_differentiableOn_ball`: uniform Cauchy–Lipschitz estimate in `y` on
  `Metric.closedBall 0 ρ` (`ρ < R`) for a bounded holomorphic map on `U ×ˢ S ×ˢ Metric.ball 0 R`.
- `shrinkingDomain` and its openness, inclusion, monotonicity, and spatial Cauchy estimate.
- `normalisedFormalSystem` and `normalisedFormalCoeff`: recursive formal perturbative solution
  of a normalised system `ℏ V g = g + ℏ G(x, ℏ, g)`, equivalence with `IsFormalSolution`,
  existence, and uniqueness on open `U`.
- `pow_mul_factorial_le_exp_mul_factorial`: elementary factorial-exponential inequality
  used in the shrinking-domain uniform Gevrey-1 estimate (`LocalGevreyEstimateMain`).
-/

public section

open Asymptotics Filter Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

open Finset (range sum_congr sum_le_sum sum_range_succ sum_range_succ')

section CauchyLipschitz

/-- Cauchy–Lipschitz estimate in `y` (`project.tex:599`): if `G_an` is holomorphic and bounded by
`C_bd` on `U ×ˢ S ×ˢ Metric.ball 0 R`, then for any `ρ < R`, `G_an` is uniformly Lipschitz in `y`
on `Metric.closedBall 0 ρ`. -/
theorem exists_lipschitz_of_differentiableOn_ball {N : ℕ} {U S : Set ℂ} {R ρ C_bd : ℝ}
    (hρR : ρ < R) {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_diff : DifferentiableOn ℂ G_an (U ×ˢ (S ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hG_bd : ∀ p ∈ U ×ˢ (S ×ˢ Metric.ball (0 : Fin N → ℂ) R), ‖G_an p‖ ≤ C_bd) :
    ∃ L > (0 : ℝ), ∀ x ∈ U, ∀ ℏ ∈ S,
      ∀ y₁ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
      ∀ y₂ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
        ‖G_an (x, ℏ, y₁) - G_an (x, ℏ, y₂)‖ ≤ L * ‖y₁ - y₂‖ := by
  let C' : ℝ := max C_bd 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRρ : 0 < R - ρ := sub_pos.mpr hρR
  refine ⟨2 * C' / (R - ρ), by positivity, fun x hx ℏ hh y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  let φ : (Fin N → ℂ) → (Fin N → ℂ) := fun y ↦ G_an (x, ℏ, y)
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : Fin N → ℂ) R) :=
    hG_diff.comp ((differentiableOn_const x).prodMk ((differentiableOn_const ℏ).prodMk
      differentiableOn_id)) fun _ hy ↦ ⟨hx, hh, hy⟩
  have hsub : ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
      Metric.ball y (R - ρ) ⊆ Metric.ball (0 : Fin N → ℂ) R := fun y hy w hw ↦ by
    rw [Metric.mem_ball] at hw ⊢
    rw [Metric.mem_closedBall] at hy
    linarith [dist_triangle w y 0]
  have hφ_at : ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) ρ, DifferentiableAt ℂ φ y := fun y hy ↦
    (hφ_diff.mono (hsub y hy)).differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hRρ))
  have hfderiv_bd : ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
      ‖fderiv ℂ φ y‖ ≤ 2 * C' / (R - ρ) := fun y hy ↦
    TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (hφ_diff.mono (hsub y hy)) hRρ fun w hw ↦
      (hG_bd (x, ℏ, w) ⟨hx, hh, hsub y hy hw⟩).trans (le_max_left C_bd 1)
  simpa only [norm_sub_rev] using (convex_closedBall (0 : Fin N →
    ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le
    hφ_at hfderiv_bd hy₂ hy₁

end CauchyLipschitz

section ShrinkingDomain

/-- Shrinking spatial domain family `D_j` (`project.tex:641-646`): for `j < n`, the open
`d * (1 - j / n)`-neighbourhood of `U₀`; for `j ≥ n`, `U₀` itself. -/
@[expose] noncomputable def shrinkingDomain (U₀ : Set ℂ) (d : ℝ) (n j : ℕ) : Set ℂ :=
  if j < n then ⋃ w ∈ U₀, Metric.ball w (d * (1 - (j : ℝ) / n)) else U₀

@[simp, grind =]
theorem shrinkingDomain_of_lt {U₀ : Set ℂ} {d : ℝ} {n j : ℕ} (hjn : j < n) :
    shrinkingDomain U₀ d n j = ⋃ w ∈ U₀, Metric.ball w (d * (1 - (j : ℝ) / n)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hjn h

@[simp, grind =]
theorem shrinkingDomain_of_le {U₀ : Set ℂ} {d : ℝ} {n j : ℕ} (hnj : n ≤ j) :
    shrinkingDomain U₀ d n j = U₀ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hnj.not_gt

@[grind =]
theorem shrinkingDomain_n (U₀ : Set ℂ) (d : ℝ) (n : ℕ) :
    shrinkingDomain U₀ d n n = U₀ :=
  shrinkingDomain_of_le le_rfl

theorem isOpen_shrinkingDomain {U₀ : Set ℂ} (hU₀ : IsOpen U₀) (d : ℝ) (n j : ℕ) :
    IsOpen (shrinkingDomain U₀ d n j) := by
  by_cases hjn : j < n
  · rw [shrinkingDomain_of_lt hjn]
    exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  · rw [shrinkingDomain_of_le (not_lt.mp hjn)]
    exact hU₀

theorem shrinkingDomain_subset {U₀ U : Set ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hU₀d : ∀ w ∈ U₀, Metric.closedBall w d ⊆ U) (n j : ℕ) :
    shrinkingDomain U₀ d n j ⊆ U := by
  intro x hx
  by_cases hjn : j < n
  · rw [shrinkingDomain_of_lt hjn, mem_iUnion₂] at hx
    rcases hx with ⟨w, hw, hxw⟩
    have hrad : d * (1 - (j : ℝ) / n) ≤ d := by
      have hdiv : 0 ≤ (j : ℝ) / n := div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg n)
      nlinarith
    exact hU₀d w hw (Metric.ball_subset_closedBall (Metric.ball_subset_ball hrad hxw))
  · rw [shrinkingDomain_of_le (not_lt.mp hjn)] at hx
    exact hU₀d x hx (Metric.mem_closedBall_self hd)

theorem subset_shrinkingDomain {U₀ : Set ℂ} {d : ℝ} (hd : 0 < d) (n j : ℕ) :
    U₀ ⊆ shrinkingDomain U₀ d n j := by
  intro w hw
  by_cases hjn : j < n
  · rw [shrinkingDomain_of_lt hjn, mem_iUnion₂]
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hjn)
    have hrad : 0 < d * (1 - (j : ℝ) / n) := by
      have hdiv : (j : ℝ) / n < 1 := (div_lt_one hn).mpr (Nat.cast_lt.mpr hjn)
      exact mul_pos hd (sub_pos.mpr hdiv)
    exact ⟨w, hw, Metric.mem_ball_self hrad⟩
  · rwa [shrinkingDomain_of_le (not_lt.mp hjn)]

theorem ball_subset_shrinkingDomain {U₀ : Set ℂ} {d : ℝ} {n j : ℕ} (hjn : j < n)
    {x : ℂ} (hx : x ∈ shrinkingDomain U₀ d n (j + 1)) :
    Metric.ball x (d / n) ⊆ shrinkingDomain U₀ d n j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hjn)
  rw [shrinkingDomain_of_lt hjn]
  intro y hy
  rw [Metric.mem_ball] at hy
  rw [mem_iUnion₂]
  by_cases hj1 : j + 1 < n
  · rw [shrinkingDomain_of_lt hj1, mem_iUnion₂] at hx
    rcases hx with ⟨w, hw, hxw⟩
    rw [Metric.mem_ball] at hxw
    refine ⟨w, hw, Metric.mem_ball.mpr ?_⟩
    have hcalc : d / n + d * (1 - ((j + 1 : ℕ) : ℝ) / n) = d * (1 - (j : ℝ) / n) := by
      push_cast; field_simp [hn0]; ring
    linarith [dist_triangle y x w]
  · have hnj : n = j + 1 := by omega
    rw [shrinkingDomain_of_le (not_lt.mp hj1)] at hx
    refine ⟨x, hx, Metric.mem_ball.mpr ?_⟩
    have hcalc : d / n = d * (1 - (j : ℝ) / n) := by
      subst hnj; push_cast; field_simp [hn0]; ring
    rwa [← hcalc]

theorem shrinkingDomain_mono {U₀ : Set ℂ} {d : ℝ} (hd : 0 < d) (n j : ℕ) :
    shrinkingDomain U₀ d n (j + 1) ⊆ shrinkingDomain U₀ d n j := by
  intro x hx
  by_cases hjn : j < n
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hjn)
    exact ball_subset_shrinkingDomain hjn hx (Metric.mem_ball_self (div_pos hd hn))
  · rw [shrinkingDomain_of_le (by omega)] at hx
    rwa [shrinkingDomain_of_le (not_lt.mp hjn)]

/-- Spatial Cauchy estimate for derivatives (`project.tex:648-653`): if `v` is holomorphic on
`D_j` with `‖v u‖ ≤ M_v`, then `‖deriv (fun u ↦ v u i) x‖ ≤ (2 / d) * n * M_v` on `D_{j+1}`. -/
theorem norm_deriv_le_of_mem_shrinkingDomain {N : ℕ} {U₀ : Set ℂ} {d M_v : ℝ} {n j : ℕ}
    (hd : 0 < d) (hjn : j < n) {v : ℂ → Fin N → ℂ}
    (hv_diff : DifferentiableOn ℂ v (shrinkingDomain U₀ d n j))
    (hv_bd : ∀ u ∈ shrinkingDomain U₀ d n j, ‖v u‖ ≤ M_v)
    {x : ℂ} (hx : x ∈ shrinkingDomain U₀ d n (j + 1)) (i : Fin N) :
    ‖deriv (fun u ↦ v u i) x‖ ≤ (2 / d) * (n : ℝ) * M_v := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hjn)
  have hr : 0 < d / n := div_pos hd hn
  have hball : Metric.ball x (d / n) ⊆ shrinkingDomain U₀ d n j :=
    ball_subset_shrinkingDomain hjn hx
  have hvi_diff : DifferentiableOn ℂ (fun u ↦ v u i) (Metric.ball x (d / n)) :=
    ((differentiableOn_pi.mp hv_diff) i).mono hball
  have hvi_bd : ∀ u ∈ Metric.ball x (d / n), ‖v u i‖ ≤ M_v := fun u hu ↦
    (norm_le_pi_norm (v u) i).trans (hv_bd u (hball hu))
  have hfc := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hvi_diff hr hvi_bd
  rw [← norm_deriv_eq_norm_fderiv] at hfc
  refine hfc.trans_eq ?_
  field_simp [hd.ne', hn.ne']

/-- Spatial Cauchy estimate weighted by `(lam i x)⁻¹` (`project.tex:648-653`). -/
theorem norm_inv_mul_deriv_le_of_mem_shrinkingDomain {N : ℕ} {U₀ : Set ℂ} {d A_lam M_v : ℝ}
    {n j : ℕ} (hd : 0 < d) (hjn : j < n) {lam : Fin N → ℂ → ℂ} {v : ℂ → Fin N → ℂ}
    (hlam_bd : ∀ i, ∀ u ∈ shrinkingDomain U₀ d n (j + 1), ‖(lam i u)⁻¹‖ ≤ A_lam)
    (hv_diff : DifferentiableOn ℂ v (shrinkingDomain U₀ d n j))
    (hv_bd : ∀ u ∈ shrinkingDomain U₀ d n j, ‖v u‖ ≤ M_v)
    {x : ℂ} (hx : x ∈ shrinkingDomain U₀ d n (j + 1)) (i : Fin N) :
    ‖(lam i x)⁻¹ * deriv (fun u ↦ v u i) x‖ ≤ (2 * A_lam / d) * (n : ℝ) * M_v := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hjn)
  have hMv : 0 ≤ M_v :=
    (norm_nonneg (v x)).trans (hv_bd x (ball_subset_shrinkingDomain hjn hx
      (Metric.mem_ball_self (div_pos hd hn))))
  have hderiv := norm_deriv_le_of_mem_shrinkingDomain hd hjn hv_diff hv_bd hx i
  rw [norm_mul]
  calc ‖(lam i x)⁻¹‖ * ‖deriv (fun u ↦ v u i) x‖
      ≤ A_lam * ((2 / d) * (n : ℝ) * M_v) :=
        mul_le_mul (hlam_bd i x hx) hderiv (norm_nonneg _)
          ((norm_nonneg (lam i x)⁻¹).trans (hlam_bd i x hx))
    _ = (2 * A_lam / d) * (n : ℝ) * M_v := by ring

end ShrinkingDomain

section NormalisedFormalSolution

/-- Formal right-hand side corresponding to the normalised system
`ℏ ∂_x g_i = λ_i(x) g_i + ℏ λ_i(x) G_i(x, ℏ, g)` (`project.tex:439-449`). -/
@[expose] def normalisedFormalSystem {N : ℕ}
    (G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (lam : Fin N → ℂ → ℂ) :
    ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)
  | 0 => fun p i ↦ lam i p.1 * p.2 i
  | k + 1 => fun p i ↦ lam i p.1 * G_ser k p i

@[simp, grind =]
theorem normalisedFormalSystem_zero {N : ℕ}
    (G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (lam : Fin N → ℂ → ℂ) (p : ℂ × (Fin N → ℂ)) :
    normalisedFormalSystem G_ser lam 0 p = fun i ↦ lam i p.1 * p.2 i :=
  rfl

@[simp, grind =]
theorem normalisedFormalSystem_succ {N : ℕ}
    (G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (lam : Fin N → ℂ → ℂ) (k : ℕ)
    (p : ℂ × (Fin N → ℂ)) :
    normalisedFormalSystem G_ser lam (k + 1) p = fun i ↦ lam i p.1 * G_ser k p i :=
  rfl

theorem differentiableOn_normalisedFormalSystem {N : ℕ} {U : Set ℂ} {Y : Set (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {lam : Fin N → ℂ → ℂ}
    (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) U)
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Y)) (k : ℕ) :
    DifferentiableOn ℂ (normalisedFormalSystem G_ser lam k) (U ×ˢ Y) := by
  cases k with
  | zero =>
    refine differentiableOn_pi.mpr fun i ↦ ?_
    have h1 : DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) ↦ lam i p.1) (U ×ˢ Y) :=
      (hlam_diff i).comp differentiableOn_fst fun _ hp ↦ hp.1
    have h2 : DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) ↦ p.2 i) (U ×ˢ Y) :=
      (differentiableOn_pi.mp (differentiableOn_snd (s := U ×ˢ Y))) i
    exact h1.mul h2
  | succ k =>
    refine differentiableOn_pi.mpr fun i ↦ ?_
    have h1 : DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) ↦ lam i p.1) (U ×ˢ Y) :=
      (hlam_diff i).comp differentiableOn_fst fun _ hp ↦ hp.1
    have h2 : DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) ↦ G_ser k p i) (U ×ˢ Y) :=
      (differentiableOn_pi.mp (hG_ser k)) i
    exact h1.mul h2

private noncomputable def normalisedFormalPrefix {N : ℕ}
    (G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (lam : Fin N → ℂ → ℂ) :
    ℕ → ℕ → ℂ → (Fin N → ℂ)
  | 0 => fun _ _ ↦ 0
  | n + 1 => fun k ↦
      if k ≤ n then normalisedFormalPrefix G_ser lam n k
      else if k = n + 1 then fun x i ↦
        (lam i x)⁻¹ * deriv (fun u ↦ normalisedFormalPrefix G_ser lam n n u i) x -
          formalComposeCoeff G_ser (normalisedFormalPrefix G_ser lam n) n x i
      else fun _ _ ↦ 0

private theorem normalisedFormalPrefix_eq_of_le {N : ℕ}
    (G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (lam : Fin N → ℂ → ℂ) {m n k : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ n) :
    normalisedFormalPrefix G_ser lam n k = normalisedFormalPrefix G_ser lam m k := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hkn : k ≤ n := hkm.trans hmn'
      simp only [normalisedFormalPrefix, ite_eq_left_iff.mpr fun h ↦ absurd hkn h]
      exact ih hmn'

/-- Explicit recursive formal power series coefficients `g_ser` of a normalised system
`ℏ V g = g + ℏ G(x, ℏ, g)` (`project.tex:522, 667-670`). -/
noncomputable def normalisedFormalCoeff {N : ℕ}
    (G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (lam : Fin N → ℂ → ℂ) (n : ℕ) :
    ℂ → (Fin N → ℂ) :=
  normalisedFormalPrefix G_ser lam n n

@[simp]
theorem normalisedFormalCoeff_zero {N : ℕ}
    (G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (lam : Fin N → ℂ → ℂ) (x : ℂ) :
    normalisedFormalCoeff G_ser lam 0 x = 0 := by
  unfold normalisedFormalCoeff normalisedFormalPrefix
  rfl

theorem normalisedFormalCoeff_succ {N : ℕ}
    (G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (lam : Fin N → ℂ → ℂ) (n : ℕ) (x : ℂ)
    (i : Fin N) :
    normalisedFormalCoeff G_ser lam (n + 1) x i =
      (lam i x)⁻¹ * deriv (fun u ↦ normalisedFormalCoeff G_ser lam n u i) x -
        formalComposeCoeff G_ser (normalisedFormalCoeff G_ser lam) n x i := by
  have hlow :
      formalComposeCoeff G_ser (normalisedFormalPrefix G_ser lam n) n x =
        formalComposeCoeff G_ser (normalisedFormalCoeff G_ser lam) n x :=
    formalComposeCoeff_congr_upto fun j hj ↦ by
      rw [normalisedFormalCoeff, normalisedFormalPrefix_eq_of_le G_ser lam le_rfl hj]
  change normalisedFormalPrefix G_ser lam (n + 1) (n + 1) x i = _
  simp only [normalisedFormalPrefix, Nat.not_succ_le_self, ↓reduceIte]
  rw [hlow]
  rfl

/-- Iterated derivative of a `ContDiffAt` map composed on the left with a continuous linear map. -/
theorem continuousLinearMap_iteratedDeriv_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
    {g : ℂ → E} {x : ℂ} {n : ℕ} (hg : ContDiffAt ℂ n g x) :
    iteratedDeriv n (L ∘ g) x = L (iteratedDeriv n g x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hg le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ← iteratedDeriv_eq_iteratedFDeriv]

/-- Holomorphy of `formalComposeCoeff G_ser f n` on an open set `X₀ ⊆ X` when `G_ser` is
holomorphic on `X ×ˢ Y` and `f 0, ..., f n` are holomorphic on `X₀` with `f 0 x ∈ Y`. -/
theorem differentiableOn_formalComposeCoeff {N : ℕ} {X X₀ : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hX : IsOpen X) (hX₀ : IsOpen X₀) (hY : IsOpen Y) (hsub : X₀ ⊆ X)
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG : ∀ k, DifferentiableOn ℂ (G_ser k) (X ×ˢ Y))
    {f : ℕ → ℂ → (Fin N → ℂ)} {n : ℕ}
    (hf : ∀ j ≤ n, DifferentiableOn ℂ (f j) X₀) (hf0 : ∀ x ∈ X₀, f 0 x ∈ Y) :
    DifferentiableOn ℂ (formalComposeCoeff G_ser f n) X₀ := by
  let F' : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ) := fun k p ↦
    match k with
    | 0 => 0
    | k + 1 => G_ser k p
  have hF' : ∀ k, DifferentiableOn ℂ (F' k) (X ×ˢ Y) := fun k ↦ by
    cases k with
    | zero => exact differentiableOn_const _
    | succ k => exact hG k
  have hd := differentiableOn_formalComposeLower hX hX₀ hY hsub hF' hf hf0
  refine hd.congr fun x _ ↦ ?_
  rw [formalComposeLower_def, formalComposeCoeff_def]
  have hz : iteratedDeriv (n + 1) (fun _ : ℂ ↦ (0 : Fin N → ℂ)) 0 = 0 :=
    iteratedDeriv_fun_const_zero
  simp only [F', hz, smul_zero, zero_add]
  refine sum_congr rfl fun k _ ↦ ?_
  simp [show n + 1 - (k + 1) = n - k by omega]

theorem formalComposeCoeff_normalisedFormalSystem_zero {N : ℕ}
    (G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (lam : Fin N → ℂ → ℂ)
    (f : ℕ → ℂ → (Fin N → ℂ)) (x : ℂ) (i : Fin N) :
    formalComposeCoeff (normalisedFormalSystem G_ser lam) f 0 x i = lam i x * f 0 x i := by
  rw [formalComposeCoeff_zero, normalisedFormalSystem_zero]

theorem formalComposeCoeff_normalisedFormalSystem_succ {N : ℕ} {U : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hY : IsOpen Y) {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Y)) (lam : Fin N → ℂ → ℂ)
    {f : ℕ → ℂ → (Fin N → ℂ)} {x : ℂ} (hx : x ∈ U) (hf0 : f 0 x ∈ Y) (n : ℕ) (i : Fin N) :
    formalComposeCoeff (normalisedFormalSystem G_ser lam) f (n + 1) x i =
      lam i x * f (n + 1) x i + lam i x * formalComposeCoeff G_ser f n x i := by
  rw [formalComposeCoeff_def, Finset.sum_range_succ']
  simp only [Nat.sub_zero, show ∀ k : ℕ, n + 1 - (k + 1) = n - k from fun k ↦ by omega]
  have hhead :
      (((n + 1).factorial : ℂ)⁻¹ • iteratedDeriv (n + 1)
          (fun h : ℂ ↦ normalisedFormalSystem G_ser lam 0
            (x, ∑ j ∈ range (n + 1 + 1), h ^ j • f j x)) 0) i =
        lam i x * f (n + 1) x i := by
    let p_i : ℂ → ℂ := fun h ↦ ∑ j ∈ range (n + 1 + 1), h ^ j * (lam i x * f j x i)
    have hcomp :
        (fun h : ℂ ↦ (normalisedFormalSystem G_ser lam 0
            (x, ∑ j ∈ range (n + 1 + 1), h ^ j • f j x)) i) = p_i := by
      ext h
      simp only [normalisedFormalSystem_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, p_i]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    have hp_deriv : iteratedDeriv (n + 1) p_i 0 =
        ((n + 1).factorial : ℂ) * (lam i x * f (n + 1) x i) := by
      have hcd : ∀ j ∈ range (n + 1 + 1),
          ContDiffAt ℂ (n + 1) (fun h : ℂ ↦ h ^ j * (lam i x * f j x i)) 0 := fun j _ ↦
        ((analyticAt_id.pow j).mul analyticAt_const).contDiffAt.of_le le_top
      have hproj : iteratedDeriv (n + 1) p_i 0 =
          ∑ j ∈ range (n + 1 + 1), iteratedDeriv (n + 1)
            (fun h : ℂ ↦ h ^ j * (lam i x * f j x i)) 0 := by
        simpa [p_i] using iteratedDeriv_fun_sum hcd
      rw [hproj]
      have hterm : ∀ j ∈ range (n + 1 + 1),
          iteratedDeriv (n + 1) (fun h : ℂ ↦ h ^ j * (lam i x * f j x i)) 0 =
            if n + 1 = j then ((n + 1).factorial : ℂ) * (lam i x * f (n + 1) x i) else 0 := by
        intro j _
        rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
        split_ifs with hnj
        · subst hnj; rfl
        · simp
      rw [sum_congr rfl hterm]
      simp_rw [eq_comm (a := n + 1)]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_range]
    have hcd_sys : ContDiffAt ℂ (n + 1) (fun h : ℂ ↦
        normalisedFormalSystem G_ser lam 0 (x, ∑ j ∈ range (n + 1 + 1), h ^ j • f j x)) 0 := by
      have hsum_an : AnalyticAt ℂ (fun h : ℂ ↦ ∑ j ∈ range (n + 1 + 1), h ^ j • f j x) 0 :=
        Finset.analyticAt_fun_sum _ fun j _ ↦ (analyticAt_id.pow j).smul analyticAt_const
      let diag₀ : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) := ContinuousLinearMap.pi fun j ↦
        lam j x • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) j
      have hfn : (fun h : ℂ ↦
          normalisedFormalSystem G_ser lam 0 (x, ∑ j ∈ range (n + 1 + 1), h ^ j • f j x)) =
            fun h : ℂ ↦ diag₀ (∑ j ∈ range (n + 1 + 1), h ^ j • f j x) := by
        ext h j
        simp only [normalisedFormalSystem_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          diag₀, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
          ContinuousLinearMap.proj_apply, Finset.mul_sum]
      rw [hfn]
      exact ((diag₀.analyticAt _).comp hsum_an).contDiffAt.of_le le_top
    have hproj_i :
        (iteratedDeriv (n + 1) (fun h : ℂ ↦ normalisedFormalSystem G_ser lam 0
            (x, ∑ j ∈ range (n + 1 + 1), h ^ j • f j x)) 0) i =
          iteratedDeriv (n + 1) (fun h : ℂ ↦ (normalisedFormalSystem G_ser lam 0
            (x, ∑ j ∈ range (n + 1 + 1), h ^ j • f j x)) i) 0 :=
      (continuousLinearMap_iteratedDeriv_comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i) hcd_sys).symm
    simp only [Pi.smul_apply, smul_eq_mul, hproj_i, hcomp, hp_deriv]
    have hfac : ((n + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    field_simp [hfac]
  let diag : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) :=
    ContinuousLinearMap.pi fun j ↦
      lam j x • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) j
  have htail :
      (∑ k ∈ range (n + 1), ((n - k).factorial : ℂ)⁻¹ • iteratedDeriv (n - k)
          (fun h : ℂ ↦ normalisedFormalSystem G_ser lam (k + 1)
            (x, ∑ j ∈ range (n - k + 1), h ^ j • f j x)) 0) i =
        lam i x * formalComposeCoeff G_ser f n x i := by
    rw [formalComposeCoeff_def, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    let q : ℂ → Fin N → ℂ := fun h ↦ ∑ j ∈ range (n - k + 1), h ^ j • f j x
    have hq_an : AnalyticAt ℂ q 0 :=
      Finset.analyticAt_fun_sum _ fun j _ ↦ (analyticAt_id.pow j).smul analyticAt_const
    have hq0 : q 0 = f 0 x := by
      simp only [q]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [zero_pow hj]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    have hGk_an : AnalyticAt ℂ (G_ser k) (x, q 0) :=
      (hG_ser k).analyticAt_of_finiteDimensional ((hU.prod hY).mem_nhds ⟨hx, hq0 ▸ hf0⟩)
    have hg_cd : ContDiffAt ℂ (n - k) (fun h : ℂ ↦ G_ser k (x, q h)) 0 :=
      ((hGk_an.comp_of_eq (analyticAt_const.prod hq_an) rfl).contDiffAt).of_le le_top
    have heq :
        (fun h : ℂ ↦ normalisedFormalSystem G_ser lam (k + 1) (x, q h)) =
          diag ∘ fun h : ℂ ↦ G_ser k (x, q h) := by
      ext h j
      simp [diag]
    rw [heq, continuousLinearMap_iteratedDeriv_comp diag hg_cd]
    simp only [Pi.smul_apply, smul_eq_mul, diag, ContinuousLinearMap.pi_apply,
      FunLike.coe_smul, ContinuousLinearMap.proj_apply]
    ring
  simp only [Pi.add_apply]
  rw [htail, hhead, add_comm]

/-- Equivalence between `IsFormalSolution U (Metric.ball 0 R) (normalisedFormalSystem G_ser lam)`
and the explicit recursive equations (`project.tex:522, 667-670`). -/
theorem isFormalSolution_normalisedFormalSystem_iff {N : ℕ} {U : Set ℂ} (hU : IsOpen U) {R : ℝ}
    (hR : 0 < R) {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin N → ℂ) R))
    {lam : Fin N → ℂ → ℂ} (hlam_ne : ∀ i, ∀ x ∈ U, lam i x ≠ 0)
    {g_ser : ℕ → ℂ → (Fin N → ℂ)} :
    IsFormalSolution U (Metric.ball (0 : Fin N → ℂ) R)
        (normalisedFormalSystem G_ser lam) g_ser ↔
      (∀ n, DifferentiableOn ℂ (g_ser n) U) ∧
        (∀ x ∈ U, g_ser 0 x = 0) ∧
        (∀ n, ∀ x ∈ U, ∀ i,
          g_ser (n + 1) x i =
            (lam i x)⁻¹ * deriv (fun u ↦ g_ser n u i) x -
              formalComposeCoeff G_ser g_ser n x i) := by
  constructor
  · intro ⟨_, _, hdiff, hg0_mem, hsol⟩
    have hg0 : ∀ x ∈ U, g_ser 0 x = 0 := fun x hx ↦ by
      ext i
      have h0 := congrFun (hsol x hx).1 i
      rw [formalComposeCoeff_normalisedFormalSystem_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hlam_ne i x hx)
    refine ⟨hdiff, hg0, fun n x hx i ↦ ?_⟩
    have hderiv_i : deriv (g_ser n) x i = deriv (fun u ↦ g_ser n u i) x := by
      have hcd : DifferentiableAt ℂ (g_ser n) x := (hdiff n).differentiableAt (hU.mem_nhds hx)
      exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ)
        i).hasFDerivAt.comp_hasDerivAt x hcd.hasDerivAt).deriv).symm
    have hrec := congrFun ((hsol x hx).2 n) i
    rw [formalComposeCoeff_normalisedFormalSystem_succ hU Metric.isOpen_ball hG_ser lam hx
      (hg0_mem x hx), hderiv_i] at hrec
    have hne : lam i x ≠ 0 := hlam_ne i x hx
    have hsum : g_ser (n + 1) x i + formalComposeCoeff G_ser g_ser n x i =
        (lam i x)⁻¹ * deriv (fun u ↦ g_ser n u i) x := by
      rw [eq_inv_mul_iff_mul_eq₀ hne, hrec]
      ring
    exact eq_sub_of_add_eq hsum
  · intro ⟨hdiff, hg0, hrec⟩
    have hg0_mem : ∀ x ∈ U, g_ser 0 x ∈ Metric.ball (0 : Fin N → ℂ) R := fun x hx ↦ by
      rw [hg0 x hx]
      exact Metric.mem_ball_self hR
    refine ⟨hU, Metric.isOpen_ball, hdiff, hg0_mem, fun x hx ↦ ⟨?_, fun n ↦ ?_⟩⟩
    · ext i
      simp [formalComposeCoeff_normalisedFormalSystem_zero, hg0 x hx]
    · ext i
      have hderiv_i : deriv (g_ser n) x i = deriv (fun u ↦ g_ser n u i) x := by
        have hcd : DifferentiableAt ℂ (g_ser n) x := (hdiff n).differentiableAt (hU.mem_nhds hx)
        exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ)
          i).hasFDerivAt.comp_hasDerivAt x hcd.hasDerivAt).deriv).symm
      rw [formalComposeCoeff_normalisedFormalSystem_succ hU Metric.isOpen_ball hG_ser lam hx
        (hg0_mem x hx), hderiv_i, hrec n x hx i]
      have hne : lam i x ≠ 0 := hlam_ne i x hx
      field_simp [hne]
      ring

/-- Every coefficient `normalisedFormalCoeff G_ser lam n` is holomorphic on `U`. -/
theorem differentiableOn_normalisedFormalCoeff {N : ℕ} {U : Set ℂ} (hU : IsOpen U) {R : ℝ}
    (hR : 0 < R) {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {lam : Fin N → ℂ → ℂ}
    (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) U)
    (hlam_ne : ∀ i, ∀ x ∈ U, lam i x ≠ 0)
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin N → ℂ) R))
    (n : ℕ) :
    DifferentiableOn ℂ (normalisedFormalCoeff G_ser lam n) U := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  cases n with
  | zero => exact differentiableOn_const _
  | succ m =>
    have heq :
        normalisedFormalCoeff G_ser lam (m + 1) = fun x i ↦
          (lam i x)⁻¹ * deriv (fun u ↦ normalisedFormalCoeff G_ser lam m u i) x -
            formalComposeCoeff G_ser (normalisedFormalCoeff G_ser lam) m x i := by
      ext x i
      exact normalisedFormalCoeff_succ G_ser lam m x i
    rw [heq]
    have hm_diff : DifferentiableOn ℂ (normalisedFormalCoeff G_ser lam m) U :=
      ih m (Nat.lt_succ_self m)
    have hcomp_diff :
        DifferentiableOn ℂ (formalComposeCoeff G_ser (normalisedFormalCoeff G_ser lam) m) U :=
      differentiableOn_formalComposeCoeff hU hU Metric.isOpen_ball Subset.rfl hG_ser
        (fun j hj ↦ ih j (Nat.lt_succ_of_le hj)) fun x _ ↦ Metric.mem_ball_self hR
    refine differentiableOn_pi.mpr fun i ↦ ?_
    have hlam_inv : DifferentiableOn ℂ (fun x ↦ (lam i x)⁻¹) U :=
      (hlam_diff i).inv (hlam_ne i)
    have hderiv_diff :
        DifferentiableOn ℂ (fun x ↦ deriv (fun u ↦ normalisedFormalCoeff G_ser lam m u i) x) U :=
      ((differentiableOn_pi.mp hm_diff) i).deriv hU
    exact (hlam_inv.mul hderiv_diff).sub ((differentiableOn_pi.mp hcomp_diff) i)

/-- **Existence of the formal solution for a normalised system** (`project.tex:522`). -/
theorem isFormalSolution_normalisedFormalCoeff {N : ℕ} {U : Set ℂ} (hU : IsOpen U) {R : ℝ}
    (hR : 0 < R) {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {lam : Fin N → ℂ → ℂ}
    (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) U)
    (hlam_ne : ∀ i, ∀ x ∈ U, lam i x ≠ 0)
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin N → ℂ) R)) :
    IsFormalSolution U (Metric.ball (0 : Fin N → ℂ) R)
      (normalisedFormalSystem G_ser lam) (normalisedFormalCoeff G_ser lam) :=
  (isFormalSolution_normalisedFormalSystem_iff hU hR hG_ser hlam_ne).mpr
    ⟨differentiableOn_normalisedFormalCoeff hU hR hlam_diff hlam_ne hG_ser,
      fun x _ ↦ normalisedFormalCoeff_zero G_ser lam x,
      fun n x _ i ↦ normalisedFormalCoeff_succ G_ser lam n x i⟩

/-- **Uniqueness of the formal solution for a normalised system on any open domain `U`**
(`project.tex:522`). -/
theorem eqOn_normalisedFormalCoeff_of_isFormalSolution {N : ℕ} {U : Set ℂ} (hU : IsOpen U) {R : ℝ}
    (hR : 0 < R) {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (U ×ˢ Metric.ball (0 : Fin N → ℂ) R))
    {lam : Fin N → ℂ → ℂ} (hlam_ne : ∀ i, ∀ x ∈ U, lam i x ≠ 0)
    {g_ser : ℕ → ℂ → (Fin N → ℂ)}
    (hg_ser : IsFormalSolution U (Metric.ball (0 : Fin N → ℂ) R)
      (normalisedFormalSystem G_ser lam) g_ser) (n : ℕ) :
    Set.EqOn (g_ser n) (normalisedFormalCoeff G_ser lam n) U := by
  obtain ⟨_, hg0, hrec⟩ :=
    (isFormalSolution_normalisedFormalSystem_iff hU hR hG_ser hlam_ne).mp hg_ser
  induction n using Nat.strong_induction_on with | ind n ih =>
  cases n with
  | zero =>
    intro x hx
    rw [hg0 x hx, normalisedFormalCoeff_zero]
  | succ m =>
    intro x hx
    ext i
    rw [hrec m x hx i, normalisedFormalCoeff_succ]
    have hderiv_eq :
        deriv (fun u ↦ g_ser m u i) x =
          deriv (fun u ↦ normalisedFormalCoeff G_ser lam m u i) x := by
      have hev : (fun u ↦ g_ser m u i) =ᶠ[𝓝 x]
          fun u ↦ normalisedFormalCoeff G_ser lam m u i :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun u hu ↦
          congrFun (ih m (Nat.lt_succ_self m) hu) i
      exact hev.deriv_eq
    have hcomp_eq :
        formalComposeCoeff G_ser g_ser m x =
          formalComposeCoeff G_ser (normalisedFormalCoeff G_ser lam) m x :=
      formalComposeCoeff_congr_upto fun j hj ↦ ih j (Nat.lt_succ_of_le hj) hx
    rw [hderiv_eq, hcomp_eq]

end NormalisedFormalSolution

section ElementaryCombinatorics

/-- Elementary factorial–exponential inequality (`project.tex:708`): for `k ≤ n`,
`n ^ (n - k) * k! ≤ exp (n - k) * n!`. -/
theorem pow_mul_factorial_le_exp_mul_factorial {n k : ℕ} (hkn : k ≤ n) :
    (n : ℝ) ^ (n - k) * (k.factorial : ℝ) ≤ Real.exp (n - k) * (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · obtain rfl : k = 0 := Nat.le_zero.mp hkn
    simp
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hbase : (n : ℝ) ^ n ≤ Real.exp n * (n.factorial : ℝ) := by
    have hsum_le : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n := by
      have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
          ∑ m ∈ range (n + 1), (n : ℝ) ^ m / (m.factorial : ℝ) :=
        Finset.single_le_sum (f := fun m ↦ (n : ℝ) ^ m / (m.factorial : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      exact hterm.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1))
    exact (div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos)).mp hsum_le
  let a : ℕ → ℝ := fun j ↦ (j.factorial : ℝ) * (Real.exp 1 / n) ^ j
  have ha0_le_han : a 0 ≤ a n := by
    have ha0 : a 0 = 1 := by simp [a]
    have han : 1 ≤ a n := by
      dsimp [a]
      rw [div_pow, ← Real.exp_nat_mul, mul_one, ← mul_div_assoc, mul_comm (n.factorial : ℝ)]
      exact (one_le_div (pow_pos hn n)).mpr hbase
    linarith
  have ha_step (j : ℕ) : a (j + 1) = ((j + 1 : ℕ) : ℝ) * (Real.exp 1 / n) * a j := by
    dsimp [a]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring
  have ha_le : a k ≤ a n := by
    by_cases hcond : 1 ≤ ((k + 1 : ℕ) : ℝ) * (Real.exp 1 / n)
    · have hmono : ∀ m, k ≤ m → a k ≤ a m := by
        intro m hm
        induction m with
        | zero =>
          obtain rfl : k = 0 := Nat.le_zero.mp hm
          exact le_rfl
        | succ m ihm =>
          rcases eq_or_lt_of_le hm with rfl | hkm
          · exact le_rfl
          · have hm_ge : k ≤ m := Nat.lt_succ_iff.mp hkm
            have hstep_ge : 1 ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 / n) := by
              have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.succ_le_succ hm_ge
              exact hcond.trans (mul_le_mul_of_nonneg_right hcast (by positivity))
            have h1 : a m ≤ a (m + 1) := by
              rw [ha_step]
              exact le_mul_of_one_le_left (by positivity) hstep_ge
            exact (ihm hm_ge).trans h1
      exact hmono n hkn
    · push Not at hcond
      have hdec : ∀ m, m ≤ k → a m ≤ a 0 := by
        intro m hm
        induction m with
        | zero => exact le_rfl
        | succ m ihm =>
          have hstep_le : ((m + 1 : ℕ) : ℝ) * (Real.exp 1 / n) ≤ 1 := by
            have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_succ_of_le hm
            exact (mul_le_mul_of_nonneg_right hcast (by positivity)).trans hcond.le
          have h1 : a (m + 1) ≤ a m := by
            rw [ha_step]
            exact mul_le_of_le_one_left (by positivity) hstep_le
          exact h1.trans (ihm (Nat.le_of_succ_le hm))
      exact (hdec k le_rfl).trans ha0_le_han
  have hmul : (n : ℝ) ^ n / Real.exp 1 ^ k * a k ≤ (n : ℝ) ^ n / Real.exp 1 ^ k * a n :=
    mul_le_mul_of_nonneg_left ha_le (by positivity)
  have hlhs : (n : ℝ) ^ n / Real.exp 1 ^ k * a k = (n : ℝ) ^ (n - k) * (k.factorial : ℝ) := by
    dsimp [a]
    rw [div_pow, ← pow_sub_mul_pow (n : ℝ) hkn]
    field_simp [he.ne', hn.ne']
  have hrhs : (n : ℝ) ^ n / Real.exp 1 ^ k * a n = Real.exp (n - k) * (n.factorial : ℝ) := by
    dsimp [a]
    rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one, mul_one, Real.exp_sub]
    field_simp [(Real.exp_pos _).ne', hn.ne']
  linarith

end ElementaryCombinatorics

end Papers.arxiv_2201_04526
