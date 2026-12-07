module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v5),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_00265.SimilarityIntegrability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 3.4 (Part I): Degasperis–Procesi ($b = 3$) Painlevé III & Table 2

Formalization of Section 3, Example 3.4 (lines 984–1086) of Lucy E. Barnes and Andrew N. W. Hone,
*"Similarity reductions of peakon equations: the $b$-family"* (`arXiv:2201.00265v5`):
* **Painlevé III `(0, 4a/3, 1, -1)` transformation**: localization, global
  equivalence on `(0, ∞)`, lift lemma, and discrete reflection symmetry $(P, a) \mapsto (-P, -a)$.
* **Bäcklund transformations $w^{(1)}, w^{(2)}$**: composite shifts
  $(\alpha, \beta) \mapsto (\alpha, \beta + 4)$ and inverse shifts $\beta \mapsto \beta - 4$.
* **Table 2**: rational solutions and $P_{3n}$ lifts for
  $a \in \{0, \pm 3, \pm 6, \pm 9\}$, joint non-vacuity, ramp asymptotics, and counterexample to the
  printed `-192000\ze^3` coefficient at $a = 9$.

For the Bessel-0 cylinder hierarchy ($a = 3n + 3/2$) and Remark 3.5 ($b = -1$), see
`Papers.arxiv_2201_00265.DegasperisProcesiBessel`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2201_00265

/-! ### Private polynomial and rational derivative helpers -/

private lemma hd_poly6_r (f f' : ℝ → ℝ) (c₆ c₅ c₄ c₃ c₂ c₁ c₀ : ℝ)
    (hf : ∀ x, f x = c₆ * x ^ 6 + c₅ * x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 +
      c₂ * x ^ 2 + c₁ * x + c₀)
    (hf' : ∀ x, f' x = 6 * c₆ * x ^ 5 + 5 * c₅ * x ^ 4 + 4 * c₄ * x ^ 3 +
      3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁) (θ : ℝ) : HasDerivAt f (f' θ) θ :=
  (((((((hasDerivAt_pow 6 θ).const_mul c₆).fun_add ((hasDerivAt_pow 5 θ).const_mul c₅)).fun_add
    ((hasDerivAt_pow 4 θ).const_mul c₄)).fun_add ((hasDerivAt_pow 3 θ).const_mul c₃)).fun_add
    ((hasDerivAt_pow 2 θ).const_mul c₂)).fun_add ((hasDerivAt_id' θ).const_mul c₁)).add_const c₀
    |>.congr_of_eventuallyEq (Eventually.of_forall hf) |>.congr_deriv (by rw [hf']; ring)

private lemma hasDerivAt_fun_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y) ^ 2) (2 * f x * f') x := (hf.pow 2).congr_deriv (by ring)

private lemma hasDerivAt_polyProd2 {P P' P'' Q Q' Q'' : ℝ → ℝ}
    (hP : ∀ θ, HasDerivAt P (P' θ) θ) (hP' : ∀ θ, HasDerivAt P' (P'' θ) θ)
    (hQ : ∀ θ, HasDerivAt Q (Q' θ) θ) (hQ' : ∀ θ, HasDerivAt Q' (Q'' θ) θ) :
    (∀ θ, HasDerivAt (fun x ↦ P x * Q x) (P' θ * Q θ + P θ * Q' θ) θ) ∧
      (∀ θ, HasDerivAt (fun x ↦ P' x * Q x + P x * Q' x)
        (P'' θ * Q θ + 2 * P' θ * Q' θ + P θ * Q'' θ) θ) :=
  ⟨fun θ ↦ ((hP θ).fun_mul (hQ θ)).congr_deriv (by ring),
   fun θ ↦ (((hP' θ).fun_mul (hQ θ)).fun_add ((hP θ).fun_mul (hQ' θ))).congr_deriv (by ring)⟩

private lemma rational_second_deriv {N N' N'' M M' M'' : ℝ → ℝ}
    (hN : ∀ θ, HasDerivAt N (N' θ) θ) (hN' : ∀ θ, HasDerivAt N' (N'' θ) θ)
    (hM : ∀ θ, HasDerivAt M (M' θ) θ) (hM' : ∀ θ, HasDerivAt M' (M'' θ) θ)
    {ζ : ℝ} (hMζ : M ζ ≠ 0) :
    DifferentiableAt ℝ (fun x ↦ N x / M x) ζ ∧ DifferentiableAt ℝ (deriv (fun x ↦ N x / M x)) ζ ∧
      deriv (fun x ↦ N x / M x) ζ = (N' ζ * M ζ - N ζ * M' ζ) / (M ζ) ^ 2 ∧
      deriv (deriv (fun x ↦ N x / M x)) ζ =
        ((N'' ζ * M ζ - N ζ * M'' ζ) * M ζ - 2 * M' ζ * (N' ζ * M ζ - N ζ * M' ζ)) /
          (M ζ) ^ 3 := by
  have hq : deriv (fun x ↦ N x / M x) =ᶠ[𝓝 ζ] fun θ ↦ (N' θ * M θ - N θ * M' θ) / (M θ) ^ 2 :=
    eventually_of_mem ((hM ζ).continuousAt.eventually_ne hMζ) fun _ hM0 ↦
      ((hN _).fun_div (hM _) hM0).deriv
  have hnum_d : HasDerivAt (fun θ ↦ N' θ * M θ - N θ * M' θ) (N'' ζ * M ζ - N ζ * M'' ζ) ζ :=
    (((hN' ζ).fun_mul (hM ζ)).fun_sub ((hN ζ).fun_mul (hM' ζ))).congr_deriv (by ring)
  have hd2 := hnum_d.fun_div (hasDerivAt_fun_sq (hM ζ)) (pow_ne_zero 2 hMζ)
  refine ⟨((hN ζ).fun_div (hM ζ) hMζ).differentiableAt,
    hd2.differentiableAt.congr_of_eventuallyEq hq, hq.self_of_nhds, ?_⟩
  rw [hq.deriv_eq, hd2.deriv]; field_simp [hMζ]

private lemma hd_lin2 (c θ : ℝ) : HasDerivAt (fun x ↦ 2 * x + c) 2 θ := by
  simpa using ((hasDerivAt_id' θ).const_mul 2).add_const c

private lemma hd_lin2_sub (c θ : ℝ) : HasDerivAt (fun x ↦ 2 * x - c) 2 θ := by
  simpa using ((hasDerivAt_id' θ).const_mul 2).sub_const c

private abbrev dpW9P (b₂ b₁ b₀ θ : ℝ) : ℝ := 8 * θ ^ 3 + b₂ * θ ^ 2 + b₁ * θ + b₀
private abbrev dpW9P' (b₂ b₁ θ : ℝ) : ℝ := 24 * θ ^ 2 + 2 * b₂ * θ + b₁
private abbrev dpW9P'' (b₂ θ : ℝ) : ℝ := 48 * θ + 2 * b₂
private abbrev dpW9Q (c₅ c₄ c₃ c₂ c₁ c₀ θ : ℝ) : ℝ :=
  64 * θ ^ 6 + c₅ * θ ^ 5 + c₄ * θ ^ 4 + c₃ * θ ^ 3 + c₂ * θ ^ 2 + c₁ * θ + c₀
private abbrev dpW9Q' (c₅ c₄ c₃ c₂ c₁ θ : ℝ) : ℝ :=
  384 * θ ^ 5 + 5 * c₅ * θ ^ 4 + 4 * c₄ * θ ^ 3 + 3 * c₃ * θ ^ 2 + 2 * c₂ * θ + c₁
private abbrev dpW9Q'' (c₅ c₄ c₃ c₂ θ : ℝ) : ℝ :=
  1920 * θ ^ 4 + 20 * c₅ * θ ^ 3 + 12 * c₄ * θ ^ 2 + 6 * c₃ * θ + 2 * c₂

private lemma dpW9P_deriv (b₂ b₁ b₀ : ℝ) :
    (∀ θ, HasDerivAt (dpW9P b₂ b₁ b₀) (dpW9P' b₂ b₁ θ) θ) ∧
      (∀ θ, HasDerivAt (dpW9P' b₂ b₁) (dpW9P'' b₂ θ) θ) :=
  ⟨hd_poly6_r _ _ 0 0 0 8 b₂ b₁ b₀ (fun _ ↦ by ring) (fun _ ↦ by ring),
   hd_poly6_r _ _ 0 0 0 0 24 (2 * b₂) b₁ (fun _ ↦ by ring) (fun _ ↦ by ring)⟩

private lemma dpW9Q_deriv (c₅ c₄ c₃ c₂ c₁ c₀ : ℝ) :
    (∀ θ, HasDerivAt (dpW9Q c₅ c₄ c₃ c₂ c₁ c₀) (dpW9Q' c₅ c₄ c₃ c₂ c₁ θ) θ) ∧
      (∀ θ, HasDerivAt (dpW9Q' c₅ c₄ c₃ c₂ c₁) (dpW9Q'' c₅ c₄ c₃ c₂ θ) θ) :=
  ⟨hd_poly6_r _ _ 64 c₅ c₄ c₃ c₂ c₁ c₀ (fun _ ↦ by ring) (fun _ ↦ by ring),
   hd_poly6_r _ _ 0 384 (5 * c₅) (4 * c₄) (3 * c₃) (2 * c₂) c₁ (fun _ ↦ by ring) (fun _ ↦ by ring)⟩

private lemma dpW9PQ_deriv (b₂ b₁ b₀ c₅ c₄ c₃ c₂ c₁ c₀ : ℝ) :
    (∀ θ, HasDerivAt (fun x ↦ dpW9P b₂ b₁ b₀ x * dpW9Q c₅ c₄ c₃ c₂ c₁ c₀ x)
      (dpW9P' b₂ b₁ θ * dpW9Q c₅ c₄ c₃ c₂ c₁ c₀ θ +
        dpW9P b₂ b₁ b₀ θ * dpW9Q' c₅ c₄ c₃ c₂ c₁ θ) θ) ∧
    (∀ θ, HasDerivAt (fun x ↦ dpW9P' b₂ b₁ x * dpW9Q c₅ c₄ c₃ c₂ c₁ c₀ x +
        dpW9P b₂ b₁ b₀ x * dpW9Q' c₅ c₄ c₃ c₂ c₁ x)
      (dpW9P'' b₂ θ * dpW9Q c₅ c₄ c₃ c₂ c₁ c₀ θ + 2 * dpW9P' b₂ b₁ θ * dpW9Q' c₅ c₄ c₃ c₂ c₁ θ +
        dpW9P b₂ b₁ b₀ θ * dpW9Q'' c₅ c₄ c₃ c₂ θ) θ) :=
  hasDerivAt_polyProd2 (dpW9P_deriv b₂ b₁ b₀).1 (dpW9P_deriv b₂ b₁ b₀).2
    (dpW9Q_deriv c₅ c₄ c₃ c₂ c₁ c₀).1 (dpW9Q_deriv c₅ c₄ c₃ c₂ c₁ c₀).2

private lemma tendsto_invPoly6 (a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    Tendsto (fun ζ : ℝ ↦ a₆ + a₅ * ζ⁻¹ + a₄ * ζ⁻¹ ^ 2 + a₃ * ζ⁻¹ ^ 3 +
      a₂ * ζ⁻¹ ^ 4 + a₁ * ζ⁻¹ ^ 5 + a₀ * ζ⁻¹ ^ 6) atTop (𝓝 a₆) := by
  have hp (k : ℕ) (hk : k ≠ 0) : Tendsto (fun x : ℝ ↦ x⁻¹ ^ k) atTop (𝓝 0) := by
    simpa only [zero_pow hk] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).pow k
  have hc := tendsto_const_nhds (x := a₆) (f := (atTop : Filter ℝ))
  simpa only [mul_zero, add_zero] using ((((((hc.add
    (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).add
    (tendsto_const_nhds.mul (hp 2 (by omega)))).add
    (tendsto_const_nhds.mul (hp 3 (by omega)))).add
    (tendsto_const_nhds.mul (hp 4 (by omega)))).add
    (tendsto_const_nhds.mul (hp 5 (by omega)))).add (tendsto_const_nhds.mul (hp 6 (by omega))))

private lemma tendsto_invPoly3 (a₃ a₂ a₁ a₀ : ℝ) :
    Tendsto (fun ζ : ℝ ↦ a₃ + a₂ * ζ⁻¹ + a₁ * ζ⁻¹ ^ 2 + a₀ * ζ⁻¹ ^ 3) atTop (𝓝 a₃) := by
  simpa only [zero_mul, add_zero] using tendsto_invPoly6 a₃ a₂ a₁ a₀ 0 0 0

private lemma tendsto_invPoly1 (a₁ a₀ : ℝ) :
    Tendsto (fun ζ : ℝ ↦ a₁ + a₀ * ζ⁻¹) atTop (𝓝 a₁) := by
  simpa only [zero_mul, add_zero] using tendsto_invPoly3 a₁ a₀ 0 0

/-! ### 3.8 Example 3.4: Degasperis–Procesi ($b = 3$), Painlevé III, and Table 2 -/

/-- Rescaled Painlevé III independent variable $\zeta = 4 (Z / 3)^{3/4}$. -/
def dpToPainleveZeta (Z : ℝ) : ℝ := 4 * (Z / 3) ^ (3 / 4 : ℝ)

@[simp, grind =] theorem dpToPainleveZeta_apply (Z : ℝ) :
    dpToPainleveZeta Z = 4 * (Z / 3) ^ (3 / 4 : ℝ) := by rfl

/-- Rescaled Painlevé III dependent variable $w(\zeta) = (\zeta / 4)^{-1/3} P(3 (\zeta /
4)^{4/3})$. -/
def dpToPainleveW (P : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ((ζ / 4) ^ (1 / 3 : ℝ))⁻¹ * P (3 * (ζ / 4) ^ (4 / 3 : ℝ))

@[simp, grind =] theorem dpToPainleveW_apply (P : ℝ → ℝ) (ζ : ℝ) :
    dpToPainleveW P ζ = ((ζ / 4) ^ (1 / 3 : ℝ))⁻¹ * P (3 * (ζ / 4) ^ (4 / 3 : ℝ)) := by rfl

/-- Positivity of $Z(\zeta) = 3 (\zeta / 4)^{4/3}$ for $\zeta > 0$. -/
theorem dp_Z_pos {ζ : ℝ} (hζ : 0 < ζ) : 0 < 3 * (ζ / 4) ^ (4 / 3 : ℝ) :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hζ (by norm_num)) _)

private lemma dp_zeta_pos {Z : ℝ} (hZ : 0 < Z) : 0 < dpToPainleveZeta Z := by
  rw [dpToPainleveZeta_apply]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hZ (by norm_num)) _)

private lemma continuous_dpToPainleveZeta : Continuous dpToPainleveZeta := by
  rw [show dpToPainleveZeta = fun Z : ℝ ↦ 4 * (Z / 3) ^ (3 / 4 : ℝ) from
    funext dpToPainleveZeta_apply]
  exact continuous_const.mul ((continuous_id.div_const 3).rpow_const fun _ ↦ Or.inr (by norm_num))

private lemma dp_zeta_inv_Z {Z : ℝ} (hZ : 0 < Z) :
    3 * (dpToPainleveZeta Z / 4) ^ (4 / 3 : ℝ) = Z := by
  rw [show dpToPainleveZeta Z / 4 = (Z / 3) ^ (3 / 4 : ℝ) by rw [dpToPainleveZeta_apply]; ring,
    ← Real.rpow_mul (by positivity)]; norm_num; ring

/-- Right inverse $\zeta(3 (\zeta / 4)^{4/3}) = \zeta$ for $\zeta > 0$. -/
theorem dp_zeta_of_Z_eq {ζ : ℝ} (hζ : 0 < ζ) :
    dpToPainleveZeta (3 * (ζ / 4) ^ (4 / 3 : ℝ)) = ζ := by
  rw [dpToPainleveZeta_apply, show 3 * (ζ / 4) ^ (4 / 3 : ℝ) / 3 = (ζ / 4) ^ (4 / 3 : ℝ) by ring,
    ← Real.rpow_mul (by positivity)]; norm_num; ring

private lemma dp_zeta_scale_Z {Z : ℝ} (hZ : 0 < Z) :
    (dpToPainleveZeta Z / 4) ^ (1 / 3 : ℝ) = (Z / 3) ^ (1 / 4 : ℝ) := by
  rw [show dpToPainleveZeta Z / 4 = (Z / 3) ^ (3 / 4 : ℝ) by rw [dpToPainleveZeta_apply]; ring,
    ← Real.rpow_mul (by positivity)]; norm_num

/-- Inverse relation $w(4(Z/3)^{3/4}) = (Z/3)^{-1/4} P(Z)$ for $Z > 0$. -/
theorem dpToPainleveW_dpToPainleveZeta (P : ℝ → ℝ) {Z : ℝ} (hZ : 0 < Z) :
    dpToPainleveW P (dpToPainleveZeta Z) = ((Z / 3) ^ (1 / 4 : ℝ))⁻¹ * P Z := by
  rw [dpToPainleveW_apply, dp_zeta_inv_Z hZ, dp_zeta_scale_Z hZ]

private lemma dp_Z_of_zeta_eq {ζ : ℝ} (hζ : 0 < ζ) :
    3 * (ζ / 4) ^ (4 / 3 : ℝ) = (3 * ζ / 4) * (ζ / 4) ^ (1 / 3 : ℝ) := by
  have h4 : 0 < ζ / 4 := by positivity
  conv_lhs => rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by ring, Real.rpow_add h4, Real.rpow_one]
  ring

private lemma hasDerivAt_dp_scale {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt (fun η ↦ (η / 4) ^ (1 / 3 : ℝ)) ((ζ / 4) ^ (1 / 3 : ℝ) / (3 * ζ)) ζ := by
  have h4 : 0 < ζ / 4 := by positivity
  refine (((hasDerivAt_id' ζ).div_const 4).rpow_const (p := 1 / 3) (Or.inl h4.ne')).congr_deriv ?_
  rw [sub_eq_add_neg, Real.rpow_add h4, Real.rpow_neg_one]; field_simp [hζ.ne']

private lemma hasDerivAt_dp_Z_of_zeta {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt (fun η ↦ 3 * (η / 4) ^ (4 / 3 : ℝ)) ((ζ / 4) ^ (1 / 3 : ℝ)) ζ := by
  refine ((((hasDerivAt_id' ζ).div_const 4).rpow_const (p := 4 / 3)
    (Or.inl (by positivity))).const_mul 3).congr_deriv ?_
  rw [show (4 / 3 - 1 : ℝ) = 1 / 3 by ring]; ring

private lemma dp_P_cube_of_w (P : ℝ → ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    P (3 * (ζ / 4) ^ (4 / 3 : ℝ)) = (ζ / 4) ^ (1 / 3 : ℝ) * dpToPainleveW P ζ ∧
      (P (3 * (ζ / 4) ^ (4 / 3 : ℝ))) ^ (3 : ℝ) = (ζ / 4) * (dpToPainleveW P ζ) ^ 3 := by
  have h4 : 0 < ζ / 4 := by positivity
  have hP : P (3 * (ζ / 4) ^ (4 / 3 : ℝ)) = (ζ / 4) ^ (1 / 3 : ℝ) * dpToPainleveW P ζ := by
    rw [dpToPainleveW_apply]; field_simp [(Real.rpow_pos_of_pos h4 _).ne']
  have hc3 : ((ζ / 4) ^ (1 / 3 : ℝ)) ^ 3 = ζ / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4.le]; norm_num
  exact ⟨hP, by rw [show ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 from fun x ↦ by norm_cast, hP, mul_pow, hc3]⟩

private lemma dpToPainleveW_derivs_local {P : ℝ → ℝ} {ζ : ℝ} (hζ : 0 < ζ)
    (hPd_ev : ∀ᶠ η in 𝓝 ζ, DifferentiableAt ℝ P (3 * (η / 4) ^ (4 / 3 : ℝ)))
    (hdPd : DifferentiableAt ℝ (deriv P) (3 * (ζ / 4) ^ (4 / 3 : ℝ))) :
    DifferentiableAt ℝ (dpToPainleveW P) ζ ∧ DifferentiableAt ℝ (deriv (dpToPainleveW P)) ζ ∧
      deriv (dpToPainleveW P) ζ =
        deriv P (3 * (ζ / 4) ^ (4 / 3 : ℝ)) - dpToPainleveW P ζ / (3 * ζ) ∧
      deriv (deriv (dpToPainleveW P)) ζ =
        (ζ / 4) ^ (1 / 3 : ℝ) * deriv (deriv P) (3 * (ζ / 4) ^ (4 / 3 : ℝ)) -
          deriv P (3 * (ζ / 4) ^ (4 / 3 : ℝ)) / (3 * ζ) + 4 * dpToPainleveW P ζ / (9 * ζ ^ 2) := by
  have hwd : ∀ᶠ η in 𝓝 ζ, HasDerivAt (dpToPainleveW P)
      (deriv P (3 * (η / 4) ^ (4 / 3 : ℝ)) - dpToPainleveW P η / (3 * η)) η := by
    filter_upwards [lt_mem_nhds hζ, hPd_ev] with η hη hPdη
    have hc : (η / 4) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
    refine (((hasDerivAt_dp_scale hη).inv hc).fun_mul
      (hPdη.hasDerivAt.comp η (hasDerivAt_dp_Z_of_zeta hη))).congr_deriv ?_
    dsimp only [Function.comp_def, Pi.inv_apply]; rw [dpToPainleveW_apply]
    generalize deriv P (3 * (η / 4) ^ (4 / 3 : ℝ)) = dP
    generalize (η / 4) ^ (1 / 3 : ℝ) = c at *; field_simp [hη.ne', hc]; ring
  have hev : deriv (dpToPainleveW P) =ᶠ[𝓝 ζ]
      fun η ↦ deriv P (3 * (η / 4) ^ (4 / 3 : ℝ)) - dpToPainleveW P η / (3 * η) :=
    hwd.mono fun _ h ↦ h.deriv
  have hd2 := (hdPd.hasDerivAt.comp ζ (hasDerivAt_dp_Z_of_zeta hζ)).fun_sub
    (hwd.self_of_nhds.fun_div ((hasDerivAt_id' ζ).const_mul 3) (mul_ne_zero three_ne_zero hζ.ne'))
  dsimp only [Function.comp_def] at hd2
  refine ⟨hwd.self_of_nhds.differentiableAt, hd2.differentiableAt.congr_of_eventuallyEq hev,
    hwd.self_of_nhds.deriv, ?_⟩
  rw [hev.deriv_eq, hd2.deriv]; field_simp [hζ.ne']; ring

private lemma dp_ode_alg {a Z P P' P'' ζ w w' w'' c : ℝ}
    (hζ : ζ ≠ 0) (hc : c ≠ 0) (hw : w ≠ 0) (hZ : Z = (3 * ζ / 4) * c) (hP : P = c * w)
    (hP3 : P ^ (3 : ℝ) = (ζ / 4) * w ^ 3) (hw1 : w' = P' - w / (3 * ζ))
    (hw2 : w'' = c * P'' - P' / (3 * ζ) + 4 * w / (9 * ζ ^ 2)) :
    P'' = similarityPainleveLikeRHS 3 a Z P P' ↔
      w'' = painleveIIIRHS 0 (4 / 3 * a) 1 (-1) ζ w w' := by
  rw [similarityPainleveLikeRHS_apply, painleveIIIRHS_apply, hw2, hw1, hP3, hP, hZ]
  constructor <;> intro h
  · rw [h]; field_simp [hζ, hc, hw]; ring
  · have hmul : c * P'' = c * (P' ^ 2 / (c * w) - P' / (3 * ζ / 4 * c) +
        (3 * (ζ / 4 * w ^ 3) + a) / (3 * ζ / 4 * c) - 1 / (c * w)) := by
      have h0 : c * P'' = (P' - w / (3 * ζ)) ^ 2 / w - (P' - w / (3 * ζ)) / ζ +
          (0 * w ^ 2 + 4 / 3 * a) / ζ + 1 * w ^ 3 + -1 / w + P' / (3 * ζ) -
          4 * w / (9 * ζ ^ 2) := by linarith
      rw [h0]; field_simp [hζ, hc, hw]; ring
    exact mul_left_cancel₀ hc hmul

/-- **Localized Degasperis–Procesi to Painlevé III equivalence**: for any open
subset $V \subseteq (0, \infty)$ and preimage $U = \{ Z > 0 : \zeta(Z) \in V \}$, $P$ solves on
$U$ if and only if $w(\zeta) = (\zeta/4)^{-1/3} P(3(\zeta/4)^{4/3})$ solves
Painlevé III `(0, 4a/3, 1, -1)` on $V$. -/
theorem dp_solves_painleveIII_on_iff (a : ℝ) {P : ℝ → ℝ} {V : Set ℝ}
    (hV_open : IsOpen V) (hV_sub : V ⊆ Ioi (0 : ℝ))
    (hPd : ∀ Z ∈ {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V}, DifferentiableAt ℝ P Z)
    (hdPd : ∀ Z ∈ {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V}, DifferentiableAt ℝ (deriv P) Z) :
    IsSimilarityPainleveLikeSol 3 a P {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V} ↔
      IsPainleveIIISol 0 (4 / 3 * a) 1 (-1) (dpToPainleveW P) V := by
  have hZ_cont : Continuous (fun η : ℝ ↦ 3 * (η / 4) ^ (4 / 3 : ℝ)) :=
    continuous_const.mul ((continuous_id.div_const 4).rpow_const fun _ ↦ Or.inr (by norm_num))
  have hU_open : IsOpen {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V} :=
    isOpen_Ioi.inter (hV_open.preimage continuous_dpToPainleveZeta)
  have hZ_mem : ∀ {ζ : ℝ}, ζ ∈ V →
      3 * (ζ / 4) ^ (4 / 3 : ℝ) ∈ {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V} := fun hζV ↦
    ⟨dp_Z_pos (hV_sub hζV), (dp_zeta_of_Z_eq (hV_sub hζV)).symm ▸ hζV⟩
  have hPd_ev : ∀ {ζ : ℝ}, ζ ∈ V →
      ∀ᶠ η in 𝓝 ζ, DifferentiableAt ℝ P (3 * (η / 4) ^ (4 / 3 : ℝ)) := fun hζV ↦
    (hZ_cont.continuousAt.eventually (hU_open.mem_nhds (hZ_mem hζV))).mono fun η hη ↦ hPd _ hη
  rw [isSimilarityPainleveLikeSol_iff, isPainleveIIISol_iff]; constructor
  · intro hP ζ hζV; have hζ : 0 < ζ := hV_sub hζV
    rcases hP _ (hZ_mem hζV) with ⟨_, hPZ, _, hdPZ, hodeP⟩
    rcases dpToPainleveW_derivs_local hζ (hPd_ev hζV) hdPZ with ⟨hwd, hdwd, hw1, hw2⟩
    rcases dp_P_cube_of_w P hζ with ⟨hP_eq, hP3⟩
    have hc : (ζ / 4) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
    have hw_ne : dpToPainleveW P ζ ≠ 0 := mul_ne_zero (inv_ne_zero hc) hPZ
    exact ⟨hζ.ne', hw_ne, hwd, hdwd,
      (dp_ode_alg hζ.ne' hc hw_ne (dp_Z_of_zeta_eq hζ) hP_eq hP3 hw1 hw2).mp hodeP⟩
  · intro hw Z hZU; have hZ : 0 < Z := hZU.1
    set ζ := dpToPainleveZeta Z; have hζ : 0 < ζ := hV_sub hZU.2
    have hZ_eq : 3 * (ζ / 4) ^ (4 / 3 : ℝ) = Z := dp_zeta_inv_Z hZ
    rcases hw ζ hZU.2 with ⟨_, hw_ne, _, _, hodew⟩
    rcases dpToPainleveW_derivs_local hζ (hPd_ev hZU.2) (hZ_eq ▸ hdPd Z hZU) with ⟨_, _, hw1, hw2⟩
    rcases dp_P_cube_of_w P hζ with ⟨hP_eq, hP3⟩; rw [hZ_eq] at hw1 hw2 hP_eq hP3
    have hc : (ζ / 4) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
    exact ⟨hZ.ne', by rw [hP_eq]; exact mul_ne_zero hc hw_ne, hPd Z hZU, hdPd Z hZU,
      (dp_ode_alg hζ.ne' hc hw_ne (hZ_eq.symm.trans (dp_Z_of_zeta_eq hζ))
        hP_eq hP3 hw1 hw2).mpr hodew⟩

/-- **Degasperis–Procesi to Painlevé III equivalence**: on $(0, \infty)$,
$P$ solves with parameter $a$ if and only if $w(\zeta) = (\zeta/4)^{-1/3}
P(3(\zeta/4)^{4/3})$ solves Painlevé III `(0, 4a/3, 1, -1)`. -/
theorem dp_solves_painleveIII_iff (a : ℝ) {P : ℝ → ℝ}
    (hPd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ P Z)
    (hdPd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv P) Z) :
    IsSimilarityPainleveLikeSol 3 a P (Ioi 0) ↔
      IsPainleveIIISol 0 (4 / 3 * a) 1 (-1) (dpToPainleveW P) (Ioi 0) := by
  have hset : {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ Ioi (0 : ℝ)} = Ioi (0 : ℝ) :=
    Set.ext fun Z ↦ ⟨fun h ↦ h.1, fun hZ ↦ ⟨hZ, dp_zeta_pos hZ⟩⟩
  have h1 := dp_solves_painleveIII_on_iff a isOpen_Ioi Subset.rfl
    (fun Z hZ ↦ hPd Z hZ.1) (fun Z hZ ↦ hdPd Z hZ.1)
  rwa [hset] at h1

/-- Preimage identity simplifying $\{ Z > 0 : \zeta(Z) \in \{ \zeta > 0 : q(\zeta) \} \}$ to
$\{ Z > 0 : q(\zeta(Z)) \}$. -/
theorem dp_preimage_Ioi_eq (q : ℝ → Prop) :
    {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ {ζ ∈ Ioi (0 : ℝ) | q ζ}} =
      {Z ∈ Ioi (0 : ℝ) | q (dpToPainleveZeta Z)} :=
  Set.ext fun _ ↦ ⟨fun ⟨hZ, _, hq⟩ ↦ ⟨hZ, hq⟩, fun ⟨hZ, hq⟩ ↦ ⟨hZ, ⟨dp_zeta_pos hZ, hq⟩⟩⟩

/-- Lifting a Painlevé III `(0, 4a/3, 1, -1)` solution $w$ on an open subset
$V \subseteq (0, \infty)$ to a Degasperis–Procesi solution
$P(Z) = (Z/3)^{1/4} w(\zeta(Z))$. -/
theorem dp_lift_of_painleveIII (a : ℝ) {P w : ℝ → ℝ} {V : Set ℝ}
    (hP_eq : P = fun Z ↦ (Z / 3) ^ (1 / 4 : ℝ) * w (dpToPainleveZeta Z))
    (hV_open : IsOpen V) (hV_sub : V ⊆ Ioi (0 : ℝ))
    (hw_sol : IsPainleveIIISol 0 (4 / 3 * a) 1 (-1) w V) :
    IsSimilarityPainleveLikeSol 3 a P {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V} := by
  subst hP_eq; let P : ℝ → ℝ := fun Z ↦ (Z / 3) ^ (1 / 4 : ℝ) * w (dpToPainleveZeta Z)
  let U : Set ℝ := {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V}
  have hw_at := isPainleveIIISol_iff.mp hw_sol
  have hU_open : IsOpen U := isOpen_Ioi.inter (hV_open.preimage continuous_dpToPainleveZeta)
  have hzeta_d : ∀ {Z : ℝ}, 0 < Z → HasDerivAt dpToPainleveZeta ((Z / 3) ^ (-1 / 4 : ℝ)) Z :=
    fun {Z} hZ ↦ ((((hasDerivAt_id' Z).div_const 3).rpow_const (p := 3 / 4)
      (Or.inl (div_ne_zero hZ.ne' three_ne_zero))).const_mul 4
      |>.congr_of_eventuallyEq (Eventually.of_forall fun Y ↦ (dpToPainleveZeta_apply Y).symm)
      |>.congr_deriv (by rw [show (3 / 4 - 1 : ℝ) = -1 / 4 by ring]; ring))
  have hP_d : ∀ Z ∈ U, HasDerivAt P
      ((1 / 12) * (Z / 3) ^ (-3 / 4 : ℝ) * w (dpToPainleveZeta Z) +
        deriv w (dpToPainleveZeta Z)) Z := fun Z hZU ↦ by
    rcases hw_at (dpToPainleveZeta Z) hZU.2 with ⟨_, _, hwd, _, _⟩
    have hpow : HasDerivAt (fun W ↦ (W / 3) ^ (1 / 4 : ℝ)) ((1 / 12) * (Z / 3) ^ (-3 / 4 : ℝ)) Z :=
      (((hasDerivAt_id' Z).div_const 3).rpow_const (p := 1 / 4)
        (Or.inl (div_ne_zero hZU.1.ne' three_ne_zero))).congr_deriv
        (by rw [show (1 / 4 - 1 : ℝ) = -3 / 4 by ring]; ring)
    refine (hpow.fun_mul (hwd.hasDerivAt.comp Z (hzeta_d hZU.1))).congr_deriv ?_
    have hrpow : (Z / 3) ^ (1 / 4 : ℝ) * (Z / 3) ^ (-1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add (div_pos hZU.1 three_pos)]; norm_num
    dsimp only [Function.comp_def]; linear_combination deriv w (dpToPainleveZeta Z) * hrpow
  have hdP_d : ∀ Z ∈ U, DifferentiableAt ℝ (deriv P) Z := fun Z hZU ↦ by
    rcases hw_at (dpToPainleveZeta Z) hZU.2 with ⟨_, _, hwd, hdwd, _⟩
    have hev : deriv P =ᶠ[𝓝 Z] fun W ↦
        (1 / 12) * (W / 3) ^ (-3 / 4 : ℝ) * w (dpToPainleveZeta W) + deriv w (dpToPainleveZeta W) :=
      eventually_of_mem (hU_open.mem_nhds hZU) fun W hWU ↦ (hP_d W hWU).deriv
    have hp2 : DifferentiableAt ℝ (fun W ↦ (W / 3) ^ (-3 / 4 : ℝ)) Z :=
      (differentiableAt_id.div_const 3).rpow_const (Or.inl (div_ne_zero hZU.1.ne' three_ne_zero))
    exact (((hp2.const_mul (1 / 12)).mul (hwd.comp Z (hzeta_d hZU.1).differentiableAt)).add
      (hdwd.comp Z (hzeta_d hZU.1).differentiableAt)).congr_of_eventuallyEq hev
  rw [dp_solves_painleveIII_on_iff a hV_open hV_sub (fun Z hZU ↦ (hP_d Z hZU).differentiableAt)
    hdP_d, isPainleveIIISol_iff]; intro ζ hζV
  have hev : dpToPainleveW P =ᶠ[𝓝 ζ] w := eventually_of_mem (hV_open.mem_nhds hζV) fun η hηV ↦ by
    have h4 : 0 < η / 4 := div_pos (hV_sub hηV) (by norm_num)
    rw [dpToPainleveW_apply]; dsimp only [P]
    rw [dp_zeta_of_Z_eq (hV_sub hηV),
      show 3 * (η / 4) ^ (4 / 3 : ℝ) / 3 = (η / 4) ^ (4 / 3 : ℝ) by ring,
      ← Real.rpow_mul h4.le, show (4 / 3 : ℝ) * (1 / 4 : ℝ) = 1 / 3 by norm_num]
    field_simp [(Real.rpow_pos_of_pos h4 _).ne']
  have hev_d : deriv (dpToPainleveW P) =ᶠ[𝓝 ζ] deriv w :=
    hev.eventuallyEq_nhds.mono fun _ h ↦ h.deriv_eq
  rcases hw_at ζ hζV with ⟨hζ0, hw0, hwd, hdwd, hode⟩
  refine ⟨hζ0, hev.self_of_nhds ▸ hw0, hwd.congr_of_eventuallyEq hev,
    hdwd.congr_of_eventuallyEq hev_d, ?_⟩
  rw [hev_d.deriv_eq, hev_d.self_of_nhds, hev.self_of_nhds]; exact hode

/-- Discrete reflection symmetry $(P, a) \mapsto (-P, -a)$ of (line 1111). -/
theorem dp_discrete_symmetry (a Z P P' : ℝ) :
    similarityPainleveLikeRHS 3 (-a) Z (-P) (-P') = -similarityPainleveLikeRHS 3 a Z P P' := by
  rw [similarityPainleveLikeRHS_apply, similarityPainleveLikeRHS_apply,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; ring

private lemma isSimilarityPainleveLikeSol_neg_mp {a : ℝ} {P : ℝ → ℝ} {U : Set ℝ}
    (h : IsSimilarityPainleveLikeSol 3 a P U) :
    IsSimilarityPainleveLikeSol 3 (-a) (fun Z ↦ -P Z) U := by
  have hdf : deriv (fun x ↦ -P x) = fun x ↦ -deriv P x := funext fun _ ↦ deriv.neg
  rw [isSimilarityPainleveLikeSol_iff] at h ⊢; intro Z hZ
  rcases h Z hZ with ⟨hZ0, hPZ, hPd, hdPd, hode⟩
  refine ⟨hZ0, neg_ne_zero.mpr hPZ, hPd.neg, hdf ▸ hdPd.neg, ?_⟩
  rw [hdf]
  rw [show (fun x ↦ -deriv P x) = -deriv P from rfl, deriv.neg, Pi.neg_apply, hode,
    dp_discrete_symmetry]

/-- Reflection equivalence for `IsSimilarityPainleveLikeSol 3`:
$(P, a) \mapsto (-P, -a)$ preserves solutions of on any set $U$. -/
theorem isSimilarityPainleveLikeSol_neg_iff (a : ℝ) (P : ℝ → ℝ) (U : Set ℝ) :
    IsSimilarityPainleveLikeSol 3 a P U ↔ IsSimilarityPainleveLikeSol 3 (-a) (fun Z ↦ -P Z) U :=
  ⟨isSimilarityPainleveLikeSol_neg_mp,
    fun h ↦ by simpa only [neg_neg] using isSimilarityPainleveLikeSol_neg_mp h⟩

/-- Discrete reflection symmetry $(P, a) \mapsto (-P, -a)$ lifted to `IsSimilarityPainleveLikeSol 3`
(line 1111). -/
theorem isSimilarityPainleveLikeSol_neg {a : ℝ} {P : ℝ → ℝ} {U : Set ℝ}
    (hP : IsSimilarityPainleveLikeSol 3 a P U) :
    IsSimilarityPainleveLikeSol 3 (-a) (fun Z ↦ -P Z) U :=
  isSimilarityPainleveLikeSol_neg_mp hP

/-! #### Bäcklund transformations $w^{(1)}, w^{(2)}$, composition, negation, and inverse -/

/-- First Bäcklund transformation $w^{(1)}$ (, eq. 3.17) shifting
$(\alpha, \beta) \mapsto (\alpha + 2, \beta + 2)$. -/
def piiiBacklundW1 (α β ζ w w' : ℝ) : ℝ :=
  1 / w - (α + β + 2) / (ζ * (w' + w ^ 2 + 1) + (1 + α) * w)

@[simp, grind =] theorem piiiBacklundW1_apply (α β ζ w w' : ℝ) :
    piiiBacklundW1 α β ζ w w' = 1 / w - (α + β + 2) / (ζ * (w' + w ^ 2 + 1) + (1 + α) * w) := by
  rfl

/-- Second Bäcklund transformation $w^{(2)}$ (, eq. 3.18) shifting
$(\alpha, \beta) \mapsto (\alpha - 2, \beta + 2)$. -/
def piiiBacklundW2 (α β ζ w w' : ℝ) : ℝ :=
  -1 / w - (α - β - 2) / (ζ * (w' - w ^ 2 + 1) + (1 - α) * w)

@[simp, grind =] theorem piiiBacklundW2_apply (α β ζ w w' : ℝ) :
    piiiBacklundW2 α β ζ w w' = -1 / w - (α - β - 2) / (ζ * (w' - w ^ 2 + 1) + (1 - α) * w) := by
  rfl

private lemma piiiBacklundW1_div {α β θ N N' M M' D : ℝ} (hN : N ≠ 0) (hM : M ≠ 0) (hD : D ≠ 0)
    (hD_eq : θ * (N' * M - N * M' + N ^ 2 + M ^ 2) + (1 + α) * N * M = D) :
    piiiBacklundW1 α β θ (N / M) ((N' * M - N * M') / M ^ 2) =
      M * (D - (α + β + 2) * N * M) / (N * D) := by
  have hden : θ * ((N' * M - N * M') / M ^ 2 + (N / M) ^ 2 + 1) + (1 + α) * (N / M) =
      D / M ^ 2 := by
    rw [← hD_eq]; field_simp [hM]
  rw [piiiBacklundW1_apply, hden]; field_simp [hN, hM, hD, div_ne_zero hD (pow_ne_zero 2 hM)]

private lemma piiiBacklundW2_div {α β θ N N' M M' D : ℝ} (hN : N ≠ 0) (hM : M ≠ 0) (hD : D ≠ 0)
    (hD_eq : θ * (N' * M - N * M' - N ^ 2 + M ^ 2) + (1 - α) * N * M = D) :
    piiiBacklundW2 α β θ (N / M) ((N' * M - N * M') / M ^ 2) =
      M * (-D - (α - β - 2) * N * M) / (N * D) := by
  have hden : θ * ((N' * M - N * M') / M ^ 2 - (N / M) ^ 2 + 1) + (1 - α) * (N / M) =
      D / M ^ 2 := by
    rw [← hD_eq]; field_simp [hM]
  rw [piiiBacklundW2_apply, hden]; field_simp [hN, hM, hD, div_ne_zero hD (pow_ne_zero 2 hM)]

private abbrev piiiBacklundGen (s α β ζ w w' : ℝ) : ℝ :=
  s / w - (α + s * β + 2 * s) / (ζ * (w' + s * w ^ 2 + 1) + (1 + s * α) * w)

private lemma piiiBacklundW1_eq_gen : piiiBacklundW1 = piiiBacklundGen 1 := by
  ext a b z u u'; simp only [piiiBacklundW1_apply]; ring

private lemma piiiBacklundW2_eq_gen : piiiBacklundW2 = piiiBacklundGen (-1) := by
  ext a b z u u'; simp only [piiiBacklundW2_apply]; ring

private lemma hasDerivAt_piiiBacklund_denom (s α ζ : ℝ) {w : ℝ → ℝ}
    (hwd : DifferentiableAt ℝ w ζ) (hdwd : DifferentiableAt ℝ (deriv w) ζ) :
    HasDerivAt (fun η ↦ η * (deriv w η + s * (w η) ^ 2 + 1) + (1 + s * α) * w η)
      ((deriv w ζ + s * (w ζ) ^ 2 + 1) +
        ζ * (deriv (deriv w) ζ + 2 * s * w ζ * deriv w ζ) + (1 + s * α) * deriv w ζ) ζ :=
  (((hasDerivAt_id' ζ).fun_mul ((hdwd.hasDerivAt.fun_add
    ((hasDerivAt_fun_sq hwd.hasDerivAt).const_mul s)).add_const 1)).fun_add
    (hwd.hasDerivAt.const_mul (1 + s * α))).congr_deriv (by ring)

private lemma hasDerivAt_piiiBacklundGen {s α β ζ : ℝ} (hs : s ^ 2 = 1) {w : ℝ → ℝ}
    (hζ : ζ ≠ 0) (hw : w ζ ≠ 0)
    (hD : ζ * (deriv w ζ + s * (w ζ) ^ 2 + 1) + (1 + s * α) * w ζ ≠ 0)
    (hwd : DifferentiableAt ℝ w ζ) (hdwd : DifferentiableAt ℝ (deriv w) ζ)
    (hode : deriv (deriv w) ζ = painleveIIIRHS α β 1 (-1) ζ (w ζ) (deriv w ζ)) :
    HasDerivAt (fun η ↦ piiiBacklundGen s α β η (w η) (deriv w η))
      (-s * deriv w ζ / (w ζ) ^ 2 + (α + s * β + 2 * s) *
        ((deriv w ζ + s * (w ζ) ^ 2 + 1) *
            (ζ * (deriv w ζ + s * (w ζ) ^ 2 + 1) + (1 + s * α) * w ζ - 2 * ζ) +
          (β - s * α) * w ζ) /
        (w ζ * (ζ * (deriv w ζ + s * (w ζ) ^ 2 + 1) + (1 + s * α) * w ζ) ^ 2)) ζ := by
  have h1 := (hasDerivAt_const ζ s).fun_div hwd.hasDerivAt hw
  have hD_d := hasDerivAt_piiiBacklund_denom s α ζ hwd hdwd
  refine (h1.fun_sub ((hasDerivAt_const ζ (α + s * β + 2 * s)).fun_div hD_d hD)).congr_deriv ?_
  set D := ζ * (deriv w ζ + s * (w ζ) ^ 2 + 1) + (1 + s * α) * w ζ
  rw [hode, painleveIIIRHS_apply]; field_simp [hζ, hw, hD]; dsimp [D]
  rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with rfl | rfl <;> ring

private lemma piiiBacklundGen_solves {s α β ζ : ℝ} (hs : s ^ 2 = 1) {w : ℝ → ℝ}
    (hζ : ζ ≠ 0) (hw : w ζ ≠ 0)
    (hD : ζ * (deriv w ζ + s * (w ζ) ^ 2 + 1) + (1 + s * α) * w ζ ≠ 0)
    (hW : piiiBacklundGen s α β ζ (w ζ) (deriv w ζ) ≠ 0)
    (hwd_ev : ∀ᶠ η in 𝓝 ζ, DifferentiableAt ℝ w η)
    (hdwd_ev : ∀ᶠ η in 𝓝 ζ, DifferentiableAt ℝ (deriv w) η)
    (hode_ev : ∀ᶠ η in 𝓝 ζ, deriv (deriv w) η = painleveIIIRHS α β 1 (-1) η (w η) (deriv w η)) :
    DifferentiableAt ℝ (fun η ↦ piiiBacklundGen s α β η (w η) (deriv w η)) ζ ∧
      DifferentiableAt ℝ (deriv (fun η ↦ piiiBacklundGen s α β η (w η) (deriv w η))) ζ ∧
      deriv (deriv (fun η ↦ piiiBacklundGen s α β η (w η) (deriv w η))) ζ =
        painleveIIIRHS (α + 2 * s) (β + 2) 1 (-1) ζ
          (piiiBacklundGen s α β ζ (w ζ) (deriv w ζ))
          (deriv (fun η ↦ piiiBacklundGen s α β η (w η) (deriv w η)) ζ) := by
  have hwd := hwd_ev.self_of_nhds; have hdwd := hdwd_ev.self_of_nhds
  have hD_d := hasDerivAt_piiiBacklund_denom s α ζ hwd hdwd
  have hW_d := hasDerivAt_piiiBacklundGen hs hζ hw hD hwd hdwd hode_ev.self_of_nhds
  have hW_ev : deriv (fun θ ↦ piiiBacklundGen s α β θ (w θ) (deriv w θ)) =ᶠ[𝓝 ζ] fun η ↦
      -s * deriv w η / (w η) ^ 2 + (α + s * β + 2 * s) *
        ((deriv w η + s * (w η) ^ 2 + 1) *
            (η * (deriv w η + s * (w η) ^ 2 + 1) + (1 + s * α) * w η - 2 * η) +
          (β - s * α) * w η) /
        (w η * (η * (deriv w η + s * (w η) ^ 2 + 1) + (1 + s * α) * w η) ^ 2) := by
    filter_upwards [eventually_ne_nhds hζ, hwd.continuousAt.eventually_ne hw,
      hD_d.continuousAt.eventually_ne hD, hwd_ev, hdwd_ev, hode_ev] with
      η hη hwη hDη hηd hdηd hodeη
    exact (hasDerivAt_piiiBacklundGen hs hη hwη hDη hηd hdηd hodeη).deriv
  have hw2 := hasDerivAt_fun_sq hwd.hasDerivAt
  have hd_num := (((hdwd.hasDerivAt.fun_add (hw2.const_mul s)).add_const 1).fun_mul
    (hD_d.fun_sub ((hasDerivAt_id' ζ).const_mul 2))).fun_add
    (hwd.hasDerivAt.const_mul (β - s * α)) |>.const_mul (α + s * β + 2 * s)
  have hd_tot := ((hdwd.hasDerivAt.const_mul (-s)).fun_div hw2 (pow_ne_zero 2 hw)).fun_add
    (hd_num.fun_div (hwd.hasDerivAt.fun_mul (hasDerivAt_fun_sq hD_d))
      (mul_ne_zero hw (pow_ne_zero 2 hD)))
  refine ⟨hW_d.differentiableAt, hd_tot.differentiableAt.congr_of_eventuallyEq hW_ev, ?_⟩
  rw [hW_ev.deriv_eq, hd_tot.deriv, hW_d.deriv, hode_ev.self_of_nhds,
    painleveIIIRHS_apply, painleveIIIRHS_apply]
  dsimp only [piiiBacklundGen] at hW ⊢
  generalize hd_eq : ζ * (deriv w ζ + s * (w ζ) ^ 2 + 1) + (1 + s * α) * w ζ = d
  rw [hd_eq] at hD hW; generalize w ζ = u at hw hW hd_eq ⊢
  generalize deriv w ζ = u' at hW hd_eq ⊢
  have hW_num : s * d - (α + s * β + 2 * s) * u ≠ 0 := fun h0 ↦
    hW (by field_simp [hw, hD]; linear_combination h0)
  generalize hN_eq : d - ζ * (s * u ^ 2 + 1) - (1 + s * α) * u = N
  have hu' : u' = N / ζ := by rw [← hN_eq, ← hd_eq]; field_simp [hζ]; ring
  rw [hu']
  clear hW_d hwd hdwd hwd_ev hdwd_ev hode_ev hd_eq hu' u' hW hD_d hW_ev hw2 hd_num hd_tot w
  generalize hu''_eq :
      (N / ζ) ^ 2 / u - (N / ζ) / ζ + (α * u ^ 2 + β) / ζ + 1 * u ^ 3 + -1 / u = u''
  rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with hs1 | hs1 <;> rw [hs1] at hW_num hN_eq ⊢
  · have hW1 : d - u * (α + β + 2) ≠ 0 := fun h0 ↦ hW_num (by linear_combination h0)
    field_simp [hζ, hw, hD]; rw [← hu''_eq]; field_simp [hζ, hw, hW1]; rw [← hN_eq]; ring
  · have hW2 : -d - u * (α + -β + -2) ≠ 0 := fun h0 ↦ hW_num (by linear_combination h0)
    field_simp [hζ, hw, hD]; rw [← hu''_eq]; field_simp [hζ, hw, hW2]; rw [← hN_eq]; ring

private lemma piiiBacklundGen_isPainleveIIISol {s α β : ℝ} (hs : s ^ 2 = 1) {w : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hw_sol : IsPainleveIIISol α β 1 (-1) w U)
    (hD : ∀ ζ ∈ U, ζ * (deriv w ζ + s * (w ζ) ^ 2 + 1) + (1 + s * α) * w ζ ≠ 0)
    (hW : ∀ ζ ∈ U, piiiBacklundGen s α β ζ (w ζ) (deriv w ζ) ≠ 0) :
    IsPainleveIIISol (α + 2 * s) (β + 2) 1 (-1)
      (fun η ↦ piiiBacklundGen s α β η (w η) (deriv w η)) U := by
  have hw_at := isPainleveIIISol_iff.mp hw_sol; rw [isPainleveIIISol_iff]; intro ζ hζU
  rcases hw_at ζ hζU with ⟨hζ, hw, _, _, _⟩
  have hres := piiiBacklundGen_solves hs hζ hw (hD ζ hζU) (hW ζ hζU)
    (eventually_of_mem (hU.mem_nhds hζU) fun η hη ↦ (hw_at η hη).2.2.1)
    (eventually_of_mem (hU.mem_nhds hζU) fun η hη ↦ (hw_at η hη).2.2.2.1)
    (eventually_of_mem (hU.mem_nhds hζU) fun η hη ↦ (hw_at η hη).2.2.2.2)
  exact ⟨hζ, hW ζ hζU, hres.1, hres.2.1, hres.2.2⟩

/-- **Bäcklund transformation $w^{(1)}$**: maps solutions of Painlevé III
`(\alpha, \beta, 1, -1)` to solutions of Painlevé III `(\alpha + 2, \beta + 2, 1, -1)`. -/
theorem piiiBacklundW1_solves {α β ζ : ℝ} {w : ℝ → ℝ} (hζ : ζ ≠ 0) (hw : w ζ ≠ 0)
    (hD : ζ * (deriv w ζ + (w ζ) ^ 2 + 1) + (1 + α) * w ζ ≠ 0)
    (hW1 : piiiBacklundW1 α β ζ (w ζ) (deriv w ζ) ≠ 0)
    (hwd_ev : ∀ᶠ η in 𝓝 ζ, DifferentiableAt ℝ w η)
    (hdwd_ev : ∀ᶠ η in 𝓝 ζ, DifferentiableAt ℝ (deriv w) η)
    (hode_ev : ∀ᶠ η in 𝓝 ζ, deriv (deriv w) η = painleveIIIRHS α β 1 (-1) η (w η) (deriv w η)) :
    deriv (deriv (fun η ↦ piiiBacklundW1 α β η (w η) (deriv w η))) ζ =
      painleveIIIRHS (α + 2) (β + 2) 1 (-1) ζ (piiiBacklundW1 α β ζ (w ζ) (deriv w ζ))
        (deriv (fun η ↦ piiiBacklundW1 α β η (w η) (deriv w η)) ζ) := by
  rw [piiiBacklundW1_eq_gen]
  simpa using (piiiBacklundGen_solves (s := 1) (by norm_num) hζ hw (by simpa using hD)
    (by simpa [piiiBacklundW1_eq_gen] using hW1) hwd_ev hdwd_ev hode_ev).2.2

/-- **Bäcklund transformation $w^{(2)}$**: maps solutions of Painlevé III
`(\alpha, \beta, 1, -1)` to solutions of Painlevé III `(\alpha - 2, \beta + 2, 1, -1)`. -/
theorem piiiBacklundW2_solves {α β ζ : ℝ} {w : ℝ → ℝ} (hζ : ζ ≠ 0) (hw : w ζ ≠ 0)
    (hD : ζ * (deriv w ζ - (w ζ) ^ 2 + 1) + (1 - α) * w ζ ≠ 0)
    (hW2 : piiiBacklundW2 α β ζ (w ζ) (deriv w ζ) ≠ 0)
    (hwd_ev : ∀ᶠ η in 𝓝 ζ, DifferentiableAt ℝ w η)
    (hdwd_ev : ∀ᶠ η in 𝓝 ζ, DifferentiableAt ℝ (deriv w) η)
    (hode_ev : ∀ᶠ η in 𝓝 ζ, deriv (deriv w) η = painleveIIIRHS α β 1 (-1) η (w η) (deriv w η)) :
    deriv (deriv (fun η ↦ piiiBacklundW2 α β η (w η) (deriv w η))) ζ =
      painleveIIIRHS (α - 2) (β + 2) 1 (-1) ζ (piiiBacklundW2 α β ζ (w ζ) (deriv w ζ))
        (deriv (fun η ↦ piiiBacklundW2 α β η (w η) (deriv w η)) ζ) := by
  rw [piiiBacklundW2_eq_gen]
  simpa [sub_eq_add_neg] using (piiiBacklundGen_solves (s := -1) (by norm_num) hζ hw
    (by simpa [sub_eq_add_neg] using hD) (by simpa [piiiBacklundW2_eq_gen] using hW2)
    hwd_ev hdwd_ev hode_ev).2.2

/-- Open-set `IsPainleveIIISol` version of `piiiBacklundW1_solves`. -/
theorem piiiBacklundW1_isPainleveIIISol {α β : ℝ} {w : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hw_sol : IsPainleveIIISol α β 1 (-1) w U)
    (hD : ∀ ζ ∈ U, ζ * (deriv w ζ + (w ζ) ^ 2 + 1) + (1 + α) * w ζ ≠ 0)
    (hW1 : ∀ ζ ∈ U, piiiBacklundW1 α β ζ (w ζ) (deriv w ζ) ≠ 0) :
    IsPainleveIIISol (α + 2) (β + 2) 1 (-1)
      (fun η ↦ piiiBacklundW1 α β η (w η) (deriv w η)) U := by
  rw [piiiBacklundW1_eq_gen]; simpa using piiiBacklundGen_isPainleveIIISol (s := 1) (by norm_num) hU
    hw_sol (fun ζ hζ ↦ by simpa using hD ζ hζ)
    (fun ζ hζ ↦ by simpa [piiiBacklundW1_eq_gen] using hW1 ζ hζ)

/-- Open-set `IsPainleveIIISol` version of `piiiBacklundW2_solves`. -/
theorem piiiBacklundW2_isPainleveIIISol {α β : ℝ} {w : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hw_sol : IsPainleveIIISol α β 1 (-1) w U)
    (hD : ∀ ζ ∈ U, ζ * (deriv w ζ - (w ζ) ^ 2 + 1) + (1 - α) * w ζ ≠ 0)
    (hW2 : ∀ ζ ∈ U, piiiBacklundW2 α β ζ (w ζ) (deriv w ζ) ≠ 0) :
    IsPainleveIIISol (α - 2) (β + 2) 1 (-1)
      (fun η ↦ piiiBacklundW2 α β η (w η) (deriv w η)) U := by
  rw [piiiBacklundW2_eq_gen]
  simpa [sub_eq_add_neg] using piiiBacklundGen_isPainleveIIISol (s := -1) (by norm_num) hU hw_sol
    (fun ζ hζ ↦ by simpa [sub_eq_add_neg] using hD ζ hζ)
    (fun ζ hζ ↦ by simpa [piiiBacklundW2_eq_gen] using hW2 ζ hζ)

/-- Composite Bäcklund transformation $w^{(2)} \circ w^{(1)}$ (`main.tex:1004–1016`) sending
$(\alpha, \beta) \mapsto (\alpha, \beta + 4)$. -/
def piiiBacklundComp (α β ζ : ℝ) (w : ℝ → ℝ) : ℝ :=
  piiiBacklundW2 (α + 2) (β + 2) ζ (piiiBacklundW1 α β ζ (w ζ) (deriv w ζ))
    (deriv (fun η ↦ piiiBacklundW1 α β η (w η) (deriv w η)) ζ)

@[simp, grind =] theorem piiiBacklundComp_apply (α β ζ : ℝ) (w : ℝ → ℝ) :
    piiiBacklundComp α β ζ w =
      piiiBacklundW2 (α + 2) (β + 2) ζ (piiiBacklundW1 α β ζ (w ζ) (deriv w ζ))
        (deriv (fun η ↦ piiiBacklundW1 α β η (w η) (deriv w η)) ζ) := by rfl

/-- **Composite Bäcklund theorem (`main.tex:1004–1016`)**: on an open set $U$, if $w$ solves
Painlevé III `(\alpha, \beta, 1, -1)` and both intermediate denominators and transforms $w_1, w_2$
remain nonzero on $U$, then `fun ζ ↦ piiiBacklundComp α β ζ w` solves Painlevé III
`(\alpha, \beta + 4, 1, -1)` on $U$. -/
theorem piiiBacklundComp_solves {α β : ℝ} {w : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hw_sol : IsPainleveIIISol α β 1 (-1) w U)
    (hD₁ : ∀ ζ ∈ U, ζ * (deriv w ζ + (w ζ) ^ 2 + 1) + (1 + α) * w ζ ≠ 0)
    (hw₁ : ∀ ζ ∈ U, piiiBacklundW1 α β ζ (w ζ) (deriv w ζ) ≠ 0)
    (hD₂ : ∀ ζ ∈ U,
      let w₁ : ℝ → ℝ := fun η ↦ piiiBacklundW1 α β η (w η) (deriv w η)
      ζ * (deriv w₁ ζ - (w₁ ζ) ^ 2 + 1) + (1 - (α + 2)) * w₁ ζ ≠ 0)
    (hw₂ : ∀ ζ ∈ U, piiiBacklundComp α β ζ w ≠ 0) :
    IsPainleveIIISol α (β + 4) 1 (-1) (fun ζ ↦ piiiBacklundComp α β ζ w) U := by
  have h1 := piiiBacklundW1_isPainleveIIISol hU hw_sol hD₁ hw₁
  have h2 := piiiBacklundW2_isPainleveIIISol hU h1 hD₂ fun ζ hζ ↦ by
    simpa only [piiiBacklundComp_apply] using hw₂ ζ hζ
  simpa only [add_sub_cancel_right, add_assoc, show (2 : ℝ) + 2 = 4 by norm_num,
    piiiBacklundComp_apply] using h2

/-- Pointwise sign reflection of `painleveIIIRHS`: negating $(\alpha, \beta, w, w')$ negates
`painleveIIIRHS`. -/
theorem painleveIIIRHS_neg (α β γ δ ζ w w' : ℝ) :
    painleveIIIRHS (-α) (-β) γ δ ζ (-w) (-w') = -painleveIIIRHS α β γ δ ζ w w' := by
  rw [painleveIIIRHS_apply, painleveIIIRHS_apply]; ring

private lemma painleveIII_neg_mp {α β : ℝ} {w : ℝ → ℝ} {U : Set ℝ}
    (h : IsPainleveIIISol α β 1 (-1) w U) :
    IsPainleveIIISol (-α) (-β) 1 (-1) (fun η ↦ -w η) U := by
  have hdf : deriv (fun x ↦ -w x) = fun x ↦ -deriv w x := funext fun _ ↦ deriv.neg
  rw [isPainleveIIISol_iff] at h ⊢; intro ζ hζ
  rcases h ζ hζ with ⟨hζ0, hw0, hwd, hdwd, hode⟩
  refine ⟨hζ0, neg_ne_zero.mpr hw0, hwd.neg, hdf ▸ hdwd.neg, ?_⟩
  rw [hdf]
  rw [show (fun x ↦ -deriv w x) = -deriv w from rfl, deriv.neg, Pi.neg_apply, hode,
    painleveIIIRHS_neg]

/-- **Negation symmetry of Painlevé III**: $w$ solves Painlevé III
`(\alpha, \beta, 1, -1)` on $U$ if and only if $-w$ solves Painlevé III `(-\alpha, -\beta, 1, -1)`
on $U$. -/
theorem painleveIII_neg_iff (α β : ℝ) (w : ℝ → ℝ) (U : Set ℝ) :
    IsPainleveIIISol α β 1 (-1) w U ↔ IsPainleveIIISol (-α) (-β) 1 (-1) (fun η ↦ -w η) U :=
  ⟨painleveIII_neg_mp, fun h ↦ by simpa only [neg_neg] using painleveIII_neg_mp h⟩

/-- Inverse composite Bäcklund transformation (`main.tex:1016–1018`) obtained by conjugating
`piiiBacklundComp` with the negation symmetry $w \mapsto -w$, shifting
$(\alpha, \beta) \mapsto (\alpha, \beta - 4)$. -/
def piiiBacklundCompInv (α β ζ : ℝ) (w : ℝ → ℝ) : ℝ :=
  -piiiBacklundComp (-α) (-β) ζ (fun η ↦ -w η)

@[simp, grind =] theorem piiiBacklundCompInv_apply (α β ζ : ℝ) (w : ℝ → ℝ) :
    piiiBacklundCompInv α β ζ w = -piiiBacklundComp (-α) (-β) ζ (fun η ↦ -w η) := by rfl

/-- **Inverse composite Bäcklund theorem (`main.tex:1016–1018`)**: on an open set $U$, if $w$
solves Painlevé III `(\alpha, \beta, 1, -1)` and the conjugated intermediate denominators and
transforms remain nonzero on $U$, then `fun ζ ↦ piiiBacklundCompInv α β ζ w` solves Painlevé III
`(\alpha, \beta - 4, 1, -1)` on $U$. -/
theorem piiiBacklundCompInv_solves {α β : ℝ} {w : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hw_sol : IsPainleveIIISol α β 1 (-1) w U)
    (hD₁ : ∀ ζ ∈ U, ζ * (-deriv w ζ + (w ζ) ^ 2 + 1) - (1 - α) * w ζ ≠ 0)
    (hw₁ : ∀ ζ ∈ U, piiiBacklundW1 (-α) (-β) ζ (-w ζ) (-deriv w ζ) ≠ 0)
    (hD₂ : ∀ ζ ∈ U,
      let v₁ : ℝ → ℝ := fun η ↦ piiiBacklundW1 (-α) (-β) η (-w η) (-deriv w η)
      ζ * (deriv v₁ ζ - (v₁ ζ) ^ 2 + 1) + (1 - (-α + 2)) * v₁ ζ ≠ 0)
    (hw₂ : ∀ ζ ∈ U, piiiBacklundCompInv α β ζ w ≠ 0) :
    IsPainleveIIISol α (β - 4) 1 (-1) (fun ζ ↦ piiiBacklundCompInv α β ζ w) U := by
  have hd_neg : ∀ η, deriv (fun θ ↦ -w θ) η = -deriv w η := fun _ ↦ deriv.neg
  have hcomp := piiiBacklundComp_solves hU ((painleveIII_neg_iff α β w U).mp hw_sol)
    (fun ζ hζ h0 ↦ hD₁ ζ hζ (by rw [hd_neg] at h0; linear_combination h0))
    (fun ζ hζ ↦ by rw [hd_neg]; exact hw₁ ζ hζ)
    (fun ζ hζ ↦ by simpa only [hd_neg] using hD₂ ζ hζ)
    (fun ζ hζ ↦ neg_ne_zero.mp (by simpa only [piiiBacklundCompInv_apply] using hw₂ ζ hζ))
  simpa only [neg_neg, neg_add_rev, neg_sub, sub_eq_add_neg, add_comm (-4 : ℝ) β,
    piiiBacklundCompInv_apply] using (painleveIII_neg_iff (-α) (-β + 4) _ U).mp hcomp

/-! #### Table 2: Algebraic solutions for $a = 0, \pm 3, \pm 6, \pm 9$ -/

/-- Table 2 rational seed $w_0(\zeta) = 1$ at $(\alpha, \beta) = (0, 0)$ ($a = 0$). -/
def dpAlgW0 (_ : ℝ) : ℝ := 1

@[simp, grind =] theorem dpAlgW0_apply (ζ : ℝ) : dpAlgW0 ζ = 1 := by rfl

/-- Table 2 rational solution $w_3(\zeta) = \frac{2\zeta - 3}{2\zeta - 1}$ at $(0, 4)$ ($a = 3$). -/
def dpAlgW3 (ζ : ℝ) : ℝ := (2 * ζ - 3) / (2 * ζ - 1)

@[simp, grind =] theorem dpAlgW3_apply (ζ : ℝ) : dpAlgW3 ζ = (2 * ζ - 3) / (2 * ζ - 1) := by rfl

/-- Table 2 rational solution $w_6(\zeta)$ at $(0, 8)$ ($a = 6$). -/
def dpAlgW6 (ζ : ℝ) : ℝ :=
  ((2 * ζ - 3) * (8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105)) /
    ((2 * ζ - 5) * (8 * ζ ^ 3 - 36 * ζ ^ 2 + 54 * ζ - 15))

@[simp, grind =] theorem dpAlgW6_apply (ζ : ℝ) :
    dpAlgW6 ζ = ((2 * ζ - 3) * (8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105)) /
      ((2 * ζ - 5) * (8 * ζ ^ 3 - 36 * ζ ^ 2 + 54 * ζ - 15)) := by rfl

/-- Corrected Table 2 rational solution $w_9(\zeta)$ at $(0, 12)$ ($a = 9$). -/
def dpAlgW9 (ζ : ℝ) : ℝ :=
  ((8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) * (64 * ζ ^ 6 - 1344 * ζ ^ 5 + 11760 * ζ ^ 4 -
    53760 * ζ ^ 3 + 132300 * ζ ^ 2 - 162540 * ζ + 72765)) /
    ((8 * ζ ^ 3 - 84 * ζ ^ 2 + 294 * ζ - 315) * (64 * ζ ^ 6 - 960 * ζ ^ 5 + 6000 * ζ ^ 4 -
      19200 * ζ ^ 3 + 31500 * ζ ^ 2 - 23940 * ζ + 4725))

@[simp, grind =] theorem dpAlgW9_apply (ζ : ℝ) : dpAlgW9 ζ =
    ((8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) * (64 * ζ ^ 6 - 1344 * ζ ^ 5 + 11760 * ζ ^ 4 -
      53760 * ζ ^ 3 + 132300 * ζ ^ 2 - 162540 * ζ + 72765)) /
      ((8 * ζ ^ 3 - 84 * ζ ^ 2 + 294 * ζ - 315) * (64 * ζ ^ 6 - 960 * ζ ^ 5 + 6000 * ζ ^ 4 -
        19200 * ζ ^ 3 + 31500 * ζ ^ 2 - 23940 * ζ + 4725)) := by rfl

/-- Printed Table 2 expression (line 1078) with the typographical coefficient `-192000 * ζ ^ 3`. -/
def dpAlgW9Printed (ζ : ℝ) : ℝ :=
  ((8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) * (64 * ζ ^ 6 - 1344 * ζ ^ 5 + 11760 * ζ ^ 4 -
    53760 * ζ ^ 3 + 132300 * ζ ^ 2 - 162540 * ζ + 72765)) /
    ((8 * ζ ^ 3 - 84 * ζ ^ 2 + 294 * ζ - 315) * (64 * ζ ^ 6 - 960 * ζ ^ 5 + 6000 * ζ ^ 4 -
      192000 * ζ ^ 3 + 31500 * ζ ^ 2 - 23940 * ζ + 4725))

@[simp, grind =] theorem dpAlgW9Printed_apply (ζ : ℝ) : dpAlgW9Printed ζ =
    ((8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) * (64 * ζ ^ 6 - 1344 * ζ ^ 5 + 11760 * ζ ^ 4 -
      53760 * ζ ^ 3 + 132300 * ζ ^ 2 - 162540 * ζ + 72765)) /
      ((8 * ζ ^ 3 - 84 * ζ ^ 2 + 294 * ζ - 315) * (64 * ζ ^ 6 - 960 * ζ ^ 5 + 6000 * ζ ^ 4 -
        192000 * ζ ^ 3 + 31500 * ζ ^ 2 - 23940 * ζ + 4725)) := by rfl

/-- Degasperis–Procesi Table 2 profile $P_0(Z) = (Z/3)^{1/4} w_0(\zeta)$ at $a = 0$. -/
def dpAlgP0 (Z : ℝ) : ℝ := (Z / 3) ^ (1 / 4 : ℝ) * dpAlgW0 (dpToPainleveZeta Z)

@[simp, grind =] theorem dpAlgP0_apply (Z : ℝ) :
    dpAlgP0 Z = (Z / 3) ^ (1 / 4 : ℝ) * dpAlgW0 (dpToPainleveZeta Z) := by rfl

/-- Degasperis–Procesi Table 2 profile $P_3(Z) = (Z/3)^{1/4} w_3(\zeta)$ at $a = 3$. -/
def dpAlgP3 (Z : ℝ) : ℝ := (Z / 3) ^ (1 / 4 : ℝ) * dpAlgW3 (dpToPainleveZeta Z)

@[simp, grind =] theorem dpAlgP3_apply (Z : ℝ) :
    dpAlgP3 Z = (Z / 3) ^ (1 / 4 : ℝ) * dpAlgW3 (dpToPainleveZeta Z) := by rfl

/-- Degasperis–Procesi Table 2 profile $P_6(Z) = (Z/3)^{1/4} w_6(\zeta)$ at $a = 6$. -/
def dpAlgP6 (Z : ℝ) : ℝ := (Z / 3) ^ (1 / 4 : ℝ) * dpAlgW6 (dpToPainleveZeta Z)

@[simp, grind =] theorem dpAlgP6_apply (Z : ℝ) :
    dpAlgP6 Z = (Z / 3) ^ (1 / 4 : ℝ) * dpAlgW6 (dpToPainleveZeta Z) := by rfl

/-- Degasperis–Procesi Table 2 profile $P_9(Z) = (Z/3)^{1/4} w_9(\zeta)$ at $a = 9$. -/
def dpAlgP9 (Z : ℝ) : ℝ := (Z / 3) ^ (1 / 4 : ℝ) * dpAlgW9 (dpToPainleveZeta Z)

@[simp, grind =] theorem dpAlgP9_apply (Z : ℝ) :
    dpAlgP9 Z = (Z / 3) ^ (1 / 4 : ℝ) * dpAlgW9 (dpToPainleveZeta Z) := by rfl

/-- `dpAlgW0` solves Painlevé III `(0, 0, 1, -1)` on $\{ \zeta \in \mathbb{R} : \zeta \ne 0 \}$. -/
theorem dpAlgW0_solves_painleveIII : IsPainleveIIISol 0 0 1 (-1) dpAlgW0 {ζ : ℝ | ζ ≠ 0} := by
  rw [isPainleveIIISol_iff]; intro ζ hζ
  have heq : dpAlgW0 = fun _ ↦ (1 : ℝ) := funext dpAlgW0_apply
  have hd1 : deriv dpAlgW0 = fun _ ↦ 0 := funext fun _ ↦ by rw [heq, deriv_const]
  refine ⟨hζ, one_ne_zero, heq ▸ differentiableAt_const 1, hd1 ▸ differentiableAt_const 0, ?_⟩
  rw [hd1, deriv_const, painleveIIIRHS_apply, dpAlgW0_apply]; field_simp [hζ]; ring

private lemma rational_solves_painleveIII {β ζ : ℝ} {N N' N'' M M' M'' : ℝ → ℝ}
    (hN : ∀ θ, HasDerivAt N (N' θ) θ) (hN' : ∀ θ, HasDerivAt N' (N'' θ) θ)
    (hM : ∀ θ, HasDerivAt M (M' θ) θ) (hM' : ∀ θ, HasDerivAt M' (M'' θ) θ)
    (hζ : ζ ≠ 0) (hNζ : N ζ ≠ 0) (hMζ : M ζ ≠ 0)
    (hpoly : ((N'' ζ * M ζ - N ζ * M'' ζ) * M ζ - 2 * M' ζ * (N' ζ * M ζ - N ζ * M' ζ)) *
        (ζ * N ζ) =
      ζ * (N' ζ * M ζ - N ζ * M' ζ) ^ 2 - (N' ζ * M ζ - N ζ * M' ζ) * N ζ * M ζ +
        β * N ζ * (M ζ) ^ 3 + ζ * (N ζ) ^ 4 - ζ * (M ζ) ^ 4) :
    ζ ≠ 0 ∧ (fun θ ↦ N θ / M θ) ζ ≠ 0 ∧ DifferentiableAt ℝ (fun θ ↦ N θ / M θ) ζ ∧
      DifferentiableAt ℝ (deriv (fun θ ↦ N θ / M θ)) ζ ∧
      deriv (deriv (fun θ ↦ N θ / M θ)) ζ =
        painleveIIIRHS 0 β 1 (-1) ζ ((fun θ ↦ N θ / M θ) ζ) (deriv (fun θ ↦ N θ / M θ) ζ) := by
  rcases rational_second_deriv hN hN' hM hM' hMζ with ⟨hdiff, hddiff, hd1, hd2⟩
  refine ⟨hζ, div_ne_zero hNζ hMζ, hdiff, hddiff, ?_⟩
  rw [hd2, hd1, painleveIIIRHS_apply]; field_simp [hζ, hNζ, hMζ]; linear_combination hpoly

/-- `dpAlgW3` solves Painlevé III `(0, 4, 1, -1)` wherever $\zeta(2\zeta - 3)(2\zeta - 1) \ne 0$. -/
theorem dpAlgW3_solves_painleveIII :
    IsPainleveIIISol 0 4 1 (-1) dpAlgW3 {ζ : ℝ | ζ ≠ 0 ∧ 2 * ζ - 3 ≠ 0 ∧ 2 * ζ - 1 ≠ 0} := by
  rw [isPainleveIIISol_iff, show dpAlgW3 = fun θ ↦ (2 * θ - 3) / (2 * θ - 1) from
    funext dpAlgW3_apply]
  exact fun ζ ⟨hζ, h3, h1⟩ ↦ rational_solves_painleveIII (hd_lin2_sub 3)
    (fun θ ↦ hasDerivAt_const θ 2) (hd_lin2_sub 1) (fun θ ↦ hasDerivAt_const θ 2)
    hζ h3 h1 (by ring)

/-- `dpAlgW6` solves Painlevé III `(0, 8, 1, -1)` on its non-degenerate rational locus. -/
theorem dpAlgW6_solves_painleveIII :
    IsPainleveIIISol 0 8 1 (-1) dpAlgW6
      {ζ : ℝ | ζ ≠ 0 ∧ (2 * ζ - 3) * (8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) ≠ 0 ∧
        (2 * ζ - 5) * (8 * ζ ^ 3 - 36 * ζ ^ 2 + 54 * ζ - 15) ≠ 0} := by
  rw [isPainleveIIISol_iff]; rintro ζ ⟨hζ, hNζ, hMζ⟩
  have hN := hasDerivAt_polyProd2 (hd_lin2_sub 3) (fun θ ↦ hasDerivAt_const θ 2)
    (dpW9P_deriv (-60) 150 (-105)).1 (dpW9P_deriv (-60) 150 (-105)).2
  have hM := hasDerivAt_polyProd2 (hd_lin2_sub 5) (fun θ ↦ hasDerivAt_const θ 2)
    (dpW9P_deriv (-36) 54 (-15)).1 (dpW9P_deriv (-36) 54 (-15)).2
  rw [show dpAlgW6 = fun θ ↦
      ((2 * θ - 3) * dpW9P (-60) 150 (-105) θ) / ((2 * θ - 5) * dpW9P (-36) 54 (-15) θ) from
    funext fun θ ↦ by simp only [dpAlgW6_apply, dpW9P]; ring]
  exact rational_solves_painleveIII hN.1 hN.2 hM.1 hM.2 hζ
    (by dsimp [dpW9P]; convert hNζ using 2; ring)
    (by dsimp [dpW9P]; convert hMζ using 2; ring) (by ring)

/-- Corrected `dpAlgW9` solves Painlevé III `(0, 12, 1, -1)` on its non-degenerate locus. -/
theorem dpAlgW9_solves_painleveIII :
    IsPainleveIIISol 0 12 1 (-1) dpAlgW9
      {ζ : ℝ | ζ ≠ 0 ∧
        (8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) * (64 * ζ ^ 6 - 1344 * ζ ^ 5 +
          11760 * ζ ^ 4 - 53760 * ζ ^ 3 + 132300 * ζ ^ 2 - 162540 * ζ + 72765) ≠ 0 ∧
        (8 * ζ ^ 3 - 84 * ζ ^ 2 + 294 * ζ - 315) * (64 * ζ ^ 6 - 960 * ζ ^ 5 +
          6000 * ζ ^ 4 - 19200 * ζ ^ 3 + 31500 * ζ ^ 2 - 23940 * ζ + 4725) ≠ 0} := by
  rw [isPainleveIIISol_iff]; rintro ζ ⟨hζ, hNζ, hMζ⟩
  have hN := dpW9PQ_deriv (-60) 150 (-105) (-1344) 11760 (-53760) 132300 (-162540) 72765
  have hM := dpW9PQ_deriv (-84) 294 (-315) (-960) 6000 (-19200) 31500 (-23940) 4725
  rw [show dpAlgW9 = fun θ ↦
      (dpW9P (-60) 150 (-105) θ * dpW9Q (-1344) 11760 (-53760) 132300 (-162540) 72765 θ) /
      (dpW9P (-84) 294 (-315) θ * dpW9Q (-960) 6000 (-19200) 31500 (-23940) 4725 θ) from
    funext fun θ ↦ by simp only [dpAlgW9_apply, dpW9P, dpW9Q]; ring]
  exact rational_solves_painleveIII hN.1 hN.2 hM.1 hM.2 hζ
    (by dsimp [dpW9P, dpW9Q]; convert hNζ using 2; ring)
    (by dsimp [dpW9P, dpW9Q]; convert hMζ using 2; ring) (by ring)

private lemma piiiBacklundComp_rat (α β ζ : ℝ) (w : ℝ → ℝ) {N N' M M' D₁ N₁ N₁' M₁ M₁' D₂ : ℝ → ℝ}
    (hN : ∀ θ, HasDerivAt N (N' θ) θ) (hM : ∀ θ, HasDerivAt M (M' θ) θ)
    (hD₁c : ContinuousAt D₁ ζ) (hN₁ : ∀ θ, HasDerivAt N₁ (N₁' θ) θ)
    (hM₁ : ∀ θ, HasDerivAt M₁ (M₁' θ) θ) (hNζ : N ζ ≠ 0) (hMζ : M ζ ≠ 0) (hD₁ζ : D₁ ζ ≠ 0)
    (hN₁ζ : N₁ ζ ≠ 0) (hM₁ζ : M₁ ζ ≠ 0) (hD₂ζ : D₂ ζ ≠ 0) (hw_eq : ∀ θ, w θ = N θ / M θ)
    (hD₁_eq : ∀ θ, θ * (N' θ * M θ - N θ * M' θ + N θ ^ 2 + M θ ^ 2) +
      (1 + α) * N θ * M θ = D₁ θ)
    (hw₁_eq : ∀ θ, M θ * (D₁ θ - (α + β + 2) * N θ * M θ) * M₁ θ = N₁ θ * (N θ * D₁ θ))
    (hD₂_eq : ζ * (N₁' ζ * M₁ ζ - N₁ ζ * M₁' ζ - N₁ ζ ^ 2 + M₁ ζ ^ 2) +
      (1 - (α + 2)) * N₁ ζ * M₁ ζ = D₂ ζ) :
    piiiBacklundComp α β ζ w = M₁ ζ * (-D₂ ζ - (α - β - 2) * N₁ ζ * M₁ ζ) / (N₁ ζ * D₂ ζ) := by
  have hu₁_ev : (fun η ↦ piiiBacklundW1 α β η (w η) (deriv w η)) =ᶠ[𝓝 ζ] fun η ↦ N₁ η / M₁ η := by
    filter_upwards [(hN ζ).continuousAt.eventually_ne hNζ, (hM ζ).continuousAt.eventually_ne hMζ,
      hD₁c.eventually_ne hD₁ζ, (hM₁ ζ).continuousAt.eventually_ne hM₁ζ] with η hNη hMη hD₁η hM₁η
    have hdη : deriv w η = (N' η * M η - N η * M' η) / (M η) ^ 2 := by
      rw [show w = fun θ ↦ N θ / M θ from funext hw_eq]; exact ((hN η).fun_div (hM η) hMη).deriv
    rw [hw_eq, hdη, piiiBacklundW1_div hNη hMη hD₁η (hD₁_eq η),
      div_eq_div_iff (mul_ne_zero hNη hD₁η) hM₁η]; exact hw₁_eq η
  have hdu₁ : deriv (fun η ↦ piiiBacklundW1 α β η (w η) (deriv w η)) ζ =
      (N₁' ζ * M₁ ζ - N₁ ζ * M₁' ζ) / (M₁ ζ) ^ 2 := by
    rw [hu₁_ev.deriv_eq]; exact ((hN₁ ζ).fun_div (hM₁ ζ) hM₁ζ).deriv
  have hu₁ζ : piiiBacklundW1 α β ζ (w ζ) (deriv w ζ) = N₁ ζ / M₁ ζ := hu₁_ev.self_of_nhds
  rw [piiiBacklundComp_apply, hu₁ζ, hdu₁, piiiBacklundW2_div hN₁ζ hM₁ζ hD₂ζ hD₂_eq,
    show (α + 2) - (β + 2) - 2 = α - β - 2 by ring]

/-- Table 2 Bäcklund generation $w_0 \mapsto w_3$ (, `main.tex:1032–1037`):
`piiiBacklundComp 0 0 ζ dpAlgW0 = dpAlgW3 ζ` away from poles. -/
theorem piiiBacklundComp_0_0_dpAlgW0 {ζ : ℝ} (hD₁ : 2 * ζ + 1 ≠ 0) (hw₁ : 2 * ζ - 1 ≠ 0) :
    piiiBacklundComp 0 0 ζ dpAlgW0 = dpAlgW3 ζ := by
  have h := piiiBacklundComp_rat 0 0 ζ dpAlgW0 (D₁ := fun θ ↦ 2 * θ + 1)
    (D₂ := fun θ ↦ (2 * θ + 1) ^ 2) (fun θ ↦ hasDerivAt_const θ 1) (fun θ ↦ hasDerivAt_const θ 1)
    (by fun_prop) (hd_lin2_sub 1) (hd_lin2 1) one_ne_zero one_ne_zero hD₁ hw₁ hD₁
    (pow_ne_zero 2 hD₁) (fun _ ↦ by rw [dpAlgW0_apply, div_one])
    (fun _ ↦ by ring) (fun _ ↦ by ring) (by ring)
  rw [h, dpAlgW3_apply]; field_simp [hw₁, hD₁]; ring

/-- Table 2 Bäcklund generation $w_3 \mapsto w_6$ (, `main.tex:1032–1037`):
`piiiBacklundComp 0 4 ζ dpAlgW3 = dpAlgW6 ζ` away from poles. -/
theorem piiiBacklundComp_0_4_dpAlgW3 {ζ : ℝ}
    (h1 : 2 * ζ - 1 ≠ 0) (h3 : 2 * ζ - 3 ≠ 0) (h5 : 2 * ζ - 5 ≠ 0)
    (hQ : 8 * ζ ^ 3 - 12 * ζ ^ 2 + 6 * ζ + 3 ≠ 0)
    (hP₁ : 8 * ζ ^ 3 - 36 * ζ ^ 2 + 54 * ζ - 15 ≠ 0) :
    piiiBacklundComp 0 4 ζ dpAlgW3 = dpAlgW6 ζ := by
  let P₁ := dpW9P (-36) 54 (-15); let Q := dpW9P (-12) 6 3
  have hQζ : Q ζ ≠ 0 := by dsimp [Q, dpW9P]; convert hQ using 2; ring
  have hP₁ζ : P₁ ζ ≠ 0 := by dsimp [P₁, dpW9P]; convert hP₁ using 2; ring
  have hD₂ : 3 * (2 * ζ - 5) * (2 * ζ - 1) * (Q ζ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero h5) h1) (pow_ne_zero 2 hQζ)
  have h := piiiBacklundComp_rat 0 4 ζ dpAlgW3 (D₁ := Q)
    (D₂ := fun θ ↦ 3 * (2 * θ - 5) * (2 * θ - 1) * (Q θ) ^ 2)
    (hd_lin2_sub 3) (hd_lin2_sub 1) ((dpW9P_deriv (-12) 6 3).1 ζ).continuousAt
    (hasDerivAt_polyProd2 (hd_lin2_sub 1) (fun θ ↦ hasDerivAt_const θ 2)
      (dpW9P_deriv (-36) 54 (-15)).1 (dpW9P_deriv (-36) 54 (-15)).2).1
    (hasDerivAt_polyProd2 (hd_lin2_sub 3) (fun θ ↦ hasDerivAt_const θ 2)
      (dpW9P_deriv (-12) 6 3).1 (dpW9P_deriv (-12) 6 3).2).1
    h3 h1 hQζ (mul_ne_zero h1 hP₁ζ) (mul_ne_zero h3 hQζ) hD₂ dpAlgW3_apply
    (fun _ ↦ by dsimp [Q, dpW9P]; ring) (fun _ ↦ by dsimp [P₁, Q, dpW9P]; ring)
    (by dsimp [P₁, Q, dpW9P, dpW9P']; ring)
  rw [h, dpAlgW6_apply]
  have hdeg : (2 * ζ - 3) * Q ζ * (-(3 * (2 * ζ - 5) * (2 * ζ - 1) * (Q ζ) ^ 2) -
      (0 - 4 - 2) * ((2 * ζ - 1) * P₁ ζ) * ((2 * ζ - 3) * Q ζ)) =
      3 * (2 * ζ - 1) ^ 2 * (Q ζ) ^ 2 *
        ((2 * ζ - 3) * (8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105)) := by
    dsimp [P₁, Q, dpW9P]; ring
  have hden : (2 * ζ - 1) * P₁ ζ * (3 * (2 * ζ - 5) * (2 * ζ - 1) * (Q ζ) ^ 2) =
      3 * (2 * ζ - 1) ^ 2 * (Q ζ) ^ 2 *
        ((2 * ζ - 5) * (8 * ζ ^ 3 - 36 * ζ ^ 2 + 54 * ζ - 15)) := by dsimp [P₁, dpW9P]; ring
  rw [hdeg, hden, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero three_ne_zero
    (pow_ne_zero 2 h1)) (pow_ne_zero 2 hQζ))]

/-- Table 2 Bäcklund generation $w_6 \mapsto w_9$ (, `main.tex:1032–1037`):
`piiiBacklundComp 0 8 ζ dpAlgW6 = dpAlgW9 ζ` away from poles. -/
theorem piiiBacklundComp_0_8_dpAlgW6 {ζ : ℝ}
    (h3 : 2 * ζ - 3 ≠ 0) (h5 : 2 * ζ - 5 ≠ 0)
    (hP₁ : 8 * ζ ^ 3 - 36 * ζ ^ 2 + 54 * ζ - 15 ≠ 0)
    (hP₂ : 8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105 ≠ 0)
    (hP₃ : 8 * ζ ^ 3 - 84 * ζ ^ 2 + 294 * ζ - 315 ≠ 0)
    (hQ₁ : 64 * ζ ^ 6 - 576 * ζ ^ 5 + 2160 * ζ ^ 4 - 3840 * ζ ^ 3 +
      2700 * ζ ^ 2 - 540 * ζ - 315 ≠ 0)
    (hQ₂ : 64 * ζ ^ 6 - 960 * ζ ^ 5 + 6000 * ζ ^ 4 - 19200 * ζ ^ 3 +
      31500 * ζ ^ 2 - 23940 * ζ + 4725 ≠ 0) :
    piiiBacklundComp 0 8 ζ dpAlgW6 = dpAlgW9 ζ := by
  let P₁ := dpW9P (-36) 54 (-15); let P₂ := dpW9P (-60) 150 (-105)
  let P₃ := dpW9P (-84) 294 (-315); let QD₁ := dpW9Q (-576) 2160 (-3840) 2700 (-540) (-315)
  let QM := dpW9Q (-960) 6000 (-19200) 31500 (-23940) 4725
  let QN := dpW9Q (-1344) 11760 (-53760) 132300 (-162540) 72765
  have hP₁ζ : P₁ ζ ≠ 0 := by dsimp [P₁, dpW9P]; convert hP₁ using 2; ring
  have hP₂ζ : P₂ ζ ≠ 0 := by dsimp [P₂, dpW9P]; convert hP₂ using 2; ring
  have hP₃ζ : P₃ ζ ≠ 0 := by dsimp [P₃, dpW9P]; convert hP₃ using 2; ring
  have hQD₁ζ : QD₁ ζ ≠ 0 := by dsimp [QD₁, dpW9Q]; convert hQ₁ using 2; ring
  have hQMζ : QM ζ ≠ 0 := by dsimp [QM, dpW9Q]; convert hQ₂ using 2; ring
  let D₁ : ℝ → ℝ := fun θ ↦ (2 * θ - 5) ^ 2 * (2 * θ - 3) * QD₁ θ
  let D₂ : ℝ → ℝ := fun θ ↦ 5 * P₃ θ * P₁ θ * (QD₁ θ) ^ 2
  have hD₁ζ : D₁ ζ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h5) h3) hQD₁ζ
  have hD₂ζ : D₂ ζ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hP₃ζ) hP₁ζ) (pow_ne_zero 2 hQD₁ζ)
  have hD₁c : ContinuousAt D₁ ζ :=
    (by dsimp [D₁, QD₁, dpW9Q]; fun_prop : Continuous D₁).continuousAt
  have h := piiiBacklundComp_rat 0 8 ζ dpAlgW6 (D₁ := D₁) (D₂ := D₂)
    (hasDerivAt_polyProd2 (hd_lin2_sub 3) (fun θ ↦ hasDerivAt_const θ 2)
      (dpW9P_deriv (-60) 150 (-105)).1 (dpW9P_deriv (-60) 150 (-105)).2).1
    (hasDerivAt_polyProd2 (hd_lin2_sub 5) (fun θ ↦ hasDerivAt_const θ 2)
      (dpW9P_deriv (-36) 54 (-15)).1 (dpW9P_deriv (-36) 54 (-15)).2).1
    hD₁c (dpW9PQ_deriv (-36) 54 (-15) (-960) 6000 (-19200) 31500 (-23940) 4725).1
    (dpW9PQ_deriv (-60) 150 (-105) (-576) 2160 (-3840) 2700 (-540) (-315)).1
    (mul_ne_zero h3 hP₂ζ) (mul_ne_zero h5 hP₁ζ) hD₁ζ (mul_ne_zero hP₁ζ hQMζ)
    (mul_ne_zero hP₂ζ hQD₁ζ) hD₂ζ (fun _ ↦ by dsimp [P₁, P₂, dpW9P]; rw [dpAlgW6_apply]; ring)
    (fun _ ↦ by dsimp [D₁, P₁, P₂, QD₁, dpW9P, dpW9P', dpW9Q]; ring)
    (fun _ ↦ by dsimp [D₁, P₁, P₂, QD₁, QM, dpW9P, dpW9Q]; ring)
    (by dsimp [D₂, P₁, P₂, P₃, QD₁, QM, dpW9P, dpW9P', dpW9Q, dpW9Q']; ring)
  rw [h, dpAlgW9_apply]
  have hdeg : P₂ ζ * QD₁ ζ * (-D₂ ζ - (0 - 8 - 2) * (P₁ ζ * QM ζ) * (P₂ ζ * QD₁ ζ)) =
      5 * (P₁ ζ) ^ 2 * (QD₁ ζ) ^ 2 * (P₂ ζ * QN ζ) := by
    dsimp [D₂, P₁, P₂, P₃, QD₁, QM, QN, dpW9P, dpW9Q]; ring
  have hden : P₁ ζ * QM ζ * D₂ ζ = 5 * (P₁ ζ) ^ 2 * (QD₁ ζ) ^ 2 * (P₃ ζ * QM ζ) := by
    dsimp [D₂]; ring
  rw [hdeg, hden, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 hP₁ζ)) (pow_ne_zero 2 hQD₁ζ))]
  dsimp [P₂, P₃, QM, QN, dpW9P, dpW9Q]; congr 1 <;> ring

/-- Degasperis–Procesi Table 2 profile $P_0(Z) = (Z/3)^{1/4}$ solves at $a = 0$
on $(0, \infty)$. -/
theorem dpAlgP0_solves_piiib3 : IsSimilarityPainleveLikeSol 3 0 dpAlgP0 (Ioi 0) := by
  rw [isSimilarityPainleveLikeSol_iff]; intro Z hZ
  have hev : dpAlgP0 =ᶠ[𝓝 Z] algebraicRampSeedP 3 := by
    filter_upwards [lt_mem_nhds hZ] with W hW
    rw [dpAlgP0_apply, dpAlgW0_apply, mul_one, algebraicRampSeedP_apply,
      Real.div_rpow hW.le (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv, mul_comm,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_div]; norm_num
  have hd_ev : deriv dpAlgP0 =ᶠ[𝓝 Z] deriv (algebraicRampSeedP 3) :=
    hev.eventuallyEq_nhds.mono fun _ h ↦ h.deriv_eq
  rcases isSimilarityPainleveLikeSol_iff.mp
      (isSimilarityPainleveLikeSol_algebraicRampSeedP (b := 3) (by norm_num)) Z hZ with
    ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, hev.self_of_nhds ▸ h2, h3.congr_of_eventuallyEq hev,
    h4.congr_of_eventuallyEq hd_ev, ?_⟩
  rw [hd_ev.deriv_eq, hd_ev.self_of_nhds, hev.self_of_nhds]; exact h5

private lemma dpAlgP_lift {a β : ℝ} {P w f g : ℝ → ℝ} (hβ : 4 / 3 * a = β)
    (hP_eq : P = fun Z ↦ (Z / 3) ^ (1 / 4 : ℝ) * w (dpToPainleveZeta Z))
    (hf : Continuous f) (hg : Continuous g)
    (hw_sol : IsPainleveIIISol 0 β 1 (-1) w {ζ : ℝ | ζ ≠ 0 ∧ f ζ ≠ 0 ∧ g ζ ≠ 0}) :
    IsSimilarityPainleveLikeSol 3 a P
      {Z ∈ Ioi (0 : ℝ) | f (dpToPainleveZeta Z) ≠ 0 ∧ g (dpToPainleveZeta Z) ≠ 0} := by
  have hV_open : IsOpen {ζ ∈ Ioi (0 : ℝ) | f ζ ≠ 0 ∧ g ζ ≠ 0} :=
    isOpen_Ioi.inter ((isOpen_ne.preimage hf).inter (isOpen_ne.preimage hg))
  have hwV : IsPainleveIIISol 0 (4 / 3 * a) 1 (-1) w {ζ ∈ Ioi (0 : ℝ) | f ζ ≠ 0 ∧ g ζ ≠ 0} := by
    rw [← hβ] at hw_sol; rw [isPainleveIIISol_iff] at hw_sol ⊢
    exact fun ζ hζ ↦ hw_sol ζ ⟨hζ.1.ne', hζ.2.1, hζ.2.2⟩
  simpa only [dp_preimage_Ioi_eq] using dp_lift_of_painleveIII a hP_eq hV_open (fun _ h ↦ h.1) hwV

/-- Degasperis–Procesi Table 2 profile $P_3(Z) = (Z/3)^{1/4} w_3(\zeta)$ solves
at $a = 3$ on its open positive non-degenerate locus $U_3$. -/
theorem dpAlgP3_solves_piiib3 :
    IsSimilarityPainleveLikeSol 3 3 dpAlgP3
      {Z ∈ Ioi (0 : ℝ) | 2 * dpToPainleveZeta Z - 3 ≠ 0 ∧ 2 * dpToPainleveZeta Z - 1 ≠ 0} :=
  dpAlgP_lift (by norm_num) (funext dpAlgP3_apply) (by fun_prop) (by fun_prop)
    dpAlgW3_solves_painleveIII

/-- Negated Table 2 profile $-P_3$ solves at $a = -3$ on $U_3$. -/
theorem neg_dpAlgP3_solves_piiib3 :
    IsSimilarityPainleveLikeSol 3 (-3) (fun Z ↦ -dpAlgP3 Z)
      {Z ∈ Ioi (0 : ℝ) | 2 * dpToPainleveZeta Z - 3 ≠ 0 ∧ 2 * dpToPainleveZeta Z - 1 ≠ 0} :=
  isSimilarityPainleveLikeSol_neg dpAlgP3_solves_piiib3

/-- Degasperis–Procesi Table 2 profile $P_6(Z) = (Z/3)^{1/4} w_6(\zeta)$ solves
at $a = 6$ on its open positive non-degenerate locus $U_6$. -/
theorem dpAlgP6_solves_piiib3 :
    IsSimilarityPainleveLikeSol 3 6 dpAlgP6
      {Z ∈ Ioi (0 : ℝ) | let ζ := dpToPainleveZeta Z
        (2 * ζ - 3) * (8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) ≠ 0 ∧
          (2 * ζ - 5) * (8 * ζ ^ 3 - 36 * ζ ^ 2 + 54 * ζ - 15) ≠ 0} :=
  dpAlgP_lift (by norm_num) (funext dpAlgP6_apply) (by fun_prop) (by fun_prop)
    dpAlgW6_solves_painleveIII

/-- Negated Table 2 profile $-P_6$ solves at $a = -6$ on $U_6$. -/
theorem neg_dpAlgP6_solves_piiib3 :
    IsSimilarityPainleveLikeSol 3 (-6) (fun Z ↦ -dpAlgP6 Z)
      {Z ∈ Ioi (0 : ℝ) | let ζ := dpToPainleveZeta Z
        (2 * ζ - 3) * (8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) ≠ 0 ∧
          (2 * ζ - 5) * (8 * ζ ^ 3 - 36 * ζ ^ 2 + 54 * ζ - 15) ≠ 0} :=
  isSimilarityPainleveLikeSol_neg dpAlgP6_solves_piiib3

/-- Degasperis–Procesi Table 2 profile $P_9(Z) = (Z/3)^{1/4} w_9(\zeta)$ solves
at $a = 9$ on its open positive non-degenerate locus $U_9$. -/
theorem dpAlgP9_solves_piiib3 :
    IsSimilarityPainleveLikeSol 3 9 dpAlgP9
      {Z ∈ Ioi (0 : ℝ) | let ζ := dpToPainleveZeta Z
        (8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) * (64 * ζ ^ 6 - 1344 * ζ ^ 5 +
          11760 * ζ ^ 4 - 53760 * ζ ^ 3 + 132300 * ζ ^ 2 - 162540 * ζ + 72765) ≠ 0 ∧
        (8 * ζ ^ 3 - 84 * ζ ^ 2 + 294 * ζ - 315) * (64 * ζ ^ 6 - 960 * ζ ^ 5 +
          6000 * ζ ^ 4 - 19200 * ζ ^ 3 + 31500 * ζ ^ 2 - 23940 * ζ + 4725) ≠ 0} :=
  dpAlgP_lift (by norm_num) (funext dpAlgP9_apply) (by fun_prop) (by fun_prop)
    dpAlgW9_solves_painleveIII

/-- Negated Table 2 profile $-P_9$ solves at $a = -9$ on $U_9$. -/
theorem neg_dpAlgP9_solves_piiib3 :
    IsSimilarityPainleveLikeSol 3 (-9) (fun Z ↦ -dpAlgP9 Z)
      {Z ∈ Ioi (0 : ℝ) | let ζ := dpToPainleveZeta Z
        (8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) * (64 * ζ ^ 6 - 1344 * ζ ^ 5 +
          11760 * ζ ^ 4 - 53760 * ζ ^ 3 + 132300 * ζ ^ 2 - 162540 * ζ + 72765) ≠ 0 ∧
        (8 * ζ ^ 3 - 84 * ζ ^ 2 + 294 * ζ - 315) * (64 * ζ ^ 6 - 960 * ζ ^ 5 +
          6000 * ζ ^ 4 - 19200 * ζ ^ 3 + 31500 * ζ ^ 2 - 23940 * ζ + 4725) ≠ 0} :=
  isSimilarityPainleveLikeSol_neg dpAlgP9_solves_piiib3

/-- **Joint non-vacuity of Table 2**: at $\zeta = 100$ and $Z = 3 (100 / 4)^{4/3}$, all three
Table 2 Painlevé III domains ($w_3, w_6, w_9$), all three Degasperis–Procesi domains
($U_3, U_6, U_9$), and the Bäcklund generation identities are simultaneously inhabited. -/
theorem dpAlg_table2_nonvacuous_100 :
    let Z : ℝ := 3 * (100 / 4 : ℝ) ^ (4 / 3 : ℝ)
    (100 : ℝ) ∈ {ζ : ℝ | ζ ≠ 0 ∧ 2 * ζ - 3 ≠ 0 ∧ 2 * ζ - 1 ≠ 0} ∧
    (100 : ℝ) ∈ {ζ : ℝ | ζ ≠ 0 ∧ (2 * ζ - 3) * (8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) ≠ 0 ∧
      (2 * ζ - 5) * (8 * ζ ^ 3 - 36 * ζ ^ 2 + 54 * ζ - 15) ≠ 0} ∧
    (100 : ℝ) ∈ {ζ : ℝ | ζ ≠ 0 ∧
      (8 * ζ ^ 3 - 60 * ζ ^ 2 + 150 * ζ - 105) * (64 * ζ ^ 6 - 1344 * ζ ^ 5 +
        11760 * ζ ^ 4 - 53760 * ζ ^ 3 + 132300 * ζ ^ 2 - 162540 * ζ + 72765) ≠ 0 ∧
      (8 * ζ ^ 3 - 84 * ζ ^ 2 + 294 * ζ - 315) * (64 * ζ ^ 6 - 960 * ζ ^ 5 +
        6000 * ζ ^ 4 - 19200 * ζ ^ 3 + 31500 * ζ ^ 2 - 23940 * ζ + 4725) ≠ 0} ∧
    0 < Z ∧ dpToPainleveZeta Z = 100 ∧
    piiiBacklundComp 0 0 100 dpAlgW0 = dpAlgW3 100 ∧
    piiiBacklundComp 0 4 100 dpAlgW3 = dpAlgW6 100 ∧
    piiiBacklundComp 0 8 100 dpAlgW6 = dpAlgW9 100 :=
  ⟨by norm_num, by norm_num, by norm_num, dp_Z_pos (by norm_num), dp_zeta_of_Z_eq (by norm_num),
    piiiBacklundComp_0_0_dpAlgW0 (by norm_num) (by norm_num),
    piiiBacklundComp_0_4_dpAlgW3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    piiiBacklundComp_0_8_dpAlgW6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Table 2 printed $a = 9$ counterexample**: at $\zeta = 2$, the printed formula `dpAlgW9Printed`
(with `-192000 * \ze^3` in line 1078 of `main.tex`) fails Painlevé III `(0, 12, 1, -1)`. -/
theorem dpAlgW9_printed_table2_counterexample :
    deriv (deriv dpAlgW9Printed) 2 ≠
      painleveIIIRHS 0 12 1 (-1) 2 (dpAlgW9Printed 2) (deriv dpAlgW9Printed 2) := by
  have hN := dpW9PQ_deriv (-60) 150 (-105) (-1344) 11760 (-53760) 132300 (-162540) 72765
  have hM := dpW9PQ_deriv (-84) 294 (-315) (-960) 6000 (-192000) 31500 (-23940) 4725
  have hM2 : dpW9P (-84) 294 (-315) 2 * dpW9Q (-960) 6000 (-192000) 31500 (-23940) 4725 2 ≠ 0 := by
    dsimp [dpW9P, dpW9Q]; norm_num
  rcases rational_second_deriv (ζ := 2) hN.1 hN.2 hM.1 hM.2 hM2 with ⟨_, _, hd1, hd2⟩
  rw [show dpAlgW9Printed = fun θ ↦
      (dpW9P (-60) 150 (-105) θ * dpW9Q (-1344) 11760 (-53760) 132300 (-162540) 72765 θ) /
      (dpW9P (-84) 294 (-315) θ * dpW9Q (-960) 6000 (-192000) 31500 (-23940) 4725 θ) from
    funext fun θ ↦ by simp only [dpAlgW9Printed_apply, dpW9P, dpW9Q]; ring,
    hd2, hd1, painleveIIIRHS_apply]; change _ ≠ _; norm_num

/-- As $Z \to \infty$, $\zeta(Z) = 4(Z/3)^{3/4} \to \infty$. -/
theorem tendsto_dpToPainleveZeta_atTop : Tendsto dpToPainleveZeta atTop atTop := by
  rw [show dpToPainleveZeta = fun Z : ℝ ↦ 4 * (Z / 3) ^ (3 / 4 : ℝ) from
    funext dpToPainleveZeta_apply]
  exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))).const_mul_atTop (by norm_num)

private lemma tendsto_div_atTop_one {w n d : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hn : Tendsto n atTop (𝓝 L)) (hd : Tendsto d atTop (𝓝 L))
    (hev : ∀ ζ > 0, w ζ = n ζ / d ζ) : Tendsto w atTop (𝓝 1) := by
  have hev' : w =ᶠ[atTop] n / d :=
    eventually_atTop.mpr ⟨1, fun ζ hζ ↦ by rw [Pi.div_apply, hev ζ (by linarith)]⟩
  have hdiv : Tendsto (n / d) atTop (𝓝 (L / L)) := hn.div hd hL
  rw [div_self hL] at hdiv; exact hdiv.congr' hev'.symm

/-- $w_0(\zeta) \to 1$ as $\zeta \to \infty$. -/
theorem tendsto_dpAlgW0_atTop : Tendsto dpAlgW0 atTop (𝓝 1) := by
  rw [show dpAlgW0 = fun _ : ℝ ↦ (1 : ℝ) from funext dpAlgW0_apply]; exact tendsto_const_nhds

/-- $w_3(\zeta) \to 1$ as $\zeta \to \infty$. -/
theorem tendsto_dpAlgW3_atTop : Tendsto dpAlgW3 atTop (𝓝 1) :=
  tendsto_div_atTop_one (by norm_num : (2 : ℝ) ≠ 0) (tendsto_invPoly1 2 (-3))
    (tendsto_invPoly1 2 (-1)) fun ζ hζ ↦ by rw [dpAlgW3_apply]; field_simp [hζ.ne']; ring

/-- $w_6(\zeta) \to 1$ as $\zeta \to \infty$. -/
theorem tendsto_dpAlgW6_atTop : Tendsto dpAlgW6 atTop (𝓝 1) :=
  tendsto_div_atTop_one (by norm_num : (2 * 8 : ℝ) ≠ 0)
    ((tendsto_invPoly1 2 (-3)).mul (tendsto_invPoly3 8 (-60) 150 (-105)))
    ((tendsto_invPoly1 2 (-5)).mul (tendsto_invPoly3 8 (-36) 54 (-15)))
    fun ζ hζ ↦ by rw [dpAlgW6_apply]; field_simp [hζ.ne']; ring

/-- $w_9(\zeta) \to 1$ as $\zeta \to \infty$. -/
theorem tendsto_dpAlgW9_atTop : Tendsto dpAlgW9 atTop (𝓝 1) :=
  tendsto_div_atTop_one (by norm_num : (8 * 64 : ℝ) ≠ 0)
    ((tendsto_invPoly3 8 (-60) 150 (-105)).mul
      (tendsto_invPoly6 64 (-1344) 11760 (-53760) 132300 (-162540) 72765))
    ((tendsto_invPoly3 8 (-84) 294 (-315)).mul
      (tendsto_invPoly6 64 (-960) 6000 (-19200) 31500 (-23940) 4725))
    fun ζ hζ ↦ by rw [dpAlgW9_apply]; field_simp [hζ.ne']; ring

private lemma tendsto_dpAlgP_div_dpAlgP0 {w : ℝ → ℝ} (hw : Tendsto w atTop (𝓝 1)) :
    Tendsto (fun Z ↦ ((Z / 3) ^ (1 / 4 : ℝ) * w (dpToPainleveZeta Z)) / dpAlgP0 Z)
      atTop (𝓝 1) := by
  have hev : (fun Z ↦ ((Z / 3) ^ (1 / 4 : ℝ) * w (dpToPainleveZeta Z)) / dpAlgP0 Z) =ᶠ[atTop]
      fun Z ↦ w (dpToPainleveZeta Z) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ
    have hc : (Z / 3) ^ (1 / 4 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (div_pos hZ (by norm_num)) _).ne'
    rw [dpAlgP0_apply, dpAlgW0_apply, mul_one]; field_simp [hc]
  exact (hw.comp tendsto_dpToPainleveZeta_atTop).congr' hev.symm

/-- Asymptotic ramp ratio $P_0(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (`main.tex:1038–1039`). -/
theorem tendsto_dpAlgP0_div_dpAlgP0_atTop :
    Tendsto (fun Z ↦ dpAlgP0 Z / dpAlgP0 Z) atTop (𝓝 1) := by
  simpa only [dpAlgP0_apply] using tendsto_dpAlgP_div_dpAlgP0 tendsto_dpAlgW0_atTop

/-- Asymptotic ramp ratio $P_3(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (`main.tex:1038–1039`). -/
theorem tendsto_dpAlgP3_div_dpAlgP0_atTop :
    Tendsto (fun Z ↦ dpAlgP3 Z / dpAlgP0 Z) atTop (𝓝 1) := by
  simpa only [dpAlgP3_apply] using tendsto_dpAlgP_div_dpAlgP0 tendsto_dpAlgW3_atTop

/-- Asymptotic ramp ratio $P_6(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (`main.tex:1038–1039`). -/
theorem tendsto_dpAlgP6_div_dpAlgP0_atTop :
    Tendsto (fun Z ↦ dpAlgP6 Z / dpAlgP0 Z) atTop (𝓝 1) := by
  simpa only [dpAlgP6_apply] using tendsto_dpAlgP_div_dpAlgP0 tendsto_dpAlgW6_atTop

/-- Asymptotic ramp ratio $P_9(Z) / P_0(Z) \to 1$ as $Z \to \infty$ (`main.tex:1038–1039`). -/
theorem tendsto_dpAlgP9_div_dpAlgP0_atTop :
    Tendsto (fun Z ↦ dpAlgP9 Z / dpAlgP0 Z) atTop (𝓝 1) := by
  simpa only [dpAlgP9_apply] using tendsto_dpAlgP_div_dpAlgP0 tendsto_dpAlgW9_atTop

/-- Asymptotic ramp ratio $(-P_3(Z)) / P_0(Z) \to -1$ as $Z \to \infty$ (`main.tex:1111`). -/
theorem tendsto_neg_dpAlgP3_div_dpAlgP0_atTop :
    Tendsto (fun Z ↦ (-dpAlgP3 Z) / dpAlgP0 Z) atTop (𝓝 (-1)) := by
  simpa only [neg_div] using tendsto_dpAlgP3_div_dpAlgP0_atTop.neg

/-- Asymptotic ramp ratio $(-P_6(Z)) / P_0(Z) \to -1$ as $Z \to \infty$ (`main.tex:1111`). -/
theorem tendsto_neg_dpAlgP6_div_dpAlgP0_atTop :
    Tendsto (fun Z ↦ (-dpAlgP6 Z) / dpAlgP0 Z) atTop (𝓝 (-1)) := by
  simpa only [neg_div] using tendsto_dpAlgP6_div_dpAlgP0_atTop.neg

/-- Asymptotic ramp ratio $(-P_9(Z)) / P_0(Z) \to -1$ as $Z \to \infty$ (`main.tex:1111`). -/
theorem tendsto_neg_dpAlgP9_div_dpAlgP0_atTop :
    Tendsto (fun Z ↦ (-dpAlgP9 Z) / dpAlgP0 Z) atTop (𝓝 (-1)) := by
  simpa only [neg_div] using tendsto_dpAlgP9_div_dpAlgP0_atTop.neg

end Papers.arxiv_2201_00265

end
