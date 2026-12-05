module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, Daniel J. Ratliff,
   "Reappraisal of Whitham's 1967 theory for wave-mean flow interaction in shallow water",
   arXiv:2203.04033 (v1), https://arxiv.org/abs/2203.04033. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04033.UncoupledShallowWater
public import Papers.arxiv_2203_04033.CoupledShallowWater

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Unconditional Non-Vacuity Witnesses for the Shallow-Water Modulation Theorems

Concrete non-degenerate space-time field witnesses proving joint satisfiability of all hypotheses
of the main PDE reduction theorems in `UncoupledShallowWater` and `CoupledShallowWater` under
standard Lean axioms:

- `meanFlow_wme_witness` for `meanFlow_wme_to_shallowWater`,
- `wave_wme_witness` for `wave_wme_to_shallowWater`,
- `coupled_wme_witness` for `coupled_wme_summary` (and `meanFlow_coupled_wme_to_shallowWater`,
  `wave_coupled_wme_to_shallowWater`),
- `linearized_coupled_wme_witness` for `linearized_coupled_wme_summary`.
-/

public section

namespace Papers.arxiv_2203_04033

noncomputable section

private lemma hasDerivAt_linear_t (c₀ c₁ c₂ y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * y) c₁ t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s) (0 + c₁) t :=
    (hasDerivAt_const t c₀).fun_add (by simpa using (hasDerivAt_id t).const_mul c₁)
  convert h1.fun_add (hasDerivAt_const t (c₂ * y)) using 1
  ring

private lemma hasDerivAt_linear_x (c₀ c₁ c₂ s x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c₀ + c₁ * s + c₂ * y) c₂ x := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ c₀ + c₁ * s) 0 x := hasDerivAt_const x _
  have h2 : HasDerivAt (fun y : ℝ ↦ c₂ * y) c₂ x := by
    simpa using (hasDerivAt_id x).const_mul c₂
  convert h1.fun_add h2 using 1
  ring

private lemma hasDerivAt_aff_neg (x : ℝ) :
    HasDerivAt (fun κ : ℝ ↦ 1 - (κ - 1)) (-1) x := by
  have hsub : HasDerivAt (fun κ : ℝ ↦ κ - 1) 1 x := by
    simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x 1)
  convert (hasDerivAt_const x (1 : ℝ)).fun_sub hsub using 1
  ring

/-- Concrete non-degenerate space-time witness for `meanFlow_wme_to_shallowWater`:
`h₀ = 1, g = 1, b(s, y) = -3 s + y, u(s, y) = -3 s + 1 + 2 y` satisfy all mean-flow modulation
equations and produce non-trivial shallow-water derivatives at `(t, x) = (0, 0)`. -/
theorem meanFlow_wme_witness :
    let g : ℝ := 1
    let h₀ : ℝ := 1
    let b : ℝ → ℝ → ℝ := fun s y ↦ 0 + (-3) * s + 1 * y
    let u : ℝ → ℝ → ℝ := fun s y ↦ 1 + (-3) * s + 2 * y
    let γ : ℝ → ℝ → ℝ := fun s y ↦ u s y ^ 2 / 2 + g * (h₀ + b s y)
    let h : ℝ → ℝ → ℝ := fun s y ↦ h₀ + b s y
    0 < h 0 0 ∧ u 0 0 ≠ 0 ∧ deriv (u 0) 0 ≠ 0 ∧
      deriv (fun s ↦ u s 0) 0 + deriv (γ 0) 0 = 0 ∧
      deriv (fun s ↦ h s 0) 0 + deriv (fun y ↦ u 0 y * h 0 y) 0 = 0 ∧
      deriv (fun s ↦ u s 0) 0 + u 0 0 * deriv (u 0) 0 + g * deriv (h 0) 0 = 0 := by
  intro g h₀ b u γ h
  have hb_t : HasDerivAt (fun s ↦ b s 0) (-3) 0 := hasDerivAt_linear_t 0 (-3) 1 0 0
  have hb_x : HasDerivAt (b 0) 1 0 := hasDerivAt_linear_x 0 (-3) 1 0 0
  have hu_t : HasDerivAt (fun s ↦ u s 0) (-3) 0 := hasDerivAt_linear_t 1 (-3) 2 0 0
  have hu_x : HasDerivAt (u 0) 2 0 := hasDerivAt_linear_x 1 (-3) 2 0 0
  have hLb : ∀ y, deriv (fun b' ↦ meanFlowLagrangian b' (γ 0 y) (u 0 y) g h₀) (b 0 y) = 0 :=
    fun y ↦ by rw [meanFlowLagrangian_deriv_b]; dsimp [γ]; ring
  have haction :
      deriv (fun y ↦ deriv (fun u' ↦ meanFlowLagrangian (b 0 y) (γ 0 y) u' g h₀) (u 0 y)) 0 -
        deriv (fun s ↦ deriv (fun γ' ↦ meanFlowLagrangian (b s 0) γ' (u s 0) g h₀)
          (γ s 0)) 0 = 0 := by
    simp only [meanFlowLagrangian_deriv_u, meanFlowLagrangian_deriv_gamma]
    have hd_uh : HasDerivAt (fun y ↦ u 0 y * (h₀ + b 0 y))
        (2 * (h₀ + b 0 0) + u 0 0 * (0 + 1)) 0 :=
      hu_x.fun_mul ((hasDerivAt_const 0 h₀).fun_add hb_x)
    have hd_neg : HasDerivAt (fun s ↦ -(h₀ + b s 0)) (-(0 + (-3))) 0 :=
      ((hasDerivAt_const 0 h₀).fun_add hb_t).fun_neg
    rw [hd_uh.deriv, hd_neg.deriv]
    norm_num [b, u, h₀]
  have hγ_x : HasDerivAt (γ 0) (u 0 0 * 2 + g * (0 + 1)) 0 := by
    have h1 := ((hu_x.fun_pow 2).div_const 2).fun_add
      (((hasDerivAt_const 0 h₀).fun_add hb_x).const_mul g)
    convert h1 using 1
    push_cast; ring
  have hwaves : deriv (fun s ↦ u s 0) 0 + deriv (γ 0) 0 = 0 := by
    rw [hu_t.deriv, hγ_x.deriv]; norm_num [u, g]
  have hsw := meanFlow_wme_to_shallowWater hb_t.differentiableAt hb_x.differentiableAt
    hu_t.differentiableAt hu_x.differentiableAt hLb haction hwaves
  refine ⟨by norm_num [h, b, h₀], by norm_num [u], by rw [hu_x.deriv]; norm_num, hwaves, ?_,
    hsw.2.2.1⟩
  exact hsw.1

/-- Concrete non-degenerate space-time witness for `wave_wme_to_shallowWater` with strictly
spatially varying `Gω` and wavenumber-dependent `Γ : ℝ → ℝ`:
`Gω _ κ = -(1 + κ^2)`, `G_k _ κ = κ * (1 + κ^2)`, `ω₀(κ) = κ^2 / 2`, `Γ(κ) = -(1 + κ^2)`,
`k(s', y) = 1 + s' + y`, `a(s', y) = 1 - 2 s' + (1/2) y` satisfy all wave modulation hypotheses
with `g' = -1/2 < 0` and `Gω (ω₀ (k 0 0)) (k 0 0) ≠ Gω (ω₀ (k 0 1)) (k 0 1)`. -/
theorem wave_wme_witness :
    let Gω : ℝ → ℝ → ℝ := fun _ κ ↦ -(1 + κ ^ 2)
    let G_k : ℝ → ℝ → ℝ := fun _ κ ↦ κ * (1 + κ ^ 2)
    let ω₀ : ℝ → ℝ := fun κ ↦ κ ^ 2 / 2
    let Γ : ℝ → ℝ := fun κ ↦ -(1 + κ ^ 2)
    let k : ℝ → ℝ → ℝ := fun s' y ↦ 1 + 1 * s' + 1 * y
    let a : ℝ → ℝ → ℝ := fun s' y ↦ 1 + (-2) * s' + (1 / 2) * y
    let ω : ℝ → ℝ → ℝ := fun s' y ↦ 0 + 0 * s' + (-1) * y
    let ω₀'' : ℝ := 1
    let ω₂ : ℝ := -1
    let s : ℝ := -1
    let H : ℝ → ℝ → ℝ := fun s' y ↦ waveDepth Gω ω₀ (k s' y) (a s' y)
    let V : ℝ → ℝ → ℝ := fun s' y ↦ waveVelocity Gω G_k ω₀ (k s' y)
    let g' : ℝ := 1 / |Gω (ω₀ (k 0 0)) (k 0 0)| * ω₀'' * ω₂
    0 < H 0 0 ∧ g' < 0 ∧ deriv (V 0) 0 ≠ 0 ∧ s ^ 2 = 1 ∧
      Gω (ω₀ (k 0 0)) (k 0 0) ≠ Gω (ω₀ (k 0 1)) (k 0 1) ∧
      (∀ y, Γ (k 0 y) = -Gω (ω₀ (k 0 y)) (k 0 y) * ω₂) ∧
      deriv (fun s' ↦ k s' 0) 0 + deriv (ω 0) 0 = 0 ∧
      deriv (fun s' ↦ H s' 0) 0 + deriv (fun y ↦ H 0 y * V 0 y) 0 = 0 ∧
      deriv (fun s' ↦ V s' 0) 0 + V 0 0 * deriv (V 0) 0 + g' * deriv (H 0) 0 = 0 := by
  intro Gω G_k ω₀ Γ k a ω ω₀'' ω₂ s H V g'
  have hk_t : HasDerivAt (fun s' ↦ k s' 0) 1 0 := hasDerivAt_linear_t 1 1 1 0 0
  have hk_x : HasDerivAt (k 0) 1 0 := hasDerivAt_linear_x 1 1 1 0 0
  have ha_t : HasDerivAt (fun s' ↦ a s' 0) (-2) 0 := hasDerivAt_linear_t 1 (-2) (1 / 2) 0 0
  have ha_x : HasDerivAt (a 0) (1 / 2) 0 := hasDerivAt_linear_x 1 (-2) (1 / 2) 0 0
  have hω_x : HasDerivAt (ω 0) (-1) 0 := hasDerivAt_linear_x 0 0 (-1) 0 0
  have hH_fn : ∀ s' y, H s' y = (1 + k s' y ^ 2) * a s' y ^ 2 := fun s' y ↦ by
    have hpos : 0 ≤ 1 + k s' y ^ 2 := by positivity
    simp only [H, waveDepth_apply, Gω, abs_neg, abs_of_nonneg hpos]
  have hV_fn : ∀ s' y, V s' y = k s' y := fun s' y ↦ by
    have hne : 1 + k s' y ^ 2 ≠ 0 := by positivity
    simp only [V, waveVelocity_apply, Gω, G_k]
    field_simp [hne]
  have h1k_t : HasDerivAt (fun s' ↦ 1 + k s' 0 ^ 2) 2 0 := by
    convert (hasDerivAt_const 0 (1 : ℝ)).fun_add (hk_t.fun_pow 2) using 1
    push_cast; norm_num [k]
  have h1k_x : HasDerivAt (fun y ↦ 1 + k 0 y ^ 2) 2 0 := by
    convert (hasDerivAt_const 0 (1 : ℝ)).fun_add (hk_x.fun_pow 2) using 1
    push_cast; norm_num [k]
  have ha2_t : HasDerivAt (fun s' ↦ a s' 0 ^ 2) (-4) 0 := by
    convert ha_t.fun_pow 2 using 1
    push_cast; norm_num [a]
  have ha2_x : HasDerivAt (fun y ↦ a 0 y ^ 2) 1 0 := by
    convert ha_x.fun_pow 2 using 1
    push_cast; norm_num [a]
  have hH_t : HasDerivAt (fun s' ↦ H s' 0) (-6) 0 := by
    rw [show (fun s' ↦ H s' 0) = fun s' ↦ (1 + k s' 0 ^ 2) * a s' 0 ^ 2 from
      funext fun s' ↦ hH_fn s' 0]
    convert h1k_t.fun_mul ha2_t using 1
    norm_num [k, a]
  have hH_x : HasDerivAt (H 0) 4 0 := by
    rw [show H 0 = fun y ↦ (1 + k 0 y ^ 2) * a 0 y ^ 2 from funext fun y ↦ hH_fn 0 y]
    convert h1k_x.fun_mul ha2_x using 1
    norm_num [k, a]
  have hHV_x : HasDerivAt (fun y ↦ H 0 y * V 0 y) 6 0 := by
    rw [show (fun y ↦ H 0 y * V 0 y) = fun y ↦ H 0 y * k 0 y from
      funext fun y ↦ by rw [hV_fn]]
    convert hH_x.fun_mul hk_x using 1
    norm_num [hH_fn, k, a]
  have hdV : HasDerivAt (waveVelocity Gω G_k ω₀) ω₀'' (k 0 0) := by
    rw [show waveVelocity Gω G_k ω₀ = id from funext fun z ↦ by
      have hne : 1 + z ^ 2 ≠ 0 := by positivity
      simp only [waveVelocity_apply, Gω, G_k, id_eq]
      field_simp [hne]]
    exact hasDerivAt_id (k 0 0)
  have haction :
      deriv (fun y ↦ G_k (ω₀ (k 0 y)) (k 0 y) * a 0 y ^ 2) 0 -
        deriv (fun s' ↦ Gω (ω₀ (k s' 0)) (k s' 0) * a s' 0 ^ 2) 0 = 0 := by
    rw [show (fun y ↦ G_k (ω₀ (k 0 y)) (k 0 y) * a 0 y ^ 2) = fun y ↦ H 0 y * V 0 y from
        funext fun y ↦ by rw [hH_fn, hV_fn]; simp only [G_k]; ring,
      show (fun s' ↦ Gω (ω₀ (k s' 0)) (k s' 0) * a s' 0 ^ 2) = fun s' ↦ -H s' 0 from
        funext fun s' ↦ by rw [hH_fn]; simp only [Gω]; ring,
      hHV_x.deriv, hH_t.fun_neg.deriv]
    ring
  have hwaves : deriv (fun s' ↦ k s' 0) 0 + deriv (ω 0) 0 = 0 := by
    rw [hk_t.deriv, hω_x.deriv]; ring
  have hdisp_x : Gω (ω₀ (k 0 0)) (k 0 0) * deriv (ω 0) 0 +
      G_k (ω₀ (k 0 0)) (k 0 0) * deriv (k 0) 0 +
      deriv (fun y ↦ Γ (k 0 y) * a 0 y ^ 2) 0 = 0 := by
    have hΓa : HasDerivAt (fun y ↦ Γ (k 0 y) * a 0 y ^ 2) (-4) 0 := by
      rw [show (fun y ↦ Γ (k 0 y) * a 0 y ^ 2) = fun y ↦ -H 0 y from
        funext fun y ↦ by rw [hH_fn]; simp only [Γ]; ring]
      exact hH_x.fun_neg
    rw [hω_x.deriv, hk_x.deriv, hΓa.deriv]
    norm_num [Gω, G_k, k]
  have hs_sign : ∀ s' y, Gω (ω₀ (k s' y)) (k s' y) = s * |Gω (ω₀ (k s' y)) (k s' y)| :=
    fun s' y ↦ by
      have hpos : 0 ≤ 1 + k s' y ^ 2 := by positivity
      simp only [Gω, s, abs_neg, abs_of_nonneg hpos]; ring
  have hGω_ne : ∀ y, Gω (ω₀ (k 0 y)) (k 0 y) ≠ 0 := fun y ↦ by
    have hpos : 0 < 1 + k 0 y ^ 2 := by positivity
    simp only [Gω]; linarith
  have hΓ : ∀ y, Γ (k 0 y) = -Gω (ω₀ (k 0 y)) (k 0 y) * ω₂ := fun y ↦ by
    simp only [Γ, Gω, ω₂]; ring
  have hsw := wave_wme_to_shallowWater (Γ := Γ) (s := s) (ω₀'' := ω₀'') (ω₂ := ω₂)
    (by norm_num [s]) hs_sign hGω_ne hΓ hdV hk_t.differentiableAt hk_x.differentiableAt
    hH_t.differentiableAt hH_x.differentiableAt hHV_x.differentiableAt haction hwaves hdisp_x
  have hVx : deriv (V 0) 0 = 1 := by
    rw [show V 0 = k 0 from funext fun y ↦ hV_fn 0 y]
    exact hk_x.deriv
  refine ⟨?_, ?_, ?_, ?_, ?_, hΓ, hwaves, hsw.1, hsw.2.2.1⟩
  · norm_num [hH_fn, k, a]
  · norm_num [g', Gω, k, ω₀'', ω₂]
  · rw [hVx]; norm_num
  · norm_num [s]
  · norm_num [Gω, k]

/-- Concrete non-degenerate space-time witness for `coupled_wme_summary` (and hence also
`meanFlow_coupled_wme_to_shallowWater` and `wave_coupled_wme_to_shallowWater`) using
`g = 1, h₀ = 1, k₀ = 1, ω₀ = 1, c₀ = 1, b = 0, u(s, y) = -2 B₀ s - 2 y, H(s, y) = 1 - s + 2 y,
k(s, y) = 1 - s + y` at `(t, x) = (0, 0)`. -/
theorem coupled_wme_witness :
    let g : ℝ := 1
    let h₀ : ℝ := 1
    let k₀ : ℝ := 1
    let ω₀ : ℝ := 1
    let c₀ : ℝ := 1
    let D₀ : ℝ := 1
    let ω₀'' : ℝ := -1
    let ω₂ : ℝ := 1 / 2
    let u₀ : ℝ := 0
    let B₀ : ℝ := (1 / 2 : ℝ) * 1 * ((1 - Real.tanh 1 ^ 2) / Real.tanh 1) * 1 * 1
    let b : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : ℝ → ℝ → ℝ := fun s y ↦ 0 + (-2 * B₀) * s + (-2) * y
    let H : ℝ → ℝ → ℝ := fun s y ↦ 1 + (-1) * s + 2 * y
    let E : ℝ → ℝ → ℝ := fun s y ↦ ω₀ * H s y
    let k : ℝ → ℝ → ℝ := fun s y ↦ 1 + (-1) * s + 1 * y
    let γ : ℝ → ℝ → ℝ := fun s y ↦
      u s y ^ 2 / 2 + g * b s y +
        (1 / 2 : ℝ) * k₀ * E s y * ((1 - Real.tanh (k₀ * h₀) ^ 2) / Real.tanh (k₀ * h₀))
    let ω₀' : ℝ → ℝ := fun κ ↦ 1 - (κ - 1)
    let V : ℝ → ℝ → ℝ := fun s y ↦ u₀ + ω₀' (k s y)
    let g' : ℝ := coupledModifiedGravity ω₀ ω₀'' ω₂ g
    0 < H 0 0 ∧ g' < 0 ∧ deriv (V 0) 0 ≠ 0 ∧
      ω₀ = k₀ * c₀ ∧ ω₂ = (g / (2 * ω₀)) * k₀ ^ 3 * D₀ ∧
      deriv (fun s ↦ u s 0) 0 + deriv (γ 0) 0 = 0 ∧
      (deriv (fun s ↦ b s 0) 0 + deriv (fun y ↦ u 0 y * (h₀ + b 0 y)) 0 =
        -deriv (fun y ↦ k₀ * H 0 y) 0) ∧
      (deriv (fun s ↦ u s 0) 0 + u 0 0 * deriv (u 0) 0 + g * deriv (b 0) 0 =
        -deriv (fun y ↦ k₀ * B₀ * H 0 y / h₀) 0) ∧
      (deriv (fun s ↦ H s 0) 0 + deriv (fun y ↦ V 0 y * H 0 y) 0 = 0) ∧
      (deriv (fun s ↦ V s 0) 0 + V 0 0 * deriv (V 0) 0 + g' * deriv (H 0) 0 =
        -k₀ * ω₀'' * deriv (u 0) 0 - ω₀'' * (k₀ * B₀ / h₀) * deriv (b 0) 0 -
          B₀ * b 0 0 * deriv (V 0) 0) := by
  intro g h₀ k₀ ω₀ c₀ D₀ ω₀'' ω₂ u₀ B₀ b u H E k γ ω₀' V g'
  let kB₀_fn : ℝ → ℝ := fun κ ↦ κ * B₀
  have hB₀ : (1 / 2 : ℝ) * k₀ * ((1 - Real.tanh (k₀ * h₀) ^ 2) / Real.tanh (k₀ * h₀)) =
      B₀ / (h₀ * c₀) := by simp [B₀, k₀, h₀, c₀]
  have hV_k : HasDerivAt ω₀' ω₀'' (k 0 0) := by
    simpa [ω₀', ω₀''] using hasDerivAt_aff_neg (k 0 0)
  have hkB₀_deriv : HasDerivAt kB₀_fn B₀ (k 0 0) := by
    simpa [kB₀_fn] using (hasDerivAt_id (k 0 0)).mul_const B₀
  have hb_t : HasDerivAt (fun s ↦ b s 0) 0 0 := hasDerivAt_const 0 0
  have hb_x : HasDerivAt (b 0) 0 0 := hasDerivAt_const 0 0
  have hu_t : HasDerivAt (fun s ↦ u s 0) (-2 * B₀) 0 := hasDerivAt_linear_t 0 (-2 * B₀) (-2) 0 0
  have hu_x : HasDerivAt (u 0) (-2) 0 := hasDerivAt_linear_x 0 (-2 * B₀) (-2) 0 0
  have hH_t : HasDerivAt (fun s ↦ H s 0) (-1) 0 := hasDerivAt_linear_t 1 (-1) 2 0 0
  have hH_x : HasDerivAt (H 0) 2 0 := hasDerivAt_linear_x 1 (-1) 2 0 0
  have hk_t : HasDerivAt (fun s ↦ k s 0) (-1) 0 := hasDerivAt_linear_t 1 (-1) 1 0 0
  have hk_x : HasDerivAt (k 0) 1 0 := hasDerivAt_linear_x 1 (-1) 1 0 0
  have hmean_action : deriv (fun y ↦ u 0 y * (h₀ + b 0 y) + E 0 y / c₀) 0 -
      deriv (fun s ↦ -(h₀ + b s 0)) 0 = 0 := by
    have h1 : HasDerivAt (fun y ↦ u 0 y * (h₀ + b 0 y) + E 0 y / c₀)
        ((-2) * (h₀ + b 0 0) + u 0 0 * (0 + 0) + (ω₀ * 2) / c₀) 0 :=
      (hu_x.fun_mul ((hasDerivAt_const 0 h₀).fun_add hb_x)).fun_add
        ((hH_x.const_mul ω₀).div_const c₀)
    have h2 : HasDerivAt (fun s ↦ -(h₀ + b s 0)) 0 0 := by
      simpa using ((hasDerivAt_const 0 h₀).fun_add hb_t).fun_neg
    rw [h1.deriv, h2.deriv]; norm_num [u, b, h₀, ω₀, c₀]
  have hmom : deriv (fun s ↦ u s 0) 0 + deriv (γ 0) 0 = 0 := by
    have h1 : HasDerivAt (γ 0) (u 0 0 * (-2) + g * 0 + B₀ * 2) 0 := by
      have hterm1 : HasDerivAt (fun y ↦ u 0 y ^ 2 / 2) (u 0 0 * (-2)) 0 := by
        convert (hu_x.fun_pow 2).div_const 2 using 1; push_cast; ring
      have hterm2 : HasDerivAt (fun y ↦ g * b 0 y) (g * 0) 0 := hb_x.const_mul g
      have hterm3 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * k₀ * E 0 y *
          ((1 - Real.tanh (k₀ * h₀) ^ 2) / Real.tanh (k₀ * h₀))) (B₀ * 2) 0 := by
        rw [show (fun y ↦ (1 / 2 : ℝ) * k₀ * E 0 y *
            ((1 - Real.tanh (k₀ * h₀) ^ 2) / Real.tanh (k₀ * h₀))) =
            fun y ↦ B₀ * H 0 y from funext fun y ↦ by simp [B₀, E, k₀, h₀, ω₀]; ring]
        exact hH_x.const_mul B₀
      exact (hterm1.fun_add hterm2).fun_add hterm3
    rw [hu_t.deriv, h1.deriv]; simp [u, g]; ring
  have hwave_action : deriv (fun s ↦ E s 0 / ω₀) 0 +
      deriv (fun y ↦ (u₀ + ω₀' (k 0 y)) * (E 0 y / ω₀)) 0 = 0 := by
    have h1 : (fun s ↦ E s 0 / ω₀) = fun s ↦ H s 0 := funext fun s ↦ by simp [E, ω₀]
    have h2 : (fun y ↦ (u₀ + ω₀' (k 0 y)) * (E 0 y / ω₀)) =
        fun y ↦ ω₀' (k 0 y) * H 0 y := funext fun y ↦ by simp [E, ω₀, u₀]
    have hcomp : HasDerivAt (fun y ↦ ω₀' (k 0 y)) (ω₀'' * 1) 0 := by
      change HasDerivAt (ω₀' ∘ k 0) _ 0
      exact hV_k.comp 0 hk_x
    have hprod : HasDerivAt (fun y ↦ ω₀' (k 0 y) * H 0 y)
        ((ω₀'' * 1) * H 0 0 + ω₀' (k 0 0) * 2) 0 := hcomp.fun_mul hH_x
    rw [h1, h2, hH_t.deriv, hprod.deriv]; norm_num [ω₀', k, H, ω₀'', ω₀]
  have hk_eqn : deriv (fun s ↦ k s 0) 0 + (u₀ + ω₀' (k 0 0)) * deriv (k 0) 0 +
      deriv (fun y ↦ (k₀ ^ 3 * D₀) * H 0 y) 0 =
      -deriv (fun y ↦ kB₀_fn (k 0 y) * b 0 y) 0 - k 0 0 * deriv (u 0) 0 := by
    have hkb : HasDerivAt (fun y ↦ kB₀_fn (k 0 y) * b 0 y) 0 0 := by
      simpa [b] using hasDerivAt_const 0 (0 : ℝ)
    rw [hk_t.deriv, hk_x.deriv, (hH_x.const_mul (k₀ ^ 3 * D₀)).deriv, hkb.deriv, hu_x.deriv]
    norm_num [u₀, ω₀', k, k₀, D₀]
  have hk0 : k 0 0 = k₀ := by norm_num [k, k₀]
  have hkB₀_val : kB₀_fn (k 0 0) = k 0 0 * B₀ / h₀ := by simp [kB₀_fn, h₀]
  have hsum := @coupled_wme_summary b u γ H E k ω₀' kB₀_fn u₀ g h₀ k₀ ω₀ c₀ B₀ ω₀'' ω₂ D₀ B₀
    0 0 one_ne_zero one_ne_zero one_ne_zero (by norm_num [ω₀, k₀, c₀])
    (by norm_num [ω₀, g, k₀, D₀, ω₂]) (fun _ _ ↦ rfl) hB₀ hk0 hV_k hkB₀_val hkB₀_deriv
    hb_t.differentiableAt hb_x.differentiableAt hu_t.differentiableAt hu_x.differentiableAt
    hH_x.differentiableAt hk_t.differentiableAt hk_x.differentiableAt (fun _ ↦ by ring)
    hmean_action hmom hwave_action hk_eqn
  have hVx : deriv (fun y ↦ u₀ + ω₀' (k 0 y)) 0 = -1 := by
    have hcomp : HasDerivAt (fun y ↦ ω₀' (k 0 y)) (ω₀'' * 1) 0 := by
      change HasDerivAt (ω₀' ∘ k 0) _ 0; exact hV_k.comp 0 hk_x
    exact (hcomp.const_add u₀).deriv.trans (by norm_num [ω₀''])
  refine ⟨by norm_num [H], by norm_num [g', coupledModifiedGravity_apply, ω₀, ω₀'', ω₂, g],
    by rw [hVx]; norm_num, by norm_num [ω₀, k₀, c₀], by norm_num [ω₀, g, k₀, D₀, ω₂],
    hmom, hsum.1, hsum.2.1, hsum.2.2.1, hsum.2.2.2.1⟩

/-- Concrete non-degenerate space-time witness for `linearized_coupled_wme_summary` around
`b = 0, u = 0, V = c_g = 1` at `(t, x) = (0, 0)`. -/
theorem linearized_coupled_wme_witness :
    let g : ℝ := 1
    let h₀ : ℝ := 1
    let k₀ : ℝ := 1
    let ω₀ : ℝ := 1
    let ω₀'' : ℝ := -1
    let ω₂ : ℝ := 1 / 2
    let u₀ : ℝ := 0
    let c_g : ℝ := 1
    let B₀ : ℝ := 1 / 2
    let kB₀_deriv : ℝ := 1 / 2
    let b : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : ℝ → ℝ → ℝ := fun s y ↦ 0 + (-3 * B₀) * s + (-2) * y
    let H : ℝ → ℝ → ℝ := fun s y ↦ 1 + (-1) * s + 2 * y
    let k : ℝ → ℝ → ℝ := fun s y ↦ 1 + (-1) * s + 1 * y
    let ω₀' : ℝ → ℝ := fun κ ↦ 1 - (κ - 1)
    let V : ℝ → ℝ → ℝ := fun s y ↦ u₀ + ω₀' (k s y)
    let g' : ℝ := coupledModifiedGravity ω₀ ω₀'' ω₂ g
    0 < H 0 0 ∧ g' < 0 ∧ deriv (V 0) 0 ≠ 0 ∧
      (deriv (fun s ↦ b s 0) 0 + h₀ * deriv (u 0) 0 = -k₀ * deriv (H 0) 0) ∧
      (deriv (fun s ↦ u s 0) 0 + g * deriv (b 0) 0 =
        -(k₀ * B₀ / h₀) * deriv (H 0) 0 - (kB₀_deriv / (h₀ * ω₀'')) * H 0 0 * deriv (V 0) 0) ∧
      (deriv (fun s ↦ H s 0) 0 + c_g * deriv (H 0) 0 + H 0 0 * deriv (V 0) 0 = 0) ∧
      (deriv (fun s ↦ V s 0) 0 + c_g * deriv (V 0) 0 + g' * deriv (H 0) 0 =
        -k₀ * ω₀'' * deriv (u 0) 0 - ω₀'' * (k₀ * B₀ / h₀) * deriv (b 0) 0) := by
  intro g h₀ k₀ ω₀ ω₀'' ω₂ u₀ c_g B₀ kB₀_deriv b u H k ω₀' V g'
  let kB₀_num : ℝ → ℝ := fun κ ↦ κ * B₀
  have hV_k : HasDerivAt ω₀' ω₀'' (k 0 0) := by
    simpa [ω₀', ω₀''] using hasDerivAt_aff_neg (k 0 0)
  have hkB₀_deriv : HasDerivAt kB₀_num kB₀_deriv (k 0 0) := by
    simpa [kB₀_num, kB₀_deriv, B₀] using (hasDerivAt_id (k 0 0)).mul_const B₀
  have hb_x : HasDerivAt (b 0) 0 0 := hasDerivAt_const 0 0
  have hu_t : HasDerivAt (fun s ↦ u s 0) (-3 * B₀) 0 := hasDerivAt_linear_t 0 (-3 * B₀) (-2) 0 0
  have hu_x : HasDerivAt (u 0) (-2) 0 := hasDerivAt_linear_x 0 (-3 * B₀) (-2) 0 0
  have hH_t : HasDerivAt (fun s ↦ H s 0) (-1) 0 := hasDerivAt_linear_t 1 (-1) 2 0 0
  have hH_x : HasDerivAt (H 0) 2 0 := hasDerivAt_linear_x 1 (-1) 2 0 0
  have hk_t : HasDerivAt (fun s ↦ k s 0) (-1) 0 := hasDerivAt_linear_t 1 (-1) 1 0 0
  have hk_x : HasDerivAt (k 0) 1 0 := hasDerivAt_linear_x 1 (-1) 1 0 0
  have heq1 : deriv (fun s ↦ b s 0) 0 + deriv (fun y ↦ u 0 y * (h₀ + b 0 y)) 0 =
      -deriv (fun y ↦ k₀ * H 0 y) 0 := by
    have h1 : HasDerivAt (fun y ↦ u 0 y * (h₀ + b 0 y)) (-2) 0 := by
      convert hu_x.fun_mul ((hasDerivAt_const 0 h₀).fun_add hb_x) using 1; norm_num [h₀, b, u]
    rw [show deriv (fun s ↦ b s 0) 0 = 0 from deriv_const 0 0, h1.deriv,
      (hH_x.const_mul k₀).deriv]; norm_num [k₀]
  have heq2 : deriv (fun s ↦ u s 0) 0 + u 0 0 * deriv (u 0) 0 + g * deriv (b 0) 0 =
      -deriv (fun y ↦ kB₀_num (k 0 y) * H 0 y / h₀) 0 := by
    have hcomp : HasDerivAt (fun y ↦ kB₀_num (k 0 y)) (kB₀_deriv * 1) 0 := by
      change HasDerivAt (kB₀_num ∘ k 0) _ 0; exact hkB₀_deriv.comp 0 hk_x
    have h1 : HasDerivAt (fun y ↦ kB₀_num (k 0 y) * H 0 y / h₀)
        (((kB₀_deriv * 1) * H 0 0 + kB₀_num (k 0 0) * 2) / h₀) 0 :=
      (hcomp.fun_mul hH_x).div_const h₀
    rw [hu_t.deriv, hu_x.deriv, hb_x.deriv, h1.deriv]
    norm_num [u, g, h₀, B₀, kB₀_num, k, H, kB₀_deriv]
  have heq3 : deriv (fun s ↦ H s 0) 0 + deriv (fun y ↦ (u₀ + ω₀' (k 0 y)) * H 0 y) 0 = 0 := by
    have hcomp : HasDerivAt (fun y ↦ ω₀' (k 0 y)) (ω₀'' * 1) 0 := by
      change HasDerivAt (ω₀' ∘ k 0) _ 0; exact hV_k.comp 0 hk_x
    have h1 : HasDerivAt (fun y ↦ (u₀ + ω₀' (k 0 y)) * H 0 y)
        ((0 + ω₀'' * 1) * H 0 0 + (u₀ + ω₀' (k 0 0)) * 2) 0 :=
      ((hasDerivAt_const 0 u₀).fun_add hcomp).fun_mul hH_x
    rw [hH_t.deriv, h1.deriv]; norm_num [u₀, ω₀', k, H, ω₀'']
  have heq4 : deriv (fun s ↦ u₀ + ω₀' (k s 0)) 0 +
      (u₀ + ω₀' (k 0 0)) * deriv (fun y ↦ u₀ + ω₀' (k 0 y)) 0 +
      g' * deriv (H 0) 0 = -k₀ * ω₀'' * deriv (u 0) 0 - ω₀'' * (k₀ * B₀ / h₀) * deriv (b 0) 0 -
      (kB₀_deriv / h₀) * b 0 0 * deriv (fun y ↦ u₀ + ω₀' (k 0 y)) 0 := by
    have h1 : HasDerivAt (fun s ↦ u₀ + ω₀' (k s 0)) (ω₀'' * (-1)) 0 := by
      have hc : HasDerivAt (fun s ↦ ω₀' (k s 0)) (ω₀'' * (-1)) 0 := by
        convert (hasDerivAt_const 0 (1 : ℝ)).fun_sub
          (hk_t.fun_sub (hasDerivAt_const 0 (1 : ℝ))) using 1
        norm_num [ω₀'']
      simpa using hc.const_add u₀
    have h2 : HasDerivAt (fun y ↦ u₀ + ω₀' (k 0 y)) (ω₀'' * 1) 0 := by
      have hc : HasDerivAt (fun y ↦ ω₀' (k 0 y)) (ω₀'' * 1) 0 := by
        change HasDerivAt (ω₀' ∘ k 0) _ 0; exact hV_k.comp 0 hk_x
      simpa using hc.const_add u₀
    rw [h1.deriv, h2.deriv, hH_x.deriv, hu_x.deriv, hb_x.deriv]
    norm_num [u₀, ω₀', k, k₀, ω₀'', ω₀, ω₂, g, g', coupledModifiedGravity_apply, b]
  have hlin := @linearized_coupled_wme_summary b u H k ω₀' kB₀_num u₀ ω₀ ω₀'' ω₂ g h₀ k₀ B₀
    kB₀_deriv c_g 0 0 (by simp [b]) (by simp [u]) (by norm_num [u₀, ω₀', k, c_g])
    (by norm_num [ω₀'']) hV_k (by norm_num [kB₀_num, k, k₀]) hkB₀_deriv hb_x.differentiableAt
    hu_x.differentiableAt hH_x.differentiableAt hk_x.differentiableAt heq1 heq2 heq3 heq4
  have hVx : deriv (fun y ↦ u₀ + ω₀' (k 0 y)) 0 = -1 := by
    have hc : HasDerivAt (fun y ↦ ω₀' (k 0 y)) (ω₀'' * 1) 0 := by
      change HasDerivAt (ω₀' ∘ k 0) _ 0; exact hV_k.comp 0 hk_x
    exact (hc.const_add u₀).deriv.trans (by norm_num [ω₀''])
  exact ⟨by norm_num [H], by norm_num [g', coupledModifiedGravity_apply, ω₀, ω₀'', ω₂, g],
    by rw [hVx]; norm_num, hlin.1, hlin.2.1, hlin.2.2.1, hlin.2.2.2⟩

end

end Papers.arxiv_2203_04033
