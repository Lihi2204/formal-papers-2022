module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Section 5.3 Poisson–Laplace Decomposition and Exact Benchmark PDEs

Formalization of the Poisson–Laplace boundary decomposition (`\label{for:lap}`, lines 1373–1381)
and the two exact Poisson benchmarks in Section 5.3 (`\label{for:poi}`, lines 1341–1355; 3-spike
inhomogeneous density, lines 1570–1582) of `test225.tex`
(`arXiv:2208.10443v4`). All declarations live in `namespace Papers.arxiv_2208_10443`.
-/

public section

namespace Papers.arxiv_2208_10443

open Set Laplacian Gradient
open scoped Topology InnerProductSpace

private lemma contDiff_coord (i : Fin 2) : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff

private lemma laplacian_coord_eq_zero (i : Fin 2) :
    Δ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) = 0 := by
  ext p
  rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) =
      fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i from funext fun _ ↦ by
        ext v; exact congrArg (· v) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).fderiv,
    fderiv_const_apply, map_zero, Pi.zero_apply]

private lemma norm_sq_gradient_coord (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) p‖ ^ 2 = 1 := by
  set b := EuclideanSpace.basisFun (Fin 2) ℝ; rw [← b.sum_sq_inner_left]
  have hf (j : Fin 2) : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) p (b j) =
      if j = i then 1 else 0 := by
    rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) =
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) from rfl, ContinuousLinearMap.fderiv]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.proj, EuclideanSpace.single,
      PiLp.single_apply, eq_comm]
  simp_rw [inner_gradient_left, hf]; fin_cases i <;> simp

private lemma laplacian_comp_coord (i : Fin 2) {F : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffAt ℝ 2 F (p i)) :
    Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (q i)) p = deriv (deriv F) (p i) := by
  rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (q i)) = F ∘ (fun q ↦ q i) from rfl,
    ContDiffAt.laplacian_comp (q := fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) (x := p)
      hF ((contDiff_coord i).of_le le_top).contDiffAt, laplacian_coord_eq_zero i,
    norm_sq_gradient_coord i p]; simp

private lemma laplacian_sep_mul {F G : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffAt ℝ 2 F (p 0)) (hG : ContDiffAt ℝ 2 G (p 1)) :
    Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (q 0) * G (q 1)) p =
      deriv (deriv F) (p 0) * G (p 1) + F (p 0) * deriv (deriv G) (p 1) := by
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := F ∘ π₀; let g : EuclideanSpace ℝ (Fin 2) → ℝ := G ∘ π₁
  have hf : ContDiffAt ℝ 2 f p := hF.comp p ((contDiff_coord 0).of_le le_top).contDiffAt
  have hg : ContDiffAt ℝ 2 g p := hG.comp p ((contDiff_coord 1).of_le le_top).contDiffAt
  have hinner : ⟪∇ f p, ∇ g p⟫_ℝ = 0 := by
    set b := EuclideanSpace.basisFun (Fin 2) ℝ
    have h0 : ⟪b 0, ∇ g p⟫_ℝ = 0 := by
      have hg' := fderiv_comp p (hG.differentiableAt (by norm_num)) π₁.differentiableAt
      simp only [ContinuousLinearMap.fderiv] at hg'
      rw [real_inner_comm, inner_gradient_left, show fderiv ℝ g p = _ from hg',
        ContinuousLinearMap.comp_apply]
      simp [b, π₁, EuclideanSpace.basisFun_apply, EuclideanSpace.proj]
    have h1 : ⟪∇ f p, b 1⟫_ℝ = 0 := by
      have hf' := fderiv_comp p (hF.differentiableAt (by norm_num)) π₀.differentiableAt
      simp only [ContinuousLinearMap.fderiv] at hf'
      rw [inner_gradient_left, show fderiv ℝ f p = _ from hf', ContinuousLinearMap.comp_apply]
      simp [b, π₀, EuclideanSpace.basisFun_apply, EuclideanSpace.proj]
    rw [← b.sum_inner_mul_inner (∇ f p) (∇ g p), Fin.sum_univ_two, h0, h1]; ring
  change Δ (fun q ↦ f q * g q) p = _; rw [hf.laplacian_fun_mul hg, hinner]
  change f p * Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ G (q 1)) p + 2 * 0 +
    g p * Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (q 0)) p = _
  rw [laplacian_comp_coord 0 hF, laplacian_comp_coord 1 hG]; dsimp [f, g, π₀, π₁]; ring

private lemma contDiff_sin_affine (c a b : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ c * Real.sin (a * s + b)) :=
  (contDiff_const.mul (Real.contDiff_sin.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))).of_le le_top

private lemma contDiff_cos_affine (c a b : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ c * Real.cos (a * s + b)) :=
  (contDiff_const.mul (Real.contDiff_cos.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))).of_le le_top

private lemma contDiffAt_sin_coord (c a b : ℝ) (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ c * Real.sin (a * q i + b)) p :=
  (contDiff_sin_affine c a b).contDiffAt.comp p ((contDiff_coord i).of_le le_top).contDiffAt

private lemma contDiffAt_cos_coord (c a b : ℝ) (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ c * Real.cos (a * q i + b)) p :=
  (contDiff_cos_affine c a b).contDiffAt.comp p ((contDiff_coord i).of_le le_top).contDiffAt

private lemma deriv_deriv_sin_affine (c a b t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ c * Real.sin (a * s + b))) t =
      -(c * a ^ 2) * Real.sin (a * t + b) := by
  have hm (r : ℝ) : HasDerivAt (fun s : ℝ ↦ a * s + b) a r := by
    simpa using ((hasDerivAt_id r).const_mul a).add_const b
  rw [show deriv (fun s ↦ c * Real.sin (a * s + b)) = fun s ↦ c * a * Real.cos (a * s + b) from
      funext fun s ↦ by rw [((hm s).sin.const_mul c).deriv]; ring,
    ((hm t).cos.const_mul (c * a)).deriv]; ring

private lemma deriv_deriv_cos_affine (c a b t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ c * Real.cos (a * s + b))) t =
      -(c * a ^ 2) * Real.cos (a * t + b) := by
  have hm (r : ℝ) : HasDerivAt (fun s : ℝ ↦ a * s + b) a r := by
    simpa using ((hasDerivAt_id r).const_mul a).add_const b
  rw [show deriv (fun s ↦ c * Real.cos (a * s + b)) = fun s ↦ -(c * a) * Real.sin (a * s + b)
      from funext fun s ↦ by rw [((hm s).cos.const_mul c).deriv]; ring,
    ((hm t).sin.const_mul (-(c * a))).deriv]; ring

private lemma deriv_deriv_exp_neg_sq (k t x : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.exp (-(k ^ 2) * (s - t) ^ 2))) x =
      2 * Real.exp (-(k ^ 2) * (x - t) ^ 2) * (-(k ^ 2) + 2 * k ^ 4 * (x - t) ^ 2) := by
  let e : ℝ → ℝ := fun s ↦ Real.exp (-(k ^ 2) * (s - t) ^ 2)
  have he_d (s : ℝ) : HasDerivAt e (e s * (-(k ^ 2) * (2 * (s - t)))) s :=
    (by simpa using (((hasDerivAt_id s).sub_const t).pow 2).const_mul (-(k ^ 2)) :
      HasDerivAt (fun r : ℝ ↦ -(k ^ 2) * (r - t) ^ 2) (-(k ^ 2) * (2 * (s - t))) s).exp
  have hx : HasDerivAt (fun r : ℝ ↦ (-(2 * k ^ 2)) * (r - t)) (-(2 * k ^ 2)) x := by
    simpa using ((hasDerivAt_id x).sub_const t).const_mul (-(2 * k ^ 2))
  have hm := (hx.mul (he_d x)).deriv
  change deriv (fun s ↦ (-(2 * k ^ 2)) * (s - t) * e s) x = _ at hm
  rw [show deriv e = fun s ↦ (-(2 * k ^ 2)) * (s - t) * e s from
    funext fun s ↦ by rw [(he_d s).deriv]; ring, hm]; dsimp [e]; ring

/-! ### Section 1: Poisson–Laplace Decomposition -/

/-- **Poisson–Laplace decomposition**: if `u` solves `Δ u = f` on `Ω` and `uh`
solves `Δ uh = 0` on `Ω` with `uh = g - u` on `frontier Ω`, then `Δ (u + uh) = f` on `Ω` and
`u + uh = g` on `frontier Ω`. -/
theorem poisson_eq_particular_add_harmonic
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {f g u uh : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (huh_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 uh x)
    (hu_lap : ∀ x ∈ Ω, Δ u x = f x) (huh_harm : ∀ x ∈ Ω, Δ uh x = 0)
    (huh_bc : ∀ x ∈ frontier Ω, uh x = g x - u x) :
    (∀ x ∈ Ω, Δ (u + uh) x = f x) ∧ (∀ x ∈ frontier Ω, (u + uh) x = g x) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [ContDiffAt.laplacian_add (hu_cd x hx) (huh_cd x hx), hu_lap x hx, huh_harm x hx, add_zero]
  · simp only [Pi.add_apply, huh_bc x hx]; ring

/-- Non-vacuity witness for `poisson_eq_particular_add_harmonic` on `Metric.ball 0 1`. -/
theorem poisson_eq_particular_add_harmonic_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 4
    let uh : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 / 4 + x 0
    Ω.Nonempty ∧ (frontier Ω).Nonempty ∧ (∀ x ∈ Ω, ContDiffAt ℝ 2 u x) ∧
      (∀ x ∈ Ω, ContDiffAt ℝ 2 uh x) ∧ (∀ x ∈ Ω, Δ u x = f x) ∧ (∀ x ∈ Ω, Δ uh x = 0) ∧
      (∀ x ∈ frontier Ω, uh x = g x - u x) ∧ (∀ x ∈ Ω, Δ (u + uh) x = f x) ∧
      (∀ x ∈ frontier Ω, (u + uh) x = g x) := by
  intro Ω u uh f g
  have hu_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x := fun _ _ ↦
    ((contDiff_id.norm_sq ℝ).div_const 4).of_le le_top |>.contDiffAt
  have huh_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 uh x := fun _ _ ↦
    (contDiff_coord 0).of_le le_top |>.contDiffAt
  have hu_lap : ∀ x ∈ Ω, Δ u x = f x := fun x _ ↦ by
    have hn : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x :=
      ((contDiff_id.norm_sq ℝ).of_le le_top).contDiffAt
    have hnsq : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = 4 := by
      rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]; norm_num
    rw [show u = (1 / 4 : ℝ) • (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) from
        funext fun y ↦ by simp [u, div_eq_inv_mul],
      InnerProductSpace.laplacian_smul (1 / 4 : ℝ) hn, smul_eq_mul, hnsq]; simp [f]
  have huh_harm : ∀ x ∈ Ω, Δ uh x = 0 := fun x _ ↦ congrFun (laplacian_coord_eq_zero 0) x
  have hfr : frontier Ω = Metric.sphere 0 1 := frontier_ball 0 (by norm_num : (1 : ℝ) ≠ 0)
  have huh_bc : ∀ x ∈ frontier Ω, uh x = g x - u x := fun x hx ↦ by
    rw [hfr, Metric.mem_sphere, dist_zero_right] at hx; simp [u, uh, g, hx]
  have hm := poisson_eq_particular_add_harmonic hu_cd huh_cd hu_lap huh_harm huh_bc
  refine ⟨⟨0, Metric.mem_ball_self (by norm_num)⟩, ⟨!₂[(1 : ℝ), 0], ?_⟩,
    hu_cd, huh_cd, hu_lap, huh_harm, huh_bc, hm.1, hm.2⟩
  rw [hfr, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp

/-! ### Section 2: Section 5.3 Benchmark 1 -/

/-- Exact solution `φ` for Section 5.3 Benchmark 1. -/
noncomputable def poissonBenchmark1Phi (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 12 : ℝ) * Real.sin (12 * p 0) - (1 / 16 : ℝ) * Real.cos (16 * p 1 + 8 / 5) -
    (1 / 13 : ℝ) * Real.cos (9 * p 0) * Real.sin (6 * p 1)

theorem poissonBenchmark1Phi_def (p : EuclideanSpace ℝ (Fin 2)) : poissonBenchmark1Phi p =
    (1 / 12 : ℝ) * Real.sin (12 * p 0) - (1 / 16 : ℝ) * Real.cos (16 * p 1 + 8 / 5) -
      (1 / 13 : ℝ) * Real.cos (9 * p 0) * Real.sin (6 * p 1) := by unfold poissonBenchmark1Phi; rfl

@[simp, grind =]
theorem poissonBenchmark1Phi_apply (x y : ℝ) : poissonBenchmark1Phi !₂[x, y] =
    (1 / 12 : ℝ) * Real.sin (12 * x) - (1 / 16 : ℝ) * Real.cos (16 * y + 8 / 5) -
      (1 / 13 : ℝ) * Real.cos (9 * x) * Real.sin (6 * y) := by simp [poissonBenchmark1Phi_def]

/-- Exact right-hand side `f` for Section 5.3 Benchmark 1. -/
noncomputable def poissonBenchmark1F (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  9 * Real.cos (9 * p 0) * Real.sin (6 * p 1) + 16 * Real.cos (16 * p 1 + 8 / 5) -
    12 * Real.sin (12 * p 0)

theorem poissonBenchmark1F_def (p : EuclideanSpace ℝ (Fin 2)) : poissonBenchmark1F p =
    9 * Real.cos (9 * p 0) * Real.sin (6 * p 1) + 16 * Real.cos (16 * p 1 + 8 / 5) -
      12 * Real.sin (12 * p 0) := by unfold poissonBenchmark1F; rfl

@[simp, grind =]
theorem poissonBenchmark1F_apply (x y : ℝ) : poissonBenchmark1F !₂[x, y] =
    9 * Real.cos (9 * x) * Real.sin (6 * y) + 16 * Real.cos (16 * y + 8 / 5) -
      12 * Real.sin (12 * x) := by simp [poissonBenchmark1F_def]

/-- `poissonBenchmark1Phi` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_poissonBenchmark1Phi : ContDiff ℝ ⊤ poissonBenchmark1Phi := by
  have h0 := contDiff_coord 0; have h1 := contDiff_coord 1
  rw [show poissonBenchmark1Phi = _ from funext poissonBenchmark1Phi_def]
  exact ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul h0))).sub
    (contDiff_const.mul (Real.contDiff_cos.comp
      ((contDiff_const.mul h1).add contDiff_const)))).sub
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul h0))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul h1)))

/-- Exact Laplacian identity `Δ poissonBenchmark1Phi = poissonBenchmark1F`. -/
theorem laplacian_poissonBenchmark1Phi : Δ poissonBenchmark1Phi = poissonBenchmark1F := by
  ext p
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (1 / 12 : ℝ) * Real.sin (12 * q 0 + 0)
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (1 / 16 : ℝ) * Real.cos (16 * q 1 + 8 / 5)
  let f₃ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q ↦ ((1 / 13 : ℝ) * Real.cos (9 * q 0 + 0)) * (1 * Real.sin (6 * q 1 + 0))
  have hf₁ := contDiffAt_sin_coord (1 / 12) 12 0 0 p
  have hf₂ := contDiffAt_cos_coord (1 / 16) 16 (8 / 5) 1 p
  have hf₁₂ : ContDiffAt ℝ 2 (f₁ - f₂) p := hf₁.sub hf₂
  have hf₃ : ContDiffAt ℝ 2 f₃ p :=
    (contDiffAt_cos_coord (1 / 13) 9 0 0 p).mul (contDiffAt_sin_coord 1 6 0 1 p)
  rw [show poissonBenchmark1Phi = (f₁ - f₂) - f₃ from funext fun q ↦ by
      simp only [poissonBenchmark1Phi_def, f₁, f₂, f₃, Pi.sub_apply, add_zero, one_mul],
    ContDiffAt.laplacian_sub hf₁₂ hf₃, ContDiffAt.laplacian_sub hf₁ hf₂,
    laplacian_comp_coord 0 (contDiff_sin_affine _ _ _).contDiffAt,
    laplacian_comp_coord 1 (contDiff_cos_affine _ _ _).contDiffAt,
    laplacian_sep_mul (contDiff_cos_affine _ _ _).contDiffAt (contDiff_sin_affine _ _ _).contDiffAt,
    deriv_deriv_sin_affine (1 / 12) 12 0 (p 0), deriv_deriv_cos_affine (1 / 16) 16 (8 / 5) (p 1),
    deriv_deriv_cos_affine (1 / 13) 9 0 (p 0), deriv_deriv_sin_affine 1 6 0 (p 1),
    poissonBenchmark1F_def]
  simp only [add_zero, one_mul]; ring

/-! ### Section 3: Section 5.3 Benchmark 2 (Inhomogeneous 3-Spike Density) -/

/-- Anisotropic Gaussian spike `exp(-c²(x - a)² - d²(y - b)²)` in Section 5.3 Benchmark 2. -/
noncomputable def anisotropicGaussian (a b c d : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(c ^ 2) * (p 0 - a) ^ 2 - d ^ 2 * (p 1 - b) ^ 2)

theorem anisotropicGaussian_def (a b c d : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    anisotropicGaussian a b c d p = Real.exp (-(c ^ 2) * (p 0 - a) ^ 2 - d ^ 2 * (p 1 - b) ^ 2) :=
  by unfold anisotropicGaussian; rfl

@[simp, grind =]
theorem anisotropicGaussian_apply (a b c d x y : ℝ) :
    anisotropicGaussian a b c d !₂[x, y] =
      Real.exp (-(c ^ 2) * (x - a) ^ 2 - d ^ 2 * (y - b) ^ 2) := by simp [anisotropicGaussian_def]

/-- Every `anisotropicGaussian a b c d` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_anisotropicGaussian (a b c d : ℝ) :
    ContDiff ℝ ⊤ (anisotropicGaussian a b c d) := by
  have h0 := contDiff_coord 0; have h1 := contDiff_coord 1
  rw [show anisotropicGaussian a b c d = _ from funext (anisotropicGaussian_def a b c d)]
  exact Real.contDiff_exp.comp ((contDiff_const.mul ((h0.sub contDiff_const).pow 2)).sub
    (contDiff_const.mul ((h1.sub contDiff_const).pow 2)))

/-- Exact Laplacian of `anisotropicGaussian a b c d`. -/
theorem laplacian_anisotropicGaussian (a b c d : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (anisotropicGaussian a b c d) p = 2 * anisotropicGaussian a b c d p *
      (-(c ^ 2) - d ^ 2 + 2 * c ^ 4 * (p 0 - a) ^ 2 + 2 * d ^ 4 * (p 1 - b) ^ 2) := by
  let F : ℝ → ℝ := fun x ↦ Real.exp (-(c ^ 2) * (x - a) ^ 2)
  let G : ℝ → ℝ := fun y ↦ Real.exp (-(d ^ 2) * (y - b) ^ 2)
  have hF : ContDiff ℝ 2 F := (Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))).of_le le_top
  have hG : ContDiff ℝ 2 G := (Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))).of_le le_top
  rw [show anisotropicGaussian a b c d = fun q ↦ F (q 0) * G (q 1) from funext fun q ↦ by
      simp only [anisotropicGaussian_def, F, G, ← Real.exp_add]; congr 1; ring,
    laplacian_sep_mul hF.contDiffAt hG.contDiffAt]
  dsimp only [F, G]; rw [deriv_deriv_exp_neg_sq c a (p 0), deriv_deriv_exp_neg_sq d b (p 1)]; ring

/-- Exact solution `φ` for Section 5.3 Benchmark 2 (3-spike inhomogeneous density). -/
noncomputable def poissonBenchmark2Phi (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (4 * (p 0 + p 1)) + (p 0 ^ 2 - 3 * p 1 + 8) +
    anisotropicGaussian (-3) 6 10 10 p + anisotropicGaussian 2 (-7) 5 10 p +
    anisotropicGaussian (19 / 5) (43 / 5) 15 20 p

theorem poissonBenchmark2Phi_def (p : EuclideanSpace ℝ (Fin 2)) : poissonBenchmark2Phi p =
    Real.sin (4 * (p 0 + p 1)) + (p 0 ^ 2 - 3 * p 1 + 8) + anisotropicGaussian (-3) 6 10 10 p +
      anisotropicGaussian 2 (-7) 5 10 p +
      anisotropicGaussian (19 / 5) (43 / 5) 15 20 p := by unfold poissonBenchmark2Phi; rfl

@[simp, grind =]
theorem poissonBenchmark2Phi_apply (x y : ℝ) : poissonBenchmark2Phi !₂[x, y] =
    Real.sin (4 * (x + y)) + (x ^ 2 - 3 * y + 8) +
      Real.exp (-(10 ^ 2) * (x + 3) ^ 2 - 10 ^ 2 * (y - 6) ^ 2) +
      Real.exp (-(5 ^ 2) * (x - 2) ^ 2 - 10 ^ 2 * (y + 7) ^ 2) +
      Real.exp (-(15 ^ 2) * (x - 19 / 5) ^ 2 - 20 ^ 2 * (y - 43 / 5) ^ 2) := by
  simp [poissonBenchmark2Phi_def, sub_neg_eq_add]

/-- Exact right-hand side `f` for Section 5.3 Benchmark 2. -/
noncomputable def poissonBenchmark2F (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 - 32 * Real.sin (4 * (p 0 + p 1)) + 2 * (anisotropicGaussian (-3) 6 10 10 p *
      (-(10 ^ 2) - 10 ^ 2 + 2 * 10 ^ 4 * (p 0 + 3) ^ 2 + 2 * 10 ^ 4 * (p 1 - 6) ^ 2) +
    anisotropicGaussian 2 (-7) 5 10 p *
      (-(5 ^ 2) - 10 ^ 2 + 2 * 5 ^ 4 * (p 0 - 2) ^ 2 + 2 * 10 ^ 4 * (p 1 + 7) ^ 2) +
    anisotropicGaussian (19 / 5) (43 / 5) 15 20 p *
      (-(15 ^ 2) - 20 ^ 2 + 2 * 15 ^ 4 * (p 0 - 19 / 5) ^ 2 + 2 * 20 ^ 4 * (p 1 - 43 / 5) ^ 2))

theorem poissonBenchmark2F_def (p : EuclideanSpace ℝ (Fin 2)) : poissonBenchmark2F p =
    2 - 32 * Real.sin (4 * (p 0 + p 1)) + 2 * (anisotropicGaussian (-3) 6 10 10 p *
        (-(10 ^ 2) - 10 ^ 2 + 2 * 10 ^ 4 * (p 0 + 3) ^ 2 + 2 * 10 ^ 4 * (p 1 - 6) ^ 2) +
      anisotropicGaussian 2 (-7) 5 10 p *
        (-(5 ^ 2) - 10 ^ 2 + 2 * 5 ^ 4 * (p 0 - 2) ^ 2 + 2 * 10 ^ 4 * (p 1 + 7) ^ 2) +
      anisotropicGaussian (19 / 5) (43 / 5) 15 20 p * (-(15 ^ 2) - 20 ^ 2 +
        2 * 15 ^ 4 * (p 0 - 19 / 5) ^ 2 + 2 * 20 ^ 4 * (p 1 - 43 / 5) ^ 2)) := by
  unfold poissonBenchmark2F; rfl

@[simp, grind =]
theorem poissonBenchmark2F_apply (x y : ℝ) : poissonBenchmark2F !₂[x, y] =
    2 - 32 * Real.sin (4 * (x + y)) + 2 *
      (Real.exp (-(10 ^ 2) * (x + 3) ^ 2 - 10 ^ 2 * (y - 6) ^ 2) *
          (-(10 ^ 2) - 10 ^ 2 + 2 * 10 ^ 4 * (x + 3) ^ 2 + 2 * 10 ^ 4 * (y - 6) ^ 2) +
        Real.exp (-(5 ^ 2) * (x - 2) ^ 2 - 10 ^ 2 * (y + 7) ^ 2) *
          (-(5 ^ 2) - 10 ^ 2 + 2 * 5 ^ 4 * (x - 2) ^ 2 + 2 * 10 ^ 4 * (y + 7) ^ 2) +
        Real.exp (-(15 ^ 2) * (x - 19 / 5) ^ 2 - 20 ^ 2 * (y - 43 / 5) ^ 2) * (-(15 ^ 2) - 20 ^ 2 +
          2 * 15 ^ 4 * (x - 19 / 5) ^ 2 + 2 * 20 ^ 4 * (y - 43 / 5) ^ 2)) := by
  simp [poissonBenchmark2F_def, sub_neg_eq_add]

/-- `poissonBenchmark2Phi` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_poissonBenchmark2Phi : ContDiff ℝ ⊤ poissonBenchmark2Phi := by
  have h0 := contDiff_coord 0; have h1 := contDiff_coord 1
  rw [show poissonBenchmark2Phi = _ from funext poissonBenchmark2Phi_def]
  exact (((((Real.contDiff_sin.comp (contDiff_const.mul (h0.add h1))).add (((h0.pow 2).sub
    (contDiff_const.mul h1)).add contDiff_const)).add (contDiff_anisotropicGaussian (-3) 6 10
    10)).add (contDiff_anisotropicGaussian 2 (-7) 5 10)).add
    (contDiff_anisotropicGaussian (19 / 5) (43 / 5) 15 20))

/-- Exact Laplacian identity `Δ poissonBenchmark2Phi = poissonBenchmark2F`. -/
theorem laplacian_poissonBenchmark2Phi : Δ poissonBenchmark2Phi = poissonBenchmark2F := by
  ext p
  let s₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q ↦ 1 * Real.sin (4 * q 0 + 0) * (1 * Real.cos (4 * q 1 + 0))
  let s₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q ↦ 1 * Real.cos (4 * q 0 + 0) * (1 * Real.sin (4 * q 1 + 0))
  let F₂ : ℝ → ℝ := fun x ↦ x ^ 2; let G₂ : ℝ → ℝ := fun y ↦ -3 * y + 8
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ F₂ (q 0)
  let f₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ G₂ (q 1)
  let g₁ := anisotropicGaussian (-3) 6 10 10; let g₂ := anisotropicGaussian 2 (-7) 5 10
  let g₃ := anisotropicGaussian (19 / 5) (43 / 5) 15 20
  have hs₁ : ContDiffAt ℝ 2 s₁ p :=
    (contDiffAt_sin_coord 1 4 0 0 p).mul (contDiffAt_cos_coord 1 4 0 1 p)
  have hs₂ : ContDiffAt ℝ 2 s₂ p :=
    (contDiffAt_cos_coord 1 4 0 0 p).mul (contDiffAt_sin_coord 1 4 0 1 p)
  have hF₂ : ContDiffAt ℝ 2 F₂ (p 0) := (contDiff_id.pow 2).of_le le_top |>.contDiffAt
  have hG₂ : ContDiffAt ℝ 2 G₂ (p 1) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).of_le le_top |>.contDiffAt
  have hf₂ : ContDiffAt ℝ 2 f₂ p := hF₂.comp p ((contDiff_coord 0).of_le le_top).contDiffAt
  have hf₃ : ContDiffAt ℝ 2 f₃ p := hG₂.comp p ((contDiff_coord 1).of_le le_top).contDiffAt
  have hg_cd (a b c d : ℝ) : ContDiffAt ℝ 2 (anisotropicGaussian a b c d) p :=
    ((contDiff_anisotropicGaussian a b c d).of_le le_top).contDiffAt
  have h12 : ContDiffAt ℝ 2 (s₁ + s₂) p := hs₁.add hs₂
  have h123 : ContDiffAt ℝ 2 ((s₁ + s₂) + f₂) p := h12.add hf₂
  have h1234 : ContDiffAt ℝ 2 (((s₁ + s₂) + f₂) + f₃) p := h123.add hf₃
  have h12345 : ContDiffAt ℝ 2 ((((s₁ + s₂) + f₂) + f₃) + g₁) p := h1234.add (hg_cd _ _ _ _)
  have h123456 : ContDiffAt ℝ 2 (((((s₁ + s₂) + f₂) + f₃) + g₁) + g₂) p :=
    h12345.add (hg_cd _ _ _ _)
  rw [show poissonBenchmark2Phi = (((((s₁ + s₂) + f₂) + f₃) + g₁) + g₂) + g₃ from funext fun q ↦ by
      simp only [poissonBenchmark2Phi_def, s₁, s₂, f₂, f₃, F₂, G₂, g₁, g₂, g₃, Pi.add_apply,
        one_mul, add_zero, show 4 * (q 0 + q 1) = 4 * q 0 + 4 * q 1 by ring, Real.sin_add]; ring,
    ContDiffAt.laplacian_add h123456 (hg_cd _ _ _ _),
    ContDiffAt.laplacian_add h12345 (hg_cd _ _ _ _),
    ContDiffAt.laplacian_add h1234 (hg_cd _ _ _ _), ContDiffAt.laplacian_add h123 hf₃,
    ContDiffAt.laplacian_add h12 hf₂, ContDiffAt.laplacian_add hs₁ hs₂,
    laplacian_sep_mul (contDiff_sin_affine 1 4 0).contDiffAt (contDiff_cos_affine 1 4 0).contDiffAt,
    laplacian_sep_mul (contDiff_cos_affine 1 4 0).contDiffAt (contDiff_sin_affine 1 4 0).contDiffAt,
    deriv_deriv_sin_affine 1 4 0 (p 0), deriv_deriv_cos_affine 1 4 0 (p 1),
    deriv_deriv_cos_affine 1 4 0 (p 0), deriv_deriv_sin_affine 1 4 0 (p 1),
    laplacian_comp_coord 0 hF₂, laplacian_comp_coord 1 hG₂,
    show deriv F₂ = fun x ↦ 2 * x from funext fun x ↦ by rw [(hasDerivAt_pow 2 x).deriv]; ring,
    show deriv (fun x : ℝ ↦ 2 * x) (p 0) = 2 by simp,
    show deriv G₂ = fun _ ↦ -3 from funext fun y ↦ by simp [G₂], deriv_const,
    laplacian_anisotropicGaussian (-3) 6 10 10 p, laplacian_anisotropicGaussian 2 (-7) 5 10 p,
    laplacian_anisotropicGaussian (19 / 5) (43 / 5) 15 20 p, poissonBenchmark2F_def]
  simp only [one_mul, add_zero, show 4 * (p 0 + p 1) = 4 * p 0 + 4 * p 1 by ring, Real.sin_add]
  ring

end Papers.arxiv_2208_10443
