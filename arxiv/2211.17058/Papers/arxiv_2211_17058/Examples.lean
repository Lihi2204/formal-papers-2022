module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058v1, https://arxiv.org/abs/2211.17058v1, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2211_17058.FieldsVakonomic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Section 5 Examples: Damped Vibrating String and Vakonomic vs. Non-Holonomic Non-Equivalence

Formalization of Sections 5.1 and 5.2 of *The Herglotz variational principle for dissipative field
theories* (`arXiv:2211.17058v1`), proved under standard Lean axioms:

1. **Vibrating string with damping (`§5.1`)**: undamped string Lagrangian `stringUndampedL`,
   damped string Lagrangian `dampedStringL`, unconditional closed action dependence
   `dampedStringL_closedActionDependence`, damped wave equation equivalence
   `dampedStringL_herglotz_iff`, equivalence of vakonomic and non-holonomic principles
   `dampedStringL_vakonomic_iff_nonholonomic`, and non-constant damped solution witness
   `dampedStringL_witness`.
2. **Non-equivalence of non-holonomic and vakonomic principles (`§5.2`)**: counterexample
   Lagrangian `nonEquivExampleL`, Herglotz equation characterization
   `nonEquivExampleL_herglotz_iff`, explicit section `nonEquivExampleSection`, and general and
   unit-ball non-equivalence theorems `nonEquivExample_main` and `nonEquivExample_ball`.

## Main declarations

* `Papers.arxiv_2211_17058.stringUndampedL`, `Papers.arxiv_2211_17058.dampedStringL`,
  `Papers.arxiv_2211_17058.dampedStringL_herglotz_iff`,
  `Papers.arxiv_2211_17058.dampedStringL_vakonomic_iff_nonholonomic`,
  `Papers.arxiv_2211_17058.dampedStringL_witness`.
* `Papers.arxiv_2211_17058.nonEquivExampleL`, `Papers.arxiv_2211_17058.nonEquivExampleSection`,
  `Papers.arxiv_2211_17058.nonEquivExample_main`,
  `Papers.arxiv_2211_17058.nonEquivExample_ball`.

## Source correspondence

* Section 5.1 (`main.tex:1000-1026`):
  `stringUndampedL`, `stringUndampedL_herglotz_iff`, `dampedStringL`,
  `dampedStringL_closedActionDependence`, `dampedStringL_herglotz_iff`,
  `dampedStringL_vakonomic_iff_nonholonomic`, `dampedStringL_witness`.
* Section 5.2 (`main.tex:1028-1044`):
  `nonEquivExampleL`, `nonEquivExampleL_herglotz_iff`, `nonEquivExampleSection`,
  `nonEquivExample_main`, `nonEquivExample_ball`.
-/

public section

namespace Papers.arxiv_2211_17058

open ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

/-! ### Private Derivative and Projection Helpers -/

private lemma dirDeriv_eq_deriv_line {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin m → ℝ) → F} {x : Fin m → ℝ} (hf : DifferentiableAt ℝ f x) (μ : Fin m) :
    dirDeriv μ f x = deriv (fun t : ℝ ↦ f (x + t • Pi.single μ 1)) 0 := by
  rw [dirDeriv_apply]
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single μ (1 : ℝ)) (Pi.single μ 1) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ (1 : ℝ))).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single μ 1) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hpath).deriv.symm

private lemma dirDeriv_smul_id {m : ℕ} (μ : Fin m) (g : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    dirDeriv μ (fun y ↦ g y • ContinuousLinearMap.id ℝ ℝ) x =
      dirDeriv μ g x • ContinuousLinearMap.id ℝ ℝ := by
  by_cases hg : DifferentiableAt ℝ g x
  · rw [dirDeriv_apply, dirDeriv_apply,
      (hg.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv]
    rfl
  · have hng : ¬ DifferentiableAt ℝ (fun y ↦ g y • ContinuousLinearMap.id ℝ ℝ) x := by
      intro hF
      have heval := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x hF
      exact hg (by simpa [Function.comp_def] using heval)
    rw [dirDeriv_apply, dirDeriv_apply, fderiv_zero_of_not_differentiableAt hg,
      fderiv_zero_of_not_differentiableAt hng]
    simp

private lemma dirDeriv_const_fn {m : ℕ} (c : ℝ) (μ : Fin m) (x : Fin m → ℝ) :
    dirDeriv μ (fun _ : Fin m → ℝ ↦ c) x = 0 := by
  simp [dirDeriv_apply]

private lemma dirDeriv_proj {m : ℕ} (i μ : Fin m) (x : Fin m → ℝ) :
    dirDeriv μ (fun y : Fin m → ℝ ↦ y i) x = if i = μ then 1 else 0 := by
  rw [dirDeriv_apply]
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x
    (Pi.single μ 1) = _
  rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).fderiv]
  simp [Pi.single_apply]

private lemma dirDeriv_const_mul_at {m : ℕ} (c : ℝ) {f : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (μ : Fin m) :
    dirDeriv μ (fun y ↦ c * f y) x = c * dirDeriv μ f x := by
  rw [dirDeriv_apply, dirDeriv_apply]
  have hf' : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_smul c
  rw [hf'.fderiv, smul_apply, smul_eq_mul]

private lemma contDiffOn_dirDeriv_real {m : ℕ} {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {f : (Fin m → ℝ) → ℝ} {k : ℕ} (hk : 1 ≤ k) (hf : ContDiffOn ℝ k f D) (μ : Fin m) :
    ContDiffOn ℝ (k - 1 : ℕ) (dirDeriv μ f) D := by
  have hle : (((k - 1 : ℕ) : ℕ∞ω) + 1) ≤ (k : ℕ∞ω) := by
    norm_cast
    omega
  exact ((hf.fderivWithin hD.uniqueDiffOn hle).clm_apply contDiffOn_const).congr fun x hx ↦ by
    rw [dirDeriv_apply, fderivWithin_of_isOpen hD hx]

private lemma contDiff_fin2_proj (i : Fin 2) :
    ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff

/-! ### 1. Section 5.1: Vibrating String with Damping (`main.tex:1000-1026`) -/

/-- Undamped vibrating-string Lagrangian `L₀(u, u_t, u_x) = (1/2) ρ u_t² - (1/2) τ u_x²`
(`\label{eq:Lagrangian-vibrating-string}`, `main.tex:1004`), with `0 = t` and `1 = x`. -/
noncomputable def stringUndampedL (ρ_m τ_t : ℝ) : FirstOrderLagrangian 2 ℝ :=
  fun p ↦ (1 / 2 : ℝ) * ρ_m * p.2.2.1 0 ^ 2 - (1 / 2 : ℝ) * τ_t * p.2.2.1 1 ^ 2

@[simp, grind =]
theorem stringUndampedL_apply (ρ_m τ_t : ℝ)
    (p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    stringUndampedL ρ_m τ_t p =
      (1 / 2 : ℝ) * ρ_m * p.2.2.1 0 ^ 2 - (1 / 2 : ℝ) * τ_t * p.2.2.1 1 ^ 2 := by rfl

theorem stringUndampedL_contDiff (ρ_m τ_t : ℝ) : ContDiff ℝ ∞ (stringUndampedL ρ_m τ_t) := by
  have hdu0 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hdu1 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2.1 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  exact (contDiff_const.mul (hdu0.pow 2)).sub (contDiff_const.mul (hdu1.pow 2))

/-- Damped vibrating-string Herglotz Lagrangian `L = (1/2) ρ u_t² - (1/2) τ u_x² - γ z^t`
(`main.tex:1013`), with `0 = t` and `1 = x`. -/
noncomputable def dampedStringL (ρ_m τ_t γ : ℝ) : FirstOrderLagrangian 2 ℝ :=
  fun p ↦ stringUndampedL ρ_m τ_t p - γ * p.2.2.2 0

@[simp, grind =]
theorem dampedStringL_apply (ρ_m τ_t γ : ℝ)
    (p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    dampedStringL ρ_m τ_t γ p =
      (1 / 2 : ℝ) * ρ_m * p.2.2.1 0 ^ 2 - (1 / 2 : ℝ) * τ_t * p.2.2.1 1 ^ 2 -
        γ * p.2.2.2 0 := by rfl

theorem dampedStringL_contDiff (ρ_m τ_t γ : ℝ) : ContDiff ℝ ∞ (dampedStringL ρ_m τ_t γ) := by
  have hz0 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact (stringUndampedL_contDiff ρ_m τ_t).sub (contDiff_const.mul hz0)

private lemma dampedStringL_partialU1 (ρ_m τ_t γ : ℝ) (x : Fin 2 → ℝ) (u : ℝ)
    (du z : Fin 2 → ℝ) :
    partialU1 (dampedStringL ρ_m τ_t γ) x u du z = 0 := by
  rw [partialU1_apply]
  have hfun : (fun u' : ℝ ↦ dampedStringL ρ_m τ_t γ (x, u', du, z)) =
      Function.const ℝ ((1 / 2 : ℝ) * ρ_m * du 0 ^ 2 - (1 / 2 : ℝ) * τ_t * du 1 ^ 2 - γ * z 0) :=
    funext fun _ ↦ rfl
  rw [hfun, fderiv_const]
  rfl

private lemma dampedStringL_partialUJet1_zero (ρ_m τ_t γ : ℝ) (x : Fin 2 → ℝ) (u : ℝ)
    (du z : Fin 2 → ℝ) :
    partialUJet1 (dampedStringL ρ_m τ_t γ) x u du z 0 =
      (ρ_m * du 0) • ContinuousLinearMap.id ℝ ℝ := by
  rw [partialUJet1_apply]
  let c : ℝ := -(1 / 2 : ℝ) * τ_t * du 1 ^ 2 - γ * z 0
  have hfun : (fun w : ℝ ↦ dampedStringL ρ_m τ_t γ (x, u, Function.update du 0 w, z)) =
      fun w ↦ (1 / 2 : ℝ) * ρ_m * w ^ 2 + c := by
    ext w; simp [c]; ring
  have hd : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * ρ_m * w ^ 2 + c)
      (ρ_m * du 0) (du 0) := by
    have hpow := (hasDerivAt_pow 2 (du 0)).const_mul ((1 / 2 : ℝ) * ρ_m)
    convert hpow.add_const c using 1
    ring
  rw [hfun, hd.hasFDerivAt.fderiv]
  ext
  simp

private lemma dampedStringL_partialUJet1_one (ρ_m τ_t γ : ℝ) (x : Fin 2 → ℝ) (u : ℝ)
    (du z : Fin 2 → ℝ) :
    partialUJet1 (dampedStringL ρ_m τ_t γ) x u du z 1 =
      (-τ_t * du 1) • ContinuousLinearMap.id ℝ ℝ := by
  rw [partialUJet1_apply]
  let c : ℝ := (1 / 2 : ℝ) * ρ_m * du 0 ^ 2 - γ * z 0
  have hfun : (fun w : ℝ ↦ dampedStringL ρ_m τ_t γ (x, u, Function.update du 1 w, z)) =
      fun w ↦ -(1 / 2 : ℝ) * τ_t * w ^ 2 + c := by
    ext w; simp [c]; ring
  have hd : HasDerivAt (fun w : ℝ ↦ -(1 / 2 : ℝ) * τ_t * w ^ 2 + c)
      (-τ_t * du 1) (du 1) := by
    have hpow := (hasDerivAt_pow 2 (du 1)).const_mul (-(1 / 2 : ℝ) * τ_t)
    convert hpow.add_const c using 1
    ring
  rw [hfun, hd.hasFDerivAt.fderiv]
  ext
  simp

private lemma dampedStringL_partialZ1 (ρ_m τ_t γ : ℝ) (x : Fin 2 → ℝ) (u : ℝ)
    (du z : Fin 2 → ℝ) (ν : Fin 2) :
    partialZ1 (dampedStringL ρ_m τ_t γ) x u du z ν = if ν = 0 then -γ else 0 := by
  rw [partialZ1_apply]
  fin_cases ν
  · have hfun : (fun r : ℝ ↦ dampedStringL ρ_m τ_t γ (x, u, du, Function.update z 0 r)) =
        fun r ↦ -γ * r + ((1 / 2 : ℝ) * ρ_m * du 0 ^ 2 - (1 / 2 : ℝ) * τ_t * du 1 ^ 2) := by
      ext r; simp; ring
    change deriv (fun r : ℝ ↦ dampedStringL ρ_m τ_t γ (x, u, du, Function.update z 0 r)) (z 0) = _
    rw [hfun]
    simp
  · have hfun : (fun r : ℝ ↦ dampedStringL ρ_m τ_t γ (x, u, du, Function.update z 1 r)) =
        fun _ ↦ dampedStringL ρ_m τ_t γ (x, u, du, z) := by
      ext r; simp
    change deriv (fun r : ℝ ↦ dampedStringL ρ_m τ_t γ (x, u, du, Function.update z 1 r)) (z 1) = _
    rw [hfun, deriv_const]
    simp

/-- For the damped string Lagrangian (`main.tex:1013`), closed action dependence holds
unconditionally because `∂L / ∂z^0 = -γ` and `∂L / ∂z^1 = 0` are constant (`main.tex:1020-1025`). -/
theorem dampedStringL_closedActionDependence (D : Set (Fin 2 → ℝ)) (ρ_m τ_t γ : ℝ)
    (ρ : FieldSection 2 ℝ) :
    HasClosedActionDependenceAlong1 D (dampedStringL ρ_m τ_t γ) ρ := by
  rw [hasClosedActionDependenceAlong1_iff]
  intro x _ μ ν
  have hc (σ : Fin 2) :
      (fun y ↦ partialZ1 (dampedStringL ρ_m τ_t γ) y (ρ.1 y)
        (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) σ) =
        fun _ ↦ if σ = 0 then -γ else 0 := by
    ext y; exact dampedStringL_partialZ1 ρ_m τ_t γ y _ _ _ σ
  rw [hc μ, hc ν, dirDeriv_const_fn, dirDeriv_const_fn]

/-- Characterization of the Herglotz field equation for the damped vibrating string
(`main.tex:1017`): `u_{tt} = (τ / ρ) u_{xx} - γ u_t`. -/
theorem dampedStringL_herglotz_iff {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {ρ_m τ_t γ : ℝ} (hρ_m : ρ_m ≠ 0) {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ 2 u D)
    (ζ : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    IsFirstOrderHerglotzFieldSolution D (dampedStringL ρ_m τ_t γ) (u, ζ) ↔
      ∀ y ∈ D, dirDeriv 0 (dirDeriv 0 u) y =
        (τ_t / ρ_m) * dirDeriv 1 (dirDeriv 1 u) y - γ * dirDeriv 0 u y := by
  rw [isFirstOrderHerglotzFieldSolution_iff]
  have hel (y : Fin 2 → ℝ) (hy : y ∈ D) :
      ((∑ μ : Fin 2, dirDeriv μ (fun q ↦ partialUJet1 (dampedStringL ρ_m τ_t γ) q (u q)
        (fun τ ↦ dirDeriv τ u q) (ζ q) μ) y) -
        partialU1 (dampedStringL ρ_m τ_t γ) y (u y) (fun τ ↦ dirDeriv τ u y) (ζ y) -
        ∑ μ : Fin 2, partialZ1 (dampedStringL ρ_m τ_t γ) y (u y) (fun τ ↦ dirDeriv τ u y)
          (ζ y) μ • partialUJet1 (dampedStringL ρ_m τ_t γ) y (u y) (fun τ ↦ dirDeriv τ u y)
            (ζ y) μ) =
        (ρ_m * dirDeriv 0 (dirDeriv 0 u) y - τ_t * dirDeriv 1 (dirDeriv 1 u) y +
          γ * ρ_m * dirDeriv 0 u y) • ContinuousLinearMap.id ℝ ℝ := by
    have hd0 : DifferentiableAt ℝ (dirDeriv 0 u) y :=
      ((contDiffOn_dirDeriv_real hD (k := 2) (by decide) hu 0).differentiableOn
        (by norm_num)).differentiableAt (hD.mem_nhds hy)
    have hd1 : DifferentiableAt ℝ (dirDeriv 1 u) y :=
      ((contDiffOn_dirDeriv_real hD (k := 2) (by decide) hu 1).differentiableOn
        (by norm_num)).differentiableAt (hD.mem_nhds hy)
    simp only [Fin.sum_univ_two, dampedStringL_partialUJet1_zero,
      dampedStringL_partialUJet1_one, dampedStringL_partialU1, dampedStringL_partialZ1,
      dirDeriv_smul_id, sub_zero]
    rw [dirDeriv_const_mul_at ρ_m hd0 0, dirDeriv_const_mul_at (-τ_t) hd1 1]
    have h01 : ((1 : Fin 2) = (0 : Fin 2)) = False := eq_false (by decide)
    simp only [↓reduceIte, h01, smul_smul, ← add_smul, ← sub_smul]
    congr 1
    ring
  constructor
  · intro hsol y hy
    have heq := congrArg (fun A : ℝ →L[ℝ] ℝ ↦ A 1) (sub_eq_zero.mpr (hsol y hy))
    rw [hel y hy] at heq
    simp only [smul_apply, id_apply, smul_eq_mul, mul_one, zero_apply] at heq
    field_simp [hρ_m]
    linarith
  · intro hpde y hy
    rw [← sub_eq_zero, hel y hy]
    have h0 : ρ_m * dirDeriv 0 (dirDeriv 0 u) y - τ_t * dirDeriv 1 (dirDeriv 1 u) y +
        γ * ρ_m * dirDeriv 0 u y = 0 := by
      have hy' := hpde y hy
      calc
        ρ_m * dirDeriv 0 (dirDeriv 0 u) y - τ_t * dirDeriv 1 (dirDeriv 1 u) y +
            γ * ρ_m * dirDeriv 0 u y
            = ρ_m * ((τ_t / ρ_m) * dirDeriv 1 (dirDeriv 1 u) y - γ * dirDeriv 0 u y) -
                τ_t * dirDeriv 1 (dirDeriv 1 u) y + γ * ρ_m * dirDeriv 0 u y := by rw [hy']
        _ = 0 := by field_simp [hρ_m]; ring
    rw [h0, zero_smul]

/-- Undamped vibrating-string PDE characterization (`main.tex:1007-1008`):
`u_{tt} = (τ / ρ) u_{xx}`. -/
theorem stringUndampedL_herglotz_iff {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {ρ_m τ_t : ℝ} (hρ_m : ρ_m ≠ 0) {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ 2 u D)
    (ζ : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    IsFirstOrderHerglotzFieldSolution D (stringUndampedL ρ_m τ_t) (u, ζ) ↔
      ∀ y ∈ D, dirDeriv 0 (dirDeriv 0 u) y =
        (τ_t / ρ_m) * dirDeriv 1 (dirDeriv 1 u) y := by
  have hL : stringUndampedL ρ_m τ_t = dampedStringL ρ_m τ_t 0 := by
    ext p; simp
  rw [hL, dampedStringL_herglotz_iff hD hρ_m hu ζ]
  simp

/-- Full equivalence of vakonomic, non-holonomic, and damped wave PDE characterizations on open
star-convex domains (`main.tex:1025`). -/
theorem dampedStringL_vakonomic_iff_nonholonomic {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ D) (hstar : StarConvex ℝ x₀ D)
    {ρ_m τ_t : ℝ} (hρ_m : ρ_m ≠ 0) (γ : ℝ) {ρ : FieldSection 2 ℝ}
    (hρ : ConstrainedFieldSections1 D (dampedStringL ρ_m τ_t γ) ρ) :
    (IsVakonomicHerglotzField D (dampedStringL ρ_m τ_t γ) ρ ↔
      IsNonholonomicHerglotzField D (dampedStringL ρ_m τ_t γ) ρ) ∧
    (IsVakonomicHerglotzField D (dampedStringL ρ_m τ_t γ) ρ ↔
      ∀ y ∈ D, dirDeriv 0 (dirDeriv 0 ρ.1) y =
        (τ_t / ρ_m) * dirDeriv 1 (dirDeriv 1 ρ.1) y - γ * dirDeriv 0 ρ.1 y) := by
  have hL := dampedStringL_contDiff ρ_m τ_t γ
  have hclosed := dampedStringL_closedActionDependence D ρ_m τ_t γ ρ
  have hvak := vakonomic_iff_nonholonomic_of_closedActionDependence hD hx₀ hstar hL hρ hclosed
  have hnh := (herglotz_principle_fields_nonholonomic hD hL hρ).symm
  obtain ⟨hρ1, -, -⟩ := (constrainedFieldSections1_iff D _ ρ).mp hρ
  have hpde := dampedStringL_herglotz_iff (D := D) hD (τ_t := τ_t) (γ := γ) hρ_m
    (hρ1.of_le (by simp)) ρ.2
  exact ⟨hvak, hvak.trans (hnh.trans hpde)⟩

/-- Explicit non-constant damped vibrating-string solution `(u, ζ)` with `u(t, x) = e^{-t} + x`,
`ζ^t(t, x) = -(1/2) e^{-2t} - 1/2`, `ζ^x = 0` for `ρ_m = τ_t = γ = 1` on `Metric.ball 0 1`. -/
theorem dampedStringL_witness :
    let D : Set (Fin 2 → ℝ) := Metric.ball 0 1
    let L : FirstOrderLagrangian 2 ℝ := dampedStringL 1 1 1
    let ρ : FieldSection 2 ℝ :=
      (fun y ↦ Real.exp (-y 0) + y 1,
       fun y ↦ ![-(1 / 2 : ℝ) * Real.exp (-2 * y 0) - (1 / 2 : ℝ), 0])
    IsOpen D ∧ StarConvex ℝ (0 : Fin 2 → ℝ) D ∧ ContDiff ℝ ∞ L ∧
      ConstrainedFieldSections1 D L ρ ∧ IsFirstOrderHerglotzFieldSolution D L ρ ∧
      IsNonholonomicHerglotzField D L ρ ∧ HasClosedActionDependenceAlong1 D L ρ ∧
      IsVakonomicHerglotzField D L ρ ∧ dirDeriv 0 ρ.1 0 ≠ 0 ∧ dirDeriv 1 ρ.1 0 ≠ 0 := by
  intro D L ρ
  have hD : IsOpen D := Metric.isOpen_ball
  have h0D : (0 : Fin 2 → ℝ) ∈ D := Metric.mem_ball_self zero_lt_one
  have hstar : StarConvex ℝ (0 : Fin 2 → ℝ) D := (convex_ball (0 : Fin 2 → ℝ) 1).starConvex h0D
  have hL : ContDiff ℝ ∞ L := dampedStringL_contDiff 1 1 1
  have hp0 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ y 0) := contDiff_fin2_proj 0
  have hp1 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ y 1) := contDiff_fin2_proj 1
  have hρ1 : ContDiff ℝ ∞ ρ.1 := (Real.contDiff_exp.comp hp0.neg).add hp1
  have hρ2 : ContDiff ℝ ∞ ρ.2 := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hp0))).sub
        contDiff_const
    · exact contDiff_const
  have hdu0 (y : Fin 2 → ℝ) : dirDeriv 0 ρ.1 y = -Real.exp (-y 0) := by
    have hdiff := hρ1.differentiable (by simp) y
    rw [dirDeriv_eq_deriv_line hdiff 0]
    have hline : (fun s : ℝ ↦ ρ.1 (y + s • Pi.single 0 1)) =
        fun s ↦ Real.exp (-(y 0 + s)) + y 1 := by
      ext s; simp [ρ]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(y 0 + s)) + y 1)
        (-Real.exp (-(y 0 + 0))) 0 := by
      have harg : HasDerivAt (fun s : ℝ ↦ -(y 0 + s)) (-1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).neg
      simpa using ((Real.hasDerivAt_exp (-(y 0 + 0))).comp 0 harg).add_const (y 1)
    rw [hline, hd.deriv, add_zero]
  have hdu1 (y : Fin 2 → ℝ) : dirDeriv 1 ρ.1 y = 1 := by
    have hdiff := hρ1.differentiable (by simp) y
    rw [dirDeriv_eq_deriv_line hdiff 1]
    have hline : (fun s : ℝ ↦ ρ.1 (y + s • Pi.single 1 1)) =
        fun s ↦ Real.exp (-y 0) + (y 1 + s) := by
      ext s; simp [ρ]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-y 0) + (y 1 + s)) 1 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (y 1)).const_add (Real.exp (-y 0)))
    rw [hline, hd.deriv]
  have hdz0 (y : Fin 2 → ℝ) : dirDeriv 0 (fun q ↦ ρ.2 q 0) y = Real.exp (-2 * y 0) := by
    have hf0 : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ ρ.2 q 0) y :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt.comp y
        (hρ2.differentiable (by simp) y))
    rw [dirDeriv_eq_deriv_line hf0 0]
    have hline : (fun s : ℝ ↦ ρ.2 (y + s • Pi.single 0 1) 0) =
        fun s ↦ -(1 / 2 : ℝ) * Real.exp (-2 * (y 0 + s)) - (1 / 2 : ℝ) := by
      ext s; simp [ρ]
    have hd : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * (y 0 + s)) - (1 / 2 : ℝ))
        (Real.exp (-2 * y 0)) 0 := by
      have harg : HasDerivAt (fun s : ℝ ↦ -2 * (y 0 + s)) (-2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).const_mul (-2 : ℝ)
      have hexp :=
        (((Real.hasDerivAt_exp (-2 * (y 0 + 0))).comp 0 harg).const_mul (-(1 / 2 : ℝ))).sub_const
          (1 / 2 : ℝ)
      have heq : (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * (y 0 + s)) - (1 / 2 : ℝ)) =
          fun s ↦ -(1 / 2 : ℝ) * (Real.exp ∘ fun s ↦ -2 * (y 0 + s)) s - (1 / 2 : ℝ) := rfl
      rw [heq]
      convert hexp using 1
      rw [add_zero]
      ring
    rw [hline, hd.deriv]
  have hdz1 (y : Fin 2 → ℝ) : dirDeriv 1 (fun q ↦ ρ.2 q 1) y = 0 := by
    have hfun : (fun q : Fin 2 → ℝ ↦ ρ.2 q 1) = fun _ ↦ 0 := by ext q; simp [ρ]
    rw [hfun, dirDeriv_const_fn]
  have hcon : ConstrainedFieldSections1 D L ρ := by
    rw [constrainedFieldSections1_iff]
    refine ⟨hρ1.contDiffOn, hρ2.contDiffOn, fun y _ ↦ ?_⟩
    rw [constraintPhi1_apply, Fin.sum_univ_two, firstJetProlong_dz, firstJetProlong_dz,
      firstJetProlong_x, firstJetProlong_u, firstJetProlong_z, hdz0 y, hdz1 y]
    have hdu : (firstJetProlong ρ y).du = ![-Real.exp (-y 0), 1] := by
      ext i; fin_cases i
      · exact (firstJetProlong_du ρ y 0).trans (hdu0 y)
      · exact (firstJetProlong_du ρ y 1).trans (hdu1 y)
    rw [hdu]
    simp only [L, dampedStringL_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ρ]
    have hexp_sq : Real.exp (-y 0) ^ 2 = Real.exp (-2 * y 0) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith [hexp_sq]
  have hsol : IsFirstOrderHerglotzFieldSolution D L ρ := by
    rw [dampedStringL_herglotz_iff hD one_ne_zero (hρ1.of_le (by simp)).contDiffOn ρ.2]
    intro y _
    have hd00 : dirDeriv 0 (dirDeriv 0 ρ.1) y = Real.exp (-y 0) := by
      rw [funext hdu0]
      have hdiff : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ -Real.exp (-q 0)) y :=
        (Real.contDiff_exp.comp hp0.neg).neg.differentiable (by simp) y
      rw [dirDeriv_eq_deriv_line hdiff 0]
      have hline : (fun s : ℝ ↦ -Real.exp (-((y + s • (Pi.single 0 1 : Fin 2 → ℝ)) 0))) =
          fun s ↦ (-Real.exp ∘ fun s ↦ -(y 0 + s)) s := by
        ext s; simp
      have harg : HasDerivAt (fun s : ℝ ↦ -(y 0 + s)) (-1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).neg
      have hd := ((Real.hasDerivAt_exp (-(y 0 + 0))).comp 0 harg).neg
      rw [hline, hd.deriv]
      simp
    have hd11 : dirDeriv 1 (dirDeriv 1 ρ.1) y = 0 := by
      rw [funext hdu1, dirDeriv_const_fn]
    rw [hd00, hd11, hdu0 y]
    ring
  have hclosed := dampedStringL_closedActionDependence D 1 1 1 ρ
  have heq := dampedStringL_vakonomic_iff_nonholonomic hD h0D hstar one_ne_zero 1 hcon
  have hnh : IsNonholonomicHerglotzField D L ρ :=
    (herglotz_principle_fields_nonholonomic hD hL hcon).mp hsol
  have hvak : IsVakonomicHerglotzField D L ρ := heq.1.mpr hnh
  refine ⟨hD, hstar, hL, hcon, hsol, hnh, hclosed, hvak, ?_, ?_⟩
  · rw [hdu0 0]; simp
  · rw [hdu1 0]; norm_num

/-! ### 2. Section 5.2: Non-Equivalence Counterexample (`main.tex:1028-1044`) -/

/-- Counterexample Lagrangian `L(t, x, u, u_t, u_x, z^t, z^x) = (1/2)(u_t² + u_x²) - u γ_x z^x`
(`\label{ex:contraejemplo}`, `main.tex:1031-1032`). -/
noncomputable def nonEquivExampleL (γ_x : ℝ) : FirstOrderLagrangian 2 ℝ :=
  fun p ↦ (1 / 2 : ℝ) * (p.2.2.1 0 ^ 2 + p.2.2.1 1 ^ 2) - p.2.1 * γ_x * p.2.2.2 1

@[simp, grind =]
theorem nonEquivExampleL_apply (γ_x : ℝ)
    (p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    nonEquivExampleL γ_x p =
      (1 / 2 : ℝ) * (p.2.2.1 0 ^ 2 + p.2.2.1 1 ^ 2) - p.2.1 * γ_x * p.2.2.2 1 := by rfl

theorem nonEquivExampleL_contDiff (γ_x : ℝ) : ContDiff ℝ ∞ (nonEquivExampleL γ_x) := by
  have hu : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hdu0 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hdu1 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2.1 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hz1 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2.2 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact (contDiff_const.mul ((hdu0.pow 2).add (hdu1.pow 2))).sub
    ((hu.mul contDiff_const).mul hz1)

private lemma nonEquivExampleL_partialU1 (γ_x : ℝ) (x : Fin 2 → ℝ) (u : ℝ) (du z : Fin 2 → ℝ) :
    partialU1 (nonEquivExampleL γ_x) x u du z =
      (-γ_x * z 1) • ContinuousLinearMap.id ℝ ℝ := by
  rw [partialU1_apply]
  let c : ℝ := (1 / 2 : ℝ) * (du 0 ^ 2 + du 1 ^ 2)
  have hfun : (fun u' : ℝ ↦ nonEquivExampleL γ_x (x, u', du, z)) =
      fun u' ↦ (-γ_x * z 1) * u' + c := by
    ext u'; simp [c]; ring
  have hd : HasDerivAt (fun u' : ℝ ↦ (-γ_x * z 1) * u' + c) (-γ_x * z 1) u := by
    simpa using ((hasDerivAt_id u).const_mul (-γ_x * z 1)).add_const c
  rw [hfun, hd.hasFDerivAt.fderiv]
  ext
  simp

private lemma nonEquivExampleL_partialUJet1 (γ_x : ℝ) (x : Fin 2 → ℝ) (u : ℝ) (du z : Fin 2 → ℝ)
    (μ : Fin 2) :
    partialUJet1 (nonEquivExampleL γ_x) x u du z μ = du μ • ContinuousLinearMap.id ℝ ℝ := by
  rw [partialUJet1_apply]
  fin_cases μ
  · let c : ℝ := (1 / 2 : ℝ) * du 1 ^ 2 - u * γ_x * z 1
    have hfun : (fun w : ℝ ↦ nonEquivExampleL γ_x (x, u, Function.update du 0 w, z)) =
        fun w ↦ (1 / 2 : ℝ) * w ^ 2 + c := by ext w; simp [c]; ring
    have hd : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2 + c) (du 0) (du 0) := by
      convert ((hasDerivAt_pow 2 (du 0)).const_mul (1 / 2 : ℝ)).add_const c using 1; ring
    change fderiv ℝ (fun w : ℝ ↦ nonEquivExampleL γ_x (x, u, Function.update du 0 w, z))
      (du 0) = _
    rw [hfun, hd.hasFDerivAt.fderiv]
    ext; simp
  · let c : ℝ := (1 / 2 : ℝ) * du 0 ^ 2 - u * γ_x * z 1
    have hfun : (fun w : ℝ ↦ nonEquivExampleL γ_x (x, u, Function.update du 1 w, z)) =
        fun w ↦ (1 / 2 : ℝ) * w ^ 2 + c := by ext w; simp [c]; ring
    have hd : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2 + c) (du 1) (du 1) := by
      convert ((hasDerivAt_pow 2 (du 1)).const_mul (1 / 2 : ℝ)).add_const c using 1; ring
    change fderiv ℝ (fun w : ℝ ↦ nonEquivExampleL γ_x (x, u, Function.update du 1 w, z))
      (du 1) = _
    rw [hfun, hd.hasFDerivAt.fderiv]
    ext; simp

private lemma nonEquivExampleL_partialZ1 (γ_x : ℝ) (x : Fin 2 → ℝ) (u : ℝ) (du z : Fin 2 → ℝ)
    (ν : Fin 2) :
    partialZ1 (nonEquivExampleL γ_x) x u du z ν = if ν = 1 then -u * γ_x else 0 := by
  rw [partialZ1_apply]
  fin_cases ν
  · have hfun : (fun r : ℝ ↦ nonEquivExampleL γ_x (x, u, du, Function.update z 0 r)) =
        fun _ ↦ nonEquivExampleL γ_x (x, u, du, z) := by ext r; simp
    change deriv (fun r : ℝ ↦ nonEquivExampleL γ_x (x, u, du, Function.update z 0 r)) (z 0) = _
    rw [hfun, deriv_const]; simp
  · have hfun : (fun r : ℝ ↦ nonEquivExampleL γ_x (x, u, du, Function.update z 1 r)) =
        fun r ↦ (-u * γ_x) * r + (1 / 2 : ℝ) * (du 0 ^ 2 + du 1 ^ 2) := by
      ext r; simp; ring
    change deriv (fun r : ℝ ↦ nonEquivExampleL γ_x (x, u, du, Function.update z 1 r)) (z 1) = _
    rw [hfun]
    simp

/-- Herglotz field equation equivalence for `nonEquivExampleL` (`main.tex:1036-1038`):
`γ_x z^x + u_{xx} + u_{tt} + u γ_x u_x = 0`. -/
theorem nonEquivExampleL_herglotz_iff {D : Set (Fin 2 → ℝ)} (_hD : IsOpen D) (γ_x : ℝ)
    {u : (Fin 2 → ℝ) → ℝ} (_hu : ContDiffOn ℝ 2 u D) (ζ : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    IsFirstOrderHerglotzFieldSolution D (nonEquivExampleL γ_x) (u, ζ) ↔
      ∀ y ∈ D, γ_x * ζ y 1 + dirDeriv 1 (dirDeriv 1 u) y + dirDeriv 0 (dirDeriv 0 u) y +
        u y * γ_x * dirDeriv 1 u y = 0 := by
  rw [isFirstOrderHerglotzFieldSolution_iff]
  have hel (y : Fin 2 → ℝ) :
      ((∑ μ : Fin 2, dirDeriv μ (fun q ↦ partialUJet1 (nonEquivExampleL γ_x) q (u q)
        (fun τ ↦ dirDeriv τ u q) (ζ q) μ) y) -
        partialU1 (nonEquivExampleL γ_x) y (u y) (fun τ ↦ dirDeriv τ u y) (ζ y) -
        ∑ μ : Fin 2, partialZ1 (nonEquivExampleL γ_x) y (u y) (fun τ ↦ dirDeriv τ u y)
          (ζ y) μ • partialUJet1 (nonEquivExampleL γ_x) y (u y) (fun τ ↦ dirDeriv τ u y)
            (ζ y) μ) =
        (γ_x * ζ y 1 + dirDeriv 1 (dirDeriv 1 u) y + dirDeriv 0 (dirDeriv 0 u) y +
          u y * γ_x * dirDeriv 1 u y) • ContinuousLinearMap.id ℝ ℝ := by
    simp only [Fin.sum_univ_two, nonEquivExampleL_partialUJet1, nonEquivExampleL_partialU1,
      nonEquivExampleL_partialZ1, dirDeriv_smul_id]
    have h01 : ((0 : Fin 2) = (1 : Fin 2)) = False := eq_false (by decide)
    simp only [h01, ↓reduceIte, smul_smul, ← add_smul, ← sub_smul]
    congr 1
    ring
  constructor
  · intro hsol y hy
    have heq := congrArg (fun A : ℝ →L[ℝ] ℝ ↦ A 1) (sub_eq_zero.mpr (hsol y hy))
    rw [hel y] at heq
    simpa only [smul_apply, id_apply, smul_eq_mul, mul_one, zero_apply] using heq
  · intro hpde y hy
    rw [← sub_eq_zero, hel y, hpde y hy, zero_smul]

/-- Explicit section `u(t, x) = t`, `z^t(t, x) = t / 2`, `z^x(t, x) = 0` (`main.tex:1040`). -/
noncomputable def nonEquivExampleSection : FieldSection 2 ℝ :=
  (fun y ↦ y 0, fun y ↦ ![y 0 / 2, 0])

@[simp, grind =]
theorem nonEquivExampleSection_fst (y : Fin 2 → ℝ) :
    nonEquivExampleSection.1 y = y 0 := by rfl

@[simp, grind =]
theorem nonEquivExampleSection_snd (y : Fin 2 → ℝ) :
    nonEquivExampleSection.2 y = ![y 0 / 2, 0] := by rfl

/-- On any open star-convex domain `D ⊆ Fin 2 → ℝ` (`x₀ ∈ D`) with `γ_x ≠ 0`,
`nonEquivExampleSection` satisfies the constraint, the Herglotz field equations, and the
non-holonomic principle, yet fails closed action dependence and the vakonomic principle
(`main.tex:1040-1043`). -/
theorem nonEquivExample_main {D : Set (Fin 2 → ℝ)} (hD : IsOpen D) {x₀ : Fin 2 → ℝ}
    (hx₀ : x₀ ∈ D) (hstar : StarConvex ℝ x₀ D) {γ_x : ℝ} (hγ : γ_x ≠ 0) :
    ConstrainedFieldSections1 D (nonEquivExampleL γ_x) nonEquivExampleSection ∧
      IsFirstOrderHerglotzFieldSolution D (nonEquivExampleL γ_x) nonEquivExampleSection ∧
      IsNonholonomicHerglotzField D (nonEquivExampleL γ_x) nonEquivExampleSection ∧
      ¬ HasClosedActionDependenceAlong1 D (nonEquivExampleL γ_x) nonEquivExampleSection ∧
      ¬ IsVakonomicHerglotzField D (nonEquivExampleL γ_x) nonEquivExampleSection := by
  have hp0 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ y 0) := contDiff_fin2_proj 0
  have hρ1 : ContDiff ℝ ∞ nonEquivExampleSection.1 := hp0
  have hρ2 : ContDiff ℝ ∞ nonEquivExampleSection.2 := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact hp0.div_const 2
    · exact contDiff_const
  have hdu0 (y : Fin 2 → ℝ) : dirDeriv 0 nonEquivExampleSection.1 y = 1 := by
    simpa [nonEquivExampleSection] using dirDeriv_proj 0 0 y
  have hdu1 (y : Fin 2 → ℝ) : dirDeriv 1 nonEquivExampleSection.1 y = 0 := by
    simpa [nonEquivExampleSection] using dirDeriv_proj 0 1 y
  have hdz0 (y : Fin 2 → ℝ) : dirDeriv 0 (fun q ↦ nonEquivExampleSection.2 q 0) y = 1 / 2 := by
    have hfun : (fun q : Fin 2 → ℝ ↦ nonEquivExampleSection.2 q 0) =
        fun q ↦ (1 / 2 : ℝ) * q 0 := by ext q; simp [nonEquivExampleSection]; ring
    rw [hfun, dirDeriv_const_mul_at (1 / 2 : ℝ) (hp0.differentiable (by simp) y) 0,
      dirDeriv_proj 0 0 y]
    simp
  have hdz1 (y : Fin 2 → ℝ) : dirDeriv 1 (fun q ↦ nonEquivExampleSection.2 q 1) y = 0 := by
    have hfun : (fun q : Fin 2 → ℝ ↦ nonEquivExampleSection.2 q 1) = fun _ ↦ 0 := by
      ext q; simp [nonEquivExampleSection]
    rw [hfun, dirDeriv_const_fn]
  have hcon : ConstrainedFieldSections1 D (nonEquivExampleL γ_x) nonEquivExampleSection := by
    rw [constrainedFieldSections1_iff]
    refine ⟨hρ1.contDiffOn, hρ2.contDiffOn, fun y _ ↦ ?_⟩
    rw [constraintPhi1_apply, Fin.sum_univ_two, firstJetProlong_dz, firstJetProlong_dz,
      firstJetProlong_x, firstJetProlong_u, firstJetProlong_z, hdz0 y, hdz1 y]
    have hdu : (firstJetProlong nonEquivExampleSection y).du = ![1, 0] := by
      ext i; fin_cases i
      · exact (firstJetProlong_du nonEquivExampleSection y 0).trans (hdu0 y)
      · exact (firstJetProlong_du nonEquivExampleSection y 1).trans (hdu1 y)
    rw [hdu]
    simp [nonEquivExampleSection]
  have hsol : IsFirstOrderHerglotzFieldSolution D (nonEquivExampleL γ_x)
      nonEquivExampleSection := by
    rw [nonEquivExampleL_herglotz_iff hD γ_x (hρ1.of_le (by simp)).contDiffOn]
    intro y _
    have hdd1 : dirDeriv 1 (dirDeriv 1 nonEquivExampleSection.1) y = 0 := by
      rw [funext hdu1, dirDeriv_const_fn]
    have hdd0 : dirDeriv 0 (dirDeriv 0 nonEquivExampleSection.1) y = 0 := by
      rw [funext hdu0, dirDeriv_const_fn]
    rw [hdd1, hdd0, hdu1 y]
    simp [nonEquivExampleSection]
  have hnh : IsNonholonomicHerglotzField D (nonEquivExampleL γ_x) nonEquivExampleSection :=
    (herglotz_principle_fields_nonholonomic hD (nonEquivExampleL_contDiff γ_x) hcon).mp hsol
  have hnot_closed : ¬ HasClosedActionDependenceAlong1 D (nonEquivExampleL γ_x)
      nonEquivExampleSection := by
    intro hcl
    rw [hasClosedActionDependenceAlong1_iff] at hcl
    have heq := hcl x₀ hx₀ 1 0
    have hz1 : (fun y ↦ partialZ1 (nonEquivExampleL γ_x) y (nonEquivExampleSection.1 y)
        (fun τ ↦ dirDeriv τ nonEquivExampleSection.1 y) (nonEquivExampleSection.2 y) 1) =
        fun y ↦ (-γ_x) * y 0 := by
      ext y; rw [nonEquivExampleL_partialZ1]; simp [nonEquivExampleSection]; ring
    have hz0 : (fun y ↦ partialZ1 (nonEquivExampleL γ_x) y (nonEquivExampleSection.1 y)
        (fun τ ↦ dirDeriv τ nonEquivExampleSection.1 y) (nonEquivExampleSection.2 y) 0) =
        fun _ ↦ 0 := by
      ext y; rw [nonEquivExampleL_partialZ1]; simp
    rw [hz1, hz0, dirDeriv_const_mul_at (-γ_x) (hp0.differentiable (by simp) x₀) 0,
      dirDeriv_proj 0 0 x₀, dirDeriv_const_fn] at heq
    simp only [↓reduceIte, mul_one] at heq
    exact hγ (neg_eq_zero.mp heq)
  have hnot_vak : ¬ IsVakonomicHerglotzField D (nonEquivExampleL γ_x) nonEquivExampleSection := by
    intro hvak
    have hcl := ((herglotz_principle_fields_vakonomic hD hx₀ hstar
      (nonEquivExampleL_contDiff γ_x) hcon).mp hvak).2
    exact hnot_closed hcl
  exact ⟨hcon, hsol, hnh, hnot_closed, hnot_vak⟩

/-- Concrete instantiation of `nonEquivExample_main` on the open unit ball `Metric.ball 0 1`. -/
theorem nonEquivExample_ball {γ_x : ℝ} (hγ : γ_x ≠ 0) :
    let D : Set (Fin 2 → ℝ) := Metric.ball 0 1
    ConstrainedFieldSections1 D (nonEquivExampleL γ_x) nonEquivExampleSection ∧
      IsFirstOrderHerglotzFieldSolution D (nonEquivExampleL γ_x) nonEquivExampleSection ∧
      IsNonholonomicHerglotzField D (nonEquivExampleL γ_x) nonEquivExampleSection ∧
      ¬ HasClosedActionDependenceAlong1 D (nonEquivExampleL γ_x) nonEquivExampleSection ∧
      ¬ IsVakonomicHerglotzField D (nonEquivExampleL γ_x) nonEquivExampleSection :=
  nonEquivExample_main Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
    ((convex_ball (0 : Fin 2 → ℝ) 1).starConvex (Metric.mem_ball_self zero_lt_one)) hγ

end Papers.arxiv_2211_17058
