module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Structured model order reduction for vibro-acoustic problems using interpolation and
   balancing methods", arXiv:2201.06518v1, https://arxiv.org/abs/2201.06518, DOI:
   https://doi.org/10.1016/j.jsv.2022.117363. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06518.BarycentricSeries

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Quadratic Truncation and Second-Order Krylov Moment Matching for Case C Systems

Second-order polynomial truncation of AAA-approximated Case C dynamic stiffness matrices around an
expansion shift `s₀`, second-order resolvent 2-jet invariance for general MIMO frequency-dependent
forcing families, one-sided (`r ≤ 3`) and two-sided (`0 ≤ d ≤ 5`) second-order Arnoldi (`soa`)
moment-matching theorems for Case C transfer functions, and a coupled `Fin 2 → Fin 1` viscoelastic
benchmark witness under standard Lean axioms.

## Main declarations

* `aaaCaseCQuadStiff`, `aaaCaseCQuadStiff_def`, `aaaCaseCQuadStiff_self`,
  `aaaCaseCQuadStiff_eq_quadPencil`, `analyticAt_aaaCaseCQuadStiff`,
  `iteratedDeriv_aaaCaseCQuadStiff_eq_aaaCaseCDynStiff`.
* `iteratedDeriv_aaaCaseC_resolvent_eq_quadStiff`.
* `aaaCaseCTransfer_soa_moment_match_right`,
  `aaaCaseCTransfer_soa_moment_match_two_sided`,
  `aaaCaseCTransfer_soa_moment_match`.
* `aaaCaseCTransfer_soa_witness_fin_two`.

## Source correspondence

Formalizes the quadratic series truncation and second-order Arnoldi (`soa`) reduction of
Subsection 3.3 (Equation (16), `sections/mor.tex`, lines 406–415) of Q. Aumann and
S. W. R. Werner, *Structured model order reduction for vibro-acoustic problems using interpolation
and balancing methods* (`arXiv:2201.06518v1`):
* Quadratic truncation of the AAA Case C stiffness series (`sections/mor.tex`, lines 406–415):
  `aaaCaseCQuadStiff`, `aaaCaseCQuadStiff_eq_quadPencil`, `analyticAt_aaaCaseCQuadStiff`,
  `iteratedDeriv_aaaCaseCQuadStiff_eq_aaaCaseCDynStiff`,
  `iteratedDeriv_aaaCaseC_resolvent_eq_quadStiff`.
* Second-order Arnoldi (`soa`) moment matching for Case C transfer functions (`sections/mor.tex`,
  lines 406–413, combined with Subsubsection 3.2.1 Equation (13) and Subsubsection 3.2.2
  Proposition 1):
  `aaaCaseCTransfer_soa_moment_match_right`,
  `aaaCaseCTransfer_soa_moment_match_two_sided`,
  `aaaCaseCTransfer_soa_moment_match`,
  `aaaCaseCTransfer_soa_witness_fin_two`.

## Formalization notes

None (see `Papers.arxiv_2201_06518.BarycentricSeries` for the series exponent-base analysis of
Equation (16)).
-/

public section

namespace Papers.arxiv_2201_06518

open Matrix
open scoped ContDiff Matrix Matrix.Norms.Operator Topology ComplexConjugate

/-! ### 1. Quadratic Truncation and Resolvent 2-Jet Invariance -/

section QuadraticTruncation

/-- Second-order truncated Case C dynamic stiffness pencil
`(s - s₀)^2 • K₂ + (s - s₀) • K₁ + K₀` around `s₀`. -/
noncomputable def aaaCaseCQuadStiff {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ s : ℂ) : Matrix n n ℂ :=
  (s - s₀) ^ 2 • aaaCaseCCoeff2 M q t f_val w C_visc s₀ +
    (s - s₀) • aaaCaseCCoeff1 M C q t f_val w C_visc s₀ +
    aaaCaseCCoeff0 M C K q t f_val w C_visc s₀

/-- Definitional expansion of `aaaCaseCQuadStiff`. -/
theorem aaaCaseCQuadStiff_def {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ s : ℂ) :
    aaaCaseCQuadStiff M C K q t f_val w C_visc s₀ s =
      (s - s₀) ^ 2 • aaaCaseCCoeff2 M q t f_val w C_visc s₀ +
        (s - s₀) • aaaCaseCCoeff1 M C q t f_val w C_visc s₀ +
        aaaCaseCCoeff0 M C K q t f_val w C_visc s₀ := by
  rfl

/-- Evaluation of `aaaCaseCQuadStiff` at its shift `s₀` recovers `aaaCaseCCoeff0`. -/
@[simp, grind =]
theorem aaaCaseCQuadStiff_self {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) :
    aaaCaseCQuadStiff M C K q t f_val w C_visc s₀ s₀ =
      aaaCaseCCoeff0 M C K q t f_val w C_visc s₀ := by
  simp [aaaCaseCQuadStiff_def]

private lemma shifted_quad_eq_quadPencil {n : Type*} (K₂ K₁ K₀ : Matrix n n ℂ) (s₀ s : ℂ) :
    (s - s₀) ^ 2 • K₂ + (s - s₀) • K₁ + K₀ =
      quadPencil K₂ (K₁ - (2 * s₀) • K₂) (K₀ - s₀ • K₁ + s₀ ^ 2 • K₂) s := by
  ext i j
  simp only [quadPencil_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Identification of `aaaCaseCQuadStiff` with an unshifted `Matrix.quadPencil`. -/
theorem aaaCaseCQuadStiff_eq_quadPencil {n ι : Type*} [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ s : ℂ) :
    aaaCaseCQuadStiff M C K q t f_val w C_visc s₀ s =
      quadPencil (aaaCaseCCoeff2 M q t f_val w C_visc s₀)
        (aaaCaseCCoeff1 M C q t f_val w C_visc s₀ -
          (2 * s₀) • aaaCaseCCoeff2 M q t f_val w C_visc s₀)
        (aaaCaseCCoeff0 M C K q t f_val w C_visc s₀ -
          s₀ • aaaCaseCCoeff1 M C q t f_val w C_visc s₀ +
          s₀ ^ 2 • aaaCaseCCoeff2 M q t f_val w C_visc s₀) s := by
  rw [aaaCaseCQuadStiff_def]
  exact shifted_quad_eq_quadPencil _ _ _ s₀ s

/-- `aaaCaseCQuadStiff` is complex-analytic at every frequency `s`. -/
theorem analyticAt_aaaCaseCQuadStiff {n ι : Type*} [Fintype n] [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ s : ℂ) :
    AnalyticAt ℂ (aaaCaseCQuadStiff M C K q t f_val w C_visc s₀) s := by
  rw [funext (aaaCaseCQuadStiff_eq_quadPencil M C K q t f_val w C_visc s₀)]
  exact analyticAt_quadPencil _ _ _ s

/-- `aaaCaseCDynStiff` and its quadratic truncation `aaaCaseCQuadStiff` have identical complex
derivatives at `s₀` up to order `2`. -/
theorem iteratedDeriv_aaaCaseCQuadStiff_eq_aaaCaseCDynStiff {n ι : Type*} [Fintype n] [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (s₀ : ℂ) {d : ℕ} (hd : d ≤ 2) :
    iteratedDeriv d (aaaCaseCDynStiff M C K q t f_val w C_visc s₀) s₀ =
      iteratedDeriv d (aaaCaseCQuadStiff M C K q t f_val w C_visc s₀) s₀ := by
  rw [iteratedDeriv_aaaCaseCDynStiff,
    funext (aaaCaseCQuadStiff_eq_quadPencil M C K q t f_val w C_visc s₀)]
  rcases d with _ | _ | _ | k
  · simp only [Nat.factorial_zero, Nat.cast_one, one_smul, aaaCaseCCoeff_zero, iteratedDeriv_zero,
      ← shifted_quad_eq_quadPencil]
    simp
  · rw [iteratedDeriv_one_quadPencil]
    simp [Nat.factorial]
  · rw [iteratedDeriv_two_quadPencil]
    simp [Nat.factorial]
  · omega

/-- **Quadratic-truncation resolvent jet invariance**: if `aaaCaseCCoeff0 ... s₀` is nonsingular
and `F, F_quad : ℂ → Matrix n m ℂ` are analytic at `s₀` with matching derivatives up to order `2`,
then `(aaaCaseCDynStiff ... s)⁻¹ * F s` and `(aaaCaseCQuadStiff ... s)⁻¹ * F_quad s` have
identical derivatives up to order `2` at `s₀`. -/
theorem iteratedDeriv_aaaCaseC_resolvent_eq_quadStiff {n m ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype ι]
    {M C K : Matrix n n ℂ} {q : ι → ℕ} {t f_val w : (i : ι) → Fin (q i + 1) → ℂ}
    {C_visc : ι → Matrix n n ℂ} {F F_quad : ℂ → Matrix n m ℂ} {s₀ : ℂ}
    (hK₀ : IsUnit (aaaCaseCCoeff0 M C K q t f_val w C_visc s₀))
    (hF : AnalyticAt ℂ F s₀) (hF_quad : AnalyticAt ℂ F_quad s₀)
    (hF_eq : ∀ d ≤ 2, iteratedDeriv d F s₀ = iteratedDeriv d F_quad s₀)
    {d : ℕ} (hd : d ≤ 2) :
    iteratedDeriv d (fun s ↦ (aaaCaseCDynStiff M C K q t f_val w C_visc s₀ s)⁻¹ * F s) s₀ =
      iteratedDeriv d
        (fun s ↦ (aaaCaseCQuadStiff M C K q t f_val w C_visc s₀ s)⁻¹ * F_quad s) s₀ := by
  have hunit : IsUnit (aaaCaseCDynStiff M C K q t f_val w C_visc s₀ s₀) := by
    rwa [aaaCaseCDynStiff_self]
  exact (iteratedDeriv_inv_mul_eq_of_iteratedDeriv_eq (d := 2)
    (analyticAt_aaaCaseCDynStiff M C K q t f_val w C_visc s₀)
    (analyticAt_aaaCaseCQuadStiff M C K q t f_val w C_visc s₀ s₀) hF hF_quad hunit
    (fun m hm ↦
      iteratedDeriv_aaaCaseCQuadStiff_eq_aaaCaseCDynStiff M C K q t f_val w C_visc s₀ hm)
    hF_eq).2.2.2 d hd

end QuadraticTruncation

/-! ### 2. `soa` Second-Order Krylov Moment Matching for Case C Systems -/

section SecondOrderArnoldi

private noncomputable def colZeroCLM {n : Type*} : Matrix n (Fin 1) ℂ →L[ℂ] (n → ℂ) where
  toFun X i := X i 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ (continuous_apply (0 : Fin 1)).comp (continuous_apply i)

private lemma shiftedQuad_inv_replicateCol_iteratedDeriv {n : Type*} [Fintype n] [DecidableEq n]
    {K₂ K₁ K₀ : Matrix n n ℂ} (v : n → ℂ) {σ : ℂ} (hK₀ : IsUnit K₀) (m : ℕ) :
    colZeroCLM (iteratedDeriv m
      (fun z ↦ ((z - σ) ^ 2 • K₂ + (z - σ) • K₁ + K₀)⁻¹ * Matrix.replicateCol (Fin 1) v) σ) =
      (m.factorial : ℂ) • secondOrderKrylovVec (-K₀⁻¹ * K₁) (-K₀⁻¹ * K₂) (K₀⁻¹ *ᵥ v) m := by
  let C_q := K₁ - (2 * σ) • K₂
  let K_q := K₀ - σ • K₁ + σ ^ 2 • K₂
  have hpen : (fun z ↦ ((z - σ) ^ 2 • K₂ + (z - σ) • K₁ + K₀)⁻¹ * Matrix.replicateCol (Fin 1) v) =
      fun z ↦ (quadPencil K₂ C_q K_q z)⁻¹ * Matrix.replicateCol (Fin 1) v :=
    funext fun z ↦ by rw [shifted_quad_eq_quadPencil K₂ K₁ K₀ σ z]
  have hpen_at : quadPencil K₂ C_q K_q σ = K₀ := by
    rw [← shifted_quad_eq_quadPencil K₂ K₁ K₀ σ σ]; simp
  have hC_at : (2 * σ) • K₂ + C_q = K₁ := by simp [C_q]
  have hunit_q : IsUnit (quadPencil K₂ C_q K_q σ) := hpen_at ▸ hK₀
  have hx_an : AnalyticAt ℂ
      (fun z ↦ (quadPencil K₂ C_q K_q z)⁻¹ * Matrix.replicateCol (Fin 1) v) σ :=
    analyticAt_mul (analyticAt_inv_of_isUnit (analyticAt_quadPencil K₂ C_q K_q σ) hunit_q).2
      analyticAt_const
  have hcomp : colZeroCLM (iteratedDeriv m
      (fun z ↦ (quadPencil K₂ C_q K_q z)⁻¹ * Matrix.replicateCol (Fin 1) v) σ) =
      iteratedDeriv m (fun z ↦ (quadPencil K₂ C_q K_q z)⁻¹ *ᵥ v) σ := by
    have hfun : (fun z ↦ (quadPencil K₂ C_q K_q z)⁻¹ *ᵥ v) =
        fun z ↦ colZeroCLM ((quadPencil K₂ C_q K_q z)⁻¹ * Matrix.replicateCol (Fin 1) v) :=
      funext fun z ↦ by rw [← Matrix.replicateCol_mulVec]; rfl
    rw [hfun]
    exact (congrArg
      (fun p : ContinuousMultilinearMap ℂ (fun _ : Fin m ↦ ℂ) (n → ℂ) ↦ p fun _ ↦ 1)
      ((colZeroCLM (n := n)).iteratedFDeriv_comp_left hx_an.contDiffAt (le_refl (m : ℕ∞ω)))).symm
  rw [hpen, hcomp, iteratedDeriv_quadPencil_inv_mulVec v hunit_q m, hpen_at, hC_at]

private lemma aaaCaseC_right_subspace_of_krylov {n r_red ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype r_red] [Fintype ι]
    {M C K : Matrix n n ℂ} {q : ι → ℕ} {t f_val w : (i : ι) → Fin (q i + 1) → ℂ}
    {C_visc : ι → Matrix n n ℂ} {f : n → ℂ} {V : Matrix n r_red ℂ} {s₀ : ℂ} {k r : ℕ}
    (hk : k ≤ 2) (hkr : k < r)
    (hK₀ : IsUnit (aaaCaseCCoeff0 M C K q t f_val w C_visc s₀))
    (hR : secondOrderKrylovSubspace
      (-(aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)⁻¹ *
        aaaCaseCCoeff1 M C q t f_val w C_visc s₀)
      (-(aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)⁻¹ *
        aaaCaseCCoeff2 M q t f_val w C_visc s₀)
      ((aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)⁻¹ *ᵥ f) r ≤
      LinearMap.range V.mulVecLin) :
    ∀ m ≤ k, ∀ c : Fin 1,
      (fun i ↦ iteratedDeriv m
        (fun s ↦ (aaaCaseCDynStiff M C K q t f_val w C_visc s₀ s)⁻¹ *
          Matrix.replicateCol (Fin 1) f) s₀ i c) ∈ LinearMap.range V.mulVecLin := by
  intro m hm c
  obtain rfl : c = 0 := Subsingleton.elim c 0
  change colZeroCLM (iteratedDeriv m
    (fun s ↦ (aaaCaseCDynStiff M C K q t f_val w C_visc s₀ s)⁻¹ *
      Matrix.replicateCol (Fin 1) f) s₀) ∈ LinearMap.range V.mulVecLin
  have hres := iteratedDeriv_aaaCaseC_resolvent_eq_quadStiff
    (F := fun _ ↦ Matrix.replicateCol (Fin 1) f) (F_quad := fun _ ↦ Matrix.replicateCol (Fin 1) f)
    hK₀ analyticAt_const analyticAt_const (fun _ _ ↦ rfl) (hm.trans hk)
  rw [hres]
  simp only [aaaCaseCQuadStiff_def]
  rw [shiftedQuad_inv_replicateCol_iteratedDeriv f hK₀ m]
  exact Submodule.smul_mem _ _ (hR (secondOrderKrylovVec_mem_secondOrderKrylovSubspace
    _ _ _ (lt_of_le_of_lt hm hkr)))

private lemma aaaCaseC_left_subspace_of_krylov {n r_red ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype r_red] [Fintype ι]
    {M C K : Matrix n n ℂ} {q : ι → ℕ} {t f_val w : (i : ι) → Fin (q i + 1) → ℂ}
    {C_visc : ι → Matrix n n ℂ} {g : n → ℂ} {W : Matrix n r_red ℂ} {s₀ : ℂ} {r₂ : ℕ}
    (hr₂ : 3 ≤ r₂)
    (hK₀ : IsUnit (aaaCaseCCoeff0 M C K q t f_val w C_visc s₀))
    (hL : secondOrderKrylovSubspace
      (-((aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)ᴴ)⁻¹ *
        (aaaCaseCCoeff1 M C q t f_val w C_visc s₀)ᴴ)
      (-((aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)ᴴ)⁻¹ *
        (aaaCaseCCoeff2 M q t f_val w C_visc s₀)ᴴ)
      (((aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)ᴴ)⁻¹ *ᵥ star g) r₂ ≤
      LinearMap.range W.mulVecLin) :
    ∀ m ≤ 2, ∀ c : Fin 1,
      (fun i ↦ ((iteratedDeriv m
        (fun s ↦ Matrix.replicateRow (Fin 1) g *
          (aaaCaseCDynStiff M C K q t f_val w C_visc s₀ s)⁻¹) s₀)ᴴ) i c) ∈
        LinearMap.range W.mulVecLin := by
  intro m hm c
  obtain rfl : c = 0 := Subsingleton.elim c 0
  let K_full := aaaCaseCDynStiff M C K q t f_val w C_visc s₀
  let K_quad := aaaCaseCQuadStiff M C K q t f_val w C_visc s₀
  let K₀ := aaaCaseCCoeff0 M C K q t f_val w C_visc s₀
  let K₁ := aaaCaseCCoeff1 M C q t f_val w C_visc s₀
  let K₂ := aaaCaseCCoeff2 M q t f_val w C_visc s₀
  change colZeroCLM ((iteratedDeriv m
    (fun s ↦ Matrix.replicateRow (Fin 1) g * (K_full s)⁻¹) s₀)ᴴ) ∈ LinearMap.range W.mulVecLin
  have hKf_an : AnalyticAt ℂ K_full s₀ := analyticAt_aaaCaseCDynStiff M C K q t f_val w C_visc s₀
  have hKq_an : AnalyticAt ℂ K_quad s₀ :=
    analyticAt_aaaCaseCQuadStiff M C K q t f_val w C_visc s₀ s₀
  have hKf_unit : IsUnit (K_full s₀) := by simpa only [K_full, aaaCaseCDynStiff_self] using hK₀
  have hK₀H_unit : IsUnit K₀ᴴ := by
    rw [isUnit_iff_isUnit_det, det_conjTranspose]
    exact ((isUnit_iff_isUnit_det K₀).mp hK₀).star
  have hdual := iteratedDeriv_conjTranspose_dual_eq
    (G := fun _ ↦ Matrix.replicateRow (Fin 1) g) (K := K_full)
    analyticAt_const (analyticAt_inv_of_isUnit hKf_an hKf_unit).2 m
  have hfun_full : (fun z ↦ ((K_full (star z))⁻¹)ᴴ * (Matrix.replicateRow (Fin 1) g)ᴴ) =
      fun z ↦ ((K_full (star z))ᴴ)⁻¹ * Matrix.replicateCol (Fin 1) (star g) :=
    funext fun z ↦ by rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_replicateRow]
  rw [hfun_full] at hdual
  have hKd_eq : ∀ j ≤ 2, iteratedDeriv j (fun z ↦ (K_full (star z))ᴴ) (star s₀) =
      iteratedDeriv j (fun z ↦ (K_quad (star z))ᴴ) (star s₀) := fun j hj ↦ by
    rw [iteratedDeriv_conjTranspose_comp_star hKf_an j,
      iteratedDeriv_conjTranspose_comp_star hKq_an j,
      iteratedDeriv_aaaCaseCQuadStiff_eq_aaaCaseCDynStiff M C K q t f_val w C_visc s₀ hj]
  have hKd_unit : IsUnit ((K_full (star (star s₀)))ᴴ) := by
    simpa only [star_star, K_full, aaaCaseCDynStiff_self] using hK₀H_unit
  have hjet := (iteratedDeriv_inv_mul_eq_of_iteratedDeriv_eq (d := 2)
    (analyticAt_conjTranspose_comp_star hKf_an) (analyticAt_conjTranspose_comp_star hKq_an)
    (analyticAt_const (v := Matrix.replicateCol (Fin 1) (star g))) analyticAt_const
    hKd_unit hKd_eq (fun _ _ ↦ rfl)).2.2.2 m hm
  have hKq_dual : (fun s ↦ ((K_quad (star s))ᴴ)⁻¹ * Matrix.replicateCol (Fin 1) (star g)) =
      fun z ↦ ((z - star s₀) ^ 2 • K₂ᴴ + (z - star s₀) • K₁ᴴ + K₀ᴴ)⁻¹ *
        Matrix.replicateCol (Fin 1) (star g) :=
    funext fun z ↦ by
      simp [K_quad, aaaCaseCQuadStiff_def, K₀, K₁, K₂, conjTranspose_add, conjTranspose_smul,
        star_pow]
  rw [← hdual, hjet, hKq_dual, shiftedQuad_inv_replicateCol_iteratedDeriv (star g) hK₀H_unit m]
  exact Submodule.smul_mem _ _ (hL (secondOrderKrylovVec_mem_secondOrderKrylovSubspace
    _ _ _ (by omega)))

/-- **One-sided `soa` second-order Krylov moment matching for Case C transfer functions**:
for `1 ≤ r ≤ 3`, if `K₀` and `Wᴴ * K₀ * V` are nonsingular and `V` contains the `r`-th right
second-order Krylov subspace generated by `(-K₀⁻¹ * K₁, -K₀⁻¹ * K₂; K₀⁻¹ *ᵥ f)`, then the
Petrov–Galerkin reduced Case C transfer function matches all derivatives `j < r` of
`aaaCaseCTransfer` at `s₀`. -/
theorem aaaCaseCTransfer_soa_moment_match_right {n r_red ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype r_red] [DecidableEq r_red] [Fintype ι]
    {M C K : Matrix n n ℂ} {q : ι → ℕ} {t f_val w : (i : ι) → Fin (q i + 1) → ℂ}
    {C_visc : ι → Matrix n n ℂ} {f : n → ℂ} (g : n → ℂ) {V W : Matrix n r_red ℂ} {s₀ : ℂ}
    {r : ℕ} (hr₁ : 1 ≤ r) (hr₃ : r ≤ 3)
    (hK₀ : IsUnit (aaaCaseCCoeff0 M C K q t f_val w C_visc s₀))
    (hred₀ : IsUnit (Wᴴ * aaaCaseCCoeff0 M C K q t f_val w C_visc s₀ * V))
    (hR : secondOrderKrylovSubspace
      (-(aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)⁻¹ *
        aaaCaseCCoeff1 M C q t f_val w C_visc s₀)
      (-(aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)⁻¹ *
        aaaCaseCCoeff2 M q t f_val w C_visc s₀)
      ((aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)⁻¹ *ᵥ f) r ≤
      LinearMap.range V.mulVecLin) :
    ∀ j < r,
      iteratedDeriv j
        (aaaCaseCTransfer M C K q t f_val w C_visc
          (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) s₀) s₀ =
        iteratedDeriv j
          (structuredRedTransfer (fun _ ↦ Matrix.replicateRow (Fin 1) g)
            (aaaCaseCDynStiff M C K q t f_val w C_visc s₀)
            (fun _ ↦ Matrix.replicateCol (Fin 1) f) V W) s₀ := by
  intro j hj
  rw [funext (aaaCaseCTransfer_eq_structuredTransfer M C K q t f_val w C_visc
    (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) s₀)]
  exact structuredTransfer_iteratedDeriv_eq_of_right_analyticAt (k := r - 1)
    analyticAt_const (analyticAt_aaaCaseCDynStiff M C K q t f_val w C_visc s₀) analyticAt_const
    (by simpa only [aaaCaseCDynStiff_self] using hK₀)
    (by simpa only [structuredRedStiff_def, aaaCaseCDynStiff_self] using hred₀)
    (aaaCaseC_right_subspace_of_krylov (by omega) (by omega) hK₀ hR) (by omega)

/-- **Two-sided `soa` second-order Krylov moment matching for Case C transfer functions**:
for `3 ≤ r₁` and `3 ≤ r₂`, if `V` contains the `r₁`-th right second-order Krylov subspace of
`(K₀, K₁, K₂; f)` and `W` contains the `r₂`-th dual second-order Krylov subspace of
`(K₀ᴴ, K₁ᴴ, K₂ᴴ; star g)`, then the Petrov–Galerkin reduced Case C transfer function matches all
six moments `0 ≤ d ≤ 5` of `aaaCaseCTransfer` at `s₀`. -/
theorem aaaCaseCTransfer_soa_moment_match_two_sided {n r_red ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype r_red] [DecidableEq r_red] [Fintype ι]
    {M C K : Matrix n n ℂ} {q : ι → ℕ} {t f_val w : (i : ι) → Fin (q i + 1) → ℂ}
    {C_visc : ι → Matrix n n ℂ} {f g : n → ℂ} {V W : Matrix n r_red ℂ} {s₀ : ℂ}
    {r₁ r₂ : ℕ} (hr₁ : 3 ≤ r₁) (hr₂ : 3 ≤ r₂)
    (hK₀ : IsUnit (aaaCaseCCoeff0 M C K q t f_val w C_visc s₀))
    (hred₀ : IsUnit (Wᴴ * aaaCaseCCoeff0 M C K q t f_val w C_visc s₀ * V))
    (hR : secondOrderKrylovSubspace
      (-(aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)⁻¹ *
        aaaCaseCCoeff1 M C q t f_val w C_visc s₀)
      (-(aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)⁻¹ *
        aaaCaseCCoeff2 M q t f_val w C_visc s₀)
      ((aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)⁻¹ *ᵥ f) r₁ ≤
      LinearMap.range V.mulVecLin)
    (hL : secondOrderKrylovSubspace
      (-((aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)ᴴ)⁻¹ *
        (aaaCaseCCoeff1 M C q t f_val w C_visc s₀)ᴴ)
      (-((aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)ᴴ)⁻¹ *
        (aaaCaseCCoeff2 M q t f_val w C_visc s₀)ᴴ)
      (((aaaCaseCCoeff0 M C K q t f_val w C_visc s₀)ᴴ)⁻¹ *ᵥ star g) r₂ ≤
      LinearMap.range W.mulVecLin) :
    ∀ d ≤ 5,
      iteratedDeriv d
        (aaaCaseCTransfer M C K q t f_val w C_visc
          (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) s₀) s₀ =
        iteratedDeriv d
          (structuredRedTransfer (fun _ ↦ Matrix.replicateRow (Fin 1) g)
            (aaaCaseCDynStiff M C K q t f_val w C_visc s₀)
            (fun _ ↦ Matrix.replicateCol (Fin 1) f) V W) s₀ := by
  intro d hd
  rw [funext (aaaCaseCTransfer_eq_structuredTransfer M C K q t f_val w C_visc
    (fun _ ↦ Matrix.replicateCol (Fin 1) f) (Matrix.replicateRow (Fin 1) g) s₀)]
  exact structuredTransfer_iteratedDeriv_eq_of_two_sided_analyticAt (k := 2) (θ := 2)
    analyticAt_const (analyticAt_aaaCaseCDynStiff M C K q t f_val w C_visc s₀) analyticAt_const
    (by simpa only [aaaCaseCDynStiff_self] using hK₀)
    (by simpa only [structuredRedStiff_def, aaaCaseCDynStiff_self] using hred₀)
    (aaaCaseC_right_subspace_of_krylov le_rfl (by omega) hK₀ hR)
    (aaaCaseC_left_subspace_of_krylov hr₂ hK₀ hL) (by omega)

/-- **Combined `soa` second-order Krylov moment-matching theorem for Case C systems**: packages
one-sided moment matching (`1 ≤ r ≤ 3`, matching orders `j < r`) and two-sided moment matching
(`3 ≤ r₁`, `3 ≤ r₂`, matching all six derivatives `0 ≤ d ≤ 5`) for SISO Case C systems reduced via
quadratic-truncation second-order Krylov subspaces at `s₀`. -/
theorem aaaCaseCTransfer_soa_moment_match {n r_red ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype r_red] [DecidableEq r_red] [Fintype ι]
    (M C K : Matrix n n ℂ) (q : ι → ℕ) (t f_val w : (i : ι) → Fin (q i + 1) → ℂ)
    (C_visc : ι → Matrix n n ℂ) (f g : n → ℂ) (V W : Matrix n r_red ℂ) {s₀ : ℂ}
    (hK₀ : IsUnit (aaaCaseCCoeff0 M C K q t f_val w C_visc s₀))
    (hred₀ : IsUnit (Wᴴ * aaaCaseCCoeff0 M C K q t f_val w C_visc s₀ * V)) :
    let K₀ := aaaCaseCCoeff0 M C K q t f_val w C_visc s₀
    let K₁ := aaaCaseCCoeff1 M C q t f_val w C_visc s₀
    let K₂ := aaaCaseCCoeff2 M q t f_val w C_visc s₀
    let F : ℂ → Matrix n (Fin 1) ℂ := fun _ ↦ Matrix.replicateCol (Fin 1) f
    let G : Matrix (Fin 1) n ℂ := Matrix.replicateRow (Fin 1) g
    (∀ r : ℕ, 1 ≤ r → r ≤ 3 →
      secondOrderKrylovSubspace (-K₀⁻¹ * K₁) (-K₀⁻¹ * K₂) (K₀⁻¹ *ᵥ f) r ≤
        LinearMap.range V.mulVecLin →
      ∀ j < r,
        iteratedDeriv j (aaaCaseCTransfer M C K q t f_val w C_visc F G s₀) s₀ =
          iteratedDeriv j
            (structuredRedTransfer (fun _ ↦ G)
              (aaaCaseCDynStiff M C K q t f_val w C_visc s₀) F V W) s₀) ∧
    (∀ r₁ r₂ : ℕ, 3 ≤ r₁ → 3 ≤ r₂ →
      secondOrderKrylovSubspace (-K₀⁻¹ * K₁) (-K₀⁻¹ * K₂) (K₀⁻¹ *ᵥ f) r₁ ≤
        LinearMap.range V.mulVecLin →
      secondOrderKrylovSubspace (-(K₀ᴴ)⁻¹ * K₁ᴴ) (-(K₀ᴴ)⁻¹ * K₂ᴴ) ((K₀ᴴ)⁻¹ *ᵥ star g) r₂ ≤
        LinearMap.range W.mulVecLin →
      ∀ d ≤ 5,
        iteratedDeriv d (aaaCaseCTransfer M C K q t f_val w C_visc F G s₀) s₀ =
          iteratedDeriv d
            (structuredRedTransfer (fun _ ↦ G)
              (aaaCaseCDynStiff M C K q t f_val w C_visc s₀) F V W) s₀) := by
  exact
    ⟨fun _ hr₁ hr₃ hR ↦ aaaCaseCTransfer_soa_moment_match_right g hr₁ hr₃ hK₀ hred₀ hR,
     fun _ _ hr₁ hr₂ hR hL ↦ aaaCaseCTransfer_soa_moment_match_two_sided hr₁ hr₂ hK₀ hred₀ hR hL⟩

end SecondOrderArnoldi

/-! ### 3. Concrete `Fin 2 → Fin 1` Case C `soa` Moment-Matching Witness -/

section Witness

private lemma isUnit_and_inv_of_mul_eq_one_fin_two
    {A B : Matrix (Fin 2) (Fin 2) ℂ} (h : A * B = 1) : IsUnit A ∧ A⁻¹ = B :=
  ⟨(isUnit_iff_isUnit_det A).mpr
    (IsUnit.of_mul_eq_one B.det (by rw [← det_mul, h, det_one])),
   Matrix.inv_eq_right_inv h⟩

private lemma barycentricPencilD_fin2_apply (t w : Fin 2 → ℂ) (i j : Fin 2) :
    Complex.barycentricPencilD t w i j =
      if i = 0 then w j else if j = 0 then -t 0 else t 1 := by
  refine Fin.cases ?_ (fun r ↦ ?_) i
  · simp
  · rw [Fin.eq_zero r, Complex.barycentricPencilD_succ]
    fin_cases j <;> simp

private lemma barycentricPencilE_fin2_apply (i j : Fin 2) :
    Complex.bidiagonalBarycentricPencilE 1 i j =
      if i = 0 then 0 else if j = 0 then 1 else -1 := by
  refine Fin.cases ?_ (fun r ↦ ?_) i
  · simp
  · rw [Fin.eq_zero r, Complex.bidiagonalBarycentricPencilE_succ]
    fin_cases j <;> simp

private lemma bisym_krylov_subspace_le_ones
    {A₀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ} {v : Fin 2 → ℂ}
    (hA₀ : A₀ 0 0 = A₀ 1 1 ∧ A₀ 0 1 = A₀ 1 0)
    (hA₁ : A₁ 0 0 = A₁ 1 1 ∧ A₁ 0 1 = A₁ 1 0)
    (hA₂ : A₂ 0 0 = A₂ 1 1 ∧ A₂ 0 1 = A₂ 1 0)
    (hv : v 0 = v 1) (r : ℕ) :
    secondOrderKrylovSubspace (-A₀ * A₁) (-A₀ * A₂) (A₀ *ᵥ v) r ≤
      LinearMap.range (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℂ)).mulVecLin := by
  have hmul : ∀ {S : Matrix (Fin 2) (Fin 2) ℂ}, S 0 0 = S 1 1 → S 0 1 = S 1 0 →
      ∀ {u : Fin 2 → ℂ}, u 0 = u 1 → (S *ᵥ u) 0 = (S *ᵥ u) 1 := by
    intro S hd hoff u hu
    simp only [mulVec, dotProduct, Fin.sum_univ_two, hd, ← hoff, hu]; ring
  have hprod : ∀ {S : Matrix (Fin 2) (Fin 2) ℂ}, S 0 0 = S 1 1 → S 0 1 = S 1 0 →
      ∀ {u : Fin 2 → ℂ}, u 0 = u 1 → ((-A₀ * S) *ᵥ u) 0 = ((-A₀ * S) *ᵥ u) 1 :=
    fun hd hoff _ hu ↦ by
      rw [neg_mul, neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_inj, ← mulVec_mulVec]
      exact hmul hA₀.1 hA₀.2 (hmul hd hoff hu)
  have hvec : ∀ j : ℕ,
      secondOrderKrylovVec (-A₀ * A₁) (-A₀ * A₂) (A₀ *ᵥ v) j 0 =
        secondOrderKrylovVec (-A₀ * A₁) (-A₀ * A₂) (A₀ *ᵥ v) j 1 := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | _ | k
      · rw [secondOrderKrylovVec_zero]; exact hmul hA₀.1 hA₀.2 hv
      · rw [zero_add, secondOrderKrylovVec_one]; exact hprod hA₁.1 hA₁.2 (hmul hA₀.1 hA₀.2 hv)
      · rw [secondOrderKrylovVec_add_two, Pi.add_apply, Pi.add_apply,
          hprod hA₁.1 hA₁.2 (ih (k + 1) (by omega)), hprod hA₂.1 hA₂.2 (ih k (by omega))]
  rw [secondOrderKrylovSubspace_def, Submodule.span_le]
  rintro _ ⟨j, -, rfl⟩
  exact ⟨![secondOrderKrylovVec (-A₀ * A₁) (-A₀ * A₂) (A₀ *ᵥ v) j 0], by
    ext i; fin_cases i
    · simp [mulVec, dotProduct]
    · rw [Fin.mk_one, mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, one_mul]
      exact hvec j⟩

/-- **Concrete `Fin 2 → Fin 1` Case C `soa` moment-matching benchmark witness**: a coupled `2`-DOF
viscoelastic system (`M = [[2, 1], [1, 2]]`, `C = 1`, `K = [[3, -1], [-1, 3]]`,
`C_visc 0 = [[1, 1], [1, 1]]`) with AAA rational material law (`t 0 = ![2, 4]`,
`f_val 0 = ![1, 3]`, `w 0 = ![1, 1]`) reduced to `1` DOF via `V = [1, 1]ᵀ` at `s₀ = 0`,
establishing non-vanishing cubic rational coefficient `aaaCaseCCoeff ... 0 3 ≠ 0`, exact one-sided
`r = 3` moment matching (`j < 3`) for asymmetric output `g₁ = ![1, 0]` (`H₁(0) = 3 / 16`), and
exact two-sided `r₁ = r₂ = 3` moment matching (`d ≤ 5`) for output `g₂ = ![1, 1]`
(`H₂(0) = 3 / 8`). -/
theorem aaaCaseCTransfer_soa_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then 2 else 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let K : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then 3 else -1
    let q : Fin 1 → ℕ := fun _ ↦ 1
    let t : (i : Fin 1) → Fin (q i + 1) → ℂ := fun _ ↦ ![2, 4]
    let f_val : (i : Fin 1) → Fin (q i + 1) → ℂ := fun _ ↦ ![1, 3]
    let w : (i : Fin 1) → Fin (q i + 1) → ℂ := fun _ ↦ ![1, 1]
    let C_visc : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let f : Fin 2 → ℂ := ![1, 1]
    let g₁ : Fin 2 → ℂ := ![1, 0]
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let K₀ := aaaCaseCCoeff0 M C K q t f_val w C_visc 0
    let K₁ := aaaCaseCCoeff1 M C q t f_val w C_visc 0
    let K₂ := aaaCaseCCoeff2 M q t f_val w C_visc 0
    let F : ℂ → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ Matrix.replicateCol (Fin 1) f
    aaaCaseCCoeff M C K q t f_val w C_visc 0 3 ≠ 0 ∧
      IsUnit K₀ ∧ IsUnit (Vᴴ * K₀ * V) ∧
      secondOrderKrylovSubspace (-K₀⁻¹ * K₁) (-K₀⁻¹ * K₂) (K₀⁻¹ *ᵥ f) 3 ≤
        LinearMap.range V.mulVecLin ∧
      secondOrderKrylovSubspace (-(K₀ᴴ)⁻¹ * K₁ᴴ) (-(K₀ᴴ)⁻¹ * K₂ᴴ) ((K₀ᴴ)⁻¹ *ᵥ star f) 3 ≤
        LinearMap.range V.mulVecLin ∧
      aaaCaseCTransfer M C K q t f_val w C_visc F (Matrix.replicateRow (Fin 1) g₁) 0 0 =
        Matrix.of (fun _ _ ↦ (3 / 16 : ℂ)) ∧
      (∀ j < 3,
        iteratedDeriv j
          (aaaCaseCTransfer M C K q t f_val w C_visc F (Matrix.replicateRow (Fin 1) g₁) 0) 0 =
        iteratedDeriv j
          (structuredRedTransfer (fun _ ↦ Matrix.replicateRow (Fin 1) g₁)
            (aaaCaseCDynStiff M C K q t f_val w C_visc 0) F V V) 0) ∧
      aaaCaseCTransfer M C K q t f_val w C_visc F (Matrix.replicateRow (Fin 1) f) 0 0 =
        Matrix.of (fun _ _ ↦ (3 / 8 : ℂ)) ∧
      (∀ d ≤ 5,
        iteratedDeriv d
          (aaaCaseCTransfer M C K q t f_val w C_visc F (Matrix.replicateRow (Fin 1) f) 0) 0 =
        iteratedDeriv d
          (structuredRedTransfer (fun _ ↦ Matrix.replicateRow (Fin 1) f)
            (aaaCaseCDynStiff M C K q t f_val w C_visc 0) F V V) 0) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let C : Matrix (Fin 2) (Fin 2) ℂ := 1
  let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 3 else -1
  let t₀ : Fin 2 → ℂ := ![2, 4]
  let f₀ : Fin 2 → ℂ := ![1, 3]
  let w₀ : Fin 2 → ℂ := ![1, 1]
  let C_v : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let f : Fin 2 → ℂ := ![1, 1]
  let g₁ : Fin 2 → ℂ := ![1, 0]
  let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let K₀ := aaaCaseCCoeff0 M C K (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀) (fun _ ↦ w₀) C_v 0
  let K₁ := aaaCaseCCoeff1 M C (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀) (fun _ ↦ w₀) C_v 0
  let K₂ := aaaCaseCCoeff2 M (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀) (fun _ ↦ w₀) C_v 0
  let D₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Complex.barycentricPencilD t₀ w₀ + (0 : ℂ) • Complex.bidiagonalBarycentricPencilE 1
  let B_D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 / 3 else -(1 / 6))
      else (if j = 0 then 1 / 3 else 1 / 6)
  have hD_mul : D₀ * B_D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D₀, B_D, barycentricPencilD_fin2_apply, t₀, w₀, Matrix.mul_apply,
        Fin.sum_univ_two] <;>
      norm_num
  obtain ⟨_, hD_inv⟩ := isUnit_and_inv_of_mul_eq_one_fin_two hD_mul
  have hb0 : Complex.barycentricShiftedB t₀ w₀ 0 = ![2 / 3, 1 / 3] := by
    rw [Complex.barycentricShiftedB_def]
    change D₀⁻¹ *ᵥ Complex.barycentricPencilB 1 = _
    rw [hD_inv]
    ext i; fin_cases i <;>
      simp [B_D, Complex.barycentricPencilB_def, mulVec, dotProduct]
  let D_sh : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (1 / 6 : ℂ) else -(1 / 6)
  have hDtilde : Complex.barycentricShiftedD t₀ w₀ 0 = D_sh := by
    rw [Complex.barycentricShiftedD_def]
    change -D₀⁻¹ * Complex.bidiagonalBarycentricPencilE 1 = D_sh
    rw [hD_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B_D, D_sh, barycentricPencilE_fin2_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hcoeff0 : aaaScalarCoeff t₀ f₀ w₀ 0 0 = 5 / 3 := by
    rw [aaaScalarCoeff_zero, hb0, dotProduct, Fin.sum_univ_two]
    simp only [Complex.barycentricPencilA_apply]
    norm_num [f₀, w₀]
  have hcoeff3 : aaaScalarCoeff t₀ f₀ w₀ 0 3 = -(1 / 81) := by
    rw [aaaScalarCoeff_def, hb0, hDtilde]
    have hp3 : D_sh ^ 3 *ᵥ (![2 / 3, 1 / 3] : Fin 2 → ℂ) = ![1 / 162, -(1 / 162)] := by
      rw [pow_succ, pow_succ, pow_one, ← mulVec_mulVec, ← mulVec_mulVec]
      ext i; fin_cases i <;> simp [D_sh, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [hp3, dotProduct, Fin.sum_univ_two]
    simp only [Complex.barycentricPencilA_apply]
    norm_num [f₀, w₀]
  have hK3_ne : aaaCaseCCoeff M C K (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀)
      (fun _ ↦ w₀) C_v 0 3 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    simp only [aaaCaseCCoeff_add_three, Fin.sum_univ_one, hcoeff3, C_v, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, Matrix.zero_apply] at h00
    norm_num at h00
  have hK₀_eq : K₀ = Matrix.of fun i j ↦ if i = j then (14 / 3 : ℂ) else 2 / 3 := by
    dsimp only [K₀]
    rw [aaaCaseCCoeff0_def, Fin.sum_univ_one, hcoeff0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, C_v] <;> norm_num
  let B_K : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (7 / 32 : ℂ) else -(1 / 32)
  have hK₀_mul : K₀ * B_K = 1 := by
    rw [hK₀_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B_K, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hK₀_unit, hK₀_inv⟩ := isUnit_and_inv_of_mul_eq_one_fin_two hK₀_mul
  have hred₀_eq : Vᴴ * K₀ * V = Matrix.of fun _ _ : Fin 1 ↦ (32 / 3 : ℂ) := by
    rw [hK₀_eq]; ext i j; fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]; norm_num
  have hred₀_unit : IsUnit (Vᴴ * K₀ * V) := by
    rw [hred₀_eq, isUnit_iff_isUnit_det]; norm_num
  have hK₀inv_sym : K₀⁻¹ 0 0 = K₀⁻¹ 1 1 ∧ K₀⁻¹ 0 1 = K₀⁻¹ 1 0 := by rw [hK₀_inv]; simp [B_K]
  have hK₁_sym : K₁ 0 0 = K₁ 1 1 ∧ K₁ 0 1 = K₁ 1 0 := by
    dsimp only [K₁]
    rw [aaaCaseCCoeff1_def, Fin.sum_univ_one]
    simp [C, C_v]
  have hK₂_sym : K₂ 0 0 = K₂ 1 1 ∧ K₂ 0 1 = K₂ 1 0 := by
    dsimp only [K₂]
    rw [aaaCaseCCoeff2_def, Fin.sum_univ_one]
    simp [M, C_v]
  have hR3 : secondOrderKrylovSubspace (-K₀⁻¹ * K₁) (-K₀⁻¹ * K₂) (K₀⁻¹ *ᵥ f) 3 ≤
      LinearMap.range V.mulVecLin :=
    bisym_krylov_subspace_le_ones hK₀inv_sym hK₁_sym hK₂_sym rfl 3
  have hK₀H_sym : (K₀ᴴ)⁻¹ 0 0 = (K₀ᴴ)⁻¹ 1 1 ∧ (K₀ᴴ)⁻¹ 0 1 = (K₀ᴴ)⁻¹ 1 0 := by
    rw [← Matrix.conjTranspose_nonsing_inv, hK₀_inv]; simp [B_K]
  have hK₁H_sym : K₁ᴴ 0 0 = K₁ᴴ 1 1 ∧ K₁ᴴ 0 1 = K₁ᴴ 1 0 := by
    simp [conjTranspose_apply, hK₁_sym.1, hK₁_sym.2]
  have hK₂H_sym : K₂ᴴ 0 0 = K₂ᴴ 1 1 ∧ K₂ᴴ 0 1 = K₂ᴴ 1 0 := by
    simp [conjTranspose_apply, hK₂_sym.1, hK₂_sym.2]
  have hL3 : secondOrderKrylovSubspace (-(K₀ᴴ)⁻¹ * K₁ᴴ) (-(K₀ᴴ)⁻¹ * K₂ᴴ)
      ((K₀ᴴ)⁻¹ *ᵥ star f) 3 ≤ LinearMap.range V.mulVecLin :=
    bisym_krylov_subspace_le_ones hK₀H_sym hK₁H_sym hK₂H_sym (by simp [f]) 3
  have hH1_val : aaaCaseCTransfer M C K (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀)
      (fun _ ↦ w₀) C_v (fun _ ↦ Matrix.replicateCol (Fin 1) f)
      (Matrix.replicateRow (Fin 1) g₁) 0 0 = Matrix.of fun _ _ ↦ (3 / 16 : ℂ) := by
    rw [aaaCaseCTransfer_eq_structuredTransfer, structuredTransfer_def, aaaCaseCDynStiff_self]
    change Matrix.replicateRow (Fin 1) g₁ * K₀⁻¹ * Matrix.replicateCol (Fin 1) f = _
    rw [hK₀_inv]
    ext i j; fin_cases i; fin_cases j
    simp [g₁, B_K, f, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hH2_val : aaaCaseCTransfer M C K (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀)
      (fun _ ↦ w₀) C_v (fun _ ↦ Matrix.replicateCol (Fin 1) f)
      (Matrix.replicateRow (Fin 1) f) 0 0 = Matrix.of fun _ _ ↦ (3 / 8 : ℂ) := by
    rw [aaaCaseCTransfer_eq_structuredTransfer, structuredTransfer_def, aaaCaseCDynStiff_self]
    change Matrix.replicateRow (Fin 1) f * K₀⁻¹ * Matrix.replicateCol (Fin 1) f = _
    rw [hK₀_inv]
    ext i j; fin_cases i; fin_cases j
    simp [B_K, f, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  exact ⟨hK3_ne, hK₀_unit, hred₀_unit, hR3, hL3, hH1_val,
    (aaaCaseCTransfer_soa_moment_match M C K (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀)
      (fun _ ↦ w₀) C_v f g₁ V V hK₀_unit hred₀_unit).1 3 (by omega) le_rfl hR3,
    hH2_val,
    (aaaCaseCTransfer_soa_moment_match M C K (fun _ : Fin 1 ↦ 1) (fun _ ↦ t₀) (fun _ ↦ f₀)
      (fun _ ↦ w₀) C_v f f V V hK₀_unit hred₀_unit).2 3 3 le_rfl le_rfl hR3 hL3⟩

end Witness

end Papers.arxiv_2201_06518
