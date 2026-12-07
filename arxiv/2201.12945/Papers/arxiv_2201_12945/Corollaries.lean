/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Lu, Manuel Pinto, Y-H Xia, "Higher
   regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture on its
   sharpness", arXiv:2201.12945, https://arxiv.org/abs/2201.12945. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12945.Regularity

/-!
# Autonomous Hartman–Grobman and Nonuniform Exponential Dichotomy Corollaries

Autonomous hyperbolic linearization with inverse Hölder regularity (Corollary 2.13)
and nonuniform exponential dichotomy linearization and inverse Hölder regularity
(Corollary 2.14) for Weijie Lu, Manuel Pinto, and Y-H Xia, *"Higher regularity of
homeomorphisms in the Hartman-Grobman theorem and a conjecture on its sharpness"*
(`arXiv:2201.12945v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2201_12945.exists_uniformExpDichotomy_of_isSpectrallyHyperbolic`: spectral
  hyperbolicity implies uniform exponential dichotomy on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2201_12945.corollary_global_hg`,
  `Papers.arxiv_2201_12945.corollary_global_hg_of_isSpectrallyHyperbolic`: autonomous hyperbolic
  linearization and inverse Hölder regularity (Corollary 2.13).
* `Papers.arxiv_2201_12945.integral_exp_nonuniform_mul_damped_eq_expKernelOp`,
  `Papers.arxiv_2201_12945.corollary_nonuniform_dichotomy`: nonuniform exponential dichotomy
  convolution cancellation, global/local topological conjugacy, and inverse Hölder regularity
  (Corollary 2.14).

## Source correspondence

* Source: `main.tex` (`arXiv:2201.12945v1`).
* Corollary 2.13: `corollary_global_hg`, `corollary_global_hg_of_isSpectrallyHyperbolic`.
* Corollary 2.14: `integral_exp_nonuniform_mul_damped_eq_expKernelOp`,
  `corollary_nonuniform_dichotomy`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2201_12945

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Op (n : ℕ) := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

section AutonomousHartmanGrobman

open PaperLib

/-- Every spectrally hyperbolic real matrix induces a uniform exponential dichotomy on
`EuclideanSpace ℝ (Fin n)`. -/
theorem exists_uniformExpDichotomy_of_isSpectrallyHyperbolic {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSpectrallyHyperbolic) :
    ∃ (P₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (K α : ℝ),
      0 < K ∧ 0 < α ∧ ODE.HasUniformExpDichotomy (fun _ : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A)
        (fun _ : ℝ ↦ P₀) K α := by
  obtain ⟨P₀, hP₀, hAP₀, K₀, α₀, hK₀, hα₀, hf, hb⟩ :=
    ((Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff A).2 hA).exists_dichotomy
  exact ⟨P₀, (K₀ : ℝ), (α₀ : ℝ), NNReal.coe_pos.2 hK₀, NNReal.coe_pos.2 hα₀,
    ODE.hasUniformExpDichotomy_const_of_pointwise_bounds
      (NNReal.coe_pos.2 hK₀) (NNReal.coe_pos.2 hα₀) hP₀ hAP₀ hf hb⟩

private lemma isGlobalPerturbation_const {n : ℕ} {A_op P₀ : Op n} {f : Vec n → Vec n}
    {r μ K α : ℝ} (hD : ODE.HasUniformExpDichotomy (fun _ ↦ A_op) (fun _ ↦ P₀) K α)
    (hf_cont : Continuous f) (hr₀ : 0 ≤ r) (hμ₀ : 0 ≤ μ)
    (hf_lip : ∀ x y : Vec n, ‖f x - f y‖ ≤ r * ‖x - y‖) (hf_bdd : ∀ x : Vec n, ‖f x‖ ≤ μ)
    (h2rK : 2 * r * K < α) : IsGlobalPerturbation (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f)
      (fun _ ↦ r) (fun _ ↦ μ) K α (2 * r / α) (2 * μ / α) :=
  ⟨continuous_const, hD, hf_cont.comp continuous_snd, locallyIntegrable_const r,
    fun _ ↦ hr₀, fun _ ↦ hμ₀, fun _ x y ↦ hf_lip x y, fun _ x ↦ hf_bdd x,
    fun s ↦ ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hD.alpha_pos
      (locallyIntegrable_const μ) (Eventually.of_forall fun _ ↦ hμ₀)
      (fun τ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf; exact le_rfl) s,
    fun s ↦ by rw [ODE.expKernelOp_const hD.alpha_pos],
    fun s ↦ by rw [ODE.expKernelOp_const hD.alpha_pos],
    (div_lt_iff₀ hD.alpha_pos).mpr (by linarith [(lt_mul_inv_iff₀ hD.K_pos).mpr h2rK])⟩

private lemma solX_const_shift {n : ℕ} {A_op : Op n} {f : Vec n → Vec n} {r : ℝ}
    (hf_cont : Continuous f) (hr₀ : 0 ≤ r) (hf_lip : ∀ x y : Vec n, ‖f x - f y‖ ≤ r * ‖x - y‖)
    (s t : ℝ) (x : Vec n) : solX (fun _ ↦ A_op) (fun _ ↦ f) (fun _ ↦ r) (s + t) t x =
      solX (fun _ ↦ A_op) (fun _ ↦ f) (fun _ ↦ r) s 0 x := by
  have hf_unc : Continuous (Function.uncurry (fun (_ : ℝ) (y : Vec n) ↦ f y)) :=
    hf_cont.comp continuous_snd
  rw [solX_def]; exact ODE.eq_nonautSemilinearSol_of_hasDerivAt continuous_const hf_unc
    (locallyIntegrable_const r) (fun _ ↦ hr₀) (fun _ ↦ hf_lip) (t₀ := 0) (x₀ := x)
    (x := fun u ↦ solX (fun _ ↦ A_op) (fun _ ↦ f) (fun _ ↦ r) (u + t) t x)
    (by rw [zero_add, solX_def]; exact ODE.nonautSemilinearSol_init _ _ _ t x) (fun u ↦ by
      have hd := (ODE.hasDerivAt_nonautSemilinearSol (A := fun _ ↦ A_op) continuous_const hf_unc
        (locallyIntegrable_const r) (fun _ ↦ hr₀) (fun _ ↦ hf_lip) t x (u + t)).scomp u
        ((hasDerivAt_id u).add_const t)
      simpa only [solX_def, Function.comp_def, id_eq, one_smul] using hd) s

private lemma integral_add_right_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ) : (∫ u : ℝ, g (u + t)) = ∫ s : ℝ, g s :=
  (measurePreserving_add_right volume t).integral_comp
    (Homeomorph.addRight t).measurableEmbedding g

private lemma conjH_const_time_independent {n : ℕ} {A_op P₀ : Op n} {f : Vec n → Vec n} {r : ℝ}
    (hf_cont : Continuous f) (hr₀ : 0 ≤ r) (hf_lip : ∀ x y : Vec n, ‖f x - f y‖ ≤ r * ‖x - y‖)
    (t : ℝ) (x : Vec n) : conjH (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) (fun _ ↦ r) t x =
      conjH (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) (fun _ ↦ r) 0 x := by
  rw [conjH_def, conjH_def, dispH_def, dispH_def, ODE.nonautGreenOp_def, ODE.nonautGreenOp_def]
  congr 2; let g : ℝ → Vec n := fun s ↦ ODE.nonautGreenKernel (fun _ ↦ A_op) (fun _ ↦ P₀) t s
    (f (solX (fun _ ↦ A_op) (fun _ ↦ f) (fun _ ↦ r) s t x))
  have hshift : (∫ s : ℝ, g s) = ∫ u : ℝ, g (u + t) := (integral_add_right_self g t).symm
  refine hshift.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_))
  have hker : ODE.nonautGreenKernel (fun _ ↦ A_op) (fun _ ↦ P₀) t (u + t) =
      ODE.nonautGreenKernel (fun _ ↦ A_op) (fun _ ↦ P₀) 0 u := by
    rw [ODE.nonautGreenKernel_def, ODE.nonautGreenKernel_def,
      TauCeti.linearPropagator_const, TauCeti.linearPropagator_const]
    simp only [show u + t ≤ t ↔ u ≤ 0 by constructor <;> intro h <;> linarith,
      show t - (u + t) = 0 - u by ring]
  dsimp only [g]; rw [hker, solX_const_shift hf_cont hr₀ hf_lip u t x]

private lemma conjG_const_time_independent {n : ℕ} {A_op P₀ : Op n} {f : Vec n → Vec n}
    {r μ K α : ℝ} (hD : ODE.HasUniformExpDichotomy (fun _ ↦ A_op) (fun _ ↦ P₀) K α)
    (hf_cont : Continuous f) (hr₀ : 0 ≤ r) (hμ₀ : 0 ≤ μ)
    (hf_lip : ∀ x y : Vec n, ‖f x - f y‖ ≤ r * ‖x - y‖) (hf_bdd : ∀ x : Vec n, ‖f x‖ ≤ μ)
    (h2rK : 2 * r * K < α) (t : ℝ) (y : Vec n) :
    conjG (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) t y =
      conjG (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) 0 y := by
  have hP := (isGlobalPerturbation_const hD hf_cont hr₀ hμ₀ hf_lip hf_bdd h2rK).toNonuniform
    (fun s ↦ ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hD.alpha_pos
      (locallyIntegrable_const r) (Eventually.of_forall fun _ ↦ hr₀)
      (fun τ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf; exact le_rfl) s)
  have hfp_t := isGreenFixedPoint_dispG hP t y
  let Z_shift : ℝ → Vec n := fun u ↦ dispG (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) (u + t) t y
  have hfp_shift : IsGreenFixedPoint (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) 0 y Z_shift := by
    refine ⟨hfp_t.1.comp (continuous_id.add continuous_const),
      ⟨hfp_t.2.1.choose, fun u ↦ hfp_t.2.1.choose_spec (u + t)⟩, fun s ↦ ?_⟩
    have hfp_eq : dispG (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) (s + t) t y =
        ODE.nonautGreenOp (fun _ ↦ A_op) (fun _ ↦ P₀) (fun u ↦ f (solY (fun _ ↦ A_op) u t y +
          dispG (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) u t y)) (s + t) := hfp_t.2.2 (s + t)
    dsimp only [Z_shift]; rw [hfp_eq, ODE.nonautGreenOp_def, ODE.nonautGreenOp_def]
    let g : ℝ → Vec n := fun u ↦ ODE.nonautGreenKernel (fun _ ↦ A_op) (fun _ ↦ P₀) (s + t) u
      (f (solY (fun _ ↦ A_op) u t y + dispG (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) u t y))
    have hshift : (∫ u : ℝ, g u) = ∫ v : ℝ, g (v + t) := (integral_add_right_self g t).symm
    refine hshift.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_))
    have hker : ODE.nonautGreenKernel (fun _ ↦ A_op) (fun _ ↦ P₀) (s + t) (u + t) =
        ODE.nonautGreenKernel (fun _ ↦ A_op) (fun _ ↦ P₀) s u := by
      rw [ODE.nonautGreenKernel_def, ODE.nonautGreenKernel_def,
        TauCeti.linearPropagator_const, TauCeti.linearPropagator_const]
      simp only [add_le_add_iff_right t, show (s + t) - (u + t) = s - u by ring]
    have hsol : solY (fun _ ↦ A_op) (u + t) t y = solY (fun _ ↦ A_op) u 0 y := by
      simp only [solY_def, TauCeti.linearPropagator_const, add_sub_cancel_right, sub_zero]
    dsimp only [g]; rw [hker, hsol]
  have heq0 :=
    congrFun (unique_isGreenFixedPoint hP 0 y hfp_shift (isGreenFixedPoint_dispG hP 0 y)) 0
  dsimp only [Z_shift] at heq0; rw [zero_add] at heq0; rw [conjG_def, conjG_def, heq0]

/-- **Autonomous global Hartman–Grobman linearization and inverse Hölder regularity**
(Corollary 2.13). -/
theorem corollary_global_hg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {P₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K α r μ : ℝ}
    (hD : ODE.HasUniformExpDichotomy (fun _ : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      (fun _ : ℝ ↦ P₀) K α) (hf_cont : Continuous f) (hr₀ : 0 ≤ r) (hμ₀ : 0 ≤ μ)
    (hf_lip : ∀ x x_bar : EuclideanSpace ℝ (Fin n), ‖f x - f x_bar‖ ≤ r * ‖x - x_bar‖)
    (hf_bdd : ∀ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ≤ μ) (h2rK : 2 * r * K < α) :
    let A_op := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    let H := conjH (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) (fun _ ↦ r) 0
    let G := conjG (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) 0
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      conjH (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) (fun _ ↦ r) t x = H x) ∧
    (∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      conjG (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) t y = G y) ∧
    ODE.IsAutonomousTopologicalConjugacy (fun x ↦ A_op x + f x) (fun y ↦ A_op y) H G ∧
    ∃ (q β : ℝ), 0 < q ∧ 0 < β ∧ β < 1 ∧ (∀ y y_bar : EuclideanSpace ℝ (Fin n),
        ‖y - y_bar‖ ≤ 1 → ‖G y - G y_bar‖ ≤ q * ‖y - y_bar‖ ^ β) ∧
      (∀ y y_bar : EuclideanSpace ℝ (Fin n),
        ‖G y - G y_bar‖ ≤ ‖y - y_bar‖ + q * ‖y - y_bar‖ ^ β) := by
  intro A_op H G
  have hH_indep := conjH_const_time_independent (A_op := A_op) (P₀ := P₀) hf_cont hr₀ hf_lip
  have hG_indep :=
    conjG_const_time_independent (A_op := A_op) (P₀ := P₀) hD hf_cont hr₀ hμ₀ hf_lip hf_bdd h2rK
  have htop := theorem_2_1_nonuniform
    ((isGlobalPerturbation_const hD hf_cont hr₀ hμ₀ hf_lip hf_bdd h2rK).toNonuniform fun s ↦
      ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hD.alpha_pos
        (locallyIntegrable_const r) (Eventually.of_forall fun _ ↦ hr₀)
        (fun τ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf; exact le_rfl) s)
  rw [show (fun s : ℝ ↦ r * Real.exp (-0 * |s|)) = fun _ ↦ r from funext fun _ ↦ by simp,
    show conjH (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) (fun _ ↦ r) = fun _ ↦ H from
      funext fun t ↦ funext fun x ↦ hH_indep t x,
    show conjG (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) = fun _ ↦ G from
      funext fun t ↦ funext fun y ↦ hG_indep t y, isTopConjugate_iff] at htop
  have hr_int : ∀ s : ℝ, Integrable (fun u : ℝ ↦ Real.exp (-α * |s - u|) * r) := fun s ↦
    ODE.integrable_exp_neg_mul_abs_mul_of_bdd_unit_integral hD.alpha_pos
      (locallyIntegrable_const r) (Eventually.of_forall fun _ ↦ hr₀)
      (fun τ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf; exact le_rfl) s
  obtain ⟨q, β, hq, hβ0, hβ1, h_loc, _, h_glob⟩ := theorem_2_2_inverse_holder
    (isGlobalPerturbation_const hD hf_cont hr₀ hμ₀ hf_lip hf_bdd h2rK)
    hr_int (fun _ ↦ le_rfl)
  refine ⟨hH_indep, hG_indep, ODE.isAutonomousTopologicalConjugacy_iff.mpr htop, q, β, hq, hβ0,
    hβ1, fun y y_bar hy ↦ by simpa only [← hG_indep 0] using h_loc 0 y y_bar hy,
    fun y y_bar ↦ by simpa only [← hG_indep 0] using h_glob 0 y y_bar⟩

/-- **Autonomous global Hartman–Grobman corollary directly from spectral hyperbolicity**
(`A.IsSpectrallyHyperbolic`, Corollary 2.13). -/
theorem corollary_global_hg_of_isSpectrallyHyperbolic {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSpectrallyHyperbolic) :
    ∃ (P₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (K α : ℝ),
      0 < K ∧ 0 < α ∧ ODE.HasUniformExpDichotomy (fun _ : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A)
        (fun _ : ℝ ↦ P₀) K α ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (r μ : ℝ), Continuous f → 0 ≤ r → 0 ≤ μ →
        (∀ x x_bar : EuclideanSpace ℝ (Fin n), ‖f x - f x_bar‖ ≤ r * ‖x - x_bar‖) →
        (∀ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ≤ μ) → 2 * r * K < α →
        let A_op := Matrix.toEuclideanCLM (𝕜 := ℝ) A
        let H := conjH (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) (fun _ ↦ r) 0
        let G := conjG (fun _ ↦ A_op) (fun _ ↦ P₀) (fun _ ↦ f) 0
        ODE.IsAutonomousTopologicalConjugacy (fun x ↦ A_op x + f x) (fun y ↦ A_op y) H G ∧
        ∃ (q β : ℝ), 0 < q ∧ 0 < β ∧ β < 1 ∧ (∀ y y_bar : EuclideanSpace ℝ (Fin n),
            ‖y - y_bar‖ ≤ 1 → ‖G y - G y_bar‖ ≤ q * ‖y - y_bar‖ ^ β) ∧
          (∀ y y_bar : EuclideanSpace ℝ (Fin n),
            ‖G y - G y_bar‖ ≤ ‖y - y_bar‖ + q * ‖y - y_bar‖ ^ β) := by
  obtain ⟨P₀, K, α, hK, hα, hD⟩ := exists_uniformExpDichotomy_of_isSpectrallyHyperbolic hA
  exact ⟨P₀, K, α, hK, hα, hD, fun f r μ hf_cont hr₀ hμ₀ hf_lip hf_bdd h2rK ↦
    let ⟨_, _, hconj, hhold⟩ := corollary_global_hg A hD hf_cont hr₀ hμ₀ hf_lip hf_bdd h2rK
    ⟨hconj, hhold⟩⟩

end AutonomousHartmanGrobman

section NonuniformDichotomyCorollaries

/-- **Exact nonuniform convolution cancellation identity** (Corollary 2.14):
`∫ s, Real.exp (-α * |t - s| + ε * |s|) * (b s * Real.exp (-ε * |s|)) = ODE.expKernelOp α b t`. -/
theorem integral_exp_nonuniform_mul_damped_eq_expKernelOp {α ε : ℝ} (b : ℝ → ℝ) (t : ℝ) :
    (∫ s : ℝ, Real.exp (-α * |t - s| + ε * |s|) * (b s * Real.exp (-ε * |s|))) =
      ODE.expKernelOp α b t := integral_damped_kernel_eq_expKernelOp b t

/-- **Nonuniform exponential dichotomy corollary** (Corollary 2.14): convolution
cancellation, global topological conjugacy, local topological conjugacy on
`Metric.closedBall 0 δ`, and inverse Hölder regularity under a nonuniform exponential dichotomy
`(K, α, ε)`. -/
theorem corollary_nonuniform_dichotomy {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r μ : ℝ → ℝ} {K α ε θ M_μ : ℝ}
    (hA : Continuous A) (hD : ODE.HasNonuniformExpDichotomy A P K α ε)
    (hf_cont : Continuous (Function.uncurry f)) (hr_loc : LocallyIntegrable r volume)
    (hr₀ : ∀ t : ℝ, 0 ≤ r t) (hμ₀ : ∀ t : ℝ, 0 ≤ μ t)
    (hf_lip : ∀ t : ℝ, ∀ x x_bar : EuclideanSpace ℝ (Fin n),
      ‖f t x - f t x_bar‖ ≤ (r t * Real.exp (-ε * |t|)) * ‖x - x_bar‖)
    (hf_bdd : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖f t x‖ ≤ μ t * Real.exp (-ε * |t|))
    (hμ_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s))
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    (hμ_op : ∀ t : ℝ, ODE.expKernelOp α μ t ≤ M_μ)
    (hr_op : ∀ t : ℝ, ODE.expKernelOp α r t ≤ θ) (hθ : θ < K⁻¹) :
    (∀ t : ℝ, (∫ s : ℝ, Real.exp (-α * |t - s| + ε * |s|) * (μ s * Real.exp (-ε * |s|))) =
      ODE.expKernelOp α μ t) ∧ (∀ t : ℝ, (∫ s : ℝ, Real.exp (-α * |t - s| + ε * |s|) *
      (r s * Real.exp (-ε * |s|))) = ODE.expKernelOp α r t) ∧ isTopConjugate
      (fun t x ↦ A t x + f t x) (fun t y ↦ A t y)
      (conjH A P f (fun s ↦ r s * Real.exp (-ε * |s|))) (conjG A P f) ∧
    (∀ {δ : ℝ}, 0 < δ → (∀ t : ℝ, f t 0 = 0) → 2 * θ < K⁻¹ →
      isLocalTopConjugate δ (fun t x ↦ A t x + f t x) (fun t y ↦ A t y)
        (conjH A P (ODE.radialBallExtend δ f) (fun s ↦ 2 * (r s * Real.exp (-ε * |s|))))
        (conjG A P (ODE.radialBallExtend δ f))) ∧
    (∀ {M : ℝ}, (∀ t : ℝ, ‖A t‖ ≤ M) → ∃ (q β : ℝ), 0 < q ∧ 0 < β ∧ β < 1 ∧
      (∀ (t : ℝ) (y y_bar : EuclideanSpace ℝ (Fin n)), ‖y - y_bar‖ ≤ 1 →
        ‖conjG A P f t y - conjG A P f t y_bar‖ ≤ q * ‖y - y_bar‖ ^ β) ∧
      (∀ (t : ℝ) (y y_bar : EuclideanSpace ℝ (Fin n)),
        ‖dispG A P f t t y - dispG A P f t t y_bar‖ ≤ q * ‖y - y_bar‖ ^ β) ∧
      (∀ (t : ℝ) (y y_bar : EuclideanSpace ℝ (Fin n)),
        ‖conjG A P f t y - conjG A P f t y_bar‖ ≤ ‖y - y_bar‖ + q * ‖y - y_bar‖ ^ β)) :=
  ⟨integral_exp_nonuniform_mul_damped_eq_expKernelOp μ,
    integral_exp_nonuniform_mul_damped_eq_expKernelOp r,
    theorem_2_1_nonuniform
      ((isNonuniformPerturbation_def A P f r μ K α ε θ M_μ).mpr
        ⟨hA, hD, hf_cont, hr_loc, hr₀, hμ₀, hf_lip, hf_bdd, hμ_int, hr_int, hμ_op, hr_op, hθ⟩),
    fun hδ hf₀ h2θ ↦ theorem_2_4_nonuniform hδ hA hD hf_cont.continuousOn hf₀ hr_loc hr₀
      (fun t x y _ _ ↦ (hf_lip t x y).trans (by
        have hnn : 0 ≤ r t * Real.exp (-ε * |t|) * ‖x - y‖ :=
          mul_nonneg (mul_nonneg (hr₀ t) (Real.exp_nonneg _)) (norm_nonneg _)
        linarith)) hr_int hr_op h2θ,
    theorem_2_2_nonuniform_inverse_holder
      ((isNonuniformPerturbation_def A P f r μ K α ε θ M_μ).mpr
        ⟨hA, hD, hf_cont, hr_loc, hr₀, hμ₀, hf_lip, hf_bdd, hμ_int, hr_int, hμ_op, hr_op, hθ⟩)⟩

end NonuniformDichotomyCorollaries

end Papers.arxiv_2201_12945
