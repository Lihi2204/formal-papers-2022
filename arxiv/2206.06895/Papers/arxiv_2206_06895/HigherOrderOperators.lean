module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Sarti, Mattia Galeotti, and
   Giovanna Citti, "The cortical V1 transform as a heterogeneous Poisson problem",
   arXiv:2206.06895 (v2), https://arxiv.org/abs/2206.06895. Original paper copyright (c) 2022-2023
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2206_06895.WeakSolutions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Weighted Horizontal Neumann Theory, Mixed-Order Sobolev Spaces, and Fourth-Order Flow

Full weighted horizontal Sobolev spaces $W^{1,2}_\Lambda(Q)$, Neumann boundary minimization,
heterogeneous mixed second- and fourth-order operators, biharmonic Poincaré inequalities, and
parabolic steepest-descent convergence under standard Lean axioms from Sections 4.2, 4.3, and 4.4
of Sarti, Galeotti, and Citti (`arXiv:2206.06895v2`).

## Main declarations

* `Papers.arxiv_2206_06895.WeightedHorizSobolev`, `Papers.arxiv_2206_06895.HasWeakHorizJet`,
  `Papers.arxiv_2206_06895.neumannHorizFunctional`,
  `Papers.arxiv_2206_06895.isMinOn_neumannHorizFunctional_iff`,
  `Papers.arxiv_2206_06895.integral_eq_zero_of_isMinOn_neumannHorizFunctional`.
* `Papers.arxiv_2206_06895.rawMixedOrderEnergy`,
  `Papers.arxiv_2206_06895.MixedOrderHorizSobolev0`,
  `Papers.arxiv_2206_06895.norm_lp2_le_planarLaplacian_of_subset_ball`,
  `Papers.arxiv_2206_06895.mixedOrder_parabolic_convergence`,
  `Papers.arxiv_2206_06895.mixedOrder_ball_intended_domain_witness`.

## Source correspondence

* Section 4.2 (`\label{J}`, lines 481--493): `Papers.arxiv_2206_06895.WeightedHorizSobolev`,
  `Papers.arxiv_2206_06895.IsWeakSolutionOnHorizSobolev`,
  `Papers.arxiv_2206_06895.isMinOn_neumannHorizFunctional_iff`,
  `Papers.arxiv_2206_06895.integral_eq_zero_of_isMinOn_neumannHorizFunctional`.
* Section 4.3 (`\label{general}`, lines 497--517):
  `Papers.arxiv_2206_06895.rawMixedOrderEnergy`,
  `Papers.arxiv_2206_06895.rawMixedOrderEnergy_zero_a3`,
  `Papers.arxiv_2206_06895.rawMixedOrderEnergy_biLaplacian`,
  `Papers.arxiv_2206_06895.MixedOrderHorizSobolev0`.
* Section 4.4 (lines 588--595):
  `Papers.arxiv_2206_06895.norm_lp2_le_planarLaplacian_of_subset_ball`,
  `Papers.arxiv_2206_06895.mixedOrder_parabolic_convergence_unit_laplacian`,
  `Papers.arxiv_2206_06895.mixedOrder_ball_intended_domain_witness`.

## Formalization Notes

* **Exponent in `\label{Fu}` vs. `\label{general}` and Section 4.4 (`arXiv:2206.06895v2`, line 510
  vs. lines 506, 515, 591)**: `\label{Fu}` writes $\int_Q a_3^2 (\Delta^2 u)^2\,dx$, whereas
  `\label{general}`, line 515, and line 591 use $\int_Q (\Delta u)^2\,dx$ so integration by parts
  yields $\Delta^2 u$ (`Papers.arxiv_2206_06895.integral_planarLaplacian_mul_planarLaplacian`,
  `Papers.arxiv_2206_06895.exists_testFunction_ball_laplacian_sq_ne_biLaplacian_sq`). -/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2206_06895

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "μQ" => fun Q : Opens (EuclideanSpace ℝ (Fin 2)) ↦
  volume.restrict (Q : Set (EuclideanSpace ℝ (Fin 2)))

/-! ### 1. Full Weighted Horizontal Space $W^{1,2}_\Lambda(Q)$ and Neumann Minimization -/
@[simp] theorem horizJetFun_const (a₁ a₂ θ : E2 → ℝ) (c : ℝ) :
    horizJetFun a₁ a₂ θ (fun _ ↦ c) = 0 := by
  ext x i; fin_cases i <;> simp [horizJetFun_def, varDirDeriv1_apply, varDirDeriv2_apply]
private lemma toLp_zero_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {f : α → E} (hf : f = 0) (hm : MemLp f 2 μ) : hm.toLp f = 0 := by
  ext1; filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero E 2 μ] with x hx h0; rw [hx, h0, hf]
private lemma horizJetFun_add (a₁ a₂ θ : E2 → ℝ) {u v : E2 → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) :
    horizJetFun a₁ a₂ θ (u + v) = horizJetFun a₁ a₂ θ u + horizJetFun a₁ a₂ θ v := by
  ext x i; fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, horizJetFun_apply_zero,
    horizJetFun_apply_one, Pi.add_apply, PiLp.add_apply, varDirDeriv1_apply, varDirDeriv2_apply,
    dirDeriv_def, fderiv_add (hu x) (hv x), add_apply, mul_add]
private lemma horizJetFun_smul (a₁ a₂ θ : E2 → ℝ) (c : ℝ) {u : E2 → ℝ} (hu : Differentiable ℝ u) :
    horizJetFun a₁ a₂ θ (c • u) = c • horizJetFun a₁ a₂ θ u := by
  ext x i; fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, horizJetFun_apply_zero,
    horizJetFun_apply_one, Pi.smul_apply, PiLp.smul_apply, varDirDeriv1_apply, varDirDeriv2_apply,
    dirDeriv_def, fderiv_const_smul (hu x), smul_apply, smul_eq_mul] <;> ring
/-- Submodule of $L^2(Q) \oplus_2 L^2(Q; \mathbb{R}^2)$ of value-jet pairs of $C^1$ functions. -/
def smoothHorizSobolevSubmodule (Q : Opens E2) (a₁ a₂ θ : E2 → ℝ) :
    Submodule ℝ (WithLp 2 (Lp ℝ 2 (μQ Q) × Lp E2 2 (μQ Q))) where
  carrier := {p | ∃ (u : E2 → ℝ) (_ : ContDiff ℝ 1 u) (huL : MemLp u 2 (μQ Q))
    (hjL : MemLp (horizJetFun a₁ a₂ θ u) 2 (μQ Q)),
      p = WithLp.toLp 2 (huL.toLp u, hjL.toLp (horizJetFun a₁ a₂ θ u))}
  zero_mem' := by
    have hu0 : MemLp (fun _ : E2 ↦ (0 : ℝ)) 2 (μQ Q) := MemLp.zero'
    have hj0 : MemLp (horizJetFun a₁ a₂ θ (fun _ ↦ 0)) 2 (μQ Q) :=
      (horizJetFun_const a₁ a₂ θ 0).symm ▸ MemLp.zero'
    refine ⟨fun _ ↦ 0, contDiff_const, hu0, hj0, ?_⟩; apply WithLp.ofLp_injective; ext1
    · exact (toLp_zero_eq rfl hu0).symm
    · exact (toLp_zero_eq (horizJetFun_const a₁ a₂ θ 0) hj0).symm
  add_mem' := by
    rintro _ _ ⟨u, hu, huL, hju, rfl⟩ ⟨v, hv, hvL, hjv, rfl⟩
    have h := horizJetFun_add a₁ a₂ θ (hu.differentiable one_ne_zero)
      (hv.differentiable one_ne_zero)
    have hjuv : MemLp (horizJetFun a₁ a₂ θ (u + v)) 2 (μQ Q) := by rw [h]; exact hju.add hjv
    refine ⟨u + v, hu.add hv, huL.add hvL, hjuv, ?_⟩; apply WithLp.ofLp_injective; ext1
    · exact (MemLp.toLp_add huL hvL).symm
    · change hju.toLp _ + hjv.toLp _ = hjuv.toLp _; rw [← MemLp.toLp_add hju hjv]
      exact MemLp.toLp_congr (hju.add hjv) hjuv (ae_of_all _ fun x ↦ congrFun h.symm x)
  smul_mem' := by
    rintro c _ ⟨u, hu, huL, hju, rfl⟩
    have h := horizJetFun_smul a₁ a₂ θ c (hu.differentiable one_ne_zero)
    have hjcu : MemLp (horizJetFun a₁ a₂ θ (c • u)) 2 (μQ Q) := by rw [h]; exact hju.const_smul c
    refine ⟨c • u, contDiff_const.smul hu, huL.const_smul c, hjcu, ?_⟩
    apply WithLp.ofLp_injective; ext1
    · exact (MemLp.toLp_const_smul c huL).symm
    · change c • hju.toLp _ = _; rw [← MemLp.toLp_const_smul c hju]
      exact MemLp.toLp_congr (hju.const_smul c) hjcu (ae_of_all _ fun x ↦ congrFun h.symm x)
/-- Full weighted horizontal Sobolev Hilbert space $W^{1,2}_\Lambda(Q)$. -/
abbrev WeightedHorizSobolev (Q : Opens E2) (a₁ a₂ θ : E2 → ℝ) :=
  ↥(smoothHorizSobolevSubmodule Q a₁ a₂ θ).topologicalClosure
/-- Weak horizontal gradient jet relation on $L^2(Q) \times L^2(Q; \mathbb{R}^2)$. -/
def HasWeakHorizJet (Q : Opens E2) (a₁ a₂ θ : E2 → ℝ) (u : Lp ℝ 2 (μQ Q)) (g : Lp E2 2 (μQ Q)) :
    Prop := WithLp.toLp 2 (u, g) ∈ (smoothHorizSobolevSubmodule Q a₁ a₂ θ).topologicalClosure
theorem hasWeakHorizJet_iff (Q : Opens E2) (a₁ a₂ θ : E2 → ℝ) (u : Lp ℝ 2 (μQ Q))
    (g : Lp E2 2 (μQ Q)) : HasWeakHorizJet Q a₁ a₂ θ u g ↔
      WithLp.toLp 2 (u, g) ∈ (smoothHorizSobolevSubmodule Q a₁ a₂ θ).topologicalClosure := Iff.rfl
/-- Embedding of a $C^1$ function with $L^2(Q)$ value and horizontal jet into $W^{1,2}_\Lambda$. -/
def ofC1HorizSobolev (Q : Opens E2) (a₁ a₂ θ : E2 → ℝ) {u : E2 → ℝ} (hu : ContDiff ℝ 1 u)
    (huL : MemLp u 2 (μQ Q)) (hjL : MemLp (horizJetFun a₁ a₂ θ u) 2 (μQ Q)) :
    WeightedHorizSobolev Q a₁ a₂ θ := ⟨WithLp.toLp 2 (huL.toLp u, hjL.toLp _), by
  apply Submodule.le_topologicalClosure; dsimp [smoothHorizSobolevSubmodule]
  exact ⟨u, hu, huL, hjL, rfl⟩⟩
section HorizSobolevEmbed
variable (Q : Opens E2) {a₁ a₂ θ : E2 → ℝ} (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp a₂ ∞ (μQ Q))
  (hθ : AEStronglyMeasurable θ (μQ Q))
include ha₁ ha₂ hθ in
/-- Canonical linear embedding of `𝓓(Q, ℝ)` into `WeightedHorizSobolev Q a₁ a₂ θ`. -/
def ofTestFunctionHorizSobolev : 𝓓(Q, ℝ) →ₗ[ℝ] WeightedHorizSobolev Q a₁ a₂ θ where
  toFun φ := ofC1HorizSobolev Q a₁ a₂ θ (φ.contDiff.of_le (by simp))
    (memLp_testFunction_two Q φ) (memLp_horizJetFun_testFunction Q ha₁ ha₂ hθ φ)
  map_add' φ ψ := Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
    (map_add (testFunctionLp2LinearMap Q) φ ψ) (map_add (horizJetLinearMap Q ha₁ ha₂ hθ) φ ψ)
  map_smul' c φ := Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
    (map_smul (testFunctionLp2LinearMap Q) c φ) (map_smul (horizJetLinearMap Q ha₁ ha₂ hθ) c φ)
@[simp] theorem fst_ofTestFunctionHorizSobolev (φ : 𝓓(Q, ℝ)) :
    (ofTestFunctionHorizSobolev Q ha₁ ha₂ hθ φ).1.fst = (memLp_testFunction_two Q φ).toLp φ := rfl
@[simp] theorem snd_ofTestFunctionHorizSobolev (φ : 𝓓(Q, ℝ)) :
    (ofTestFunctionHorizSobolev Q ha₁ ha₂ hθ φ).1.snd = horizJetLinearMap Q ha₁ ha₂ hθ φ := rfl
/-- Zero-boundary subspace embedding `WeightedHorizSobolev0 →L[ℝ] WeightedHorizSobolev`. -/
def horizSobolev0ToHorizSobolev {C_P : ℝ} (hP : ∀ φ : 𝓓(Q, ℝ),
    ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
      C_P * ‖ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ‖) :
    WeightedHorizSobolev0 Q ha₁ ha₂ hθ →L[ℝ] WeightedHorizSobolev Q a₁ a₂ θ :=
  let pairL := (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 (μQ Q))
    (Lp E2 2 (μQ Q))).symm.toContinuousLinearMap ∘L
    ((horizValueL Q ha₁ ha₂ hθ hP).prod (Submodule.subtypeL _))
  pairL.codRestrict (smoothHorizSobolevSubmodule Q a₁ a₂ θ).topologicalClosure fun u ↦
    (denseRange_ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ).induction_on u
      ((smoothHorizSobolevSubmodule Q a₁ a₂ θ).isClosed_topologicalClosure.preimage
        pairL.continuous) fun φ ↦ by
      change WithLp.toLp 2 (horizValueL Q ha₁ ha₂ hθ hP
        (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ), horizJetLinearMap Q ha₁ ha₂ hθ φ) ∈ _
      rw [horizValueL_ofTestFunction]; exact (ofTestFunctionHorizSobolev Q ha₁ ha₂ hθ φ).2
/-- Injectivity and test-function compatibility of `horizSobolev0ToHorizSobolev`. -/
theorem horizSobolev0ToHorizSobolev_injective_and_comp {C_P : ℝ} (hP : ∀ φ : 𝓓(Q, ℝ),
    ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
      C_P * ‖ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ‖) :
    Function.Injective (horizSobolev0ToHorizSobolev Q ha₁ ha₂ hθ hP) ∧ ∀ φ : 𝓓(Q, ℝ),
      horizSobolev0ToHorizSobolev Q ha₁ ha₂ hθ hP (ofTestFunctionHorizSobolev0 Q ha₁ ha₂ hθ φ) =
        ofTestFunctionHorizSobolev Q ha₁ ha₂ hθ φ :=
  ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun w : WeightedHorizSobolev Q a₁ a₂ θ ↦ w.1.snd) h),
    fun φ ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
      (horizValueL_ofTestFunction Q ha₁ ha₂ hθ hP φ) rfl⟩
/-- Weak solution predicate on `WeightedHorizSobolev` against compactly supported test functions. -/
def IsWeakSolutionOnHorizSobolev (f : Lp ℝ 2 (μQ Q)) (u : WeightedHorizSobolev Q a₁ a₂ θ) : Prop :=
  ∀ φ : 𝓓(Q, ℝ), ⟪u.1.snd, horizJetLinearMap Q ha₁ ha₂ hθ φ⟫_ℝ = -∫ x in (Q : Set E2), f x * φ x
@[simp] theorem isWeakSolutionOnHorizSobolev_iff (f : Lp ℝ 2 (μQ Q))
    (u : WeightedHorizSobolev Q a₁ a₂ θ) : IsWeakSolutionOnHorizSobolev Q ha₁ ha₂ hθ f u ↔ ∀ φ,
      ⟪u.1.snd, horizJetLinearMap Q ha₁ ha₂ hθ φ⟫_ℝ = -∫ x in (Q : Set E2), f x * φ x := Iff.rfl
/-- Equivalence between `IsWeakSolutionOnHorizSobolev` and `IsSecondOrderWeakSolution` on $C^1$. -/
theorem isWeakSolutionOnHorizSobolev_ofC1_iff (f : Lp ℝ 2 (μQ Q)) {u : E2 → ℝ} (hu : ContDiff ℝ 1 u)
    (huL : MemLp u 2 (μQ Q)) (hjL : MemLp (horizJetFun a₁ a₂ θ u) 2 (μQ Q)) :
    IsWeakSolutionOnHorizSobolev Q ha₁ ha₂ hθ f (ofC1HorizSobolev Q a₁ a₂ θ hu huL hjL) ↔
      IsSecondOrderWeakSolution Q a₁ a₂ θ f u := forall_congr' fun φ ↦ by
  rw [show ⟪(ofC1HorizSobolev Q a₁ a₂ θ hu huL hjL).1.snd, horizJetLinearMap Q ha₁ ha₂ hθ φ⟫_ℝ =
      ∫ x in (Q : Set E2), (a₁ x ^ 2 * varDirDeriv1 θ u x * varDirDeriv1 θ φ x +
        a₂ x ^ 2 * varDirDeriv2 θ u x * varDirDeriv2 θ φ x) by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hjL.coeFn_toLp, horizJetLinearMap_apply_ae Q ha₁ ha₂ hθ φ] with x hu_ae hφ_ae
    change ⟪(hjL.toLp _) x, horizJetLinearMap Q ha₁ ha₂ hθ φ x⟫_ℝ = _
    rw [hu_ae, hφ_ae, inner_horizJetFun]]
end HorizSobolevEmbed
/-- Constant function `c` on finite-measure `Q` belongs to `WeightedHorizSobolev` with zero jet. -/
def constHorizSobolev (Q : Opens E2) (a₁ a₂ θ : E2 → ℝ) (hQ : volume (Q : Set E2) < ⊤) (c : ℝ) :
    WeightedHorizSobolev Q a₁ a₂ θ :=
  have : IsFiniteMeasure (μQ Q) := ⟨by simpa [Measure.restrict_apply_univ] using hQ⟩
  ofC1HorizSobolev Q a₁ a₂ θ contDiff_const (memLp_const c)
    ((horizJetFun_const a₁ a₂ θ c).symm ▸ MemLp.zero')
@[simp] theorem snd_constHorizSobolev (Q : Opens E2) (a₁ a₂ θ : E2 → ℝ)
    (hQ : volume (Q : Set E2) < ⊤) (c : ℝ) : (constHorizSobolev Q a₁ a₂ θ hQ c).1.snd = 0 := by
  dsimp [constHorizSobolev, ofC1HorizSobolev]; exact toLp_zero_eq (horizJetFun_const a₁ a₂ θ c) _
private lemma inner_lp2_constHorizSobolev_one {Q : Opens E2} {a₁ a₂ θ : E2 → ℝ}
    (hQ : volume (Q : Set E2) < ⊤) (f : Lp ℝ 2 (μQ Q)) :
    ⟪f, (constHorizSobolev Q a₁ a₂ θ hQ 1).1.fst⟫_ℝ = ∫ x in (Q : Set E2), f x := by
  have : IsFiniteMeasure (μQ Q) := ⟨by simpa [Measure.restrict_apply_univ] using hQ⟩
  have hm1 : MemLp (fun _ : E2 ↦ (1 : ℝ)) 2 (μQ Q) := memLp_const 1
  have hfst : (constHorizSobolev Q a₁ a₂ θ hQ 1).1.fst = hm1.toLp (fun _ ↦ 1) := rfl
  rw [L2.inner_def, hfst]; refine integral_congr_ae (hm1.coeFn_toLp.mono fun x hx ↦ ?_)
  change RCLike.re (inner ℝ (f x) (hm1.toLp (fun _ ↦ 1) x)) = f x; rw [hx]; simp
/-- Neumann variational functional $\frac{1}{2}\|u_{\mathrm{jet}}\|^2 - \langle f, u\rangle$. -/
def neumannHorizFunctional (Q : Opens E2) (a₁ a₂ θ : E2 → ℝ) (f : Lp ℝ 2 (μQ Q))
    (u : WeightedHorizSobolev Q a₁ a₂ θ) : ℝ := (1 / 2 : ℝ) * ‖u.1.snd‖ ^ 2 - ⟪f, u.1.fst⟫_ℝ
private lemma neumannHorizFunctional_add_smul_sub {Q : Opens E2} {a₁ a₂ θ : E2 → ℝ}
    (f : Lp ℝ 2 (μQ Q)) (u v : WeightedHorizSobolev Q a₁ a₂ θ) (t : ℝ) :
    neumannHorizFunctional Q a₁ a₂ θ f (u + t • v) - neumannHorizFunctional Q a₁ a₂ θ f u =
      t * (⟪u.1.snd, v.1.snd⟫_ℝ - ⟪f, v.1.fst⟫_ℝ) + (1 / 2 : ℝ) * t ^ 2 * ‖v.1.snd‖ ^ 2 := by
  set gu : Lp E2 2 (μQ Q) := u.1.snd; set gv : Lp E2 2 (μQ Q) := v.1.snd
  set xu : Lp ℝ 2 (μQ Q) := u.1.fst; set xv : Lp ℝ 2 (μQ Q) := v.1.fst
  change ((1 / 2 : ℝ) * ‖gu + t • gv‖ ^ 2 - ⟪f, xu + t • xv⟫_ℝ) - ((1 / 2 : ℝ) * ‖gu‖ ^ 2 -
    ⟪f, xu⟫_ℝ) = _
  rw [inner_add_right, real_inner_smul_right, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]; ring
/-- **Euler--Lagrange characterization of Neumann minimizers** on `WeightedHorizSobolev`. -/
theorem isMinOn_neumannHorizFunctional_iff {Q : Opens E2} {a₁ a₂ θ : E2 → ℝ} (f : Lp ℝ 2 (μQ Q))
    (u : WeightedHorizSobolev Q a₁ a₂ θ) : IsMinOn (neumannHorizFunctional Q a₁ a₂ θ f) Set.univ u ↔
      ∀ v : WeightedHorizSobolev Q a₁ a₂ θ, ⟪u.1.snd, v.1.snd⟫_ℝ = ⟪f, v.1.fst⟫_ℝ := by
  refine ⟨fun hmin v ↦ ?_, fun hel w _ ↦ ?_⟩
  · set δ : ℝ := ⟪u.1.snd, v.1.snd⟫_ℝ - ⟪f, v.1.fst⟫_ℝ; set D : ℝ := ‖v.1.snd‖ ^ 2 + 1
    have hD : 0 < D := by positivity
    have hle := sub_nonneg.mpr (hmin (mem_univ (u + (-δ / D) • v)))
    rw [neumannHorizFunctional_add_smul_sub] at hle; have hmul := mul_nonneg hle (sq_nonneg D)
    rw [show ((-δ / D) * δ + (1 / 2 : ℝ) * (-δ / D) ^ 2 * ‖v.1.snd‖ ^ 2) * D ^ 2 =
        -(δ ^ 2 * ((1 / 2 : ℝ) * ‖v.1.snd‖ ^ 2 + 1)) by
      have hDne : D ≠ 0 := hD.ne'; field_simp [hDne]; dsimp [D]; ring] at hmul
    exact sub_eq_zero.mp (by nlinarith [sq_nonneg ‖v.1.snd‖, sq_nonneg δ])
  · change neumannHorizFunctional Q a₁ a₂ θ f u ≤ neumannHorizFunctional Q a₁ a₂ θ f w
    have hdiff := neumannHorizFunctional_add_smul_sub f u (w - u) 1
    rw [one_smul, add_sub_cancel, hel (w - u), sub_self, mul_zero, zero_add, one_pow, mul_one]
      at hdiff; linarith [sq_nonneg ‖(w - u).1.snd‖]
/-- Every Neumann minimizer solves the interior weak PDE with variational sign `-f`. -/
theorem isWeakSolutionOnHorizSobolev_neg_of_isMinOn_neumannHorizFunctional {Q : Opens E2}
    {a₁ a₂ θ : E2 → ℝ} (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp a₂ ∞ (μQ Q))
    (hθ : AEStronglyMeasurable θ (μQ Q)) {f : Lp ℝ 2 (μQ Q)} {u : WeightedHorizSobolev Q a₁ a₂ θ}
    (hmin : IsMinOn (neumannHorizFunctional Q a₁ a₂ θ f) Set.univ u) :
    IsWeakSolutionOnHorizSobolev Q ha₁ ha₂ hθ (-f) u := fun φ ↦ by
  have hel := (isMinOn_neumannHorizFunctional_iff f u).mp hmin
    (ofTestFunctionHorizSobolev Q ha₁ ha₂ hθ φ)
  rw [snd_ofTestFunctionHorizSobolev, fst_ofTestFunctionHorizSobolev,
    inner_lp2_testFunctionToLp2] at hel
  rw [← inner_lp2_testFunctionToLp2, inner_neg_left, inner_lp2_testFunctionToLp2, neg_neg, hel]
/-- Any $C^1$ Neumann minimizer satisfies `IsSecondOrderWeakSolution Q a₁ a₂ θ (-f) u`. -/
theorem isSecondOrderWeakSolution_neg_of_isMinOn_neumannHorizFunctional {Q : Opens E2}
    {a₁ a₂ θ : E2 → ℝ} (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp a₂ ∞ (μQ Q))
    (hθ : AEStronglyMeasurable θ (μQ Q)) {f : Lp ℝ 2 (μQ Q)} {u : E2 → ℝ} (hu : ContDiff ℝ 1 u)
    (huL : MemLp u 2 (μQ Q)) (hjL : MemLp (horizJetFun a₁ a₂ θ u) 2 (μQ Q))
    (hmin : IsMinOn (neumannHorizFunctional Q a₁ a₂ θ f) Set.univ
      (ofC1HorizSobolev Q a₁ a₂ θ hu huL hjL)) :
    IsSecondOrderWeakSolution Q a₁ a₂ θ (-f : Lp ℝ 2 (μQ Q)) u :=
  (isWeakSolutionOnHorizSobolev_ofC1_iff Q ha₁ ha₂ hθ (-f) hu huL hjL).mp
    (isWeakSolutionOnHorizSobolev_neg_of_isMinOn_neumannHorizFunctional ha₁ ha₂ hθ hmin)
/-- **Neumann compatibility**: on finite-measure `Q`, any Neumann minimizer has $\int_Q f = 0$. -/
theorem integral_eq_zero_of_isMinOn_neumannHorizFunctional {Q : Opens E2} {a₁ a₂ θ : E2 → ℝ}
    (hQ : volume (Q : Set E2) < ⊤) {f : Lp ℝ 2 (μQ Q)} {u : WeightedHorizSobolev Q a₁ a₂ θ}
    (hmin : IsMinOn (neumannHorizFunctional Q a₁ a₂ θ f) Set.univ u) :
    ∫ x in (Q : Set E2), f x = 0 := by
  have hel := (isMinOn_neumannHorizFunctional_iff f u).mp hmin (constHorizSobolev Q a₁ a₂ θ hQ 1)
  rw [snd_constHorizSobolev, inner_zero_right, inner_lp2_constHorizSobolev_one] at hel
  exact hel.symm

/-! ### 2. Heterogeneous Higher-Order Operators and Mixed Sobolev Space -/
/-- Unnormalized mixed second- and fourth-order Dirichlet integral on $Q$. -/
def rawMixedOrderEnergy (Q : Set E2) (a₁ a₂ a₃ θ u : E2 → ℝ) : ℝ := ∫ x in Q,
  (a₁ x ^ 2 * varDirDeriv1 θ u x ^ 2 + a₂ x ^ 2 * varDirDeriv2 θ u x ^ 2 +
    a₃ x ^ 2 * planarLaplacian u x ^ 2)
/-- Normalized mixed second- and fourth-order Dirichlet energy $\frac{1}{2} F(u)$. -/
def mixedOrderEnergy (Q : Set E2) (a₁ a₂ a₃ θ u : E2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * rawMixedOrderEnergy Q a₁ a₂ a₃ θ u
/-- When `a₃ = 0`, `rawMixedOrderEnergy` reduces to `rawHorizDirichletEnergy`. -/
theorem rawMixedOrderEnergy_zero_a3 (Q : Set E2) (a₁ a₂ θ u : E2 → ℝ) :
    rawMixedOrderEnergy Q a₁ a₂ 0 θ u = rawHorizDirichletEnergy Q a₁ a₂ θ u := by
  simp [rawMixedOrderEnergy, rawHorizDirichletEnergy_def]
/-- When `a₁ = 0`, `a₂ = 0`, `a₃ = 1`, `rawMixedOrderEnergy` reduces to $\int_Q (\Delta u)^2$. -/
theorem rawMixedOrderEnergy_biLaplacian (Q : Set E2) (θ u : E2 → ℝ) :
    rawMixedOrderEnergy Q 0 0 1 θ u = ∫ x in Q, planarLaplacian u x ^ 2 := by
  simp [rawMixedOrderEnergy]
private lemma integrableOn_cont_mul_test {Q : Opens E2} {g : E2 → ℝ} (hg : Continuous g)
    (φ : 𝓓(Q, ℝ)) : IntegrableOn (fun x ↦ g x * φ x) (Q : Set E2) volume :=
  ((hg.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).integrableOn
private lemma integrableOn_sq_test {Q : Opens E2} (φ : 𝓓(Q, ℝ)) :
    IntegrableOn (fun x ↦ (φ x) ^ 2) (Q : Set E2) volume := by
  simpa only [sq] using integrableOn_cont_mul_test φ.continuous φ
private lemma contDiff_dirDeriv_succ {m : ℕ} {v : E2 → ℝ} (hv : ContDiff ℝ (m + 1 : ℕ) v) (w : E2) :
    ContDiff ℝ m (dirDeriv w v) :=
  (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (hv.fderiv_right (by norm_cast))
private def lineDerivSmooth (Q : Opens E2) (w : E2) : 𝓓(Q, ℝ) →L[ℝ] 𝓓(Q, ℝ) :=
  TestFunction.lineDerivCLM ℝ w
private lemma coe_lineDerivSmooth {Q : Opens E2} (w : E2) (φ : 𝓓(Q, ℝ)) :
    ((lineDerivSmooth Q w φ : 𝓓(Q, ℝ)) : E2 → ℝ) = dirDeriv w φ := by
  ext x; rw [lineDerivSmooth, TestFunction.lineDerivCLM_apply_of_le le_top,
    ← dirDeriv_eq_lineDeriv ((φ.contDiff.differentiable (by simp)) x) w]
private def laplacianTestFunction (Q : Opens E2) : 𝓓(Q, ℝ) →L[ℝ] 𝓓(Q, ℝ) :=
  lineDerivSmooth Q (horizVec1 0) ∘L lineDerivSmooth Q (horizVec1 0) +
    lineDerivSmooth Q (horizVec2 0) ∘L lineDerivSmooth Q (horizVec2 0)
private lemma coe_laplacianTestFunction {Q : Opens E2} (φ : 𝓓(Q, ℝ)) :
    ((laplacianTestFunction Q φ : 𝓓(Q, ℝ)) : E2 → ℝ) = planarLaplacian φ := by
  ext x; change (lineDerivSmooth Q (horizVec1 0) (lineDerivSmooth Q (horizVec1 0) φ)) x +
    (lineDerivSmooth Q (horizVec2 0) (lineDerivSmooth Q (horizVec2 0) φ)) x = _
  rw [coe_lineDerivSmooth, coe_lineDerivSmooth, coe_lineDerivSmooth, coe_lineDerivSmooth]; rfl
private lemma ibp_dirDeriv_sq {Q : Opens E2} (w : E2) {u : E2 → ℝ} (hu : ContDiff ℝ 2 u)
    (φ : 𝓓(Q, ℝ)) : ∫ x in (Q : Set E2), dirDeriv w (dirDeriv w u) x * φ x =
      ∫ x in (Q : Set E2), u x * dirDeriv w (dirDeriv w φ) x := by
  have h1 := isFormalAdjointOn_dirDeriv_neg Q w _ (contDiff_dirDeriv_succ (m := 1) hu w) φ
  have h2 := isFormalAdjointOn_dirDeriv_neg Q w u (hu.of_le (by norm_num)) (lineDerivSmooth Q w φ)
  simp only [coe_lineDerivSmooth, mul_neg, integral_neg] at h1 h2; linarith
private lemma integral_planarLaplacian_mul_testFunction {Q : Opens E2} {u : E2 → ℝ}
    (hu : ContDiff ℝ 2 u) (φ : 𝓓(Q, ℝ)) : ∫ x in (Q : Set E2), planarLaplacian u x * φ x =
      ∫ x in (Q : Set E2), u x * planarLaplacian φ x := by
  have hu11 : Continuous (partialX1 (partialX1 u)) := (contDiff_dirDeriv_succ (m := 0)
    (contDiff_dirDeriv_succ (m := 1) hu (horizVec1 0)) (horizVec1 0)).continuous
  have hu22 : Continuous (partialX2 (partialX2 u)) := (contDiff_dirDeriv_succ (m := 0)
    (contDiff_dirDeriv_succ (m := 1) hu (horizVec2 0)) (horizVec2 0)).continuous
  let ψ₁ := lineDerivSmooth Q (horizVec1 0) (lineDerivSmooth Q (horizVec1 0) φ)
  let ψ₂ := lineDerivSmooth Q (horizVec2 0) (lineDerivSmooth Q (horizVec2 0) φ)
  have hψ₁ : (ψ₁ : E2 → ℝ) = partialX1 (partialX1 φ) := by simp [ψ₁, coe_lineDerivSmooth]; rfl
  have hψ₂ : (ψ₂ : E2 → ℝ) = partialX2 (partialX2 φ) := by simp [ψ₂, coe_lineDerivSmooth]; rfl
  rw [show ∫ x in (Q : Set E2), planarLaplacian u x * φ x =
      (∫ x in (Q : Set E2), partialX1 (partialX1 u) x * φ x) +
        ∫ x in (Q : Set E2), partialX2 (partialX2 u) x * φ x by
    rw [← integral_add (integrableOn_cont_mul_test hu11 φ) (integrableOn_cont_mul_test hu22 φ)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [planarLaplacian_def, add_mul]),
    show ∫ x in (Q : Set E2), u x * planarLaplacian φ x =
      (∫ x in (Q : Set E2), u x * partialX1 (partialX1 φ) x) +
        ∫ x in (Q : Set E2), u x * partialX2 (partialX2 φ) x by
    rw [← integral_add (hψ₁ ▸ integrableOn_cont_mul_test hu.continuous ψ₁)
      (hψ₂ ▸ integrableOn_cont_mul_test hu.continuous ψ₂)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [planarLaplacian_def, mul_add])]
  exact congrArg₂ (· + ·) (ibp_dirDeriv_sq (horizVec1 0) hu φ) (ibp_dirDeriv_sq (horizVec2 0) hu φ)
/-- Bi-Laplacian Green identity $\int_Q (\Delta u)(\Delta \varphi) = \int_Q (\Delta^2 u)\varphi$. -/
theorem integral_planarLaplacian_mul_planarLaplacian {Q : Opens E2} {u : E2 → ℝ}
    (hu : ContDiff ℝ 4 u) (φ : 𝓓(Q, ℝ)) : ∫ x in (Q : Set E2),
      planarLaplacian u x * planarLaplacian φ x =
      ∫ x in (Q : Set E2), planarLaplacian (planarLaplacian u) x * φ x :=
  (integral_planarLaplacian_mul_testFunction
    ((contDiff_dirDeriv_succ (m := 2) (contDiff_dirDeriv_succ (m := 3) hu (horizVec1 0))
      (horizVec1 0)).add (contDiff_dirDeriv_succ (m := 2)
      (contDiff_dirDeriv_succ (m := 3) hu (horizVec2 0)) (horizVec2 0))) φ).symm
/-- Pointwise weighted mixed jet $(a_1 X_{\theta,1} u, a_2 X_{\theta,2} u, a_3 \Delta u)$. -/
def mixedJetFun (a₁ a₂ a₃ θ u : E2 → ℝ) (x : E2) : E3 :=
  WithLp.toLp 2 ![a₁ x * varDirDeriv1 θ u x, a₂ x * varDirDeriv2 θ u x, a₃ x * planarLaplacian u x]
@[simp, grind =] theorem mixedJetFun_apply_zero (a₁ a₂ a₃ θ u : E2 → ℝ) (x : E2) :
    mixedJetFun a₁ a₂ a₃ θ u x 0 = a₁ x * varDirDeriv1 θ u x := rfl
@[simp, grind =] theorem mixedJetFun_apply_one (a₁ a₂ a₃ θ u : E2 → ℝ) (x : E2) :
    mixedJetFun a₁ a₂ a₃ θ u x 1 = a₂ x * varDirDeriv2 θ u x := rfl
@[simp, grind =] theorem mixedJetFun_apply_two (a₁ a₂ a₃ θ u : E2 → ℝ) (x : E2) :
    mixedJetFun a₁ a₂ a₃ θ u x 2 = a₃ x * planarLaplacian u x := rfl
private lemma inner_mixedJetFun (a₁ a₂ a₃ θ u v : E2 → ℝ) (x : E2) :
    ⟪mixedJetFun a₁ a₂ a₃ θ u x, mixedJetFun a₁ a₂ a₃ θ v x⟫_ℝ =
      a₁ x ^ 2 * varDirDeriv1 θ u x * varDirDeriv1 θ v x + a₂ x ^ 2 * varDirDeriv2 θ u x *
        varDirDeriv2 θ v x + a₃ x ^ 2 * planarLaplacian u x * planarLaplacian v x := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [mixedJetFun_apply_zero,
    mixedJetFun_apply_one, mixedJetFun_apply_two, RCLike.inner_apply, conj_trivial]; ring
private lemma norm_mixedJetFun_sq (a₁ a₂ a₃ θ u : E2 → ℝ) (x : E2) :
    ‖mixedJetFun a₁ a₂ a₃ θ u x‖ ^ 2 = a₁ x ^ 2 * varDirDeriv1 θ u x ^ 2 +
      a₂ x ^ 2 * varDirDeriv2 θ u x ^ 2 + a₃ x ^ 2 * planarLaplacian u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mixedJetFun]; ring
section MixedSobolev0
variable (Q : Opens E2) {a₁ a₂ a₃ θ : E2 → ℝ} (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp a₂ ∞ (μQ Q))
  (ha₃ : MemLp a₃ ∞ (μQ Q)) (hθ : AEStronglyMeasurable θ (μQ Q))
include ha₁ ha₂ ha₃ hθ in
/-- Every test function `φ ∈ 𝓓(Q, ℝ)` has square-integrable weighted mixed jet on `Q`. -/
theorem memLp_mixedJetFun_testFunction (φ : 𝓓(Q, ℝ)) :
    MemLp (mixedJetFun a₁ a₂ a₃ θ φ) 2 (μQ Q) := by
  have hj12 := memLp_horizJetFun_testFunction Q ha₁ ha₂ hθ φ
  have hm0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).comp_memLp' hj12
  have hm1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).comp_memLp' hj12
  have hm2 : MemLp (fun x ↦ a₃ x * planarLaplacian φ x) 2 (μQ Q) := ha₃.mul
    (coe_laplacianTestFunction φ ▸ memLp_testFunction_two Q (laplacianTestFunction Q φ))
    (hpqr := ⟨by simp⟩)
  let L₀ := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  let L₁ := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  let L₂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  rw [show mixedJetFun a₁ a₂ a₃ θ φ = fun x ↦ L₀ (a₁ x * varDirDeriv1 θ φ x) +
      L₁ (a₂ x * varDirDeriv2 θ φ x) + L₂ (a₃ x * planarLaplacian φ x) by
    ext x i; fin_cases i <;> simp [L₀, L₁, L₂, mixedJetFun, EuclideanSpace.single]]
  exact ((L₀.comp_memLp' hm0).add (L₁.comp_memLp' hm1)).add (L₂.comp_memLp' hm2)
/-- Linear map assigning to each `φ ∈ 𝓓(Q, ℝ)` its mixed jet in $L^2(Q; \mathbb{R}^3)$. -/
def mixedJetLinearMap : 𝓓(Q, ℝ) →ₗ[ℝ] Lp E3 2 (μQ Q) where
  toFun φ := (memLp_mixedJetFun_testFunction Q ha₁ ha₂ ha₃ hθ φ).toLp (mixedJetFun a₁ a₂ a₃ θ φ)
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_)
    have hlap : planarLaplacian ((φ : E2 → ℝ) + ψ) x = planarLaplacian φ x + planarLaplacian ψ x :=
      by have h := congrFun (congrArg DFunLike.coe (map_add (laplacianTestFunction Q) φ ψ)) x
         rwa [coe_laplacianTestFunction, FunLike.coe_add, FunLike.coe_add, Pi.add_apply,
           coe_laplacianTestFunction, coe_laplacianTestFunction] at h
    have hdφ := (φ.contDiff.differentiable (by simp)) x
    have hdψ := (ψ.contDiff.differentiable (by simp)) x
    ext i; fin_cases i <;> simp [varDirDeriv1_apply, varDirDeriv2_apply, dirDeriv_def,
      FunLike.coe_add, fderiv_add hdφ hdψ, hlap, mul_add]
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_)
    have hlap : planarLaplacian (c • (φ : E2 → ℝ)) x = c * planarLaplacian φ x := by
      have h := congrFun (congrArg DFunLike.coe (map_smul (laplacianTestFunction Q) c φ)) x
      rwa [coe_laplacianTestFunction, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, coe_laplacianTestFunction] at h
    have hdφ := (φ.contDiff.differentiable (by simp)) x
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      mixedJetFun_apply_zero, mixedJetFun_apply_one, mixedJetFun_apply_two, Pi.smul_apply,
      PiLp.smul_apply, varDirDeriv1_apply, varDirDeriv2_apply, dirDeriv_def, FunLike.coe_smul,
      fderiv_const_smul hdφ, smul_apply, hlap, smul_eq_mul] <;> ring
private lemma mixedJetLinearMap_apply_ae (φ : 𝓓(Q, ℝ)) :
    mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ φ =ᵐ[μQ Q] mixedJetFun a₁ a₂ a₃ θ φ :=
  (memLp_mixedJetFun_testFunction Q ha₁ ha₂ ha₃ hθ φ).coeFn_toLp
include ha₁ ha₂ ha₃ hθ in
/-- Mixed second- and fourth-order zero-boundary Sobolev Hilbert space on `Q`. -/
abbrev MixedOrderHorizSobolev0 :=
  ↥((LinearMap.range (mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ)).topologicalClosure)
/-- Canonical linear embedding of `𝓓(Q, ℝ)` into `MixedOrderHorizSobolev0 Q ha₁ ha₂ ha₃ hθ`. -/
def ofTestFunctionMixedOrderSobolev0 : 𝓓(Q, ℝ) →ₗ[ℝ] MixedOrderHorizSobolev0 Q ha₁ ha₂ ha₃ hθ where
  toFun φ := ⟨mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ φ, Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩
  map_add' φ ψ := Subtype.ext (map_add (mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ) φ ψ)
  map_smul' c φ := Subtype.ext (map_smul (mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ) c φ)
@[simp] theorem coe_ofTestFunctionMixedOrderSobolev0 (φ : 𝓓(Q, ℝ)) :
    (ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ : Lp E3 2 (μQ Q)) =
      mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ φ := rfl
/-- Inner product of two embedded test functions in `MixedOrderHorizSobolev0`. -/
theorem inner_ofTestFunctionMixedOrderSobolev0 (φ ψ : 𝓓(Q, ℝ)) :
    ⟪ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ,
      ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ ψ⟫_ℝ = ∫ x in (Q : Set E2),
        (a₁ x ^ 2 * varDirDeriv1 θ φ x * varDirDeriv1 θ ψ x + a₂ x ^ 2 * varDirDeriv2 θ φ x *
          varDirDeriv2 θ ψ x + a₃ x ^ 2 * planarLaplacian φ x * planarLaplacian ψ x) := by
  change ⟪mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ φ, mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ ψ⟫_ℝ = _
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [mixedJetLinearMap_apply_ae Q ha₁ ha₂ ha₃ hθ φ,
    mixedJetLinearMap_apply_ae Q ha₁ ha₂ ha₃ hθ ψ] with x hφ hψ
  change ⟪mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ φ x, mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ ψ x⟫_ℝ = _
  rw [hφ, hψ, inner_mixedJetFun]
/-- Squared Hilbert norm of an embedded test function in `MixedOrderHorizSobolev0`. -/
theorem norm_ofTestFunctionMixedOrderSobolev0_sq (φ : 𝓓(Q, ℝ)) :
    ‖ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ‖ ^ 2 =
      rawMixedOrderEnergy (Q : Set E2) a₁ a₂ a₃ θ φ := by
  rw [← real_inner_self_eq_norm_sq, inner_ofTestFunctionMixedOrderSobolev0, rawMixedOrderEnergy]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
end MixedSobolev0
/-- `ofTestFunctionMixedOrderSobolev0` has dense range in `MixedOrderHorizSobolev0`. -/
theorem denseRange_ofTestFunctionMixedOrderSobolev0 (Q : Opens E2) {a₁ a₂ a₃ θ : E2 → ℝ}
    (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp a₂ ∞ (μQ Q)) (ha₃ : MemLp a₃ ∞ (μQ Q))
    (hθ : AEStronglyMeasurable θ (μQ Q)) :
    DenseRange (ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ) :=
  denseRange_subtype_topologicalClosure Q (mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ)

/-! ### 3. Biharmonic Poincaré Inequality, Parabolic Convergence, and Mixed-Order Witness -/
private lemma integral_sq_le_four_mul_sq_partialX1 {Q : Opens E2} {R : ℝ} (hR : 0 < R)
    (hQ : (Q : Set E2) ⊆ Metric.ball 0 R) (φ : 𝓓(Q, ℝ)) :
    ∫ x in (Q : Set E2), (φ x) ^ 2 ≤ 4 * R ^ 2 * ∫ x in (Q : Set E2), (partialX1 φ x) ^ 2 := by
  let L0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let u : E2 → ℝ := fun x ↦ L0 x * φ x
  have hibp := isFormalAdjointOn_dirDeriv1_neg Q 0 u
    (L0.contDiff.mul (φ.contDiff.of_le (by simp))) φ
  let φ₁ : 𝓓(Q, ℝ) := lineDerivSmooth Q (horizVec1 0) φ
  have hφ₁ : (φ₁ : E2 → ℝ) = partialX1 φ := coe_lineDerivSmooth (horizVec1 0) φ
  have hdu (x : E2) : dirDeriv1 0 u x = φ x + x 0 * partialX1 φ x := by
    change fderiv ℝ (⇑L0 * ⇑φ) x (horizVec1 0) = _
    rw [(L0.hasFDerivAt.mul ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt).fderiv]
    change x 0 * partialX1 φ x + φ x * horizVec1 0 0 = _
    simp only [horizVec1_apply_zero, Real.cos_zero]; ring
  have hi_sq := integrableOn_sq_test φ; have hi_d1sq := hφ₁ ▸ integrableOn_sq_test φ₁
  have hi_cross : IntegrableOn (fun x ↦ x 0 * φ x * partialX1 φ x) (Q : Set E2) volume :=
    hφ₁ ▸ integrableOn_cont_mul_test (L0.continuous.mul φ.continuous) φ₁
  rw [show ∫ x in (Q : Set E2), dirDeriv1 0 u x * φ x =
      (∫ x in (Q : Set E2), (φ x) ^ 2) + ∫ x in (Q : Set E2), x 0 * φ x * partialX1 φ x by
    rw [← integral_add hi_sq hi_cross]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hdu x]; ring),
    show ∫ x in (Q : Set E2), u x * -dirDeriv1 0 φ x =
      -∫ x in (Q : Set E2), x 0 * φ x * partialX1 φ x by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by
      change (x 0 * φ x) * -dirDeriv1 0 φ x = _; rw [← partialX1_def]; ring)] at hibp
  have hcomb : ∫ x in (Q : Set E2), ((1 / 2 : ℝ) * (φ x) ^ 2 - 2 * R ^ 2 * (partialX1 φ x) ^ 2) ≤
      ∫ x in (Q : Set E2), ((φ x) ^ 2 + 2 * (x 0 * φ x * partialX1 φ x)) := by
    refine setIntegral_mono_on ((hi_sq.const_mul _).sub (hi_d1sq.const_mul _))
      (hi_sq.add (hi_cross.const_mul 2)) Q.isOpen.measurableSet fun x hx ↦ ?_
    have hxR : |x 0| ≤ R := (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans
      (mem_ball_zero_iff.mp (hQ hx)).le
    have hx0_sq : (x 0) ^ 2 ≤ R ^ 2 := sq_abs (x 0) ▸ sq_le_sq₀ (abs_nonneg _) hR.le |>.mpr hxR
    nlinarith [sq_nonneg (φ x + 2 * x 0 * partialX1 φ x),
      mul_le_mul_of_nonneg_right hx0_sq (sq_nonneg (partialX1 φ x))]
  rw [integral_sub (hi_sq.const_mul _) (hi_d1sq.const_mul _), integral_const_mul,
    integral_const_mul, integral_add hi_sq (hi_cross.const_mul 2), integral_const_mul] at hcomb
  linarith
private lemma norm_lp2_le_four_mul_sq_planarLaplacian {Q : Opens E2} {R : ℝ} (hR : 0 < R)
    (hQ : (Q : Set E2) ⊆ Metric.ball 0 R) (φ : 𝓓(Q, ℝ)) : ∫ x in (Q : Set E2), (φ x) ^ 2 ≤
      (4 * R ^ 2) ^ 2 * ∫ x in (Q : Set E2), (planarLaplacian φ x) ^ 2 := by
  have hp1 := integral_sq_le_four_mul_sq_partialX1 hR hQ φ
  have hibp := isSecondOrderWeakSolution_of_planarLaplacian_eqOn
    (φ.contDiff.of_le (by simp)) (Set.eqOn_refl _ (Q : Set E2)) φ
  let φ₁ := lineDerivSmooth Q (horizVec1 0) φ; let φ₂ := lineDerivSmooth Q (horizVec2 0) φ
  have hφ₁ : (φ₁ : E2 → ℝ) = partialX1 φ := coe_lineDerivSmooth (horizVec1 0) φ
  have hφ₂ : (φ₂ : E2 → ℝ) = partialX2 φ := coe_lineDerivSmooth (horizVec2 0) φ
  have hi1 := hφ₁ ▸ integrableOn_sq_test φ₁; have hi2 := hφ₂ ▸ integrableOn_sq_test φ₂
  have hgrad_le : ∫ x in (Q : Set E2), (partialX1 φ x) ^ 2 ≤
      -∫ x in (Q : Set E2), planarLaplacian φ x * φ x := by
    rw [← hibp]; refine setIntegral_mono_on hi1
      ((hi1.add hi2).congr_fun (fun x _ ↦ by simp [partialX1_def, partialX2_def, sq])
        Q.isOpen.measurableSet) Q.isOpen.measurableSet fun x _ ↦ ?_
    simp only [Pi.one_apply, Pi.zero_apply, one_pow, one_mul, varDirDeriv1_def, varDirDeriv2_def,
      ← sq, partialX1_def]; linarith [sq_nonneg (dirDeriv2 0 φ x)]
  let u_φ := (memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ); let ψ := laplacianTestFunction Q φ
  let u_Δφ := (memLp_testFunction_two Q ψ).toLp (ψ : E2 → ℝ)
  have hcs : -∫ x in (Q : Set E2), planarLaplacian φ x * φ x ≤ ‖u_Δφ‖ * ‖u_φ‖ := by
    rw [← show ⟪u_Δφ, u_φ⟫_ℝ = ∫ x in (Q : Set E2), planarLaplacian φ x * φ x by
      rw [inner_lp2_testFunctionToLp2]
      refine integral_congr_ae ((memLp_testFunction_two Q ψ).coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, coe_laplacianTestFunction]]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm u_Δφ u_φ)
  have hsq_φ : ‖u_φ‖ ^ 2 = ∫ x in (Q : Set E2), (φ x) ^ 2 := norm_testFunctionToLp2_sq Q φ
  have hsq_Δφ : ‖u_Δφ‖ ^ 2 = ∫ x in (Q : Set E2), (planarLaplacian φ x) ^ 2 := by
    rw [norm_testFunctionToLp2_sq Q ψ]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [coe_laplacianTestFunction])
  have hprod : ‖u_φ‖ ^ 2 ≤ 4 * R ^ 2 * (‖u_Δφ‖ * ‖u_φ‖) := by
    linarith [hp1, mul_le_mul_of_nonneg_left (hgrad_le.trans hcs) (by positivity : 0 ≤ 4 * R ^ 2)]
  have hnorm_le : ‖u_φ‖ ≤ 4 * R ^ 2 * ‖u_Δφ‖ := by
    by_cases h0 : ‖u_φ‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖u_φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0); nlinarith
  rw [← hsq_φ, ← hsq_Δφ, ← mul_pow]; exact sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hnorm_le
/-- **Biharmonic Poincaré inequality** on any bounded open $Q \subseteq B(0, R)$ ($R > 0$). -/
theorem norm_lp2_le_planarLaplacian_of_subset_ball {Q : Opens E2} {R : ℝ} (hR : 0 < R)
    (hQ : (Q : Set E2) ⊆ Metric.ball 0 R) : ∃ C_B > 0, ∀ φ : 𝓓(Q, ℝ),
      ∫ x in (Q : Set E2), (φ x) ^ 2 ≤ C_B ^ 2 * ∫ x in (Q : Set E2), (planarLaplacian φ x) ^ 2 :=
  ⟨4 * R ^ 2, by positivity, norm_lp2_le_four_mul_sq_planarLaplacian hR hQ⟩
private lemma setIntegral_sq_eq_of_sub {Q₀ Q : Opens E2} (hsub : (Q₀ : Set E2) ⊆ (Q : Set E2))
    (g₀ : 𝓓(Q₀, ℝ)) {g : E2 → ℝ} (hcoe : (g₀ : E2 → ℝ) = g) :
    ∫ x in (Q₀ : Set E2), (g₀ x) ^ 2 = ∫ x in (Q : Set E2), (g x) ^ 2 := by
  rw [← integral_indicator Q₀.isOpen.measurableSet, ← integral_indicator Q.isOpen.measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); by_cases hx0 : x ∈ (Q₀ : Set E2)
  · simp [hx0, hsub hx0, hcoe]
  · have hg0 : g₀ x = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hx0 (g₀.tsupport_subset ht)
    by_cases hxQ : x ∈ (Q : Set E2) <;> simp [hx0, hxQ, ← hcoe, hg0]
/-- **Unit-disc witness with $\int_Q (\Delta \varphi)^2 \ne \int_Q (\Delta^2 \varphi)^2$**. -/
theorem exists_testFunction_ball_laplacian_sq_ne_biLaplacian_sq :
    let Q : Opens E2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ φ : 𝓓(Q, ℝ), ∫ x in (Q : Set E2), (planarLaplacian φ x) ^ 2 ≠
      ∫ x in (Q : Set E2), (planarLaplacian (planarLaplacian φ) x) ^ 2 := by
  intro Q; let Q₀ : Opens E2 := ⟨Metric.ball 0 (1 / 4), Metric.isOpen_ball⟩
  let b : ContDiffBump (0 : E2) := ⟨1 / 10, 1 / 5, by norm_num, by norm_num⟩
  let φ₀ : 𝓓(Q₀, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport,
    b.tsupport_eq.trans_subset (closedBall_subset_ball (by norm_num))⟩
  let φ : 𝓓(Q, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport,
    b.tsupport_eq.trans_subset (closedBall_subset_ball (by norm_num))⟩
  have hsub : (Q₀ : Set E2) ⊆ (Q : Set E2) := ball_subset_ball (by norm_num)
  have hφ₀_pos : 0 < ∫ x in (Q₀ : Set E2), (φ₀ x) ^ 2 := by
    have heq : ∫ _ in Metric.ball (0 : E2) (1 / 10), (1 : ℝ) =
        ∫ x in Metric.ball (0 : E2) (1 / 10), (φ₀ x) ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        change (1 : ℝ) = (b x) ^ 2
        rw [b.one_of_mem_closedBall (ball_subset_closedBall hx), one_pow]
    have hvol : 0 < ∫ _ in Metric.ball (0 : E2) (1 / 10), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
        measure_ball_lt_top.ne
    exact hvol.trans_le (heq.trans_le (setIntegral_mono_set (integrableOn_sq_test φ₀)
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall
        (ball_subset_ball (by norm_num) : Metric.ball (0 : E2) (1 / 10) ⊆ Q₀))))
  let ψ₀ : 𝓓(Q₀, ℝ) := laplacianTestFunction Q₀ φ₀; let χ₀ : 𝓓(Q₀, ℝ) := laplacianTestFunction Q₀ ψ₀
  have hb1 := norm_lp2_le_four_mul_sq_planarLaplacian (R := 1 / 4) (by norm_num) subset_rfl φ₀
  have hb2 := norm_lp2_le_four_mul_sq_planarLaplacian (R := 1 / 4) (by norm_num) subset_rfl ψ₀
  have hψ₀ : (ψ₀ : E2 → ℝ) = planarLaplacian φ := coe_laplacianTestFunction φ₀
  have hψ₀₀ : (ψ₀ : E2 → ℝ) = planarLaplacian φ₀ := coe_laplacianTestFunction φ₀
  have hχ₀ : (χ₀ : E2 → ℝ) = planarLaplacian ψ₀ := coe_laplacianTestFunction ψ₀
  rw [← hψ₀₀] at hb1; rw [← hχ₀] at hb2; refine ⟨φ, ?_⟩
  rw [← setIntegral_sq_eq_of_sub hsub ψ₀ hψ₀,
    ← setIntegral_sq_eq_of_sub hsub χ₀ (hχ₀.trans (congrArg planarLaplacian hψ₀))]
  norm_num at hb1 hb2; linarith
/-- **Mixed-order Poincaré inequality** when $a_3(x)^2 \ge c_3 > 0$ a.e. on $Q \subseteq B(0,R)$. -/
theorem norm_lp2_le_rawMixedOrderEnergy_of_laplacian_elliptic {Q : Opens E2} {R : ℝ} (hR : 0 < R)
    (hQ : (Q : Set E2) ⊆ Metric.ball 0 R) {a₁ a₂ a₃ θ : E2 → ℝ} (ha₁ : MemLp a₁ ∞ (μQ Q))
    (ha₂ : MemLp a₂ ∞ (μQ Q)) (ha₃ : MemLp a₃ ∞ (μQ Q)) (hθ : AEStronglyMeasurable θ (μQ Q))
    {c₃ : ℝ} (hc₃ : 0 < c₃) (hell : ∀ᵐ x ∂μQ Q, c₃ ≤ a₃ x ^ 2) : ∃ C_M > 0, ∀ φ : 𝓓(Q, ℝ),
      ∫ x in (Q : Set E2), (φ x) ^ 2 ≤ C_M ^ 2 * rawMixedOrderEnergy (Q : Set E2) a₁ a₂ a₃ θ φ := by
  obtain ⟨C_B, hC_B, hB⟩ := norm_lp2_le_planarLaplacian_of_subset_ball hR hQ
  refine ⟨C_B / √c₃, div_pos hC_B (Real.sqrt_pos.mpr hc₃), fun φ ↦ ?_⟩
  have hi_lap : Integrable (fun x ↦ (planarLaplacian φ x) ^ 2) (μQ Q) :=
    coe_laplacianTestFunction φ ▸
      (memLp_testFunction_two Q (laplacianTestFunction Q φ)).integrable_sq
  have hi_raw : Integrable (fun x ↦ a₁ x ^ 2 * varDirDeriv1 θ φ x ^ 2 +
      a₂ x ^ 2 * varDirDeriv2 θ φ x ^ 2 + a₃ x ^ 2 * planarLaplacian φ x ^ 2) (μQ Q) :=
    ((Lp.memLp (mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ φ)).norm.integrable_sq).congr
      ((mixedJetLinearMap_apply_ae Q ha₁ ha₂ ha₃ hθ φ).mono fun x hx ↦ by
        dsimp only; rw [hx, norm_mixedJetFun_sq])
  have hmono : c₃ * ∫ x in (Q : Set E2), (planarLaplacian φ x) ^ 2 ≤
      rawMixedOrderEnergy (Q : Set E2) a₁ a₂ a₃ θ φ := by
    rw [← integral_const_mul, rawMixedOrderEnergy]
    refine integral_mono_ae (hi_lap.const_mul c₃) hi_raw (hell.mono fun x hx ↦ ?_)
    nlinarith [mul_nonneg (sq_nonneg (a₁ x)) (sq_nonneg (varDirDeriv1 θ φ x)),
      mul_nonneg (sq_nonneg (a₂ x)) (sq_nonneg (varDirDeriv2 θ φ x)),
      mul_le_mul_of_nonneg_right hx (sq_nonneg (planarLaplacian φ x))]
  rw [div_pow, Real.sq_sqrt hc₃.le, div_eq_mul_inv, mul_assoc]; refine (hB φ).trans ?_
  rw [show ∫ x in (Q : Set E2), (planarLaplacian φ x) ^ 2 =
    c₃⁻¹ * (c₃ * ∫ x in (Q : Set E2), (planarLaplacian φ x) ^ 2) by
    rw [← mul_assoc, inv_mul_cancel₀ hc₃.ne', one_mul]]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hc₃.le))
    (sq_nonneg _)
section MixedOrderEnergy
variable (Q : Opens E2) {a₁ a₂ a₃ θ : E2 → ℝ} (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp a₂ ∞ (μQ Q))
  (ha₃ : MemLp a₃ ∞ (μQ Q)) (hθ : AEStronglyMeasurable θ (μQ Q)) {C_M : ℝ} (hP : ∀ φ : 𝓓(Q, ℝ),
    ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
      C_M * ‖ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ‖)
/-- Continuous linear $L^2(Q)$ value map on `MixedOrderHorizSobolev0`. -/
def mixedOrderValueL : MixedOrderHorizSobolev0 Q ha₁ ha₂ ha₃ hθ →L[ℝ] Lp ℝ 2 (μQ Q) :=
  extendTestFunctionToLp2 Q (mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ) hP
@[simp] theorem mixedOrderValueL_ofTestFunction (φ : 𝓓(Q, ℝ)) :
    mixedOrderValueL Q ha₁ ha₂ ha₃ hθ hP (ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ) =
      (memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ) :=
  extendTestFunctionToLp2_ofTestFunction Q (mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ) hP φ
/-- Continuous Poincaré bound on `MixedOrderHorizSobolev0`. -/
theorem norm_mixedOrderValueL_le (u : MixedOrderHorizSobolev0 Q ha₁ ha₂ ha₃ hθ) :
    ‖mixedOrderValueL Q ha₁ ha₂ ha₃ hθ hP u‖ ≤ C_M * ‖u‖ :=
  norm_extendTestFunctionToLp2_le Q (mixedJetLinearMap Q ha₁ ha₂ ha₃ hθ) hP u
/-- Continuous linear forcing functional on `MixedOrderHorizSobolev0`. -/
def mixedOrderForcingDual (f : Lp ℝ 2 (μQ Q)) :
    StrongDual ℝ (MixedOrderHorizSobolev0 Q ha₁ ha₂ ha₃ hθ) :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 (μQ Q)) f).comp (mixedOrderValueL Q ha₁ ha₂ ha₃ hθ hP)
@[simp] theorem mixedOrderForcingDual_ofTestFunction (f : Lp ℝ 2 (μQ Q)) (φ : 𝓓(Q, ℝ)) :
    mixedOrderForcingDual Q ha₁ ha₂ ha₃ hθ hP f
        (ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ) = ∫ x in (Q : Set E2), f x * φ x := by
  simp only [mixedOrderForcingDual, comp_apply, mixedOrderValueL_ofTestFunction,
    InnerProductSpace.toDual_apply_apply, inner_lp2_testFunctionToLp2]
/-- Mixed second- and fourth-order variational energy functional on `MixedOrderHorizSobolev0`. -/
def mixedOrderEnergyFunctional (f : Lp ℝ 2 (μQ Q)) :
    MixedOrderHorizSobolev0 Q ha₁ ha₂ ha₃ hθ → ℝ :=
  hilbertQuadFunctional (mixedOrderForcingDual Q ha₁ ha₂ ha₃ hθ hP f)
/-- Evaluation of `mixedOrderEnergyFunctional` on an embedded test function. -/
theorem mixedOrderEnergyFunctional_ofTestFunction (f : Lp ℝ 2 (μQ Q)) (φ : 𝓓(Q, ℝ)) :
    mixedOrderEnergyFunctional Q ha₁ ha₂ ha₃ hθ hP f
        (ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ) =
      mixedOrderEnergy (Q : Set E2) a₁ a₂ a₃ θ φ - ∫ x in (Q : Set E2), f x * φ x := by
  rw [mixedOrderEnergyFunctional, hilbertQuadFunctional_def,
    norm_ofTestFunctionMixedOrderSobolev0_sq, mixedOrderEnergy,
    mixedOrderForcingDual_ofTestFunction]
/-- Exact Fréchet derivative of `mixedOrderEnergyFunctional` on embedded test functions. -/
theorem fderiv_mixedOrderEnergyFunctional_ofTestFunction (f : Lp ℝ 2 (μQ Q)) (u h : 𝓓(Q, ℝ)) :
    fderiv ℝ (mixedOrderEnergyFunctional Q ha₁ ha₂ ha₃ hθ hP f)
        (ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ u)
        (ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ h) =
      (∫ x in (Q : Set E2), (a₁ x ^ 2 * varDirDeriv1 θ u x * varDirDeriv1 θ h x +
        a₂ x ^ 2 * varDirDeriv2 θ u x * varDirDeriv2 θ h x + a₃ x ^ 2 * planarLaplacian u x *
          planarLaplacian h x)) - ∫ x in (Q : Set E2), f x * h x := by
  rw [mixedOrderEnergyFunctional, fderiv_hilbertQuadFunctional, sub_apply,
    InnerProductSpace.toDual_apply_apply, inner_ofTestFunctionMixedOrderSobolev0,
    mixedOrderForcingDual_ofTestFunction]
/-- Critical points of `mixedOrderEnergyFunctional` solve the mixed-order weak PDE. -/
theorem fderiv_mixedOrderEnergyFunctional_eq_zero_iff (f : Lp ℝ 2 (μQ Q))
    (u : MixedOrderHorizSobolev0 Q ha₁ ha₂ ha₃ hθ) :
    fderiv ℝ (mixedOrderEnergyFunctional Q ha₁ ha₂ ha₃ hθ hP f) u = 0 ↔ ∀ φ : 𝓓(Q, ℝ),
      ⟪u, ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ⟫_ℝ =
        ∫ x in (Q : Set E2), f x * φ x := by
  rw [mixedOrderEnergyFunctional, fderiv_hilbertQuadFunctional, sub_eq_zero]
  refine ⟨fun heq φ ↦ ?_, fun hφ ↦ ContinuousLinearMap.coeFn_injective ?_⟩
  · simpa only [InnerProductSpace.toDual_apply_apply, mixedOrderForcingDual_ofTestFunction] using
      congrArg (fun L : StrongDual ℝ _ ↦ L (ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ))
        heq
  · refine (denseRange_ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ).equalizer
      (InnerProductSpace.toDual ℝ _ u).continuous
      (mixedOrderForcingDual Q ha₁ ha₂ ha₃ hθ hP f).continuous (funext fun φ ↦ ?_)
    simpa only [Function.comp_apply, InnerProductSpace.toDual_apply_apply,
      mixedOrderForcingDual_ofTestFunction] using hφ φ
end MixedOrderEnergy
/-- **Steepest-descent convergence for heterogeneous mixed second- and fourth-order operators** when
$a_3(x)^2 \ge c_3 > 0$ a.e., with arbitrary $a_1, a_2 \in L^\infty(Q)$ and measurable $\theta$. -/
theorem mixedOrder_parabolic_convergence {Q : Opens E2} {R : ℝ} (hR : 0 < R)
    (hQ : (Q : Set E2) ⊆ Metric.ball 0 R) {a₁ a₂ a₃ θ : E2 → ℝ} (ha₁ : MemLp a₁ ∞ (μQ Q))
    (ha₂ : MemLp a₂ ∞ (μQ Q)) (ha₃ : MemLp a₃ ∞ (μQ Q)) (hθ : AEStronglyMeasurable θ (μQ Q))
    {c₃ : ℝ} (hc₃ : 0 < c₃) (hell : ∀ᵐ x ∂μQ Q, c₃ ≤ a₃ x ^ 2) (f : Lp ℝ 2 (μQ Q)) :
    ∃ (C_M : ℝ) (hP : ∀ φ : 𝓓(Q, ℝ), ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
        C_M * ‖ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ‖),
      let J := mixedOrderEnergyFunctional Q ha₁ ha₂ ha₃ hθ hP f
      0 < C_M ∧ ConvexOn ℝ Set.univ J ∧ Differentiable ℝ J ∧ TauCeti.IsPalaisSmale J ∧
      BddBelow (Set.range J) ∧ ∃ hlip : LipschitzWith 1 (fderiv ℝ J),
        ∃! u : MixedOrderHorizSobolev0 Q ha₁ ha₂ ha₃ hθ, IsMinOn J Set.univ u ∧
          (∀ φ : 𝓓(Q, ℝ), ⟪u, ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ⟫_ℝ =
            ∫ x in (Q : Set E2), f x * φ x) ∧
          ∀ u₀, Tendsto (fun t ↦ steepestDescentFlow J hlip t u₀) atTop (𝓝 u) := by
  obtain ⟨C_M, hC_M, hP_int⟩ :=
    norm_lp2_le_rawMixedOrderEnergy_of_laplacian_elliptic hR hQ ha₁ ha₂ ha₃ hθ hc₃ hell
  have hP : ∀ φ : 𝓓(Q, ℝ), ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
      C_M * ‖ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ‖ := fun φ ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_M.le (norm_nonneg _)), mul_pow,
      norm_testFunctionToLp2_sq, norm_ofTestFunctionMixedOrderSobolev0_sq]; exact hP_int φ
  let ℓ := mixedOrderForcingDual Q ha₁ ha₂ ha₃ hθ hP f
  let u_star := (InnerProductSpace.toDual ℝ (MixedOrderHorizSobolev0 Q ha₁ ha₂ ha₃ hθ)).symm ℓ
  refine ⟨C_M, hP, hC_M, convexOn_hilbertQuadFunctional ℓ, differentiable_hilbertQuadFunctional ℓ,
    isPalaisSmale_hilbertQuadFunctional ℓ, bddBelow_hilbertQuadFunctional ℓ,
    lipschitzWith_fderiv_hilbertQuadFunctional ℓ, u_star,
    ⟨(isMinOn_hilbertQuadFunctional_iff ℓ).mpr rfl, ?_,
      tendsto_steepestDescentFlow_hilbertQuadFunctional ℓ⟩,
    fun _ ⟨hv_min, _, _⟩ ↦ (isMinOn_hilbertQuadFunctional_iff ℓ).mp hv_min⟩
  exact (fderiv_mixedOrderEnergyFunctional_eq_zero_iff Q ha₁ ha₂ ha₃ hθ hP f u_star).mp
    ((isMinOn_iff_fderiv_eq_zero_of_convexOn (convexOn_hilbertQuadFunctional ℓ)
      (differentiable_hilbertQuadFunctional ℓ)).mp ((isMinOn_hilbertQuadFunctional_iff ℓ).mpr rfl))
/-- **Parabolic steepest-descent convergence for unit biharmonic weight `a₃ = 1`** and arbitrary
measurable horizontal coefficients $a_1, a_2 \in L^\infty(Q)$ and orientation $\theta$. -/
theorem mixedOrder_parabolic_convergence_unit_laplacian {Q : Opens E2} {R : ℝ} (hR : 0 < R)
    (hQ : (Q : Set E2) ⊆ Metric.ball 0 R) {a₁ a₂ θ : E2 → ℝ} (ha₁ : MemLp a₁ ∞ (μQ Q))
    (ha₂ : MemLp a₂ ∞ (μQ Q)) (hθ : AEStronglyMeasurable θ (μQ Q)) (f : Lp ℝ 2 (μQ Q)) :
    ∃ (C_M : ℝ) (hP : ∀ φ : 𝓓(Q, ℝ), ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
        C_M * ‖ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ (memLp_top_const 1) hθ φ‖),
      let J := mixedOrderEnergyFunctional Q ha₁ ha₂ (memLp_top_const 1) hθ hP f
      0 < C_M ∧ ConvexOn ℝ Set.univ J ∧ Differentiable ℝ J ∧ TauCeti.IsPalaisSmale J ∧
      BddBelow (Set.range J) ∧ ∃ hlip : LipschitzWith 1 (fderiv ℝ J),
        ∃! u : MixedOrderHorizSobolev0 Q ha₁ ha₂ (memLp_top_const 1) hθ, IsMinOn J Set.univ u ∧
          (∀ φ : 𝓓(Q, ℝ),
            ⟪u, ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ (memLp_top_const 1) hθ φ⟫_ℝ =
            ∫ x in (Q : Set E2), f x * φ x) ∧
          ∀ u₀, Tendsto (fun t ↦ steepestDescentFlow J hlip t u₀) atTop (𝓝 u) :=
  mixedOrder_parabolic_convergence hR hQ ha₁ ha₂ (memLp_top_const 1) hθ one_pos
    (ae_of_all _ fun _ ↦ by simp) f
/-- **Joint intended-domain witness on `Metric.ball 0 1`**: spatially heterogeneous order
(`a₁ = 1_{x₀ < 0}`, `a₂ = 0`, `a₃ = 1`), discontinuous orientation `θ = (π/2)·1_{x₁ < 0}`,
`f ≠ 0`, and steepest-descent convergence from `0` to `u ≠ 0`. -/
theorem mixedOrder_ball_intended_domain_witness :
    let Q : Opens E2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let a₁ : E2 → ℝ := Set.indicator {x : E2 | x 0 < 0} 1
    let θ : E2 → ℝ := Set.indicator {x : E2 | x 1 < 0} (fun _ ↦ Real.pi / 2)
    (∃ x ∈ (Q : Set E2), a₁ x = 1) ∧ (∃ x ∈ (Q : Set E2), a₁ x = 0) ∧ ¬ ContinuousAt θ 0 ∧
      ∃ (ha₁ : MemLp a₁ ∞ (μQ Q)) (ha₂ : MemLp (0 : E2 → ℝ) ∞ (μQ Q))
        (ha₃ : MemLp (1 : E2 → ℝ) ∞ (μQ Q)) (hθ : AEStronglyMeasurable θ (μQ Q))
        (f : Lp ℝ 2 (μQ Q)) (C_M : ℝ) (hP : ∀ φ : 𝓓(Q, ℝ),
          ‖(memLp_testFunction_two Q φ).toLp (φ : E2 → ℝ)‖ ≤
            C_M * ‖ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ‖),
        let J := mixedOrderEnergyFunctional Q ha₁ ha₂ ha₃ hθ hP f
        ∃ (hlip : LipschitzWith 1 (fderiv ℝ J)) (u : MixedOrderHorizSobolev0 Q ha₁ ha₂ ha₃ hθ),
          f ≠ 0 ∧ u ≠ 0 ∧ IsMinOn J Set.univ u ∧
          (∀ φ : 𝓓(Q, ℝ), ⟪u, ofTestFunctionMixedOrderSobolev0 Q ha₁ ha₂ ha₃ hθ φ⟫_ℝ =
            ∫ x in (Q : Set E2), f x * φ x) ∧
          Tendsto (fun t ↦ steepestDescentFlow J hlip t 0) atTop (𝓝 u) := by
  intro Q a₁ θ; have hx_left : ((-1 / 2 : ℝ) • horizVec1 0) ∈ (Q : Set E2) := by
    change ((-1 / 2 : ℝ) • horizVec1 0) ∈ Metric.ball 0 1
    rw [mem_ball, dist_zero_right, norm_smul, norm_horizVec1]; norm_num
  have ha₁_one : a₁ ((-1 / 2 : ℝ) • horizVec1 0) = 1 :=
    Set.indicator_of_mem (by simp [horizVec1_apply_zero]; norm_num) 1
  have hθ_not_cont : ¬ ContinuousAt θ 0 := fun hcont ↦ by
    let y : ℕ → E2 := fun n ↦ (-(((n : ℝ) + 2)⁻¹)) • horizVec2 0
    have hinv : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 2)⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).neg
    have hy_lim : Tendsto y atTop (𝓝 0) := by
      simpa [y, neg_smul] using hinv.smul_const (horizVec2 0)
    have hy_val (n : ℕ) : θ (y n) = Real.pi / 2 := Set.indicator_of_mem (by
      change (y n) 1 < 0; simp only [y, PiLp.smul_apply, horizVec2_apply_one, Real.cos_zero,
        smul_eq_mul, mul_one, Left.neg_neg_iff]; positivity) _
    have hθ0 : θ 0 = 0 := Set.indicator_of_notMem (by simp) _
    have hlim1 : Tendsto (θ ∘ y) atTop (𝓝 (Real.pi / 2)) := by simp [Function.comp_def, hy_val]
    linarith [tendsto_nhds_unique hlim1 (hθ0 ▸ hcont.tendsto.comp hy_lim), Real.pi_pos]
  have hm0 : MeasurableSet {x : E2 | x 0 < 0} :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const).measurableSet
  have hm1 : MeasurableSet {x : E2 | x 1 < 0} :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous continuous_const).measurableSet
  have ha₁ : MemLp a₁ ∞ (μQ Q) := memLp_top_of_bound (aestronglyMeasurable_const.indicator hm0) 1
    (ae_of_all _ fun x ↦ by by_cases hx : x 0 < 0 <;> simp [a₁, hx])
  let ha₂ : MemLp (0 : E2 → ℝ) ∞ (μQ Q) := memLp_top_const 0
  let ha₃ : MemLp (1 : E2 → ℝ) ∞ (μQ Q) := memLp_top_const 1
  have hθ : AEStronglyMeasurable θ (μQ Q) := aestronglyMeasurable_const.indicator hm1
  obtain ⟨φ₀, -, hint_pos⟩ := exists_testFunction_ball_integral_sq_pos
  let f : Lp ℝ 2 (μQ Q) := (memLp_testFunction_two Q φ₀).toLp (φ₀ : E2 → ℝ)
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have hsq := norm_testFunctionToLp2_sq Q φ₀
    rw [show (memLp_testFunction_two Q φ₀).toLp (φ₀ : E2 → ℝ) = f from rfl, hf0, norm_zero] at hsq
    linarith
  obtain ⟨C_M, hP, -, -, -, -, -, hlip, u, ⟨hu_min, hu_pde, hu_flow⟩, -⟩ :=
    mixedOrder_parabolic_convergence_unit_laplacian (Q := Q) one_pos subset_rfl ha₁ ha₂ hθ f
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hpde0 := hu_pde φ₀; rw [hu0, inner_zero_left, ← inner_lp2_testFunctionToLp2 Q f φ₀,
      real_inner_self_eq_norm_sq, norm_testFunctionToLp2_sq] at hpde0; linarith
  exact ⟨⟨_, hx_left, ha₁_one⟩, ⟨0, mem_ball_self one_pos, Set.indicator_of_notMem (by simp) 1⟩,
    hθ_not_cont, ha₁, ha₂, ha₃, hθ, f, C_M, hP, hlip, u, hf_ne, hu_ne, hu_min, hu_pde, hu_flow 0⟩

end Papers.arxiv_2206_06895
end
