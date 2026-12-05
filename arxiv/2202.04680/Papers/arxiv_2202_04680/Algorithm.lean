module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Lifting-based variational multiclass segmentation
   algorithm: design, convergence analysis, and implementation with applications in medical
   imaging", arXiv:2202.04680 (v1), https://arxiv.org/abs/2202.04680. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_2202_04680.Discretization
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Nonlinear Primal-Dual Hybrid Gradient Algorithm for Lifted Multiclass Segmentation

Valkonen's nonlinear Primal-Dual Hybrid Gradient (PDHG) iteration, composite splitting of the
discrete reduced segmentation energy, exact Fenchel conjugate and proximal operators, and
`Algorithm 1` for Gruber, Schwab, Court, Gizewski, and Haltmeier (`arXiv:2202.04680v1`), under
standard Lean axioms.

## Main declarations

* `compositeObjective`, `proximalMap_smul_eq`, `nonlinearPDHGStep`, `nonlinearPDHGIter`: composite
  objective, step-size scaling for `TauCeti.proximalMap`, and generic nonlinear PDHG iteration.
* `DiscreteJointDual`, `pdOperator`, `pdOperatorDeriv`, `hasFDerivAt_pdOperator`, `pdFunctionalF`,
  `pdFunctionalG`, `coe_discreteReducedEnergy_eq_compositeObjective`: operator `\mathcal{K} =
  (∇, M)`, Fréchet derivative, convex lower-semicontinuous functionals, and energy splitting.
* `InDualBall2Infty`, `InDualBallInftyInfty`, `dualIndicator2Infty`, `dualIndicatorInftyInfty`,
  `fenchelConjugate_pdFunctionalF`, `projBall2InftyUnit`, `projBall2Infty`, `projBallInftyInfty`,
  `proximalMap_fenchelConjugate_pdFunctionalF`, `projDiscreteSimplex`: Fenchel conjugate, dual
  ball projections for `\mathrm{prox}_{σ \mathcal{F}^*}`, and simplex projection `P_𝔸`.
* `segmentationPDHGStep`, `segmentationPDHGIter`, `segmentationPDHGStep_eq_nonlinearPDHGStep`:
  proposed segmentation iteration (`Algorithm 1`) and exact equivalence with `nonlinearPDHGStep`.

## Source correspondence & errata

* `main.tex`, Sections 4.2–4.3 (lines 604–726,
  `\label{eq:pdhg1}`–`\label{eq:pdhg3}`).
* **Display typos in dual projections and `λ` scaling** (`arXiv:2202.04680v1`, lines 660–665):
  line 660 omits `^2` on `v₂` (`paperProj2Infty_notMem_unitBall`), line 661 omits `|·|` in `max`
  (`paperProjInftyInfty_notMem_unitBall`), and line 665 omits outer `λ` when `λ ≠ 1`
  (`paperUnscaledProxFStar_eq_of_lam_eq_one`, `paperUnscaledProxFStar_ne_proximalMap`).
* **Index and adjoint typos** (`arXiv:2202.04680v1`, lines 623, 717, 721): line 623 writes `y^n`
  instead of `y^{n+1}` (line 721 / Valkonen 2014); line 717 writes `v^{n+1}` on the RHS instead of
  `v^n` and omits `λ` scaling; line 721 writes `(DM)(u^n) w^{n+1}` without `*`.
-/

public section
noncomputable section
namespace Papers.arxiv_2202_04680
open ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Generic Nonlinear Primal-Dual Hybrid Gradient (PDHG) Framework -/

/-- Composite primal objective `F(K_op x) + G x : EReal`. -/
def compositeObjective {X Y : Type*} (K_op : X → Y) (F : Y → EReal) (G : X → EReal) (x : X) :
    EReal := F (K_op x) + G x
@[simp] theorem compositeObjective_apply {X Y : Type*} (K_op : X → Y) (F : Y → EReal)
    (G : X → EReal) (x : X) : compositeObjective K_op F G x = F (K_op x) + G x := by rfl

private lemma ereal_coe_mul_add_div {a : EReal} (ha : a ≠ ⊥) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    (c : EReal) * (a + ((b / (2 * c) : ℝ) : EReal)) = (c : EReal) * a + ((b / 2 : ℝ) : EReal) := by
  cases a using EReal.rec with
  | bot => exact False.elim (ha rfl)
  | top => rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hc, EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    field_simp [hc.ne']

/-- Step-size scaling `\mathrm{prox}_{τ \mathcal{H}}(x) = TauCeti.proximalMap H_fn τ x`. -/
theorem proximalMap_smul_eq {H : Type*} [NormedAddCommGroup H] {H_fn : H → EReal}
    (hbot : ∀ z, H_fn z ≠ ⊥) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap (fun z ↦ ((τ : ℝ) : EReal) * H_fn z) 1 x =
      TauCeti.proximalMap H_fn τ x := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hres : TauCeti.moreauYosidaResolvent (fun z ↦ ((τ : ℝ) : EReal) * H_fn z) 1 x =
      TauCeti.moreauYosidaResolvent H_fn τ x := by
    ext y; rw [TauCeti.mem_moreauYosidaResolvent_iff, TauCeti.mem_moreauYosidaResolvent_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ]
    simp only [NNReal.coe_one, mul_one, ← ereal_coe_mul_add_div (hbot y) (dist x y ^ 2) hτ',
      ← ereal_coe_mul_add_div (hbot z) (dist x z ^ 2) hτ', EReal.coe_mul_le_coe_mul_iff hτ']
  rw [TauCeti.proximalMap_def, TauCeti.proximalMap_def, hres]

section GenericPDHG
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (K_op : X → Y) (K_deriv : X → (X →L[ℝ] Y)) (F : Y → EReal) (G : X → EReal) (σ τ : ℝ≥0) (θ : ℝ)
/-- Single step `(x^n, x̄^n, y^n) ↦ (x^{n+1}, x̄^{n+1}, y^{n+1})` of Valkonen's nonlinear PDHG. -/
def nonlinearPDHGStep (state : X × X × Y) : X × X × Y :=
  let yNext := TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) F) σ
    (state.2.2 + (σ : ℝ) • K_op state.2.1)
  let xNext := TauCeti.proximalMap G τ
    (state.1 - (τ : ℝ) • ContinuousLinearMap.adjoint (K_deriv state.1) yNext)
  (xNext, xNext + θ • (xNext - state.1), yNext)
theorem nonlinearPDHGStep_def (state : X × X × Y) : nonlinearPDHGStep K_op K_deriv F G σ τ θ state =
    let yNext := TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ Y) F) σ
      (state.2.2 + (σ : ℝ) • K_op state.2.1)
    let xNext := TauCeti.proximalMap G τ
      (state.1 - (τ : ℝ) • ContinuousLinearMap.adjoint (K_deriv state.1) yNext)
    (xNext, xNext + θ • (xNext - state.1), yNext) := by rfl
/-- `n`-step iterate sequence `(x^n, x̄^n, y^n)` generated by `nonlinearPDHGStep`. -/
def nonlinearPDHGIter (init : X × X × Y) (n : ℕ) : X × X × Y :=
  (nonlinearPDHGStep K_op K_deriv F G σ τ θ)^[n] init
theorem nonlinearPDHGIter_def (init : X × X × Y) (n : ℕ) :
    nonlinearPDHGIter K_op K_deriv F G σ τ θ init n =
      (nonlinearPDHGStep K_op K_deriv F G σ τ θ)^[n] init := by rfl
@[simp] theorem nonlinearPDHGIter_zero (init : X × X × Y) :
    nonlinearPDHGIter K_op K_deriv F G σ τ θ init 0 = init := by rfl
@[simp] theorem nonlinearPDHGIter_succ (init : X × X × Y) (n : ℕ) :
    nonlinearPDHGIter K_op K_deriv F G σ τ θ init (n + 1) = nonlinearPDHGStep K_op K_deriv F G σ τ θ
      (nonlinearPDHGIter K_op K_deriv F G σ τ θ init n) := Function.iterate_succ_apply' _ n init
end GenericPDHG

/-! ### 2. Composite Splitting of the Discrete Segmentation Energy -/

/-- Joint dual Hilbert space `(ℍ × ℍ)^K × (ℍ × ℍ)^K ≅ ℍ^{2K} × ℍ^{2K}` with `ℓ₂` product norm. -/
abbrev DiscreteJointDual (K N₁ N₂ : ℕ) : Type :=
  WithLp 2 (DiscreteDualField K N₁ N₂ × DiscreteDualField K N₁ N₂)

section Splitting
variable {K N₁ N₂ : ℕ}
/-- Nonlinear primal-dual operator `\mathcal{K}(u) = (∇u, M(u)) : ℍ^K → DiscreteJointDual`. -/
def pdOperator (ε h : ℝ) (φ u : DiscreteChannels K N₁ N₂) : DiscreteJointDual K N₁ N₂ :=
  WithLp.toLp 2 (discreteMultiGrad K N₁ N₂ h u, discreteFidelityMap ε φ u)
theorem pdOperator_def (ε h : ℝ) (φ u : DiscreteChannels K N₁ N₂) : pdOperator ε h φ u =
    WithLp.toLp 2 (discreteMultiGrad K N₁ N₂ h u, discreteFidelityMap ε φ u) := by rfl
@[simp] theorem pdOperator_ofLp (ε h : ℝ) (φ u : DiscreteChannels K N₁ N₂) :
    (pdOperator ε h φ u).ofLp = (discreteMultiGrad K N₁ N₂ h u, discreteFidelityMap ε φ u) := by rfl
/-- Exact Fréchet derivative `\mathcal{K}'(u) = (∇, (DM)(u))` of `pdOperator ε h φ` at `u`. -/
def pdOperatorDeriv (ε h : ℝ) (φ u : DiscreteChannels K N₁ N₂) :
    DiscreteChannels K N₁ N₂ →L[ℝ] DiscreteJointDual K N₁ N₂ :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (DiscreteDualField K N₁ N₂)
    (DiscreteDualField K N₁ N₂)).symm.toContinuousLinearMap).comp
    ((discreteMultiGrad K N₁ N₂ h).prod (discreteFidelityDeriv ε φ u))
@[simp] theorem pdOperatorDeriv_apply (ε h : ℝ) (φ u δu : DiscreteChannels K N₁ N₂) :
    pdOperatorDeriv ε h φ u δu =
      WithLp.toLp 2 (discreteMultiGrad K N₁ N₂ h δu, discreteFidelityDeriv ε φ u δu) := by rfl
/-- Exact Fréchet differentiability of `pdOperator ε h φ` for `0 < ε`, `0 < N₁`, and `0 < N₂`. -/
theorem hasFDerivAt_pdOperator {ε : ℝ} (h : ℝ) (hε : 0 < ε) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (φ u : DiscreteChannels K N₁ N₂) :
    HasFDerivAt (pdOperator ε h φ) (pdOperatorDeriv ε h φ u) u := by
  rw [← (WithLp.prodContinuousLinearEquiv 2 ℝ (DiscreteDualField K N₁ N₂)
    (DiscreteDualField K N₁ N₂)).comp_hasFDerivAt_iff]
  exact ((discreteMultiGrad K N₁ N₂ h).hasFDerivAt.prodMk
    (hasFDerivAt_discreteFidelityMap hε hN₁ hN₂ φ u)).congr_fderiv rfl
/-- Action of the Hilbert-space adjoint `\mathcal{K}'(u)* (v, w) = ∇* v + (DM)(u)* w`. -/
@[simp] theorem adjoint_pdOperatorDeriv_apply (ε h : ℝ) (φ u : DiscreteChannels K N₁ N₂)
    (yw : DiscreteJointDual K N₁ N₂) : ContinuousLinearMap.adjoint (pdOperatorDeriv ε h φ u) yw =
      ContinuousLinearMap.adjoint (discreteMultiGrad K N₁ N₂ h) yw.ofLp.1 +
        ContinuousLinearMap.adjoint (discreteFidelityDeriv ε φ u) yw.ofLp.2 :=
  ext_inner_left ℝ fun _ ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, pdOperatorDeriv_apply, WithLp.prod_inner_apply,
      inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
/-- Dual-space functional `\mathcal{F}(v, w) = λ ‖v‖_{2, 1} + ‖w‖_{1, 1}` valued in `EReal`. -/
def pdFunctionalF (lam : ℝ) (yw : DiscreteJointDual K N₁ N₂) : EReal :=
  ((lam * discreteNorm21 yw.ofLp.1 + discreteNorm11 yw.ofLp.2 : ℝ) : EReal)
theorem pdFunctionalF_def (lam : ℝ) (yw : DiscreteJointDual K N₁ N₂) : pdFunctionalF lam yw =
    ((lam * discreteNorm21 yw.ofLp.1 + discreteNorm11 yw.ofLp.2 : ℝ) : EReal) := by rfl
/-- Primal simplex indicator functional `\mathcal{G}(u) = i_𝔸(u)` valued in `EReal`. -/
def pdFunctionalG (u : DiscreteChannels K N₁ N₂) : EReal := discreteSimplexIndicatorEReal u
theorem pdFunctionalG_def (u : DiscreteChannels K N₁ N₂) :
    pdFunctionalG u = discreteSimplexIndicatorEReal u := by rfl
@[simp] theorem pdFunctionalG_of_mem {u : DiscreteChannels K N₁ N₂}
    (hu : u ∈ discreteSimplex K N₁ N₂) : pdFunctionalG u = 0 := by
  rw [pdFunctionalG_def, ← coe_discreteSimplexIndicator, discreteSimplexIndicator_of_mem hu]; rfl
@[simp] theorem pdFunctionalG_of_notMem {u : DiscreteChannels K N₁ N₂}
    (hu : u ∉ discreteSimplex K N₁ N₂) : pdFunctionalG u = ⊤ := by
  rw [pdFunctionalG_def, ← coe_discreteSimplexIndicator, discreteSimplexIndicator_of_notMem hu]; rfl
/-- Exact composite splitting `(ℛ_{φ, λ}(u) : EReal) = \mathcal{F}(\mathcal{K}(u)) + i_𝔸(u)`. -/
theorem coe_discreteReducedEnergy_eq_compositeObjective (ε h : ℝ) (φ : DiscreteChannels K N₁ N₂)
    {lam : ℝ} (hlam : 0 ≤ lam) (u : DiscreteChannels K N₁ N₂) :
    (discreteReducedEnergy ε h φ lam u : EReal) =
      compositeObjective (pdOperator ε h φ) (pdFunctionalF lam) pdFunctionalG u := by
  by_cases hu : u ∈ discreteSimplex K N₁ N₂
  · have htv : 0 ≤ lam * ∑ k : Fin K, discreteTV N₁ N₂ h (u k) :=
      mul_nonneg hlam (Finset.sum_nonneg fun k _ ↦ discreteTV_nonneg N₁ N₂ h (u k))
    rw [discreteReducedEnergy_of_mem ε h φ hlam hu, compositeObjective_apply, pdFunctionalF_def,
      pdOperator_ofLp, discreteNorm21_multiGrad, pdFunctionalG_of_mem hu, add_zero,
      EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg htv (discreteNorm11_nonneg _))]
  · rw [discreteReducedEnergy_of_notMem ε h φ lam hu, compositeObjective_apply, pdFunctionalF_def,
      pdFunctionalG_of_notMem hu, EReal.coe_add_top]; rfl

private lemma inner_r2_le_mul_sqrt (a₁ a₂ b₁ b₂ : ℝ) :
    a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)])
private lemma sqrt_add_sq_le (a₁ a₂ b₁ b₂ : ℝ) : Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2) ≤
    Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) +
    Real.sqrt (b₁ ^ 2 + b₂ ^ 2))]
  have h1 := Real.sq_sqrt (by positivity : 0 ≤ a₁ ^ 2 + a₂ ^ 2)
  have h2 := Real.sq_sqrt (by positivity : 0 ≤ b₁ ^ 2 + b₂ ^ 2)
  exact Real.sqrt_le_sqrt (by nlinarith [inner_r2_le_mul_sqrt a₁ a₂ b₁ b₂])
private lemma sqrt_smul_sq {c : ℝ} (hc : 0 ≤ c) (a₁ a₂ : ℝ) :
    Real.sqrt ((c * a₁) ^ 2 + (c * a₂) ^ 2) = c * Real.sqrt (a₁ ^ 2 + a₂ ^ 2) := by
  rw [show (c * a₁) ^ 2 + (c * a₂) ^ 2 = c ^ 2 * (a₁ ^ 2 + a₂ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
private lemma discreteNorm21_smul {c : ℝ} (hc : 0 ≤ c) (v : DiscreteDualField K N₁ N₂) :
    discreteNorm21 (c • v) = c * discreteNorm21 v := by
  simp only [discreteNorm21_def, Finset.mul_sum, PiLp.smul_apply, WithLp.ofLp_smul, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, sqrt_smul_sq hc]
private lemma discreteNorm11_smul {c : ℝ} (hc : 0 ≤ c) (w : DiscreteDualField K N₁ N₂) :
    discreteNorm11 (c • w) = c * discreteNorm11 w := by
  simp only [discreteNorm11_def, Finset.mul_sum, PiLp.smul_apply, WithLp.ofLp_smul, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hc, mul_add]
private lemma continuous_sum_fin {X ι : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ j ∈ s, Continuous (f j)) : Continuous (fun x ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact
      (hf j (Finset.mem_insert_self j s)).add (ih fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))
/-- Properness of the dual functional `pdFunctionalF lam`. -/
theorem isProper_pdFunctionalF (lam : ℝ) :
    TauCeti.IsProper (pdFunctionalF lam (K := K) (N₁ := N₁) (N₂ := N₂)) := TauCeti.isProper_coe _
/-- Convexity of the real epigraph of `pdFunctionalF lam` for `0 ≤ lam`. -/
theorem convex_epigraph_pdFunctionalF {lam : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ {p : DiscreteJointDual K N₁ N₂ × ℝ | pdFunctionalF lam p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, pdFunctionalF_def, EReal.coe_le_coe_iff] at hp hq ⊢
  have hv : discreteNorm21 (a • p.1.ofLp.1 + b • q.1.ofLp.1) ≤
      a * discreteNorm21 p.1.ofLp.1 + b * discreteNorm21 q.1.ofLp.1 := by
    rw [← discreteNorm21_smul ha, ← discreteNorm21_smul hb, discreteNorm21_def, discreteNorm21_def,
      discreteNorm21_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ sqrt_add_sq_le _ _ _ _
  have hw : discreteNorm11 (a • p.1.ofLp.2 + b • q.1.ofLp.2) ≤
      a * discreteNorm11 p.1.ofLp.2 + b * discreteNorm11 q.1.ofLp.2 := by
    rw [← discreteNorm11_smul ha, ← discreteNorm11_smul hb, discreteNorm11_def, discreteNorm11_def,
      discreteNorm11_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := abs_add_le (((a • p.1.ofLp.2) k).ofLp.1 i) (((b • q.1.ofLp.2) k).ofLp.1 i)
    have h2 := abs_add_le (((a • p.1.ofLp.2) k).ofLp.2 i) (((b • q.1.ofLp.2) k).ofLp.2 i)
    change |((a • p.1.ofLp.2) k).ofLp.1 i + ((b • q.1.ofLp.2) k).ofLp.1 i| +
      |((a • p.1.ofLp.2) k).ofLp.2 i + ((b • q.1.ofLp.2) k).ofLp.2 i| ≤ _; linarith
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, WithLp.ofLp_add,
    WithLp.ofLp_smul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hv hlam, mul_le_mul_of_nonneg_left hp ha,
    mul_le_mul_of_nonneg_left hq hb]
/-- Lower semicontinuity of `pdFunctionalF lam`. -/
theorem lowerSemicontinuous_pdFunctionalF (lam : ℝ) :
    LowerSemicontinuous (pdFunctionalF lam (K := K) (N₁ := N₁) (N₂ := N₂)) := by
  refine Continuous.lowerSemicontinuous ?_
  have hπ := (WithLp.prodContinuousLinearEquiv 2 ℝ (DiscreteDualField K N₁ N₂)
    (DiscreteDualField K N₁ N₂)).continuous
  have hch (k : Fin K) : Continuous (fun v : DiscreteDualField K N₁ N₂ ↦ (v k).ofLp) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (DiscreteImage N₁ N₂)
      (DiscreteImage N₁ N₂)).continuous.comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ DiscreteVectorField N₁ N₂) k).continuous
  have hpx (i : Fin N₁ × Fin N₂) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N₁ × Fin N₂ ↦ ℝ) i).continuous
  have hc21 : Continuous (discreteNorm21 (K := K) (N₁ := N₁) (N₂ := N₂)) := by
    rw [funext fun v ↦ discreteNorm21_def v]
    exact continuous_sum_fin _ fun k _ ↦ continuous_sum_fin _ fun i _ ↦ Real.continuous_sqrt.comp
      ((((hpx i).comp (continuous_fst.comp (hch k))).pow 2).add
        (((hpx i).comp (continuous_snd.comp (hch k))).pow 2))
  have hc11 : Continuous (discreteNorm11 (K := K) (N₁ := N₁) (N₂ := N₂)) := by
    rw [funext fun w ↦ discreteNorm11_def w]
    exact continuous_sum_fin _ fun k _ ↦ continuous_sum_fin _ fun i _ ↦
      (continuous_abs.comp ((hpx i).comp (continuous_fst.comp (hch k)))).add
        (continuous_abs.comp ((hpx i).comp (continuous_snd.comp (hch k))))
  exact continuous_coe_real_ereal.comp
    ((continuous_const.mul (hc21.comp (continuous_fst.comp hπ))).add
      (hc11.comp (continuous_snd.comp hπ)))
/-- Properness of `pdFunctionalG = i_𝔸` whenever `0 < K`. -/
theorem isProper_pdFunctionalG (hK : 0 < K) :
    TauCeti.IsProper (pdFunctionalG (K := K) (N₁ := N₁) (N₂ := N₂)) := by
  have heq : (pdFunctionalG (K := K) (N₁ := N₁) (N₂ := N₂)) = fun u ↦
      @ite EReal (u ∈ discreteSimplex K N₁ N₂) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤ := by
    ext u; rw [pdFunctionalG_def, discreteSimplexIndicatorEReal_def, EReal.coe_zero]
  rw [heq]
  exact @TauCeti.isProper_ite _ _ (Classical.decPred _) (discreteSimplex_nonempty hK) (fun _ ↦ 0)
end Splitting

/-- Convexity of the real epigraph of `pdFunctionalG = i_𝔸`. -/
theorem convex_epigraph_pdFunctionalG (K N₁ N₂ : ℕ) :
    Convex ℝ {p : DiscreteChannels K N₁ N₂ × ℝ | pdFunctionalG p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab; simp only [Set.mem_ofPred_eq] at hp hq ⊢
  by_cases hp₁ : p.1 ∈ discreteSimplex K N₁ N₂; swap
  · rw [pdFunctionalG_of_notMem hp₁] at hp; exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp hp))
  by_cases hq₁ : q.1 ∈ discreteSimplex K N₁ N₂; swap
  · rw [pdFunctionalG_of_notMem hq₁] at hq; exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp hq))
  simp only [pdFunctionalG_of_mem hp₁, pdFunctionalG_of_mem hq₁, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    pdFunctionalG_of_mem (convex_discreteSimplex K N₁ N₂ hp₁ hq₁ ha hb hab), ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
/-- Lower semicontinuity of `pdFunctionalG = i_𝔸`. -/
theorem lowerSemicontinuous_pdFunctionalG (K N₁ N₂ : ℕ) :
    LowerSemicontinuous (pdFunctionalG (K := K) (N₁ := N₁) (N₂ := N₂)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; classical
  by_cases hy_top : y = ⊤
  · subst hy_top
    rw [show pdFunctionalG ⁻¹' Set.Iic (⊤ : EReal) = (Set.univ : Set (DiscreteChannels K N₁ N₂))
      from Set.eq_univ_of_forall fun u ↦ show pdFunctionalG u ≤ ⊤ from le_top]; exact isClosed_univ
  · by_cases hy0 : (0 : EReal) ≤ y
    · rw [show pdFunctionalG ⁻¹' Set.Iic y = discreteSimplex K N₁ N₂ by
        ext u; by_cases hu : u ∈ discreteSimplex K N₁ N₂ <;> simp [hu, hy0, hy_top]]
      exact isClosed_discreteSimplex K N₁ N₂
    · rw [show pdFunctionalG ⁻¹' Set.Iic y = ∅ by ext u; by_cases hu : u ∈ discreteSimplex K N₁ N₂
        <;> simp [hu, hy0, top_le_iff.not.mpr hy_top]]; exact isClosed_empty

/-! ### 3. Exact Fenchel Conjugate `\mathcal{F}^*` -/

section DualConjugateAndProx
variable {K N₁ N₂ : ℕ}
/-- Membership in the radius-`r` mixed `(2, ∞)` dual ball on `(ℍ × ℍ)^K`. -/
def InDualBall2Infty (r : ℝ) (v : DiscreteDualField K N₁ N₂) : Prop :=
  ∀ k i, Real.sqrt (((v k).ofLp.1 i) ^ 2 + ((v k).ofLp.2 i) ^ 2) ≤ r
theorem inDualBall2Infty_iff {r : ℝ} {v : DiscreteDualField K N₁ N₂} :
    InDualBall2Infty r v ↔
      ∀ k i, Real.sqrt (((v k).ofLp.1 i) ^ 2 + ((v k).ofLp.2 i) ^ 2) ≤ r := by rfl
/-- Membership in the unit `(∞, ∞)` dual ball on `(ℍ × ℍ)^K`. -/
def InDualBallInftyInfty (w : DiscreteDualField K N₁ N₂) : Prop :=
  ∀ k i, |(w k).ofLp.1 i| ≤ 1 ∧ |(w k).ofLp.2 i| ≤ 1
theorem inDualBallInftyInfty_iff {w : DiscreteDualField K N₁ N₂} :
    InDualBallInftyInfty w ↔ ∀ k i, |(w k).ofLp.1 i| ≤ 1 ∧ |(w k).ofLp.2 i| ≤ 1 := by rfl
/-- Extended-real indicator function of the radius-`r` `(2, ∞)` dual ball. -/
def dualIndicator2Infty (r : ℝ) (v : DiscreteDualField K N₁ N₂) : EReal :=
  @ite EReal (InDualBall2Infty r v) (Classical.propDecidable _) 0 ⊤
@[simp] theorem dualIndicator2Infty_of_mem {r : ℝ} {v : DiscreteDualField K N₁ N₂}
    (hv : InDualBall2Infty r v) : dualIndicator2Infty r v = 0 := by
  classical simp only [dualIndicator2Infty, hv, ↓reduceIte]
@[simp] theorem dualIndicator2Infty_of_notMem {r : ℝ} {v : DiscreteDualField K N₁ N₂}
    (hv : ¬ InDualBall2Infty r v) : dualIndicator2Infty r v = ⊤ := by
  classical simp only [dualIndicator2Infty, hv, ↓reduceIte]
/-- Extended-real indicator function `i_{∞, ∞}` of the unit `(∞, ∞)` dual ball. -/
def dualIndicatorInftyInfty (w : DiscreteDualField K N₁ N₂) : EReal :=
  @ite EReal (InDualBallInftyInfty w) (Classical.propDecidable _) 0 ⊤
@[simp] theorem dualIndicatorInftyInfty_of_mem {w : DiscreteDualField K N₁ N₂}
    (hw : InDualBallInftyInfty w) : dualIndicatorInftyInfty w = 0 := by
  classical simp only [dualIndicatorInftyInfty, hw, ↓reduceIte]
@[simp] theorem dualIndicatorInftyInfty_of_notMem {w : DiscreteDualField K N₁ N₂}
    (hw : ¬ InDualBallInftyInfty w) : dualIndicatorInftyInfty w = ⊤ := by
  classical simp only [dualIndicatorInftyInfty, hw, ↓reduceIte]
/-- For `0 < λ`, `v` lies in the radius-`λ` `(2, ∞)` ball iff `λ⁻¹ • v` lies in the unit ball. -/
theorem inDualBall2Infty_iff_inv_smul {lam : ℝ} (hlam : 0 < lam) (v : DiscreteDualField K N₁ N₂) :
    InDualBall2Infty lam v ↔ InDualBall2Infty 1 (lam⁻¹ • v) :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ by
    simp only [PiLp.smul_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      sqrt_smul_sq (inv_nonneg.mpr hlam.le), inv_mul_le_iff₀ hlam, mul_one]
/-- Rescaling identity `dualIndicator2Infty λ v = i_{2, ∞}(v / λ)` for `0 < λ`. -/
theorem dualIndicator2Infty_eq_unit_inv_smul {lam : ℝ} (hlam : 0 < lam)
    (v : DiscreteDualField K N₁ N₂) :
    dualIndicator2Infty lam v = dualIndicator2Infty 1 (lam⁻¹ • v) := by
  by_cases hv : InDualBall2Infty lam v
  · rw [dualIndicator2Infty_of_mem hv,
      dualIndicator2Infty_of_mem ((inDualBall2Infty_iff_inv_smul hlam v).mp hv)]
  · rw [dualIndicator2Infty_of_notMem hv,
      dualIndicator2Infty_of_notMem (hv ∘ (inDualBall2Infty_iff_inv_smul hlam v).mpr)]

private theorem discreteDualField_inner_apply (p q : DiscreteDualField K N₁ N₂) :
    ⟪p, q⟫_ℝ = ∑ k : Fin K, ∑ i : Fin N₁ × Fin N₂,
      ((p k).ofLp.1 i * (q k).ofLp.1 i + (p k).ofLp.2 i * (q k).ofLp.2 i) := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [WithLp.prod_inner_apply, discreteImage_inner_apply, discreteImage_inner_apply,
    ← Finset.sum_add_distrib]
private def singleDualVec (k₀ : Fin K) (i₀ : Fin N₁ × Fin N₂) (a b : ℝ) :
    DiscreteDualField K N₁ N₂ :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2 (WithLp.toLp 2 fun i ↦ if k = k₀ ∧ i = i₀ then a else 0,
    WithLp.toLp 2 fun i ↦ if k = k₀ ∧ i = i₀ then b else 0)
private lemma singleDualVec_eval (k₀ : Fin K) (i₀ : Fin N₁ × Fin N₂) (a b : ℝ)
    (q : DiscreteDualField K N₁ N₂) :
    ⟪singleDualVec k₀ i₀ a b, q⟫_ℝ = a * (q k₀).ofLp.1 i₀ + b * (q k₀).ofLp.2 i₀ ∧
      discreteNorm21 (singleDualVec k₀ i₀ a b) = Real.sqrt (a ^ 2 + b ^ 2) ∧
      discreteNorm11 (singleDualVec k₀ i₀ a b) = |a| + |b| := by
  have hsum (g : Fin K → Fin N₁ × Fin N₂ → ℝ) (hz : ∀ k i, ¬ (k = k₀ ∧ i = i₀) → g k i = 0) :
      (∑ k : Fin K, ∑ i : Fin N₁ × Fin N₂, g k i) = g k₀ i₀ := by
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ Finset.sum_eq_zero fun i _ ↦ hz k i fun h ↦ hk h.1)
      (fun hk ↦ False.elim (hk (Finset.mem_univ k₀)))]
    exact Finset.sum_eq_single i₀ (fun i _ hi ↦ hz k₀ i fun h ↦ hi h.2)
      fun hi ↦ False.elim (hi (Finset.mem_univ i₀))
  refine ⟨?_, ?_, ?_⟩
  · rw [discreteDualField_inner_apply, hsum _ fun k i h ↦ by simp [singleDualVec, h]]
    simp [singleDualVec]
  · rw [discreteNorm21_def, hsum _ fun k i h ↦ by simp [singleDualVec, h]]; simp [singleDualVec]
  · rw [discreteNorm11_def, hsum _ fun k i h ↦ by simp [singleDualVec, h]]; simp [singleDualVec]
private lemma dualIndicators_eq_top {r : ℝ} {v w : DiscreteDualField K N₁ N₂}
    (h : ¬ (InDualBall2Infty r v ∧ InDualBallInftyInfty w)) :
    dualIndicator2Infty r v + dualIndicatorInftyInfty w = ⊤ := by
  by_cases hv : InDualBall2Infty r v
  · rw [dualIndicator2Infty_of_mem hv, dualIndicatorInftyInfty_of_notMem fun hw ↦ h ⟨hv, hw⟩,
      zero_add]
  · rw [dualIndicator2Infty_of_notMem hv]
    by_cases hw : InDualBallInftyInfty w
    · rw [dualIndicatorInftyInfty_of_mem hw, add_zero]
    · rw [dualIndicatorInftyInfty_of_notMem hw]; rfl
private lemma fenchelConjugate_pdFunctionalF_eq_top_of_lt {lam : ℝ}
    {xz yw : DiscreteJointDual K N₁ N₂}
    (hlt : lam * discreteNorm21 xz.ofLp.1 + discreteNorm11 xz.ofLp.2 < ⟪xz, yw⟫_ℝ) :
    TauCeti.fenchelConjugate (innerₗ (DiscreteJointDual K N₁ N₂)) (pdFunctionalF lam) yw = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]; intro r
  set δ := ⟪xz, yw⟫_ℝ - (lam * discreteNorm21 xz.ofLp.1 + discreteNorm11 xz.ofLp.2)
  have hδ : 0 < δ := sub_pos.mpr hlt; set t := max 0 ((r + 1) / δ)
  have ht : 0 ≤ t := le_max_left _ _
  refine lt_of_lt_of_le ?_ (TauCeti.sub_le_fenchelConjugate _ (pdFunctionalF lam) (t • xz) yw)
  rw [innerₗ_apply_apply, real_inner_smul_left, pdFunctionalF_def, WithLp.ofLp_smul, Prod.smul_fst,
    Prod.smul_snd, discreteNorm21_smul ht, discreteNorm11_smul ht, ← EReal.coe_sub,
    EReal.coe_lt_coe_iff]
  linarith [(div_le_iff₀ hδ).mp (le_max_right 0 ((r + 1) / δ))]
/-- Exact Fenchel conjugate `\mathcal{F}^*(v, w) = dualIndicator2Infty λ v + i_{∞, ∞}(w)`. -/
theorem fenchelConjugate_pdFunctionalF {lam : ℝ} (hlam : 0 ≤ lam)
    (yw : DiscreteJointDual K N₁ N₂) :
    TauCeti.fenchelConjugate (innerₗ (DiscreteJointDual K N₁ N₂)) (pdFunctionalF lam) yw =
      dualIndicator2Infty lam yw.ofLp.1 + dualIndicatorInftyInfty yw.ofLp.2 := by
  have h21_0 : discreteNorm21 (0 : DiscreteDualField K N₁ N₂) = 0 := by simp [discreteNorm21_def]
  have h11_0 : discreteNorm11 (0 : DiscreteDualField K N₁ N₂) = 0 := by simp [discreteNorm11_def]
  by_cases hv : InDualBall2Infty lam yw.ofLp.1
  · by_cases hw : InDualBallInftyInfty yw.ofLp.2
    · rw [dualIndicator2Infty_of_mem hv, dualIndicatorInftyInfty_of_mem hw, add_zero]
      refine le_antisymm (TauCeti.fenchelConjugate_le _ fun xz ↦ ?_) ?_
      · rw [innerₗ_apply_apply, WithLp.prod_inner_apply, pdFunctionalF_def, ← EReal.coe_sub,
          ← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos]
        have h1 : ⟪xz.ofLp.1, yw.ofLp.1⟫_ℝ ≤ lam * discreteNorm21 xz.ofLp.1 := by
          rw [discreteDualField_inner_apply, discreteNorm21_def, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hnn := Real.sqrt_nonneg (((xz.ofLp.1 k).ofLp.1 i) ^ 2 + ((xz.ofLp.1 k).ofLp.2 i) ^ 2)
          linarith [inner_r2_le_mul_sqrt ((xz.ofLp.1 k).ofLp.1 i) ((xz.ofLp.1 k).ofLp.2 i)
            ((yw.ofLp.1 k).ofLp.1 i) ((yw.ofLp.1 k).ofLp.2 i),
            mul_le_mul_of_nonneg_left (hv k i) hnn]
        have h2 : ⟪xz.ofLp.2, yw.ofLp.2⟫_ℝ ≤ discreteNorm11 xz.ofLp.2 := by
          rw [discreteDualField_inner_apply, discreteNorm11_def]
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          have ha := (le_abs_self ((xz.ofLp.2 k).ofLp.1 i * (yw.ofLp.2 k).ofLp.1 i)).trans
            ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (hw k i).1))
          have hb := (le_abs_self ((xz.ofLp.2 k).ofLp.2 i * (yw.ofLp.2 k).ofLp.2 i)).trans
            ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (hw k i).2))
          linarith
        linarith
      · simpa [innerₗ_apply_apply, pdFunctionalF_def, h21_0, h11_0] using
          TauCeti.sub_le_fenchelConjugate (innerₗ (DiscreteJointDual K N₁ N₂)) (pdFunctionalF lam)
            0 yw
    · rw [dualIndicators_eq_top fun h ↦ hw h.2]; rw [inDualBallInftyInfty_iff] at hw
      push Not at hw; obtain ⟨k₀, i₀, hki⟩ := hw
      have hel (a b : ℝ)
          (h : |a| + |b| < a * (yw.ofLp.2 k₀).ofLp.1 i₀ + b * (yw.ofLp.2 k₀).ofLp.2 i₀) :
          TauCeti.fenchelConjugate (innerₗ (DiscreteJointDual K N₁ N₂)) (pdFunctionalF lam) yw =
            ⊤ := by
        obtain ⟨hin, _, hn11⟩ := singleDualVec_eval k₀ i₀ a b yw.ofLp.2
        refine fenchelConjugate_pdFunctionalF_eq_top_of_lt
          (xz := WithLp.toLp 2 (0, singleDualVec k₀ i₀ a b)) ?_
        rw [WithLp.prod_inner_apply]; simpa only [inner_zero_left, zero_add, h21_0, mul_zero, hin,
          hn11] using h
      by_cases h1 : 1 < |(yw.ofLp.2 k₀).ofLp.1 i₀|
      · exact hel ((yw.ofLp.2 k₀).ofLp.1 i₀) 0
          (by rw [abs_zero]; nlinarith [sq_abs ((yw.ofLp.2 k₀).ofLp.1 i₀)])
      · exact hel 0 ((yw.ofLp.2 k₀).ofLp.2 i₀)
          (by rw [abs_zero]; nlinarith [hki (le_of_not_gt h1), sq_abs ((yw.ofLp.2 k₀).ofLp.2 i₀)])
  · rw [dualIndicators_eq_top fun h ↦ hv h.1]; rw [inDualBall2Infty_iff] at hv
    push Not at hv; obtain ⟨k₀, i₀, hs⟩ := hv
    set a := (yw.ofLp.1 k₀).ofLp.1 i₀; set b := (yw.ofLp.1 k₀).ofLp.2 i₀
    obtain ⟨hin, hn21, _⟩ := singleDualVec_eval k₀ i₀ a b yw.ofLp.1
    refine fenchelConjugate_pdFunctionalF_eq_top_of_lt
      (xz := WithLp.toLp 2 (singleDualVec k₀ i₀ a b, 0)) ?_
    rw [WithLp.prod_inner_apply]; simp only [inner_zero_left, add_zero, h11_0, hin, hn21]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2),
      mul_lt_mul_of_pos_right hs (lt_of_le_of_lt hlam hs)]
/-- Rescaled Fenchel conjugate `\mathcal{F}^*(v, w) = i_{2, ∞}(v / λ) + i_{∞, ∞}(w)` for `0 < λ`. -/
theorem fenchelConjugate_pdFunctionalF_div {lam : ℝ} (hlam : 0 < lam)
    (yw : DiscreteJointDual K N₁ N₂) :
    TauCeti.fenchelConjugate (innerₗ (DiscreteJointDual K N₁ N₂)) (pdFunctionalF lam) yw =
      dualIndicator2Infty 1 (lam⁻¹ • yw.ofLp.1) + dualIndicatorInftyInfty yw.ofLp.2 := by
  rw [fenchelConjugate_pdFunctionalF hlam.le, dualIndicator2Infty_eq_unit_inv_smul hlam]

/-! ### 4. Exact Proximal Operators and Display-Formula Counterexamples -/

/-- Pointwise Euclidean projection `P_{2, ∞}` onto the unit `(2, ∞)` dual ball on `(ℍ × ℍ)^K`. -/
def projBall2InftyUnit (v : DiscreteDualField K N₁ N₂) : DiscreteDualField K N₁ N₂ :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2
    (WithLp.toLp 2 fun i ↦
      (v k).ofLp.1 i / max 1 (Real.sqrt (((v k).ofLp.1 i) ^ 2 + ((v k).ofLp.2 i) ^ 2)),
     WithLp.toLp 2 fun i ↦
      (v k).ofLp.2 i / max 1 (Real.sqrt (((v k).ofLp.1 i) ^ 2 + ((v k).ofLp.2 i) ^ 2)))
theorem projBall2InftyUnit_fst_apply (v : DiscreteDualField K N₁ N₂) (k : Fin K)
    (i : Fin N₁ × Fin N₂) : (projBall2InftyUnit v k).ofLp.1 i =
      (v k).ofLp.1 i / max 1 (Real.sqrt (((v k).ofLp.1 i) ^ 2 + ((v k).ofLp.2 i) ^ 2)) := by rfl
theorem projBall2InftyUnit_snd_apply (v : DiscreteDualField K N₁ N₂) (k : Fin K)
    (i : Fin N₁ × Fin N₂) : (projBall2InftyUnit v k).ofLp.2 i =
      (v k).ofLp.2 i / max 1 (Real.sqrt (((v k).ofLp.1 i) ^ 2 + ((v k).ofLp.2 i) ^ 2)) := by rfl
/-- Radius-`λ` `(2, ∞)` dual ball projection `λ P_{2, ∞}(v / λ)` on `(ℍ × ℍ)^K`. -/
def projBall2Infty (lam : ℝ) (v : DiscreteDualField K N₁ N₂) : DiscreteDualField K N₁ N₂ :=
  lam • projBall2InftyUnit (lam⁻¹ • v)
theorem projBall2Infty_def (lam : ℝ) (v : DiscreteDualField K N₁ N₂) :
    projBall2Infty lam v = lam • projBall2InftyUnit (lam⁻¹ • v) := by rfl
@[simp] theorem projBall2Infty_one (v : DiscreteDualField K N₁ N₂) :
    projBall2Infty 1 v = projBall2InftyUnit v := by simp [projBall2Infty]
/-- Pointwise projection `P_{∞, ∞}` onto the unit `(∞, ∞)` dual ball on `(ℍ × ℍ)^K`. -/
def projBallInftyInfty (w : DiscreteDualField K N₁ N₂) : DiscreteDualField K N₁ N₂ :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2
    (WithLp.toLp 2 fun i ↦ (w k).ofLp.1 i / max 1 |(w k).ofLp.1 i|,
     WithLp.toLp 2 fun i ↦ (w k).ofLp.2 i / max 1 |(w k).ofLp.2 i|)
theorem projBallInftyInfty_fst_apply (w : DiscreteDualField K N₁ N₂) (k : Fin K)
    (i : Fin N₁ × Fin N₂) :
    (projBallInftyInfty w k).ofLp.1 i = (w k).ofLp.1 i / max 1 |(w k).ofLp.1 i| := by rfl
theorem projBallInftyInfty_snd_apply (w : DiscreteDualField K N₁ N₂) (k : Fin K)
    (i : Fin N₁ × Fin N₂) :
    (projBallInftyInfty w k).ofLp.2 i = (w k).ofLp.2 i / max 1 |(w k).ofLp.2 i| := by rfl

private lemma proj_r2_unit_mem_and_le (y₁ y₂ z₁ z₂ : ℝ) (hz : Real.sqrt (z₁ ^ 2 + z₂ ^ 2) ≤ 1) :
    let m := max 1 (Real.sqrt (y₁ ^ 2 + y₂ ^ 2))
    Real.sqrt ((y₁ / m) ^ 2 + (y₂ / m) ^ 2) ≤ 1 ∧
      (y₁ - y₁ / m) ^ 2 + (y₂ - y₂ / m) ^ 2 ≤ (y₁ - z₁) ^ 2 + (y₂ - z₂) ^ 2 := by
  intro m; set n := Real.sqrt (y₁ ^ 2 + y₂ ^ 2)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left 1 n)
  have hn_sq : n ^ 2 = y₁ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hp_norm : Real.sqrt ((y₁ / m) ^ 2 + (y₂ / m) ^ 2) = n / m := by
    rw [div_eq_inv_mul, div_eq_inv_mul y₂, sqrt_smul_sq (inv_nonneg.mpr hm_pos.le),
      ← div_eq_inv_mul]
  refine ⟨hp_norm.trans_le ((div_le_one hm_pos).mpr (le_max_right 1 n)), ?_⟩
  by_cases hn1 : n ≤ 1
  · rw [show m = 1 from max_eq_left hn1, div_one, div_one, sub_self, sub_self]
    nlinarith [sq_nonneg (y₁ - z₁), sq_nonneg (y₂ - z₂)]
  · push Not at hn1; have hmn : m = n := max_eq_right hn1.le; set p₁ := y₁ / m; set p₂ := y₂ / m
    have hn_ne : n ≠ 0 := (zero_lt_one.trans hn1).ne'
    have hp_sq : p₁ ^ 2 + p₂ ^ 2 = 1 := by
      simp only [p₁, p₂, hmn, div_pow, ← add_div, ← hn_sq]; exact div_self (pow_ne_zero 2 hn_ne)
    have hpz : p₁ * z₁ + p₂ * z₂ ≤ 1 := by
      have hcs := inner_r2_le_mul_sqrt p₁ p₂ z₁ z₂
      rw [hp_sq, Real.sqrt_one, one_mul] at hcs; exact hcs.trans hz
    have hy1 : y₁ = n * p₁ := by simp only [p₁, hmn, mul_div_cancel₀ _ hn_ne]
    have hy2 : y₂ = n * p₂ := by simp only [p₂, hmn, mul_div_cancel₀ _ hn_ne]
    have hident : (y₁ - z₁) ^ 2 + (y₂ - z₂) ^ 2 - ((y₁ - p₁) ^ 2 + (y₂ - p₂) ^ 2) =
        (p₁ - z₁) ^ 2 + (p₂ - z₂) ^ 2 + 2 * (n - 1) * (p₁ ^ 2 + p₂ ^ 2 - (p₁ * z₁ + p₂ * z₂)) := by
      (conv_lhs => rw [hy1, hy2]); ring
    rw [hp_sq] at hident; nlinarith [sq_nonneg (p₁ - z₁), sq_nonneg (p₂ - z₂),
      mul_nonneg (sub_nonneg.mpr hn1.le) (sub_nonneg.mpr hpz)]
private lemma proj_interval_unit_mem_and_le (t s : ℝ) (hs : |s| ≤ 1) :
    |(t / max 1 |t|)| ≤ 1 ∧ (t - t / max 1 |t|) ^ 2 ≤ (t - s) ^ 2 := by
  simpa [Real.sqrt_sq_eq_abs] using
    proj_r2_unit_mem_and_le t 0 s 0 (by simpa [Real.sqrt_sq_eq_abs] using hs)
/-- `projBall2InftyUnit v` always lies in the unit `(2, ∞)` dual ball. -/
theorem projBall2InftyUnit_mem (v : DiscreteDualField K N₁ N₂) :
    InDualBall2Infty 1 (projBall2InftyUnit v) := fun k i ↦
  (proj_r2_unit_mem_and_le ((v k).ofLp.1 i) ((v k).ofLp.2 i) 0 0 (by simp)).1
/-- `projBallInftyInfty w` always lies in the unit `(∞, ∞)` dual ball. -/
theorem projBallInftyInfty_mem (w : DiscreteDualField K N₁ N₂) :
    InDualBallInftyInfty (projBallInftyInfty w) := fun k i ↦
  ⟨(proj_interval_unit_mem_and_le ((w k).ofLp.1 i) 0 (by simp)).1,
   (proj_interval_unit_mem_and_le ((w k).ofLp.2 i) 0 (by simp)).1⟩
private lemma norm_sq_jointDual (x : DiscreteJointDual K N₁ N₂) :
    ‖x‖ ^ 2 = (∑ k : Fin K, ∑ i : Fin N₁ × Fin N₂,
        (((x.ofLp.1 k).ofLp.1 i) ^ 2 + ((x.ofLp.1 k).ofLp.2 i) ^ 2)) +
      (∑ k : Fin K, ∑ i : Fin N₁ × Fin N₂,
        (((x.ofLp.2 k).ofLp.1 i) ^ 2 + ((x.ofLp.2 k).ofLp.2 i) ^ 2)) := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, discreteDualField_inner_apply,
    discreteDualField_inner_apply]; simp only [sq]
/-- Closed-form proximal operator `\mathrm{prox}_{σ \mathcal{F}^*}(v, w) =
(λ P_{2, ∞}(v / λ), P_{∞, ∞}(w))` for `0 < λ` and `0 < σ`. -/
theorem proximalMap_fenchelConjugate_pdFunctionalF {lam : ℝ} (hlam : 0 < lam) {σ : ℝ≥0}
    (hσ : 0 < σ) (yw : DiscreteJointDual K N₁ N₂) :
    TauCeti.proximalMap
      (TauCeti.fenchelConjugate (innerₗ (DiscreteJointDual K N₁ N₂)) (pdFunctionalF lam)) σ yw =
      WithLp.toLp 2 (lam • projBall2InftyUnit (lam⁻¹ • yw.ofLp.1),
        projBallInftyInfty yw.ofLp.2) := by
  have hφ : TauCeti.IsProper
      (TauCeti.fenchelConjugate (innerₗ (DiscreteJointDual K N₁ N₂)) (pdFunctionalF lam)) :=
    TauCeti.isProper_fenchelConjugate_innerₗ (isProper_pdFunctionalF lam)
      (convex_epigraph_pdFunctionalF hlam.le) (lowerSemicontinuous_pdFunctionalF lam)
  set p : DiscreteJointDual K N₁ N₂ :=
    WithLp.toLp 2 (lam • projBall2InftyUnit (lam⁻¹ • yw.ofLp.1), projBallInftyInfty yw.ofLp.2)
  refine ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ
    (TauCeti.convex_epigraph_fenchelConjugate _ _)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _) hσ).mpr ?_).symm
  rw [TauCeti.mem_moreauYosidaResolvent_iff]; refine ⟨edist_ne_top yw p, fun z _ ↦ ?_⟩
  have hp1 : InDualBall2Infty lam p.ofLp.1 := (inDualBall2Infty_iff_inv_smul hlam _).mpr <| by
    simpa [p, inv_smul_smul₀ hlam.ne'] using projBall2InftyUnit_mem (lam⁻¹ • yw.ofLp.1)
  rw [fenchelConjugate_pdFunctionalF hlam.le p, fenchelConjugate_pdFunctionalF hlam.le z,
    dualIndicator2Infty_of_mem hp1, dualIndicatorInftyInfty_of_mem (projBallInftyInfty_mem _),
    add_zero, zero_add]
  by_cases hz : InDualBall2Infty lam z.ofLp.1 ∧ InDualBallInftyInfty z.ofLp.2
  · rw [dualIndicator2Infty_of_mem hz.1, dualIndicatorInftyInfty_of_mem hz.2, add_zero, zero_add,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ, EReal.coe_le_coe_iff,
      dist_eq_norm, dist_eq_norm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [norm_sq_jointDual (yw - p), norm_sq_jointDual (yw - z)]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_)
      (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_)
    · have hmul := mul_le_mul_of_nonneg_left
        (proj_r2_unit_mem_and_le (lam⁻¹ * (yw.ofLp.1 k).ofLp.1 i) (lam⁻¹ * (yw.ofLp.1 k).ofLp.2 i)
          (lam⁻¹ * (z.ofLp.1 k).ofLp.1 i) (lam⁻¹ * (z.ofLp.1 k).ofLp.2 i)
          ((inDualBall2Infty_iff_inv_smul hlam z.ofLp.1).mp hz.1 k i)).2 (sq_nonneg lam)
      simp only [p, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply, PiLp.smul_apply,
        WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, projBall2InftyUnit_fst_apply,
        projBall2InftyUnit_snd_apply, smul_eq_mul]
      have hsc (a₁ a₂ b₁ b₂ : ℝ) : (a₁ - lam * b₁) ^ 2 + (a₂ - lam * b₂) ^ 2 =
          lam ^ 2 * ((lam⁻¹ * a₁ - b₁) ^ 2 + (lam⁻¹ * a₂ - b₂) ^ 2) := by field_simp [hlam.ne']
      rw [hsc, show (z.ofLp.1 k).ofLp.1 i = lam * (lam⁻¹ * (z.ofLp.1 k).ofLp.1 i) by
          field_simp [hlam.ne'],
        show (z.ofLp.1 k).ofLp.2 i = lam * (lam⁻¹ * (z.ofLp.1 k).ofLp.2 i) by
          field_simp [hlam.ne'], hsc]; exact hmul
    · simp only [p, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply,
        projBallInftyInfty_fst_apply, projBallInftyInfty_snd_apply]
      linarith [(proj_interval_unit_mem_and_le ((yw.ofLp.2 k).ofLp.1 i)
        ((z.ofLp.2 k).ofLp.1 i) (hz.2 k i).1).2,
        (proj_interval_unit_mem_and_le ((yw.ofLp.2 k).ofLp.2 i)
        ((z.ofLp.2 k).ofLp.2 i) (hz.2 k i).2).2]
  · rw [dualIndicators_eq_top hz, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ yw z,
      EReal.top_add_coe]; exact le_top

/-- Pointwise expression dividing `v` by `max 1 √(v₁² + v₂)` without squaring the second
component `v₂`. -/
def paperProj2Infty (v : DiscreteDualField K N₁ N₂) : DiscreteDualField K N₁ N₂ :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2
    (WithLp.toLp 2 fun i ↦
      (v k).ofLp.1 i / max 1 (Real.sqrt (((v k).ofLp.1 i) ^ 2 + (v k).ofLp.2 i)),
     WithLp.toLp 2 fun i ↦
      (v k).ofLp.2 i / max 1 (Real.sqrt (((v k).ofLp.1 i) ^ 2 + (v k).ofLp.2 i)))
/-- Pointwise expression dividing `w_j` by `max 1 w_j` without taking absolute values `|w_j|`. -/
def paperProjInftyInfty (w : DiscreteDualField K N₁ N₂) : DiscreteDualField K N₁ N₂ :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2
    (WithLp.toLp 2 fun i ↦ (w k).ofLp.1 i / max 1 ((w k).ofLp.1 i),
     WithLp.toLp 2 fun i ↦ (w k).ofLp.2 i / max 1 ((w k).ofLp.2 i))
/-- Unscaled dual proximal candidate `(P_{2, ∞}(v / λ), P_{∞, ∞}(w))` omitting outer `λ`. -/
def paperUnscaledProxFStar (lam : ℝ) (yw : DiscreteJointDual K N₁ N₂) : DiscreteJointDual K N₁ N₂ :=
  WithLp.toLp 2 (projBall2InftyUnit (lam⁻¹ • yw.ofLp.1), projBallInftyInfty yw.ofLp.2)
/-- When `λ = 1` and `0 < σ`, `paperUnscaledProxFStar 1` agrees with `TauCeti.proximalMap`. -/
theorem paperUnscaledProxFStar_eq_of_lam_eq_one {σ : ℝ≥0} (hσ : 0 < σ)
    (yw : DiscreteJointDual K N₁ N₂) : paperUnscaledProxFStar 1 yw = TauCeti.proximalMap
      (TauCeti.fenchelConjugate (innerₗ (DiscreteJointDual K N₁ N₂)) (pdFunctionalF 1)) σ yw := by
  rw [proximalMap_fenchelConjugate_pdFunctionalF zero_lt_one hσ]; simp [paperUnscaledProxFStar]
/-- Orthogonal projection `P_𝔸 : ℍ^K → ℍ^K` onto `discreteSimplex K N₁ N₂` (`0 < K`). -/
def projDiscreteSimplex (hK : 0 < K) (u : DiscreteChannels K N₁ N₂) : DiscreteChannels K N₁ N₂ :=
  Set.Nonempty.some (TauCeti.existsUnique_mem_moreauYosidaResolvent (isProper_pdFunctionalG hK)
    (convex_epigraph_pdFunctionalG K N₁ N₂) (lowerSemicontinuous_pdFunctionalG K N₁ N₂)
    zero_lt_one u).exists
@[simp] theorem projDiscreteSimplex_eq_proximalMap_one (hK : 0 < K)
    (u : DiscreteChannels K N₁ N₂) :
    projDiscreteSimplex hK u = TauCeti.proximalMap pdFunctionalG 1 u := by
  have hne : (TauCeti.moreauYosidaResolvent pdFunctionalG 1 u).Nonempty :=
    (TauCeti.existsUnique_mem_moreauYosidaResolvent (isProper_pdFunctionalG hK)
      (convex_epigraph_pdFunctionalG K N₁ N₂) (lowerSemicontinuous_pdFunctionalG K N₁ N₂)
      zero_lt_one u).exists
  rw [projDiscreteSimplex, TauCeti.proximalMap_def]; simp only [hne, ↓reduceDIte]
/-- Step-size invariance `\mathrm{prox}_{τ \mathcal{G}}(u) = P_𝔸(u)` for `0 < K` and `0 < τ`. -/
theorem proximalMap_pdFunctionalG_eq_projDiscreteSimplex (hK : 0 < K) {τ : ℝ≥0} (hτ : 0 < τ)
    (u : DiscreteChannels K N₁ N₂) :
    TauCeti.proximalMap pdFunctionalG τ u = projDiscreteSimplex hK u := by
  rw [projDiscreteSimplex_eq_proximalMap_one hK,
    ← proximalMap_smul_eq (isProper_pdFunctionalG hK).ne_bot hτ u]; congr 1; ext z; classical
  by_cases hz : z ∈ discreteSimplex K N₁ N₂ <;>
    simp [hz, EReal.coe_mul_top_of_pos (NNReal.coe_pos.mpr hτ)]
/-- `projDiscreteSimplex hK u` always belongs to `discreteSimplex K N₁ N₂`. -/
theorem projDiscreteSimplex_mem (hK : 0 < K) (u : DiscreteChannels K N₁ N₂) :
    projDiscreteSimplex hK u ∈ discreteSimplex K N₁ N₂ := by
  have hnt := TauCeti.apply_proximalMap_ne_top (isProper_pdFunctionalG hK)
    (convex_epigraph_pdFunctionalG K N₁ N₂) (lowerSemicontinuous_pdFunctionalG K N₁ N₂)
    zero_lt_one u
  rw [← projDiscreteSimplex_eq_proximalMap_one hK] at hnt
  by_contra h; exact hnt (pdFunctionalG_of_notMem h)
/-- Euclidean distance-minimizing characterization of `projDiscreteSimplex hK u` on `𝔸`. -/
theorem norm_sub_projDiscreteSimplex_le (hK : 0 < K) (u : DiscreteChannels K N₁ N₂)
    {z : DiscreteChannels K N₁ N₂} (hz : z ∈ discreteSimplex K N₁ N₂) :
    ‖u - projDiscreteSimplex hK u‖ ≤ ‖u - z‖ := by
  have hle := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent zero_lt_one
    (TauCeti.proximalMap_mem_moreauYosidaResolvent (isProper_pdFunctionalG hK)
      (convex_epigraph_pdFunctionalG K N₁ N₂) (lowerSemicontinuous_pdFunctionalG K N₁ N₂)
      zero_lt_one u) z
  rw [← projDiscreteSimplex_eq_proximalMap_one hK,
    pdFunctionalG_of_mem (projDiscreteSimplex_mem hK u), pdFunctionalG_of_mem hz, zero_add,
    zero_add, EReal.coe_le_coe_iff, NNReal.coe_one, mul_one, dist_eq_norm, dist_eq_norm] at hle
  nlinarith [norm_nonneg (u - projDiscreteSimplex hK u), norm_nonneg (u - z)]
end DualConjugateAndProx

/-- Counterexample on a `1 × 1` grid with positive entry `v = (0, 4)`: `paperProj2Infty v` lies
outside the unit `(2, ∞)` dual ball because the unsquared `v₂` gives `√4 = 2` and norm `2 > 1`. -/
theorem paperProj2Infty_notMem_unitBall :
    ∃ v : DiscreteDualField 1 1 1, ¬ InDualBall2Infty 1 (paperProj2Infty v) := by
  refine ⟨WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 (0, WithLp.toLp 2 fun _ ↦ 4), fun h ↦ ?_⟩
  have h0 := h 0 (0, 0)
  have hs1 : Real.sqrt ((0 : ℝ) ^ 2 + 4) = 2 := by
    rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [paperProj2Infty, PiLp.zero_apply, hs1, show max (1 : ℝ) 2 = 2 by norm_num] at h0
  have hs2 : Real.sqrt (((0 : ℝ) / 2) ^ 2 + ((4 : ℝ) / 2) ^ 2) = 2 := by
    rw [show ((0 : ℝ) / 2) ^ 2 + ((4 : ℝ) / 2) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith
/-- Counterexample on a `1 × 1` grid with `w = (-2, 0)`: omitting `|·|` leaves
`-2 / max 1 (-2) = -2`, outside the unit `(∞, ∞)` dual ball. -/
theorem paperProjInftyInfty_notMem_unitBall :
    ∃ w : DiscreteDualField 1 1 1, ¬ InDualBallInftyInfty (paperProjInftyInfty w) := by
  refine ⟨WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ -2, 0), fun h ↦ ?_⟩
  have h0 := (h 0 (0, 0)).1; simp only [paperProjInftyInfty] at h0; norm_num at h0
/-- Counterexample for `λ = 2 ≠ 1` on a `1 × 1` grid with `v = (2, 0)`: `paperUnscaledProxFStar`
differs from `TauCeti.proximalMap (fenchelConjugate ... (pdFunctionalF 2)) 1`. -/
theorem paperUnscaledProxFStar_ne_proximalMap :
    ∃ yw : DiscreteJointDual 1 1 1, paperUnscaledProxFStar 2 yw ≠ TauCeti.proximalMap
      (TauCeti.fenchelConjugate (innerₗ (DiscreteJointDual 1 1 1)) (pdFunctionalF 2)) 1 yw := by
  let yw : DiscreteJointDual 1 1 1 :=
    WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 2, 0), 0)
  refine ⟨yw, fun h ↦ ?_⟩
  rw [proximalMap_fenchelConjugate_pdFunctionalF (by norm_num : (0 : ℝ) < 2) zero_lt_one] at h
  have hval := congr_arg (fun q : DiscreteJointDual 1 1 1 ↦ (q.ofLp.1 0).ofLp.1 (0, 0)) h
  have hs : Real.sqrt (((2 : ℝ)⁻¹ * 2) ^ 2 + ((2 : ℝ)⁻¹ * 0) ^ 2) = 1 := by
    rw [show ((2 : ℝ)⁻¹ * 2) ^ 2 + ((2 : ℝ)⁻¹ * 0) ^ 2 = 1 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  simp only [paperUnscaledProxFStar, yw, PiLp.smul_apply, WithLp.ofLp_smul, Prod.smul_fst,
    Prod.smul_snd, PiLp.zero_apply, projBall2InftyUnit_fst_apply, smul_eq_mul, hs] at hval
  norm_num at hval

/-! ### 5. Proposed Multiclass Segmentation Algorithm (`Algorithm 1`) and Derivation -/

/-- Product space `ℍ^K × ℍ^K × (ℍ × ℍ)^K × (ℍ × ℍ)^K` of primal-dual iterates `(u, ū, v, w)`. -/
abbrev DiscretePrimalDual (K N₁ N₂ : ℕ) : Type := DiscreteChannels K N₁ N₂ ×
  DiscreteChannels K N₁ N₂ × DiscreteDualField K N₁ N₂ × DiscreteDualField K N₁ N₂

section SegmentationAlg
variable (ε h lam : ℝ) {K N₁ N₂ : ℕ} (hK : 0 < K) (φ : DiscreteChannels K N₁ N₂) (σ τ : ℝ≥0) (θ : ℝ)
/-- Single primal-dual update `(u^n, ū^n, v^n, w^n) ↦ (u^{n+1}, ū^{n+1}, v^{n+1}, w^{n+1})`. -/
def segmentationPDHGStep (state : DiscretePrimalDual K N₁ N₂) : DiscretePrimalDual K N₁ N₂ :=
  let vNext := lam • projBall2InftyUnit
    (lam⁻¹ • (state.2.2.1 + (σ : ℝ) • discreteMultiGrad K N₁ N₂ h state.2.1))
  let wNext := projBallInftyInfty (state.2.2.2 + (σ : ℝ) • discreteFidelityMap ε φ state.2.1)
  let uNext := projDiscreteSimplex hK (state.1 - (τ : ℝ) • (adjoint
    (discreteMultiGrad K N₁ N₂ h) vNext + adjoint (discreteFidelityDeriv ε φ state.1) wNext))
  (uNext, uNext + θ • (uNext - state.1), vNext, wNext)
theorem segmentationPDHGStep_def (state : DiscretePrimalDual K N₁ N₂) :
    segmentationPDHGStep ε h lam hK φ σ τ θ state =
      let vNext := lam • projBall2InftyUnit
        (lam⁻¹ • (state.2.2.1 + (σ : ℝ) • discreteMultiGrad K N₁ N₂ h state.2.1))
      let wNext := projBallInftyInfty (state.2.2.2 + (σ : ℝ) • discreteFidelityMap ε φ state.2.1)
      let uNext := projDiscreteSimplex hK (state.1 - (τ : ℝ) • (adjoint
        (discreteMultiGrad K N₁ N₂ h) vNext + adjoint (discreteFidelityDeriv ε φ state.1) wNext))
      (uNext, uNext + θ • (uNext - state.1), vNext, wNext) := by rfl
/-- `n`-step iterate sequence `(u^n, ū^n, v^n, w^n)` of `segmentationPDHGStep`. -/
def segmentationPDHGIter (init : DiscretePrimalDual K N₁ N₂) (n : ℕ) : DiscretePrimalDual K N₁ N₂ :=
  (segmentationPDHGStep ε h lam hK φ σ τ θ)^[n] init
theorem segmentationPDHGIter_def (init : DiscretePrimalDual K N₁ N₂) (n : ℕ) :
    segmentationPDHGIter ε h lam hK φ σ τ θ init n =
      (segmentationPDHGStep ε h lam hK φ σ τ θ)^[n] init := by rfl
@[simp] theorem segmentationPDHGIter_zero (init : DiscretePrimalDual K N₁ N₂) :
    segmentationPDHGIter ε h lam hK φ σ τ θ init 0 = init := by rfl
@[simp] theorem segmentationPDHGIter_succ (init : DiscretePrimalDual K N₁ N₂) (n : ℕ) :
    segmentationPDHGIter ε h lam hK φ σ τ θ init (n + 1) = segmentationPDHGStep ε h lam hK φ σ τ θ
      (segmentationPDHGIter ε h lam hK φ σ τ θ init n) := Function.iterate_succ_apply' _ n init
end SegmentationAlg

/-- Algebraic equivalence between `segmentationPDHGStep` and `nonlinearPDHGStep` with
`pdOperatorDeriv`. -/
theorem segmentationPDHGStep_eq_nonlinearPDHGStep_deriv (ε h : ℝ) {lam : ℝ} {K N₁ N₂ : ℕ}
    (hK : 0 < K) (hlam : 0 < lam) (φ : DiscreteChannels K N₁ N₂) {σ τ : ℝ≥0} (hσ : 0 < σ)
    (hτ : 0 < τ) (θ : ℝ) (state : DiscretePrimalDual K N₁ N₂) :
    let next := segmentationPDHGStep ε h lam hK φ σ τ θ state
    nonlinearPDHGStep (pdOperator ε h φ) (pdOperatorDeriv ε h φ) (pdFunctionalF lam) pdFunctionalG
      σ τ θ (state.1, state.2.1, WithLp.toLp 2 (state.2.2.1, state.2.2.2)) =
      (next.1, next.2.1, WithLp.toLp 2 (next.2.2.1, next.2.2.2)) := by
  intro next
  have hy : WithLp.toLp 2 (state.2.2.1, state.2.2.2) + (σ : ℝ) • pdOperator ε h φ state.2.1 =
      WithLp.toLp 2 (state.2.2.1 + (σ : ℝ) • discreteMultiGrad K N₁ N₂ h state.2.1,
        state.2.2.2 + (σ : ℝ) • discreteFidelityMap ε φ state.2.1) := rfl
  dsimp only [next, nonlinearPDHGStep, segmentationPDHGStep]
  rw [hy, proximalMap_fenchelConjugate_pdFunctionalF hlam hσ, adjoint_pdOperatorDeriv_apply,
    proximalMap_pdFunctionalG_eq_projDiscreteSimplex hK hτ]
/-- For `0 < K, N₁, N₂, ε, lam, σ, τ`, one step of `segmentationPDHGStep` coincides with
`nonlinearPDHGStep` applied to `(pdOperator ε h φ, fderiv ℝ (pdOperator ε h φ))`. -/
theorem segmentationPDHGStep_eq_nonlinearPDHGStep {ε : ℝ} (h : ℝ) {lam : ℝ} {K N₁ N₂ : ℕ}
    (hK : 0 < K) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hε : 0 < ε) (hlam : 0 < lam)
    (φ : DiscreteChannels K N₁ N₂) {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) (θ : ℝ)
    (state : DiscretePrimalDual K N₁ N₂) :
    let next := segmentationPDHGStep ε h lam hK φ σ τ θ state
    nonlinearPDHGStep (pdOperator ε h φ) (fderiv ℝ (pdOperator ε h φ)) (pdFunctionalF lam)
      pdFunctionalG σ τ θ (state.1, state.2.1, WithLp.toLp 2 (state.2.2.1, state.2.2.2)) =
      (next.1, next.2.1, WithLp.toLp 2 (next.2.2.1, next.2.2.2)) := by
  intro next; dsimp only [nonlinearPDHGStep]
  rw [(hasFDerivAt_pdOperator h hε hN₁ hN₂ φ state.1).fderiv]
  exact segmentationPDHGStep_eq_nonlinearPDHGStep_deriv ε h hK hlam φ hσ hτ θ state
/-- Multi-step equivalence of `segmentationPDHGIter` and `nonlinearPDHGIter` with `fderiv ℝ`. -/
theorem segmentationPDHGIter_eq_nonlinearPDHGIter {ε : ℝ} (h : ℝ) {lam : ℝ} {K N₁ N₂ : ℕ}
    (hK : 0 < K) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hε : 0 < ε) (hlam : 0 < lam)
    (φ : DiscreteChannels K N₁ N₂) {σ τ : ℝ≥0} (hσ : 0 < σ) (hτ : 0 < τ) (θ : ℝ)
    (init : DiscretePrimalDual K N₁ N₂) (n : ℕ) :
    let iter := segmentationPDHGIter ε h lam hK φ σ τ θ init n
    nonlinearPDHGIter (pdOperator ε h φ) (fderiv ℝ (pdOperator ε h φ)) (pdFunctionalF lam)
      pdFunctionalG σ τ θ (init.1, init.2.1, WithLp.toLp 2 (init.2.2.1, init.2.2.2)) n =
      (iter.1, iter.2.1, WithLp.toLp 2 (iter.2.2.1, iter.2.2.2)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [nonlinearPDHGIter_succ, segmentationPDHGIter_succ]; rw [ih]
    exact segmentationPDHGStep_eq_nonlinearPDHGStep h hK hN₁ hN₂ hε hlam φ hσ hτ θ _

end Papers.arxiv_2202_04680
