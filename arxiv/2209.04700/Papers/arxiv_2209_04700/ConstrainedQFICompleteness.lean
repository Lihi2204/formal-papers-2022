module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Quadratic first integrals of constrained autonomous conservative dynamical systems with
   fixed energy", arXiv:2209.04700 (v1), https://arxiv.org/abs/2209.04700, DOI:
   https://doi.org/10.3390/sym14091870. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.ConformalKillingTensor
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2209_04700.ConstrainedQFI
public import Papers.arxiv_2209_04700.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Polynomial Ansätze and PDE Reductions (Appendix `sec.solution`, Part 1)

Formalizes the polynomial ansätze and PDE reductions from Appendix `sec.solution` of Mitsopoulos
and Tsamparlis (2022), `arXiv:2209.04700v1` (`Symmetry` 14(9), 1870, `main.tex:1001-1056`), under
standard Lean axioms (Cases I--III and full completeness decomposition appear in
`ConstrainedQFISameDegree`, `ConstrainedQFIDecomposition`, and `ConstrainedQFIExponential`):

## Main declarations
- `polyK₂`, `polyK₁`, `polyX`, `polyPsi`, `polyK₀`: polynomial ansätze (`eq.cons8.1`--`eq.cons9.2`)
  and integrated scalar `K(t, q)` (`eq.cons11.7`).
- `poly_ckt_C`, `poly_contMDiff_L`, `poly_X_eq`, `poly_psi_eq`: CKT extraction (`eq.cons11.1`,
  `eq.cons10`), smoothness, and algebraic forms of `X_a` and `ψ`.
- `poly_eq_symm_deriv`, `poly_eq_grad_scalar_pde`, `poly_eq_time_scalar`, `poly_K₀_eq`,
  `poly_eq_grad_scalar`, `poly_integrability_time_space`, `poly_integrability_space_space`:
  reduced PDE system (`eq.cons11.2`--`eq.cons11.8`, with repaired `eq.cons11.5`).
- `printed_eq_cons11_5_false`: `E² \ {0}` counterexample disproving the printed `eq.cons11.5`.

## Source correspondence
`main.tex` (`arXiv:2209.04700v1`, Appendix ,
lines 1001--1056): --.

## Formalization notes
`main.tex:1034-1035`: omits the product-rule terms
`+ (2 / n) V_{,a} C_{(P)}{}^b{}_b` and `+ (2 / n) V_{,a} L_{(M)}{}^b{}_{;b}`; disproved in
`printed_eq_cons11_5_false` and repaired in `poly_integrability_time_space`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

section Helpers
section ManifoldHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem mvfderiv_fun_add_apply (f₁ f₂ : M → ℝ) {x : M} (hf₁ : MDiffAt f₁ x)
    (hf₂ : MDiffAt f₂ x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ f₁ y + f₂ y) x u = mvfderiv I f₁ x u + mvfderiv I f₂ x u :=
  congrArg (· u) (mvfderiv_add hf₁ hf₂)

private theorem mvfderiv_fun_mul_apply (f₁ f₂ : M → ℝ) {x : M} (hf₁ : MDiffAt f₁ x)
    (hf₂ : MDiffAt f₂ x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ f₁ y * f₂ y) x u = f₁ x * mvfderiv I f₂ x u + f₂ x * mvfderiv I f₁ x u := by
  simpa only [show (fun y ↦ f₁ y * f₂ y) = f₁ * f₂ from rfl, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul] using congrArg (· u) (mvfderiv_mul hf₁ hf₂)

private theorem mvfderiv_fun_const_mul_apply (c : ℝ) {f : M → ℝ} {x : M} (hf : MDiffAt f x)
    (u : TangentSpace I x) : mvfderiv I (fun y ↦ c * f y) x u = c * mvfderiv I f x u := by
  have h := mvfderiv_fun_mul_apply (fun _ : M ↦ c) f (mdifferentiableAt_const (c := c)) hf u
  rwa [mvfderiv_const, _root_.zero_apply, mul_zero, add_zero] at h

private theorem mvfderiv_scaledPot_mul_apply (c E₀ : ℝ) {V f : M → ℝ} {x : M}
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hf : MDiffAt f x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ c * (V y - E₀) * f y) x u =
      c * (V x - E₀) * mvfderiv I f x u + c * mvfderiv I V x u * f x := by
  have hVx := (hV x).mdifferentiableAt (by simp)
  have hVs : MDiffAt (fun y ↦ V y - E₀) x := hVx.sub (mdifferentiableAt_const (c := E₀))
  have hVsc := congrArg (· u) (mvfderiv_sub hVx (mdifferentiableAt_const (c := E₀)))
  rw [mvfderiv_const, _root_.sub_apply, _root_.zero_apply, sub_zero] at hVsc
  rw [mvfderiv_fun_mul_apply (fun y ↦ c * (V y - E₀)) f ((mdifferentiableAt_const (c := c)).mul hVs)
    hf u, mvfderiv_fun_const_mul_apply c hVs u]
  rw [show (fun y ↦ V y - E₀) = V - fun _ ↦ E₀ from rfl, hVsc]; ring

private theorem mdiffAt_finset_sum_const_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {f : ι → M → ℝ} {x : M} (hf : ∀ i ∈ s, MDiffAt (f i) x) :
    MDiffAt (fun y ↦ ∑ i ∈ s, c i * f i y) x := by
  rw [show (fun y ↦ ∑ i ∈ s, c i * f i y) = ∑ i ∈ s, fun y ↦ c i * f i y from
    funext fun _ ↦ by simp]
  exact MDifferentiableAt.sum fun i hi ↦ mdifferentiableAt_const.mul (hf i hi)

private theorem mvfderiv_finset_sum_const_mul_apply {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {f : ι → M → ℝ} {x : M} (hf : ∀ i ∈ s, MDiffAt (f i) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ ∑ i ∈ s, c i * f i y) x u = ∑ i ∈ s, c i * mvfderiv I (f i) x u := by
  rw [TauCeti.mvfderiv_fun_sum (f := fun i y ↦ c i * f i y)
    (fun i hi ↦ mdifferentiableAt_const.mul (hf i hi)), _root_.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ mvfderiv_fun_const_mul_apply (c i) (hf i hi) u

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

private theorem traceBilin_finset_sum (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (B : ι → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.traceBilin (fun y ↦ ∑ i ∈ s, c i • B i y) x = ∑ i ∈ s, c i * g.traceBilin (B i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact g.traceBilin_zero x
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, g.traceBilin_apply] at ih ⊢
    rw [show (c a • B a x + ∑ i ∈ s, c i • B i x).toBilinForm = c a • (B a x).toBilinForm +
        (∑ i ∈ s, c i • B i x).toBilinForm from by ext; simp,
      LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul, ih]

private theorem symmCovDerivOneForm_finset_sum
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {L : ι → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hL : ∀ i ∈ s, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L i x))) (x : M) :
    g.symmCovDerivOneForm (fun y ↦ ∑ i ∈ s, c i • L i y) x =
      ∑ i ∈ s, c i • g.symmCovDerivOneForm (L i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact g.symmCovDerivOneForm_zero x
  | @insert a s ha ih =>
    have haL : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y ((c a • L a) y)) x :=
      ((contMDiff_const (c := c a)).smul_section (hL a (Finset.mem_insert_self a s))
        x).mdifferentiableAt (by simp)
    have hsL : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (∑ i ∈ s, c i • L i y)) x :=
      ((ContMDiff.sum_section fun i hi ↦ (contMDiff_const (c := c i)).smul_section
        (hL i (Finset.mem_insert_of_mem hi))) x).mdifferentiableAt (by simp)
    rw [show (fun y ↦ ∑ i ∈ insert a s, c i • L i y) = (c a • L a) + fun y ↦
        ∑ i ∈ s, c i • L i y from funext fun _ ↦ by simp [Finset.sum_insert ha],
      g.symmCovDerivOneForm_add haL hsL, g.symmCovDerivOneForm_const_smul,
      ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem antisymmCovDerivOneForm_add (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {L₁ L₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (h₁ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (L₁ y)) x)
    (h₂ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (L₂ y)) x) (u v : TangentSpace I x) :
    antisymmCovDerivOneForm g (L₁ + L₂) x u v =
      antisymmCovDerivOneForm g L₁ x u v + antisymmCovDerivOneForm g L₂ x u v := by
  have h := (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ))
    |>.isCovariantDerivativeOnUniv.add h₁ h₂ (Set.mem_univ x)
  simp only [antisymmCovDerivOneForm_apply, h, _root_.add_apply]; ring

private theorem antisymmCovDerivOneForm_finset_sum
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {L : ι → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hL : ∀ i ∈ s, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L i x))) (x : M) (u v : TangentSpace I x) :
    antisymmCovDerivOneForm g (fun y ↦ ∑ i ∈ s, c i • L i y) x u v =
      ∑ i ∈ s, c i * antisymmCovDerivOneForm g (L i) x u v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun y ↦ ∑ i ∈ (∅ : Finset ι), c i • L i y) = 0 from funext fun _ ↦ Finset.sum_empty]
    simp [(g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)).zero]
  | @insert a s ha ih =>
    have haL : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y ((c a • L a) y)) x :=
      ((contMDiff_const (c := c a)).smul_section (hL a (Finset.mem_insert_self a s))
        x).mdifferentiableAt (by simp)
    have hsL : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (∑ i ∈ s, c i • L i y)) x :=
      ((ContMDiff.sum_section fun i hi ↦ (contMDiff_const (c := c i)).smul_section
        (hL i (Finset.mem_insert_of_mem hi))) x).mdifferentiableAt (by simp)
    have hsm : antisymmCovDerivOneForm g (c a • L a) x u v =
        c a * antisymmCovDerivOneForm g (L a) x u v := by
      have hl := (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ))
        |>.isCovariantDerivativeOnUniv.leibniz (g := fun _ : M ↦ c a)
        ((hL a (Finset.mem_insert_self a s) x).mdifferentiableAt (by simp))
        mdifferentiableAt_const (Set.mem_univ x)
      rw [show (fun _ : M ↦ c a) • L a = c a • L a from rfl, mvfderiv_const,
        ContinuousLinearMap.zero_smulRight, add_zero] at hl
      simp only [antisymmCovDerivOneForm_apply, hl, _root_.smul_apply, smul_eq_mul]; ring
    rw [show (fun y ↦ ∑ i ∈ insert a s, c i • L i y) = (c a • L a) + fun y ↦
        ∑ i ∈ s, c i • L i y from funext fun _ ↦ by simp [Finset.sum_insert ha],
      antisymmCovDerivOneForm_add g haL hsL u v, hsm,
      ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem contMDiff_evalLorentzGrad {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) ∞ V) {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ L x (lorentzGrad g V x)) := fun x ↦ by
  simpa [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply] using
    (contMDiffAt_totalSpace_iff.mp ((hL x).clm_bundle_apply (contMDiff_lorentzGrad g hV x))).2

private theorem differentiableAt_bundle_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {W : M → Type*} [TopologicalSpace (TotalSpace F W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [FiberBundle F W] [VectorBundle ℝ F W] {K : ℝ → Π x : M, W x} {t : ℝ} {x : M}
    (hK : DifferentiableAt ℝ (fun τ ↦ (trivializationAt F W x ⟨x, K τ x⟩).2) t)
    (ev : W x →ₗ[ℝ] ℝ) : DifferentiableAt ℝ (fun τ ↦ ev (K τ x)) t := by
  let e := trivializationAt F W x; have hx := mem_baseSet_trivializationAt F W x
  let Φ : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (ev.comp (e.symmL ℝ x).toLinearMap)
  exact (Φ.differentiableAt.comp t hK).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    by change ev (K τ x) = Φ (e ⟨x, K τ x⟩).2; dsimp [Φ]
       rw [e.symmL_apply hx, e.symm_apply_apply_mk hx])

private theorem hasDerivAt_oneForm_apply {K : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hK : IsSmoothTimeDepOneForm (I := I) K) (t : ℝ) (x : M) (u : TangentSpace I x) :
    HasDerivAt (fun τ ↦ K τ x u) (timeDerivOneForm (I := I) K t x u) t := by
  rw [hK.timeDeriv_apply t x u]
  exact (differentiableAt_bundle_apply (hK.differentiableAt x t)
    { toFun := fun L ↦ L u, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).hasDerivAt

private theorem hasDerivAt_bilin_apply
    {K : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hK : IsSmoothTimeDepBilin (I := I) K) (t : ℝ) (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun τ ↦ K τ x u v) (timeDerivBilin (I := I) K t x u v) t := by
  rw [hK.timeDeriv_apply t x u v]
  exact (differentiableAt_bundle_apply (hK.differentiableAt x t)
    { toFun := fun L ↦ L u v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).hasDerivAt

private theorem isConformalKillingTensor2With_timeDeriv
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hK₂ : IsSmoothTimeDepBilin (I := I) K₂) (hX : IsSmoothTimeDepOneForm (I := I) X)
    (hckt : ∀ t, g.IsConformalKillingTensor2With (X t) (K₂ t)) (t : ℝ) :
    g.IsConformalKillingTensor2With (timeDerivOneForm (I := I) X t)
      (timeDerivBilin (I := I) K₂ t) := by
  rw [g.isConformalKillingTensor2With_iff_diag]
  refine ⟨hK₂.timeDeriv.contMDiff_at t, fun x u v ↦ ?_, fun x v ↦ ?_⟩
  · rw [hK₂.timeDeriv_apply t x u v, hK₂.timeDeriv_apply t x v u]
    congr 1; funext τ; exact (hckt τ).isSymm x u v
  · let _ : IsManifold I (minSmoothness ℝ 2) M :=
      IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
    let V := extend E v
    have hVp := (contMDiffAt_extend (k := ∞) I E v).comp (t, x)
      (contMDiffAt_snd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ Prod.snd (t, x))
    have hKV : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M ↦ K₂ p.1 p.2 (V p.2) (V p.2)) (t, x) := by
      simpa [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
        using (contMDiffAt_totalSpace_iff.mp (ContMDiffAt.clm_bundle_apply₂ (F₁ := E)
          (E₁ := TangentSpace I) (F₂ := E) (E₂ := TangentSpace I) (F₃ := ℝ)
          (E₃ := Bundle.Trivial M ℝ) (b := Prod.snd) (ψ := fun p : ℝ × M ↦ K₂ p.1 p.2)
          (((isSmoothTimeDepBilin_iff_contMDiff K₂).1 hK₂) (t, x)) hVp hVp)).2
    have hmv : HasDerivAt (fun τ ↦ mvfderiv I (fun y ↦ K₂ τ y (V y) (V y)) x v)
        (mvfderiv I (fun y ↦ timeDerivBilin (I := I) K₂ t y (V y) (V y)) x v) t := by
      rw [show (fun y ↦ timeDerivBilin (I := I) K₂ t y (V y) (V y)) =
          fun y ↦ deriv (fun τ ↦ K₂ τ y (V y) (V y)) t from
        funext fun y ↦ hK₂.timeDeriv_apply t y (V y) (V y)]
      exact hasDerivAt_mvfderiv_apply (hKV.of_le (by simp)) v
    have hD (B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (B y))) :
        g.leviCivitaConnection.derivBilinearTensor B x v v v = mvfderiv I (fun y ↦ B y (V y) (V y))
          x v - B x (g.leviCivitaConnection V x v) v - B x v (g.leviCivitaConnection V x v) := by
      simpa [V, extend_apply_self] using g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend
        (fun _ _ hσ hτ ↦ by simpa [mdifferentiableAt_section] using
          ((hB x).mdifferentiableAt (by simp)).clm_bundle_apply₂ hσ hτ) v v v
    have hdL : HasDerivAt (fun τ ↦ g.leviCivitaConnection.derivBilinearTensor (K₂ τ) x v v v)
        (g.leviCivitaConnection.derivBilinearTensor (timeDerivBilin (I := I) K₂ t) x v v v) t := by
      simpa only [funext fun τ ↦ hD (K₂ τ) (hK₂.contMDiff_at τ),
          hD _ (hK₂.timeDeriv.contMDiff_at t)] using
        (hmv.fun_sub (hasDerivAt_bilin_apply hK₂ t x (g.leviCivitaConnection V x v) v)).fun_sub
          (hasDerivAt_bilin_apply hK₂ t x v (g.leviCivitaConnection V x v))
    have hdR : HasDerivAt (fun τ ↦ g.leviCivitaConnection.derivBilinearTensor (K₂ τ) x v v v)
        (timeDerivOneForm (I := I) X t x v * g x v v) t := by
      rw [show (fun τ ↦ g.leviCivitaConnection.derivBilinearTensor (K₂ τ) x v v v) =
          fun τ ↦ X τ x v * g x v v from funext fun τ ↦
          ((g.isConformalKillingTensor2With_iff_diag (X τ) (K₂ τ)).1 (hckt τ)).2.2 x v]
      exact (hasDerivAt_oneForm_apply hX t x v).mul_const (g x v v)
    exact hdL.unique hdR

end ManifoldHelpers

private theorem iteratedDeriv_sum_pow_zero {N : ℕ} (j : Fin N) (a : Fin N → ℝ) :
    iteratedDeriv j.1 (fun τ : ℝ ↦ ∑ k : Fin N, τ ^ k.1 * a k) 0 = (j.1.factorial : ℝ) * a j := by
  rw [iteratedDeriv_fun_sum fun k _ ↦ ((contDiff_id.pow k.1).mul contDiff_const).contDiffAt]
  simp_rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Fin.val_ne_iff.mpr hkj.symm])
    (fun h ↦ absurd (Finset.mem_univ j) h)]; simp

private theorem eq_zero_of_sum_pow_eq_zero {N : ℕ} {c : Fin N → ℝ}
    (h : ∀ t : ℝ, ∑ i : Fin N, t ^ i.1 * c i = 0) (i : Fin N) : c i = 0 := by
  have h0 := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv i.1 f 0) (funext h)
  rw [iteratedDeriv_sum_pow_zero, iteratedDeriv_const] at h0; simp only [ite_self] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.1))

private theorem eq_zero_of_same_exp_combo_eq_zero {lam a b : ℝ} (hlam : lam ≠ 0)
    (h : ∀ t : ℝ, a + b * Real.exp (lam * t) = 0) : a = 0 ∧ b = 0 := by
  have hd := ((hasDerivAt_const 0 a).fun_add
    (((hasDerivAt_id' 0).const_mul lam).exp.const_mul b)).deriv
  rw [show (fun τ ↦ a + b * Real.exp (lam * τ)) = fun _ ↦ 0 from funext h, deriv_const,
    mul_zero, Real.exp_zero, one_mul, zero_add] at hd
  have hb0 := (mul_eq_zero.mp hd.symm).resolve_right (by simp [hlam])
  exact ⟨by simpa [hb0] using h 0, hb0⟩

private theorem eq_zero_of_exp_combo_eq_zero {lam mu a b c : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hne : lam ≠ mu) (h : ∀ t : ℝ, a + b * Real.exp (mu * t) + c * Real.exp (lam * t) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd1 (t : ℝ) : b * mu * Real.exp (mu * t) + c * lam * Real.exp (lam * t) = 0 := by
    have hd := (((hasDerivAt_const t a).fun_add (((hasDerivAt_id' t).const_mul mu).exp.const_mul
      b)).fun_add (((hasDerivAt_id' t).const_mul lam).exp.const_mul c)).deriv
    rw [show (fun τ ↦ a + b * Real.exp (mu * τ) + c * Real.exp (lam * τ)) = fun _ ↦ 0 from
      funext h, deriv_const] at hd; linarith
  have hd2 (t : ℝ) : c * lam + b * mu * Real.exp ((mu - lam) * t) = 0 := by
    have hm := congrArg (· * Real.exp (-(lam * t))) (hd1 t)
    simp only [zero_mul, add_mul, mul_assoc, ← Real.exp_add] at hm
    rw [show mu * t + -(lam * t) = (mu - lam) * t by ring, add_neg_cancel, Real.exp_zero,
      mul_one] at hm; linarith
  obtain ⟨hca, hba⟩ := eq_zero_of_same_exp_combo_eq_zero (sub_ne_zero.mpr hne.symm) hd2
  have hb := (mul_eq_zero.mp hba).resolve_right hmu
  have hc := (mul_eq_zero.mp hca).resolve_right hlam
  exact ⟨by simpa [hb, hc] using h 0, hb, hc⟩

section QFIHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem isConstrainedQFI_congr_on_trajectory
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {V : M → ℝ} {E₀ : ℝ}
    {I₁ I₂ : ℝ → Π x : M, TangentSpace I x → ℝ} (hI₁ : IsConstrainedQFI g V E₀ I₁)
    (heq : ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsConstrainedTrajectoryOn g V E₀ γ s →
      ∀ t ∈ s, I₁ t (γ t) (curveVelocityWithin I γ s t) =
        I₂ t (γ t) (curveVelocityWithin I γ s t)) : IsConstrainedQFI g V E₀ I₂ := by
  rw [isConstrainedQFI_iff] at hI₁ ⊢; intro γ s hconn hγ t₁ t₂ ht₁ ht₂
  rw [← heq hγ t₁ ht₁, ← heq hγ t₂ ht₂]; exact hI₁ hconn hγ ht₁ ht₂

private theorem isConstrainedQFI_add {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {V : M → ℝ} {E₀ : ℝ} {I₁ I₂ : ℝ → Π x : M, TangentSpace I x → ℝ}
    (h₁ : IsConstrainedQFI g V E₀ I₁) (h₂ : IsConstrainedQFI g V E₀ I₂) :
    IsConstrainedQFI g V E₀ (fun t x v ↦ I₁ t x v + I₂ t x v) := by
  rw [isConstrainedQFI_iff] at h₁ h₂ ⊢; intro γ s hc hγ t₁ t₂ ht₁ ht₂
  rw [h₁ hc hγ ht₁ ht₂, h₂ hc hγ ht₁ ht₂]

private theorem isConstrainedQFI_const_smul {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {V : M → ℝ} {E₀ : ℝ} (c : ℝ) {I₁ : ℝ → Π x : M, TangentSpace I x → ℝ}
    (h₁ : IsConstrainedQFI g V E₀ I₁) : IsConstrainedQFI g V E₀ (fun t x v ↦ c * I₁ t x v) := by
  rw [isConstrainedQFI_iff] at h₁ ⊢; intro γ s hc hγ t₁ t₂ ht₁ ht₂
  rw [h₁ hc hγ ht₁ ht₂]

omit [FiniteDimensional ℝ E] in
private theorem isLocallyConstant_const_along_trajectory
    {G : M → ℝ} (hG : ContMDiff I 𝓘(ℝ) ∞ G) (hdG : ∀ x u, mvfderiv I G x u = 0)
    {γ : ℝ → M} {s : Set ℝ} (hconn : IsPreconnected s) (hγ : ContinuousOn γ s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : G (γ t₁) = G (γ t₂) := by
  have hloc : IsLocallyConstant G :=
    (hG.mdifferentiable (by simp)).isLocallyConstant_of_mfderiv_eq_zero fun x ↦
      TauCeti.mvfderiv_eq_zero_iff.mp (ContinuousLinearMap.ext (hdG x))
  refine IsPreconnected.eq_of_hasDerivWithinAt_zero (f := fun r ↦ G (γ r)) hconn (fun t ht ↦ ?_)
    ht₁ ht₂
  exact (hasDerivWithinAt_const t s (G (γ t))).congr_of_eventuallyEq
    (Filter.Eventually.mono ((hγ t ht).preimage_mem_nhdsWithin
      ((hloc {G (γ t)}).mem_nhds (mem_singleton _))) fun _ hr ↦ hr) rfl

end QFIHelpers
end Helpers

/-! ### 1. Polynomial Ansätze and PDE Reductions (`eq.cons8.1`–`eq.cons11.8`) -/

section PolynomialMethod
section PolyDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Polynomial `(0, 2)` tensor ansatz `K_{ab} = C_{(0)ab} + ∑_{P=1}^{m₁} C_{(P)ab} t^P / P`
(`eq.cons8.1`). -/
def polyK₂ (m₁ : ℕ) (C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  C 0 x + ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • C P.succ x
theorem polyK₂_def (m₁ : ℕ) (C : Fin (m₁ + 1) → (x : M) →
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : polyK₂ (I := I) m₁ C = fun t x ↦
      C 0 x + ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • C P.succ x := (rfl)
@[simp, grind =] theorem polyK₂_apply (m₁ : ℕ) (C : Fin (m₁ + 1) → (x : M) →
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) (u v : TangentSpace I x) :
    polyK₂ (I := I) m₁ C t x u v =
      C 0 x u v + ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * C P.succ x u v := by simp [polyK₂]
@[simp] theorem polyK₂_eval_zero (m₁ : ℕ) (C : Fin (m₁ + 1) → (x : M) →
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    polyK₂ (I := I) m₁ C 0 x = C 0 x := by ext u v; simp

/-- Polynomial 1-form ansatz `K_a(t, q) = ∑_{M=0}^{m₂} L_{(M)a}(q) t^M` (`eq.cons8.2`). -/
def polyK₁ (m₂ : ℕ) (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] ℝ := ∑ J : Fin (m₂ + 1), t ^ J.1 • L J x
theorem polyK₁_def (m₂ : ℕ) (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    polyK₁ (I := I) m₂ L = fun t x ↦ ∑ J : Fin (m₂ + 1), t ^ J.1 • L J x := (rfl)
@[simp, grind =] theorem polyK₁_apply (m₂ : ℕ) (L : Fin (m₂ + 1) → (x : M) →
    TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) (u : TangentSpace I x) :
    polyK₁ (I := I) m₂ L t x u = ∑ J : Fin (m₂ + 1), t ^ J.1 * L J x u := by simp [polyK₁]

/-- Polynomial associated 1-form `X_a = X_{(0)a} + ∑_{P=1}^{m₁} X_{(P)a} t^P / P` (`eq.cons9.1`).
-/
def polyX (m₁ : ℕ) (X : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] ℝ := X 0 x + ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • X P.succ x
theorem polyX_def (m₁ : ℕ) (X : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    polyX (I := I) m₁ X = fun t x ↦
      X 0 x + ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • X P.succ x := (rfl)
@[simp, grind =] theorem polyX_apply (m₁ : ℕ) (X : Fin (m₁ + 1) → (x : M) →
    TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) (u : TangentSpace I x) :
    polyX (I := I) m₁ X t x u =
      X 0 x u + ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * X P.succ x u := by simp [polyX]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- Polynomial Lagrange multiplier scalar `ψ` (`eq.cons9.2`). -/
def polyPsi (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (m₁ m₂ : ℕ)
    (C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) : ℝ :=
  (1 / (Module.finrank ℝ E : ℝ)) * (∑ J : Fin (m₂ + 1), t ^ J.1 *
    g.traceBilin (g.symmCovDerivOneForm (L J)) x +
    ∑ P : Fin m₁, t ^ P.1 * g.traceBilin (C P.succ) x)
theorem polyPsi_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (m₁ m₂ : ℕ)
    (C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) : polyPsi g m₁ m₂ C L = fun t x ↦
      (1 / (Module.finrank ℝ E : ℝ)) * (∑ J : Fin (m₂ + 1), t ^ J.1 *
        g.traceBilin (g.symmCovDerivOneForm (L J)) x +
        ∑ P : Fin m₁, t ^ P.1 * g.traceBilin (C P.succ) x) := (rfl)
@[simp, grind =] theorem polyPsi_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (m₁ m₂ : ℕ) (C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) :
    polyPsi g m₁ m₂ C L t x = (1 / (Module.finrank ℝ E : ℝ)) * (∑ J : Fin (m₂ + 1), t ^ J.1 *
      g.traceBilin (g.symmCovDerivOneForm (L J)) x +
      ∑ P : Fin m₁, t ^ P.1 * g.traceBilin (C P.succ) x) := (rfl)

/-- Polynomial scalar `K(t, q)` obtained by integrating `eq.cons11.4` (`eq.cons11.7`). -/
def polyK₀ (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (V : M → ℝ) (E₀ : ℝ) (m₁ m₂ : ℕ)
    (C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
      ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * g.traceBilin (C P.succ) x +
    ∑ J : Fin (m₂ + 1), (t ^ (J.1 + 1) / (J.1 + 1 : ℝ)) * (L J x (lorentzGrad g V x) +
      (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
        g.traceBilin (g.symmCovDerivOneForm (L J)) x) + G x
theorem polyK₀_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (V : M → ℝ) (E₀ : ℝ)
    (m₁ m₂ : ℕ) (C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) :
    polyK₀ g V E₀ m₁ m₂ C L G = fun t x ↦ (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
        ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * g.traceBilin (C P.succ) x +
      ∑ J : Fin (m₂ + 1), (t ^ (J.1 + 1) / (J.1 + 1 : ℝ)) * (L J x (lorentzGrad g V x) +
        (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
          g.traceBilin (g.symmCovDerivOneForm (L J)) x) + G x := (rfl)
@[simp, grind =] theorem polyK₀_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : M → ℝ) (E₀ : ℝ) (m₁ m₂ : ℕ)
    (C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) (t : ℝ) (x : M) :
    polyK₀ g V E₀ m₁ m₂ C L G t x = (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
        ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * g.traceBilin (C P.succ) x +
      ∑ J : Fin (m₂ + 1), (t ^ (J.1 + 1) / (J.1 + 1 : ℝ)) * (L J x (lorentzGrad g V x) +
        (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
          g.traceBilin (g.symmCovDerivOneForm (L J)) x) + G x := (rfl)
theorem polyK₀_eval_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : M → ℝ) (E₀ : ℝ) (m₁ m₂ : ℕ)
    (C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) (x : M) :
    polyK₀ g V E₀ m₁ m₂ C L G 0 x = G x := by simp [polyK₀]

end PolyDefs

section ExtractionAndReductions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

private theorem hasDerivAt_poly_pow_div (n : ℕ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ τ ^ (n + 1) / (n + 1 : ℝ)) (t ^ n) t := by
  refine ((hasDerivAt_pow (n + 1) t).div_const _).congr_deriv ?_
  have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]; push_cast; field_simp

/-- Time derivative of the polynomial `(0, 2)` tensor ansatz `polyK₂ m₁ C`. -/
theorem timeDerivBilin_polyK₂ {m₁ : ℕ}
    {C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hK₂ : IsSmoothTimeDepBilin (I := I) (polyK₂ (I := I) m₁ C)) (t : ℝ) (x : M) :
    timeDerivBilin (I := I) (polyK₂ (I := I) m₁ C) t x = ∑ P : Fin m₁, t ^ P.1 • C P.succ x := by
  ext u v; rw [hK₂.timeDeriv_apply t x u v]
  have hs := (hasDerivAt_const t (C 0 x u v)).fun_add (HasDerivAt.fun_sum
    (u := (Finset.univ : Finset (Fin m₁))) fun P _ ↦
      (hasDerivAt_poly_pow_div P.1 t).mul_const (C P.succ x u v))
  rw [show (fun τ ↦ polyK₂ (I := I) m₁ C τ x u v) = fun τ ↦ C 0 x u v + ∑ P : Fin m₁,
      (τ ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * C P.succ x u v from
    funext fun τ ↦ polyK₂_apply m₁ C τ x u v, hs.deriv]; simp

/-- Time derivative of the polynomial 1-form ansatz `polyK₁ m₂ L`. -/
theorem timeDerivOneForm_polyK₁ {m₂ : ℕ}
    {L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hK₁ : IsSmoothTimeDepOneForm (I := I) (polyK₁ (I := I) m₂ L)) (t : ℝ) (x : M) :
    timeDerivOneForm (I := I) (polyK₁ (I := I) m₂ L) t x =
      ∑ J : Fin m₂, (J.1 + 1 : ℝ) • (t ^ J.1 • L J.succ x) := by
  ext u; rw [hK₁.timeDeriv_apply t x u]
  have hs := (hasDerivAt_const t (L 0 x u)).fun_add (HasDerivAt.fun_sum
    (u := (Finset.univ : Finset (Fin m₂))) fun J _ ↦ by
      simpa [Nat.cast_add] using (hasDerivAt_pow (J.1 + 1) t).mul_const (L J.succ x u))
  rw [show (fun τ ↦ polyK₁ (I := I) m₂ L τ x u) = fun τ ↦ L 0 x u + ∑ J : Fin m₂,
      τ ^ (J.1 + 1) * L J.succ x u from funext fun τ ↦ by
        rw [polyK₁_apply, Fin.sum_univ_succ]; simp, hs.deriv]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, zero_add]
  exact Finset.sum_congr rfl fun J _ ↦ by ring

/-- Smoothness of each spatial 1-form coefficient `L J` extracted from a smooth `polyK₁ m₂ L`. -/
theorem contMDiff_oneForm_of_polyK₁ {m₂ : ℕ}
    {L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hK₁ : IsSmoothTimeDepOneForm (I := I) (polyK₁ (I := I) m₂ L)) (J : Fin (m₂ + 1)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L J x)) := by
  let T := fun k ↦ (timeDerivOneForm (I := I))^[k] (polyK₁ (I := I) m₂ L)
  have hTs (k : ℕ) : IsSmoothTimeDepOneForm (I := I) (T k) := by
    induction k with | zero => exact hK₁ | succ _ ih =>
      simpa [T, Function.iterate_succ_apply'] using ih.timeDeriv
  have hT_eq (k : ℕ) (t : ℝ) (x : M) (u : TangentSpace I x) :
      T k t x u = iteratedDeriv k (fun τ ↦ polyK₁ (I := I) m₂ L τ x u) t := by
    induction k generalizing t with | zero => simp [T] | succ k ih =>
      rw [show T (k + 1) t x u = timeDerivOneForm (I := I) (T k) t x u by
          simp [T, Function.iterate_succ_apply'], (hTs k).timeDeriv_apply t x u, iteratedDeriv_succ]
      congr 1; funext τ; exact ih τ
  have hzero (x : M) : T J.1 0 x = (J.1.factorial : ℝ) • L J x := by
    ext u; rw [hT_eq J.1 0 x u, show (fun τ ↦ polyK₁ (I := I) m₂ L τ x u) = fun τ ↦
        ∑ K : Fin (m₂ + 1), τ ^ K.1 * L K x u from funext fun τ ↦ polyK₁_apply m₂ L τ x u,
      iteratedDeriv_sum_pow_zero]; simp [_root_.smul_apply, smul_eq_mul]
  rw [show (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L J x)) =
      fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
        x ((J.1.factorial : ℝ)⁻¹ • T J.1 0 x) from funext fun x ↦ by congr 1; rw [hzero x,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero J.1))]]
  exact (contMDiff_const (c := (J.1.factorial : ℝ)⁻¹)).smul_section ((hTs J.1).contMDiff_at 0)

/-- Extraction of CKT property for each spatial tensor coefficient `C P` from a smooth
conformal Killing tensor `polyK₂ m₁ C`. -/
theorem ckt_C_of_polyK₂ {m₁ : ℕ}
    {C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hK₂ : IsSmoothTimeDepBilin (I := I) (polyK₂ (I := I) m₁ C))
    (hX : IsSmoothTimeDepOneForm (I := I) X)
    (hckt : ∀ t, g.IsConformalKillingTensor2With (X t) (polyK₂ (I := I) m₁ C t))
    (P : Fin (m₁ + 1)) :
    g.IsConformalKillingTensor2With (g.cktAssociatedOneForm (C P)) (C P) := by
  let S := fun k ↦ (timeDerivBilin (I := I))^[k] (polyK₂ (I := I) m₁ C)
  let T := fun k ↦ (timeDerivOneForm (I := I))^[k] X
  have hSs (k : ℕ) : IsSmoothTimeDepBilin (I := I) (S k) := by
    induction k with | zero => exact hK₂ | succ _ ih =>
      simpa [S, Function.iterate_succ_apply'] using ih.timeDeriv
  have hTs (k : ℕ) : IsSmoothTimeDepOneForm (I := I) (T k) := by
    induction k with | zero => exact hX | succ _ ih =>
      simpa [T, Function.iterate_succ_apply'] using ih.timeDeriv
  have hckt_k (k : ℕ) (t : ℝ) : g.IsConformalKillingTensor2With (T k t) (S k t) := by
    induction k generalizing t with | zero => exact hckt t | succ k ih =>
      simpa [S, T, Function.iterate_succ_apply'] using
        isConformalKillingTensor2With_timeDeriv (hSs k) (hTs k) ih t
  rcases Fin.eq_zero_or_eq_succ P with rfl | ⟨Q, rfl⟩
  · have h0 := hckt 0
    rw [show polyK₂ (I := I) m₁ C 0 = C 0 from funext (polyK₂_eval_zero m₁ C)] at h0
    exact h0.congr (fun x ↦ congrFun h0.eq_cktAssociatedOneForm x)
  · have hS_eq (k : ℕ) (t : ℝ) (x : M) (u v : TangentSpace I x) :
        S k t x u v = iteratedDeriv k (fun τ ↦ polyK₂ (I := I) m₁ C τ x u v) t := by
      induction k generalizing t with | zero => simp [S] | succ k ih =>
        rw [show S (k + 1) t x u v = timeDerivBilin (I := I) (S k) t x u v by
            simp [S, Function.iterate_succ_apply'], (hSs k).timeDeriv_apply t x u v,
          iteratedDeriv_succ]; congr 1; funext τ; exact ih τ
    have hzero (x : M) : S (Q.1 + 1) 0 x = (Q.1.factorial : ℝ) • C Q.succ x := by
      ext u v
      let a : Fin (m₁ + 1) → ℝ := Fin.cases (C 0 x u v) (fun R ↦ C R.succ x u v / (R.1 + 1))
      have hpoly : (fun τ ↦ polyK₂ (I := I) m₁ C τ x u v) =
          fun τ ↦ ∑ k : Fin (m₁ + 1), τ ^ k.1 * a k := funext fun τ ↦ by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, one_mul, Fin.cases_zero,
          Fin.val_succ, Fin.cases_succ, polyK₂_apply, a]; congr 1
        exact Finset.sum_congr rfl fun R _ ↦ by ring
      rw [hS_eq (Q.1 + 1) 0 x u v, hpoly, ← Fin.val_succ Q, iteratedDeriv_sum_pow_zero Q.succ a]
      simp only [Fin.val_succ, Fin.cases_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, a, _root_.smul_apply, smul_eq_mul]
      have hq0 : (Q.1 + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    have hC_eq : C Q.succ = (Q.1.factorial : ℝ)⁻¹ • S (Q.1 + 1) 0 := funext fun x ↦ by
      change C Q.succ x = (Q.1.factorial : ℝ)⁻¹ • S (Q.1 + 1) 0 x
      rw [hzero x, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero Q.1))]
    have hckt_Q := (hckt_k (Q.1 + 1) 0).const_smul (Q.1.factorial : ℝ)⁻¹
    rw [← hC_eq] at hckt_Q; exact hckt_Q.congr (fun x ↦ congrFun hckt_Q.eq_cktAssociatedOneForm x)

section PolySol

variable {V : M → ℝ} {E₀ : ℝ} {m₁ m₂ : ℕ}
  {C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}

/-- Every polynomial `IsDirectQFISolution` extracts `C_{(P)}` as CKTs with associated vectors
`X_{(P)} = g.cktAssociatedOneForm (C P)` (`eq.cons11.1`, `eq.cons10`). -/
theorem poly_ckt_C
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (P : Fin (m₁ + 1)) :
    g.IsConformalKillingTensor2With (g.cktAssociatedOneForm (C P)) (C P) :=
  ckt_C_of_polyK₂ h.smooth₂ h.smoothX h.eq_ckt P

theorem poly_contMDiff_L
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (J : Fin (m₂ + 1)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L J x)) :=
  contMDiff_oneForm_of_polyK₁ h.smooth₁ J

/-- Polynomial associated 1-form `X = polyX` (`eq.cons9.1`). -/
theorem poly_X_eq
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (t : ℝ) (x : M) : X t x = polyX (I := I) m₁ (fun P ↦ g.cktAssociatedOneForm (C P)) t x :=
  congrFun ((h.eq_ckt t).associated_unique ((poly_ckt_C h 0).add
    (g.isConformalKillingTensor2With_finset_sum Finset.univ
      (u := fun P : Fin m₁ ↦ (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • g.cktAssociatedOneForm (C P.succ))
      (U := fun P : Fin m₁ ↦ (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • C P.succ)
      fun P _ ↦ (poly_ckt_C h P.succ).const_smul _))) x

/-- Polynomial Lagrange multiplier `ψ = polyPsi` (`eq.cons9.2`). -/
theorem poly_psi_eq
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (t : ℝ) (x : M) : ψ t x = polyPsi g m₁ m₂ C L t x := by
  have hL_sum : g.symmCovDerivOneForm (polyK₁ (I := I) m₂ L t) = fun y ↦ ∑ J : Fin (m₂ + 1),
      t ^ J.1 • g.symmCovDerivOneForm (L J) y := funext fun y ↦ by
    rw [polyK₁_def]; exact symmCovDerivOneForm_finset_sum g Finset.univ _
      (fun J _ ↦ poly_contMDiff_L h J) y
  rw [h.psi_eq hn t x, show timeDerivBilin (I := I) (polyK₂ (I := I) m₁ C) t =
      fun y ↦ ∑ P : Fin m₁, t ^ P.1 • C P.succ y from
    funext fun y ↦ timeDerivBilin_polyK₂ h.smooth₂ t y, traceBilin_finset_sum g Finset.univ _ _ x,
    hL_sum, traceBilin_finset_sum, polyPsi_apply]

/-- Polynomial reduction `eq.cons11.2`. -/
theorem poly_eq_symm_deriv
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (t : ℝ) (x : M) (u v : TangentSpace I x) :
    ∑ P : Fin m₁, t ^ P.1 *
        (C P.succ x u v - (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin (C P.succ) x * g x u v) +
      ∑ J : Fin (m₂ + 1), t ^ J.1 * (g.symmCovDerivOneForm (L J) x u v -
        (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin (g.symmCovDerivOneForm (L J)) x * g x u v) =
      0 := by
  have heq := h.eq_symm_deriv t x u v
  have hL : g.symmCovDerivOneForm (polyK₁ (I := I) m₂ L t) x = ∑ J : Fin (m₂ + 1), t ^ J.1 •
      g.symmCovDerivOneForm (L J) x := by
    rw [polyK₁_def]; exact symmCovDerivOneForm_finset_sum g Finset.univ _
      (fun J _ ↦ poly_contMDiff_L h J) x
  rw [poly_psi_eq h hn t x, timeDerivBilin_polyK₂ h.smooth₂ t x, hL] at heq
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, polyPsi_apply, mul_sub,
    Finset.sum_sub_distrib, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul] at heq ⊢
  simp_rw [mul_assoc, mul_left_comm] at heq ⊢; linarith

/-- Polynomial spatial gradient equation `eq.cons11.3`. -/
theorem poly_eq_grad_scalar_pde
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (t : ℝ) (x : M) (u : TangentSpace I x) :
    mvfderiv I (K₀ t) x u - 2 * C 0 x u (lorentzGrad g V x) -
        2 * (V x - E₀) * g.cktAssociatedOneForm (C 0) x u +
      ∑ J : Fin m₂, ((J.1 + 1 : ℝ) * t ^ J.1) * L J.succ x u -
      2 * ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) *
        (C P.succ x u (lorentzGrad g V x) + (V x - E₀) * g.cktAssociatedOneForm (C P.succ) x u) =
      0 := by
  have heq := h.eq_grad_scalar t x u
  rw [poly_X_eq h t x, timeDerivOneForm_polyK₁ h.smooth₁ t x] at heq
  simp only [polyK₂_apply, polyX_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib] at heq ⊢
  simp_rw [mul_assoc, mul_left_comm] at heq ⊢; linarith

/-- Polynomial time derivative equation `eq.cons11.4`. -/
theorem poly_eq_time_scalar
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (t : ℝ) (x : M) :
    deriv (fun τ ↦ K₀ τ x) t - (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
          ∑ P : Fin m₁, t ^ P.1 * g.traceBilin (C P.succ) x -
        ∑ J : Fin (m₂ + 1), t ^ J.1 * (L J x (lorentzGrad g V x) +
          (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
            g.traceBilin (g.symmCovDerivOneForm (L J)) x) = 0 := by
  have heq := h.eq_time_scalar t x; rw [poly_psi_eq h hn t x] at heq
  simp only [polyK₁_apply, polyPsi_apply, mul_add] at heq
  have h1 : 2 * (V x - E₀) * ((1 / (Module.finrank ℝ E : ℝ)) * ∑ P : Fin m₁, t ^ P.1 *
      g.traceBilin (C P.succ) x) = (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
      ∑ P : Fin m₁, t ^ P.1 * g.traceBilin (C P.succ) x := by ring
  have h2 : ∑ J : Fin (m₂ + 1), t ^ J.1 * L J x (lorentzGrad g V x) + 2 * (V x - E₀) *
      ((1 / (Module.finrank ℝ E : ℝ)) * ∑ J : Fin (m₂ + 1), t ^ J.1 *
        g.traceBilin (g.symmCovDerivOneForm (L J)) x) = ∑ J : Fin (m₂ + 1), t ^ J.1 *
      (L J x (lorentzGrad g V x) + (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
        g.traceBilin (g.symmCovDerivOneForm (L J)) x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Integrating `eq.cons11.4` (`eq.cons11.7`): `K₀ t x = polyK₀ ... (K₀ 0) t x`. -/
theorem poly_K₀_eq
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (t : ℝ) (x : M) :
    K₀ t x = polyK₀ g V E₀ m₁ m₂ C L (K₀ 0) t x := by
  have hd (τ : ℝ) : HasDerivAt (fun r ↦ K₀ r x - polyK₀ g V E₀ m₁ m₂ C L (K₀ 0) r x) 0 τ := by
    refine (((h.smooth₀.differentiableAt x τ).hasDerivAt).fun_sub
      ((((HasDerivAt.fun_sum (u := Finset.univ) fun P _ ↦
        (hasDerivAt_poly_pow_div P.1 τ).mul_const (g.traceBilin (C P.succ) x)).const_mul
        ((2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀))).fun_add
        (HasDerivAt.fun_sum (u := Finset.univ) fun J _ ↦
          (hasDerivAt_poly_pow_div J.1 τ).mul_const (L J x (lorentzGrad g V x) +
            (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
              g.traceBilin (g.symmCovDerivOneForm (L J)) x))).fun_add
        (hasDerivAt_const τ (K₀ 0 x)))).congr_deriv ?_
    linear_combination poly_eq_time_scalar h hn τ x
  have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t 0
  have hz : K₀ 0 x - polyK₀ g V E₀ m₁ m₂ C L (K₀ 0) 0 x = 0 := by simp
  linarith

/-- Polynomial spatial gradient reduction `eq.cons11.8`. -/
theorem poly_eq_grad_scalar
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E)
    (t : ℝ) (x : M) (u : TangentSpace I x) :
    mvfderiv I (K₀ 0) x u - 2 * C 0 x u (lorentzGrad g V x) -
        2 * (V x - E₀) * g.cktAssociatedOneForm (C 0) x u +
      ∑ J : Fin m₂, ((J.1 + 1 : ℝ) * t ^ J.1) * L J.succ x u +
      ∑ J : Fin (m₂ + 1), (t ^ (J.1 + 1) / (J.1 + 1 : ℝ)) *
        (mvfderiv I (fun y ↦ L J y (lorentzGrad g V y)) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
            mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L J))) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
            g.traceBilin (g.symmCovDerivOneForm (L J)) x) +
      2 * ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) *
        ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * mvfderiv I (g.traceBilin (C P.succ)) x u +
          (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * g.traceBilin (C P.succ) x -
          C P.succ x u (lorentzGrad g V x) -
          (V x - E₀) * g.cktAssociatedOneForm (C P.succ) x u) = 0 := by
  have heq := h.eq_grad_scalar t x u
  rw [show K₀ t = polyK₀ g V E₀ m₁ m₂ C L (K₀ 0) t from funext fun y ↦ poly_K₀_eq h hn t y,
    poly_X_eq h t x, timeDerivOneForm_polyK₁ h.smooth₁ t x] at heq
  have htrC (P : Fin m₁) : MDiffAt (g.traceBilin (C P.succ)) x :=
    (g.contMDiff_traceBilin (poly_ckt_C h P.succ).contMDiff x).mdifferentiableAt (by simp)
  have htrL (J : Fin (m₂ + 1)) : MDiffAt (g.traceBilin (g.symmCovDerivOneForm (L J))) x :=
    (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm (poly_contMDiff_L h J))
      x).mdifferentiableAt (by simp)
  have hLV (J : Fin (m₂ + 1)) : MDiffAt (fun y ↦ L J y (lorentzGrad g V y)) x :=
    (contMDiff_evalLorentzGrad hV (poly_contMDiff_L h J) x).mdifferentiableAt (by simp)
  let cV : ℝ := 2 / (Module.finrank ℝ E : ℝ)
  let fSC : M → ℝ :=
    fun y ↦ ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * g.traceBilin (C P.succ) y
  let fL (J : Fin (m₂ + 1)) (y : M) : ℝ :=
    L J y (lorentzGrad g V y) + cV * (V y - E₀) * g.traceBilin (g.symmCovDerivOneForm (L J)) y
  let fSL : M → ℝ := fun y ↦ ∑ J : Fin (m₂ + 1), (t ^ (J.1 + 1) / (J.1 + 1 : ℝ)) * fL J y
  have hV' : MDiffAt (fun y ↦ cV * (V y - E₀)) x := (mdifferentiableAt_const (c := cV)).mul
    (((hV x).mdifferentiableAt (by simp)).sub (mdifferentiableAt_const (c := E₀)))
  have hSC : MDiffAt fSC x := mdiffAt_finset_sum_const_mul Finset.univ _ fun P _ ↦ htrC P
  have hfL (J : Fin (m₂ + 1)) : MDiffAt (fL J) x := (hLV J).add (hV'.mul (htrL J))
  have hSL : MDiffAt fSL x := mdiffAt_finset_sum_const_mul Finset.univ _ fun J _ ↦ hfL J
  have hfSL : mvfderiv I fSL x u = ∑ J : Fin (m₂ + 1), (t ^ (J.1 + 1) / (J.1 + 1 : ℝ)) *
      (mvfderiv I (fun y ↦ L J y (lorentzGrad g V y)) x u + cV * (V x - E₀) *
        mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L J))) x u +
        cV * mvfderiv I V x u * g.traceBilin (g.symmCovDerivOneForm (L J)) x) := by
    rw [mvfderiv_finset_sum_const_mul_apply Finset.univ _ (f := fL) (fun J _ ↦ hfL J) u]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    dsimp only [fL]; rw [mvfderiv_fun_add_apply (fun y ↦ L J y (lorentzGrad g V y))
      (fun y ↦ cV * (V y - E₀) * g.traceBilin (g.symmCovDerivOneForm (L J)) y)
      (hLV J) (hV'.mul (htrL J)) u, mvfderiv_scaledPot_mul_apply cV E₀ hV (htrL J) u]; ring
  rw [show polyK₀ g V E₀ m₁ m₂ C L (K₀ 0) t = fun y ↦ (cV * (V y - E₀) * fSC y + fSL y) + K₀ 0 y
      from rfl, mvfderiv_fun_add_apply (fun y ↦ cV * (V y - E₀) * fSC y + fSL y) (K₀ 0)
      ((hV'.mul hSC).add hSL) ((h.smooth₀.contMDiff_at 0 x).mdifferentiableAt (by simp)) u,
    mvfderiv_fun_add_apply (fun y ↦ cV * (V y - E₀) * fSC y) fSL (hV'.mul hSC) hSL u,
    mvfderiv_scaledPot_mul_apply cV E₀ hV hSC u,
    mvfderiv_finset_sum_const_mul_apply Finset.univ _ (fun P _ ↦ htrC P) u, hfSL] at heq
  simp only [cV, fSC, polyK₂_apply, polyX_apply, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul] at heq
  have hP : 2 * ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) *
      ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * mvfderiv I (g.traceBilin (C P.succ)) x u +
        (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * g.traceBilin (C P.succ) x -
        C P.succ x u (lorentzGrad g V x) - (V x - E₀) * g.cktAssociatedOneForm (C P.succ) x u) =
      (2 / (Module.finrank ℝ E : ℝ) * (V x - E₀) * ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) *
          mvfderiv I (g.traceBilin (C P.succ)) x u + (∑ P : Fin m₁, (t ^ (P.1 + 1) /
          (P.1 + 1 : ℝ)) * g.traceBilin (C P.succ) x) * (2 / (Module.finrank ℝ E : ℝ) *
          mvfderiv I V x u)) - 2 * ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) *
        C P.succ x u (lorentzGrad g V x) - 2 * (V x - E₀) * ∑ P : Fin m₁,
        (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * g.cktAssociatedOneForm (C P.succ) x u := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show ∑ J : Fin m₂, ((J.1 + 1 : ℝ) * t ^ J.1) * L J.succ x u =
      ∑ J : Fin m₂, (J.1 + 1 : ℝ) * (t ^ J.1 * L J.succ x u) from
    Finset.sum_congr rfl fun _ _ ↦ by ring]
  linarith

/-- **Repaired polynomial integrability condition
(`eq.cons11.5`, repaired product-rule form)**: includes the product-rule terms
`+ (2 / n) V_{,a} C_{(P)}{}^b{}_b` and `+ (2 / n) V_{,a} L_{(M)}{}^b{}_{;b}` omitted in
`main.tex:1034-1035`. -/
theorem poly_integrability_time_space
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E)
    (t : ℝ) (x : M) (u : TangentSpace I x) :
    ∑ J : Fin (m₂ - 1), ((J.1 : ℝ) + 2) * ((J.1 : ℝ) + 1) * t ^ J.1 *
        L ⟨J.1 + 2, by omega⟩ x u +
      2 * ∑ P : Fin m₁, ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
          mvfderiv I (g.traceBilin (C P.succ)) x u +
          (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * g.traceBilin (C P.succ) x -
          (V x - E₀) * g.cktAssociatedOneForm (C P.succ) x u -
          C P.succ x u (lorentzGrad g V x)) * t ^ P.1 +
      ∑ J : Fin (m₂ + 1), (mvfderiv I (fun y ↦ L J y (lorentzGrad g V y)) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
            mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L J))) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
            g.traceBilin (g.symmCovDerivOneForm (L J)) x) * t ^ J.1 = 0 := by
  let a₀ := mvfderiv I (K₀ 0) x u - 2 * C 0 x u (lorentzGrad g V x) -
    2 * (V x - E₀) * g.cktAssociatedOneForm (C 0) x u
  let bM (J : Fin (m₂ + 1)) := mvfderiv I (fun y ↦ L J y (lorentzGrad g V y)) x u +
    (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
      mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L J))) x u +
    (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
      g.traceBilin (g.symmCovDerivOneForm (L J)) x
  let dP (P : Fin m₁) := (1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
      mvfderiv I (g.traceBilin (C P.succ)) x u +
    (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * g.traceBilin (C P.succ) x -
    C P.succ x u (lorentzGrad g V x) - (V x - E₀) * g.cktAssociatedOneForm (C P.succ) x u
  have hdL : HasDerivAt (fun τ : ℝ ↦ ∑ J : Fin m₂, ((J.1 + 1 : ℝ) * τ ^ J.1) * L J.succ x u)
      (∑ J : Fin (m₂ - 1), ((J.1 : ℝ) + 2) * ((J.1 : ℝ) + 1) * t ^ J.1 *
        L ⟨J.1 + 2, by omega⟩ x u) t := by
    cases m₂ with | zero => simpa using hasDerivAt_const t (0 : ℝ) | succ m₂' =>
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun J _ ↦
        ((hasDerivAt_pow J.1 t).const_mul (J.1 + 1 : ℝ)).mul_const (L J.succ x u)).congr_deriv ?_
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.cast_zero, zero_add, zero_mul, mul_zero,
        Nat.add_sub_cancel, Fin.val_succ, Nat.add_succ_sub_one]
      exact Finset.sum_congr rfl fun J _ ↦ by
        rw [show J.succ.succ = ⟨J.1 + 2, by omega⟩ from Fin.ext (by simp)]; push_cast; ring
  have hd := ((((hasDerivAt_const t a₀).fun_add hdL).fun_add (HasDerivAt.fun_sum
    (u := (Finset.univ : Finset (Fin (m₂ + 1)))) fun J _ ↦
      (hasDerivAt_poly_pow_div J.1 t).mul_const (bM J))).fun_add ((HasDerivAt.fun_sum
    (u := (Finset.univ : Finset (Fin m₁))) fun P _ ↦
      (hasDerivAt_poly_pow_div P.1 t).mul_const (dP P)).const_mul 2)).deriv
  rw [show (fun τ : ℝ ↦ a₀ + ∑ J : Fin m₂, ((J.1 + 1 : ℝ) * τ ^ J.1) * L J.succ x u +
      ∑ J : Fin (m₂ + 1), (τ ^ (J.1 + 1) / (J.1 + 1 : ℝ)) * bM J +
      2 * ∑ P : Fin m₁, (τ ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * dP P) = fun _ ↦ 0 from
    funext fun τ ↦ poly_eq_grad_scalar h hV hn τ x u, deriv_const, zero_add] at hd
  rw [show ∑ J : Fin (m₂ + 1), bM J * t ^ J.1 = ∑ J : Fin (m₂ + 1), t ^ J.1 * bM J from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
    show ∑ P : Fin m₁, ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
        mvfderiv I (g.traceBilin (C P.succ)) x u + (1 / (Module.finrank ℝ E : ℝ)) *
        mvfderiv I V x u * g.traceBilin (C P.succ) x - (V x - E₀) *
        g.cktAssociatedOneForm (C P.succ) x u - C P.succ x u (lorentzGrad g V x)) * t ^ P.1 =
      ∑ P : Fin m₁, t ^ P.1 * dP P from Finset.sum_congr rfl fun _ _ ↦ by dsimp only [dP]; ring]
  linarith

/-- Polynomial spatial curl integrability condition `eq.cons11.6`. -/
theorem poly_integrability_space_space
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (t : ℝ) (x : M) (u v : TangentSpace I x) :
    2 * antisymmCovDerivOneForm g (fun y ↦ C 0 y (lorentzGrad g V y)) x u v +
      2 * antisymmCovDerivOneForm g
        (fun y ↦ (V y - E₀) • g.cktAssociatedOneForm (C 0) y) x u v -
      ∑ J : Fin m₂, ((J.1 + 1 : ℝ) * t ^ J.1) * antisymmCovDerivOneForm g (L J.succ) x u v +
      2 * ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) *
        (antisymmCovDerivOneForm g (fun y ↦ C P.succ y (lorentzGrad g V y)) x u v +
          antisymmCovDerivOneForm g
            (fun y ↦ (V y - E₀) • g.cktAssociatedOneForm (C P.succ) y) x u v) = 0 := by
  have hint := h.integrability_space_space hV t x u v
  let a₂ (P : Fin (m₁ + 1)) (y : M) := C P y (lorentzGrad g V y)
  let b₂ (P : Fin (m₁ + 1)) (y : M) := (V y - E₀) • g.cktAssociatedOneForm (C P) y
  have hanti (f : Fin (m₁ + 1) → (y : M) → TangentSpace I y →L[ℝ] ℝ)
      (hf : ∀ P, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (f P y))) :
      antisymmCovDerivOneForm g (fun y ↦ f 0 y +
          ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • f P.succ y) x u v =
        antisymmCovDerivOneForm g (f 0) x u v + ∑ P : Fin m₁,
          (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * antisymmCovDerivOneForm g (f P.succ) x u v := by
    have hsm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y
        (∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • f P.succ y)) :=
      (ContMDiff.sum_section fun (P : Fin m₁) (_ : P ∈ Finset.univ) ↦
        (contMDiff_const (c := t ^ (P.1 + 1) / (P.1 + 1 : ℝ))).smul_section (hf P.succ)).congr
        fun _ ↦ rfl
    rw [show (fun y ↦ f 0 y + ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • f P.succ y) =
        f 0 + fun y ↦ ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • f P.succ y from rfl,
      antisymmCovDerivOneForm_add g ((hf 0 x).mdifferentiableAt (by simp))
        ((hsm x).mdifferentiableAt (by simp)) u v,
      antisymmCovDerivOneForm_finset_sum g Finset.univ _ (fun P _ ↦ hf P.succ) x u v]
  have hK₂V : antisymmCovDerivOneForm g
      (fun y ↦ polyK₂ (I := I) m₁ C t y (lorentzGrad g V y)) x u v =
      antisymmCovDerivOneForm g (a₂ 0) x u v + ∑ P : Fin m₁,
        (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * antisymmCovDerivOneForm g (a₂ P.succ) x u v := by
    rw [← hanti a₂ fun P ↦ (poly_ckt_C h P).contMDiff.clm_bundle_apply
      (contMDiff_lorentzGrad g hV)]; congr 1; funext y; ext w; simp [a₂]
  have hVX : antisymmCovDerivOneForm g (fun y ↦ (V y - E₀) • X t y) x u v =
      antisymmCovDerivOneForm g (b₂ 0) x u v + ∑ P : Fin m₁,
        (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * antisymmCovDerivOneForm g (b₂ P.succ) x u v := by
    rw [← hanti b₂ fun P ↦ (hV.sub contMDiff_const).smul_section
      (poly_ckt_C h P).contMDiff_associated]
    congr 1; funext y; ext w; dsimp only [b₂, _root_.add_apply, _root_.smul_apply]
    rw [poly_X_eq h t y]; simp only [polyX_apply, _root_.add_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdK₁ : deriv (fun τ ↦ antisymmCovDerivOneForm g (polyK₁ (I := I) m₂ L τ) x u v) t =
      ∑ J : Fin m₂, ((J.1 + 1 : ℝ) * t ^ J.1) * antisymmCovDerivOneForm g (L J.succ) x u v := by
    have hfun : (fun τ ↦ antisymmCovDerivOneForm g (polyK₁ (I := I) m₂ L τ) x u v) =
        fun τ ↦ antisymmCovDerivOneForm g (L 0) x u v + ∑ J : Fin m₂,
          τ ^ (J.1 + 1) * antisymmCovDerivOneForm g (L J.succ) x u v := funext fun τ ↦ by
      rw [polyK₁_def, antisymmCovDerivOneForm_finset_sum g Finset.univ
        (fun J : Fin (m₂ + 1) ↦ τ ^ J.1) (fun J _ ↦ poly_contMDiff_L h J) x u v,
        Fin.sum_univ_succ]; simp
    rw [hfun, ((hasDerivAt_const t (antisymmCovDerivOneForm g (L 0) x u v)).fun_add
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m₂))) fun J _ ↦ by
        simpa [Nat.cast_add] using (hasDerivAt_pow (J.1 + 1) t).mul_const _)).deriv]; simp
  rw [hK₂V, hVX, hdK₁] at hint; simp only [a₂, b₂] at hint
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib] at hint ⊢
  simp_rw [mul_assoc] at hint ⊢; linarith

end PolySol

/-- **Disproof of printed `eq.cons11.5` (`main.tex:1034-1035`)**: on `E² \ {0}`
with `V(p) = ‖p‖⁻²`, `E₀ = 0`, `m₁ = 0`, `m₂ = 0`, `C = 0`, `L 0 = radialOneForm 0`, `K₀ = 0`,
`ψ = 1`, `X = 0`, `IsDirectQFISolution` holds, while the printed `eq.cons11.5` (omitting
`+ (2 / n) V_{,a} C_{(P)}{}^b{}_b` and `+ (2 / n) V_{,a} L_{(M)}{}^b{}_{;b}`) is nonzero. -/
theorem printed_eq_cons11_5_false :
    ∃ (p : puncturedPlane) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) (t : ℝ),
      let C : Fin 1 → (x : puncturedPlane) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ := 0
      let L : Fin 1 → (x : puncturedPlane) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ := fun _ ↦ radialOneForm 0
      let K₀ : ℝ → puncturedPlane → ℝ := 0
      let ψ : ℝ → puncturedPlane → ℝ := fun _ _ ↦ 1
      let X : ℝ → (x : puncturedPlane) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ := 0
      IsDirectQFISolution puncturedPlaneMetric invSqPotential 0
          (polyK₂ (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 0 C)
          (polyK₁ (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 0 L) K₀ ψ X ∧
        ∑ J : Fin 1, (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (fun y ↦ L J y (lorentzGrad puncturedPlaneMetric invSqPotential y)) p u +
            (2 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) * (invSqPotential p - 0) *
              mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (puncturedPlaneMetric.traceBilin
                (puncturedPlaneMetric.symmCovDerivOneForm (L J))) p u) * t ^ J.1 ≠ 0 := by
  obtain ⟨p0, u0, t0, hsol, hne0⟩ := printed_eq_cons7_1_false
  refine ⟨p0, u0, 0, ?_, ?_⟩
  · rw [show polyK₂ (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 0 (0 : Fin 1 → (x : puncturedPlane) →
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →L[ℝ] ℝ) = 0 from by
        funext τ y; ext a b; simp,
      show polyK₁ (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 0 (fun _ : Fin 1 ↦ radialOneForm 0) =
        radialOneForm from by funext τ y; ext w; simp [polyK₁_apply, radialOneForm_apply]]
    exact hsol
  · have htr : (fun y : puncturedPlane ↦ puncturedPlaneMetric.traceBilin
        (puncturedPlaneMetric.symmCovDerivOneForm (radialOneForm 0)) y) = fun _ ↦ (2 : ℝ) := by
      funext y; have hψ := hsol.finrank_mul_psi_eq 0 y
      have htd : timeDerivBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := puncturedPlane)
          0 0 = 0 := funext fun z ↦ by ext a b; rw [hsol.smooth₂.timeDeriv_apply]; simp
      rw [htd, puncturedPlaneMetric.traceBilin_zero, add_zero] at hψ; simpa using hψ.symm
    have ht0 (τ : ℝ) : timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        radialOneForm τ p0 u0 = 0 := by
      rw [hsol.smooth₁.timeDeriv_apply]; simp [radialOneForm_apply]
    rw [show timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) radialOneForm) t0 p0 u0 = 0 from by
        rw [hsol.smooth₁.timeDeriv.timeDeriv_apply, funext ht0]; simp,
      show timeDerivBilin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        0 t0 p0 u0 (lorentzGrad puncturedPlaneMetric invSqPotential p0) = 0 from by
        rw [hsol.smooth₂.timeDeriv_apply]; simp,
      show timeDerivOneForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 0 t0 p0 u0 = 0 from by
        rw [hsol.smoothX.timeDeriv_apply]; simp,
      show (fun y ↦ radialOneForm t0 y (lorentzGrad puncturedPlaneMetric invSqPotential y)) =
        fun y ↦ radialOneForm 0 y (lorentzGrad puncturedPlaneMetric invSqPotential y) from
        funext fun y ↦ by simp [radialOneForm_apply], mvfderiv_const, _root_.zero_apply] at hne0
    simp only [sub_zero, mul_zero, zero_add, add_zero] at hne0; rw [Fin.sum_univ_one]
    simpa only [Fin.val_zero, pow_zero, mul_one, htr, mvfderiv_const, _root_.zero_apply, mul_zero,
      add_zero] using hne0

end ExtractionAndReductions
end PolynomialMethod

end Papers.arxiv_2209_04700
