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
public import Papers.arxiv_2209_04700.ConstrainedGeodesics
public import Papers.arxiv_2209_04700.ConstrainedQFI
public import Papers.arxiv_2209_04700.ConstrainedQFICompleteness
public import Papers.arxiv_2209_04700.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2209_04700.ConstrainedQFIDecomposition
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Appendix Mixed Case II (`m₁ ≠ m₂`, Infinite Branch) and Case III (`m₁ = m₂ = ∞`)

Formalizes the exponential-ansatz Case III and mixed finite/exponential Case II of Appendix
`sec.solution` of Mitsopoulos and Tsamparlis (2022), `arXiv:2209.04700v1` (`Symmetry` 14(9), 1870,
`main.tex:1216-1282`), completing Theorem 1 (`theorem.energy.constrained.systems`) and its geodesic
specialization Theorem 2 (`theorem.geodesics.constrained`) in the exponential and mixed branches
under standard Lean axioms.

## Main declarations
- `expK₂`, `expK₁`, `expResidualG`: exponential ansätze `K_{ab} = e^{λ t} C_{ab}`,
  `K_a = e^{μ t} L_a`, and integration residual `G(q)` (`eq.cons18`).
- `exp_ckt_C`, `exp_contMDiff_L`, `exp_X_eq`, `exp_psi_eq`, `exp_K₀_eq`, `exp_eq_symm_deriv`,
  `exp_eq_grad_scalar`: exponential PDE system (`eq.cons18`--`eq.cons18.2`).
- `exp_subcase_ne` (`λ ≠ μ`, gradient CKT and reduced LFI `I_e(λ ≠ μ)`), `exp_subcase_eq`
  (`λ = μ`, reducible CKT `L_{(a;b)}` and `I_e(λ = μ)`), `theorem1_exponential_completeness`, and
  `theorem2_exponential_completeness`.
- `mixed_polyC_expL_completeness`, `mixed_expC_polyL_completeness`,
  `theorem2_mixed_polyC_expL_completeness`, `theorem2_mixed_expC_polyL_completeness`: mixed
  Case II (`m₁` finite, `m₂ = ∞` and `m₁ = ∞`, `m₂` finite, `main.tex:1216-1218`).

## Source correspondence
`main.tex` (`arXiv:2209.04700v1`, Appendix ,
lines 1216--1282): Case II mixed infinite/finite branches and Case III --
.

## Formalization Notes
None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

section Helpers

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

private theorem iteratedDeriv_sum_pow_zero {N : ℕ} (j : Fin N) (a : Fin N → ℝ) :
    iteratedDeriv j.1 (fun τ : ℝ ↦ ∑ k : Fin N, τ ^ k.1 * a k) 0 = (j.1.factorial : ℝ) * a j := by
  rw [iteratedDeriv_fun_sum fun k _ ↦ ((contDiff_id.pow k.1).mul contDiff_const).contDiffAt]
  simp_rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Fin.val_ne_iff.mpr hkj.symm])
    (fun h ↦ absurd (Finset.mem_univ j) h)]; simp

private theorem eq_zero_of_sum_pow_eq_zero {N : ℕ} {c : Fin N → ℝ}
    (h : ∀ t : ℝ, ∑ i : Fin N, t ^ i.1 * c i = 0) (i : Fin N) : c i = 0 := by
  have h0 := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv i.1 f 0) (funext h)
  rw [iteratedDeriv_sum_pow_zero, iteratedDeriv_fun_const_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.1))

private theorem iteratedDeriv_sum_pow_zero_of_lt {N M : ℕ} (hMN : M ≤ N) (b : Fin M → ℝ) :
    iteratedDeriv N (fun τ : ℝ ↦ ∑ j : Fin M, τ ^ j.1 * b j) 0 = 0 := by
  rw [iteratedDeriv_fun_sum fun j _ ↦ ((contDiff_id.pow j.1).mul contDiff_const).contDiffAt]
  simp_rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  exact Finset.sum_eq_zero fun j _ ↦ by
    have hne : N ≠ j.1 := by omega
    simp [hne]

private theorem eq_zero_of_exp_add_fin_poly_eq_zero {N : ℕ} {c a : ℝ} {b : Fin N → ℝ}
    (hc : c ≠ 0) (h : ∀ t : ℝ, Real.exp (c * t) * a + ∑ j : Fin N, t ^ j.1 * b j = 0) :
    a = 0 ∧ ∀ j : Fin N, b j = 0 := by
  let f₁ : ℝ → ℝ := fun t ↦ Real.exp (c * t) * a
  let f₂ : ℝ → ℝ := fun t ↦ ∑ j : Fin N, t ^ j.1 * b j
  have hf₁ : ContDiffAt ℝ N f₁ 0 :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).contDiffAt
  have hf₂ : ContDiffAt ℝ N f₂ 0 :=
    (ContDiff.sum fun j _ ↦ (contDiff_id.pow j.1).mul contDiff_const).contDiffAt
  have h0 := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv N f 0) (funext h)
  change iteratedDeriv N (f₁ + f₂) 0 = _ at h0
  rw [iteratedDeriv_add hf₁ hf₂, iteratedDeriv_fun_const_zero,
    iteratedDeriv_sum_pow_zero_of_lt le_rfl b, add_zero,
    iteratedDeriv_mul_const_field, iteratedDeriv_exp_const_mul] at h0
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  have ha : a = 0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero N hc)
  refine ⟨ha, fun j ↦ eq_zero_of_sum_pow_eq_zero (fun t ↦ ?_) j⟩
  have ht := h t
  rw [ha, mul_zero, zero_add] at ht
  exact ht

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

omit [FiniteDimensional ℝ E] in
private theorem isLocallyConstant_of_mvfderiv_zero {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (hdF : ∀ x u, mvfderiv I F x u = 0) : IsLocallyConstant F :=
  (hF.mdifferentiable (by simp)).isLocallyConstant_of_mfderiv_eq_zero fun x ↦
    TauCeti.mvfderiv_eq_zero_iff.mp (ContinuousLinearMap.ext (hdF x))

private theorem contMDiff_evalLorentzGrad {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) ∞ V) {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ L x (lorentzGrad g V x)) := fun x ↦ by
  simpa [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply] using
    (contMDiffAt_totalSpace_iff.mp ((hL x).clm_bundle_apply (contMDiff_lorentzGrad g hV x))).2

private theorem traceBilin_const_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.traceBilin (fun y ↦ c • B y) x = c * g.traceBilin B x := by
  simp only [g.traceBilin_apply]
  rw [show (c • B x).toBilinForm = c • (B x).toBilinForm from by ext; simp,
    LinearMap.BilinForm.metricTrace_smul]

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

end ManifoldHelpers
end Helpers

/-! ### 1. Exponential Ansätze (`eq.cons18`–`eq.cons18.2`) -/

section CaseThree

section ExpDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Exponential `(0, 2)` tensor ansatz `K_{ab}(t, q) = e^{λ t} C_{ab}(q)`. -/
def expK₂ (lam : ℝ) (C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  Real.exp (lam * t) • C x

theorem expK₂_def (lam : ℝ) (C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    expK₂ (I := I) lam C = fun t x ↦ Real.exp (lam * t) • C x := (rfl)

@[simp, grind =] theorem expK₂_apply (lam : ℝ)
    (C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) (u v : TangentSpace I x) :
    expK₂ (I := I) lam C t x u v = Real.exp (lam * t) * C x u v := by simp [expK₂]

@[simp] theorem expK₂_eval_zero (lam : ℝ)
    (C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    expK₂ (I := I) lam C 0 x = C x := by simp [expK₂]

/-- Exponential 1-form ansatz `K_a(t, q) = e^{μ t} L_a(q)`. -/
def expK₁ (mu : ℝ) (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  Real.exp (mu * t) • L x

theorem expK₁_def (mu : ℝ) (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    expK₁ (I := I) mu L = fun t x ↦ Real.exp (mu * t) • L x := (rfl)

@[simp, grind =] theorem expK₁_apply (mu : ℝ) (L : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) (u : TangentSpace I x) :
    expK₁ (I := I) mu L t x u = Real.exp (mu * t) * L x u := by simp [expK₁]

@[simp] theorem expK₁_eval_zero (mu : ℝ) (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    expK₁ (I := I) mu L 0 x = L x := by simp [expK₁]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- Integration constant `G(q)` in `eq.cons18` obtained by subtracting the exponential terms at
`t = 0` from `K₀(0, q)`. -/
def expResidualG (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (V : M → ℝ) (E₀ mu : ℝ)
    (C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (K₀ : ℝ → M → ℝ) (x : M) : ℝ :=
  K₀ 0 x - (1 / mu) * (L x (lorentzGrad g V x) +
      (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin (g.symmCovDerivOneForm L) x) -
    (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin C x

theorem expResidualG_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (V : M → ℝ)
    (E₀ mu : ℝ) (C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (K₀ : ℝ → M → ℝ) :
    expResidualG g V E₀ mu C L K₀ = fun x ↦ K₀ 0 x - (1 / mu) * (L x (lorentzGrad g V x) +
        (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin (g.symmCovDerivOneForm L) x) -
      (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin C x := (rfl)

@[simp, grind =] theorem expResidualG_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : M → ℝ) (E₀ mu : ℝ)
    (C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (K₀ : ℝ → M → ℝ) (x : M) :
    expResidualG g V E₀ mu C L K₀ x = K₀ 0 x - (1 / mu) * (L x (lorentzGrad g V x) +
        (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin (g.symmCovDerivOneForm L) x) -
      (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin C x := (rfl)

end ExpDefs

section ExpProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {V : M → ℝ} {E₀ lam mu : ℝ}
  {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}

private lemma timeDerivBilin_expK₂
    (hK₂ : IsSmoothTimeDepBilin (I := I) (expK₂ (I := I) lam C)) (t : ℝ) (x : M) :
    timeDerivBilin (I := I) (expK₂ (I := I) lam C) t x = (lam * Real.exp (lam * t)) • C x := by
  ext u v; rw [hK₂.timeDeriv_apply t x u v]
  have hd := (((hasDerivAt_id' t).const_mul lam).exp.mul_const (C x u v))
  rw [show (fun τ ↦ expK₂ (I := I) lam C τ x u v) = fun τ ↦ Real.exp (lam * τ) * C x u v from
    funext fun _ ↦ expK₂_apply lam C _ x u v, hd.deriv]
  simp only [_root_.smul_apply, smul_eq_mul]; ring

private lemma timeDerivOneForm_expK₁
    (hK₁ : IsSmoothTimeDepOneForm (I := I) (expK₁ (I := I) mu L)) (t : ℝ) (x : M) :
    timeDerivOneForm (I := I) (expK₁ (I := I) mu L) t x = (mu * Real.exp (mu * t)) • L x := by
  ext u; rw [hK₁.timeDeriv_apply t x u]
  have hd := (((hasDerivAt_id' t).const_mul mu).exp.mul_const (L x u))
  rw [show (fun τ ↦ expK₁ (I := I) mu L τ x u) = fun τ ↦ Real.exp (mu * τ) * L x u from
    funext fun _ ↦ expK₁_apply mu L _ x u, hd.deriv]
  simp only [_root_.smul_apply, smul_eq_mul]; ring

/-- In Case III, `C` is a CKT with associated 1-form `B = g.cktAssociatedOneForm C`. -/
theorem exp_ckt_C
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ ψ X) :
    g.IsConformalKillingTensor2With (g.cktAssociatedOneForm C) C := by
  have h0 := h.eq_ckt 0
  rw [show expK₂ (I := I) lam C 0 = C from funext (expK₂_eval_zero lam C)] at h0
  exact h0.congr (fun x ↦ congrFun h0.eq_cktAssociatedOneForm x)

/-- Smoothness of the spatial 1-form `L` in the exponential ansatz. -/
theorem exp_contMDiff_L
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ ψ X) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x)) := by
  have h0 := h.smooth₁.contMDiff_at 0
  simpa [expK₁_eval_zero] using h0

/-- Associated 1-form `X(t, x) = e^{λ t} B(x)` in Case III. -/
theorem exp_X_eq
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ ψ X)
    (t : ℝ) (x : M) : X t x = Real.exp (lam * t) • g.cktAssociatedOneForm C x :=
  congrFun ((h.eq_ckt t).associated_unique ((exp_ckt_C h).const_smul (Real.exp (lam * t)))) x

/-- Conformal factor `ψ(t, x)` in Case III (`eq.cons6.2`). -/
theorem exp_psi_eq
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (t : ℝ) (x : M) :
    ψ t x = (1 / (Module.finrank ℝ E : ℝ)) *
      (Real.exp (mu * t) * g.traceBilin (g.symmCovDerivOneForm L) x +
        lam * Real.exp (lam * t) * g.traceBilin C x) := by
  rw [h.psi_eq hn t x, show expK₁ (I := I) mu L t = Real.exp (mu * t) • L from rfl,
    show g.symmCovDerivOneForm (Real.exp (mu * t) • L) =
      fun y ↦ Real.exp (mu * t) • g.symmCovDerivOneForm L y from
      funext fun y ↦ g.symmCovDerivOneForm_const_smul _ L y,
    show timeDerivBilin (I := I) (expK₂ (I := I) lam C) t =
      fun y ↦ (lam * Real.exp (lam * t)) • C y from
      funext fun y ↦ timeDerivBilin_expK₂ h.smooth₂ t y,
    traceBilin_const_smul g (Real.exp (mu * t)),
    traceBilin_const_smul g (lam * Real.exp (lam * t))]

/-- Integrated scalar `K` in Case III (`eq.cons18`, `main.tex:1226`). -/
theorem exp_K₀_eq
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ ψ X)
    (hmu : mu ≠ 0) (hn : 0 < Module.finrank ℝ E) (t : ℝ) (x : M) :
    K₀ t x = (Real.exp (mu * t) / mu) * (L x (lorentzGrad g V x) +
        (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin (g.symmCovDerivOneForm L) x) +
      (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin C x * Real.exp (lam * t) +
      expResidualG g V E₀ mu C L K₀ x := by
  let A := L x (lorentzGrad g V x) +
    (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin (g.symmCovDerivOneForm L) x
  let B := (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin C x
  let G := expResidualG g V E₀ mu C L K₀ x
  let F : ℝ → ℝ := fun τ ↦ K₀ τ x - ((Real.exp (mu * τ) / mu) * A + B * Real.exp (lam * τ) + G)
  have hd (τ : ℝ) : HasDerivAt F 0 τ := by
    have hEmu : HasDerivAt (fun r ↦ Real.exp (mu * r) / mu) (Real.exp (mu * τ)) τ := by
      refine ((((hasDerivAt_id' τ).const_mul mu).exp).div_const mu).congr_deriv ?_
      field_simp [hmu]
    have hElam : HasDerivAt (fun r ↦ Real.exp (lam * r)) (lam * Real.exp (lam * τ)) τ := by
      convert ((hasDerivAt_id' τ).const_mul lam).exp using 1; ring
    refine ((h.smooth₀.differentiableAt x τ).hasDerivAt.sub
      (((hEmu.mul_const A).add (hElam.const_mul B)).add (hasDerivAt_const τ G))).congr_deriv ?_
    have heq := h.eq_time_scalar τ x
    rw [exp_psi_eq h hn τ x, expK₁_apply] at heq
    have hs : deriv (fun r ↦ K₀ r x) τ =
        Real.exp (mu * τ) * A + B * (lam * Real.exp (lam * τ)) := by
      rw [heq]; dsimp only [A, B]; ring
    linarith
  have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t 0
  have h0 : F 0 = 0 := by simp [F, G, A, B]
  have hFt : F t = 0 := hc.trans h0
  dsimp only [F, A, B, G] at hFt; linarith

/-- Smoothness of `expResidualG g V E₀ mu C L K₀`. -/
theorem exp_contMDiff_residualG
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) :
    ContMDiff I 𝓘(ℝ) ∞ (expResidualG g V E₀ mu C L K₀) :=
  ((h.smooth₀.contMDiff_at 0).sub (contMDiff_const.mul ((contMDiff_evalLorentzGrad hV
    (exp_contMDiff_L h)).add ((contMDiff_const.mul (hV.sub contMDiff_const)).mul
      (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm (exp_contMDiff_L h))))))).sub
    ((contMDiff_const.mul (hV.sub contMDiff_const)).mul
      (g.contMDiff_traceBilin (exp_ckt_C h).contMDiff))

/-- Exponential symmetrized derivative condition (`eq.cons18.1`, `main.tex:1230`). -/
theorem exp_eq_symm_deriv
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (t : ℝ) (x : M) (u v : TangentSpace I x) :
    lam * Real.exp (lam * t) *
        (C x u v - (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin C x * g x u v) +
      Real.exp (mu * t) * (g.symmCovDerivOneForm L x u v -
        (1 / (Module.finrank ℝ E : ℝ)) *
          g.traceBilin (g.symmCovDerivOneForm L) x * g x u v) = 0 := by
  have heq := h.eq_symm_deriv t x u v
  rw [timeDerivBilin_expK₂ h.smooth₂ t x, exp_psi_eq h hn t x,
    show expK₁ (I := I) mu L t = Real.exp (mu * t) • L from rfl,
    g.symmCovDerivOneForm_const_smul] at heq
  simp only [_root_.smul_apply, smul_eq_mul] at heq
  linarith

/-- Exponential spatial gradient condition (`eq.cons18.2`, `main.tex:1231-1232`). -/
theorem exp_eq_grad_scalar
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hmu : mu ≠ 0) (hn : 0 < Module.finrank ℝ E)
    (t : ℝ) (x : M) (u : TangentSpace I x) :
    mvfderiv I (expResidualG g V E₀ mu C L K₀) x u +
      (Real.exp (mu * t) / mu) * (mvfderiv I (fun y ↦ L y (lorentzGrad g V y)) x u +
        (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
          mvfderiv I (g.traceBilin (g.symmCovDerivOneForm L)) x u +
        (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
          g.traceBilin (g.symmCovDerivOneForm L) x + mu ^ 2 * L x u) +
      2 * Real.exp (lam * t) * ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
          mvfderiv I (g.traceBilin C) x u +
        (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * g.traceBilin C x -
        C x u (lorentzGrad g V x) - (V x - E₀) * g.cktAssociatedOneForm C x u) = 0 := by
  have heq := h.eq_grad_scalar t x u
  rw [show K₀ t = fun y ↦ (Real.exp (mu * t) / mu) * (L y (lorentzGrad g V y) +
      (2 / (Module.finrank ℝ E : ℝ)) * (V y - E₀) * g.traceBilin (g.symmCovDerivOneForm L) y) +
      (2 / (Module.finrank ℝ E : ℝ)) * (V y - E₀) * g.traceBilin C y * Real.exp (lam * t) +
      expResidualG g V E₀ mu C L K₀ y from funext fun y ↦ exp_K₀_eq h hmu hn t y,
    exp_X_eq h t x, timeDerivOneForm_expK₁ h.smooth₁ t x] at heq
  have hLV : MDiffAt (fun y ↦ L y (lorentzGrad g V y)) x :=
    (contMDiff_evalLorentzGrad hV (exp_contMDiff_L h) x).mdifferentiableAt (by simp)
  have htrL : MDiffAt (g.traceBilin (g.symmCovDerivOneForm L)) x :=
    (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm
      (exp_contMDiff_L h)) x).mdifferentiableAt (by simp)
  have htrC : MDiffAt (g.traceBilin C) x :=
    (g.contMDiff_traceBilin (exp_ckt_C h).contMDiff x).mdifferentiableAt (by simp)
  have hcV : MDiffAt (fun y ↦ (2 / (Module.finrank ℝ E : ℝ)) * (V y - E₀) *
      g.traceBilin (g.symmCovDerivOneForm L) y) x :=
    ((mdifferentiableAt_const (c := 2 / (Module.finrank ℝ E : ℝ))).mul
      (((hV x).mdifferentiableAt (by simp)).sub (mdifferentiableAt_const (c := E₀)))).mul htrL
  have hA_in : MDiffAt (fun y ↦ L y (lorentzGrad g V y) +
      (2 / (Module.finrank ℝ E : ℝ)) * (V y - E₀) * g.traceBilin (g.symmCovDerivOneForm L) y) x :=
    hLV.add hcV
  have hA : MDiffAt (fun y ↦ (Real.exp (mu * t) / mu) * (L y (lorentzGrad g V y) +
      (2 / (Module.finrank ℝ E : ℝ)) * (V y - E₀) * g.traceBilin (g.symmCovDerivOneForm L) y)) x :=
    (mdifferentiableAt_const (c := Real.exp (mu * t) / mu)).mul hA_in
  have hB_in : MDiffAt (fun y ↦ (2 / (Module.finrank ℝ E : ℝ)) * (V y - E₀) *
      g.traceBilin C y) x :=
    ((mdifferentiableAt_const (c := 2 / (Module.finrank ℝ E : ℝ))).mul
      (((hV x).mdifferentiableAt (by simp)).sub (mdifferentiableAt_const (c := E₀)))).mul htrC
  have hB : MDiffAt (fun y ↦ (2 / (Module.finrank ℝ E : ℝ)) * (V y - E₀) * g.traceBilin C y *
      Real.exp (lam * t)) x :=
    hB_in.mul (mdifferentiableAt_const (c := Real.exp (lam * t)))
  have hAB : MDiffAt (fun y ↦ (Real.exp (mu * t) / mu) * (L y (lorentzGrad g V y) +
      (2 / (Module.finrank ℝ E : ℝ)) * (V y - E₀) * g.traceBilin (g.symmCovDerivOneForm L) y) +
      (2 / (Module.finrank ℝ E : ℝ)) * (V y - E₀) * g.traceBilin C y * Real.exp (lam * t)) x :=
    hA.add hB
  have hG : MDiffAt (expResidualG g V E₀ mu C L K₀) x :=
    (exp_contMDiff_residualG h hV x).mdifferentiableAt (by simp)
  rw [mvfderiv_fun_add_apply _ _ hAB hG u, mvfderiv_fun_add_apply _ _ hA hB u,
    mvfderiv_fun_const_mul_apply _ hA_in u, mvfderiv_fun_add_apply _ _ hLV hcV u,
    mvfderiv_scaledPot_mul_apply (2 / (Module.finrank ℝ E : ℝ)) E₀ hV htrL u,
    show (fun y ↦ (2 / (Module.finrank ℝ E : ℝ)) * (V y - E₀) * g.traceBilin C y *
      Real.exp (lam * t)) = fun y ↦ Real.exp (lam * t) *
        ((2 / (Module.finrank ℝ E : ℝ)) * (V y - E₀) * g.traceBilin C y) from
      funext fun y ↦ by ring,
    mvfderiv_fun_const_mul_apply (Real.exp (lam * t)) hB_in u,
    mvfderiv_scaledPot_mul_apply (2 / (Module.finrank ℝ E : ℝ)) E₀ hV htrC u] at heq
  simp only [expK₂_apply, _root_.smul_apply, smul_eq_mul] at heq
  have hmu2 : Real.exp (mu * t) / mu * (mu ^ 2 * L x u) = mu * Real.exp (mu * t) * L x u := by
    field_simp [hmu]
  linear_combination heq + hmu2

/-- **Case III, Subcase 1 (`λ ≠ μ`, `main.tex:1237-1256`)**:
`C = f g` is a gradient CKT, `L` is a CKV 1-form with conformal factor `ρ = (1 / n) tr(L_{(a;b)})`,
`G` is locally constant, `(L, dρ)` satisfies `IsExponentialQFICondition` at rate `μ`, and on the
constraint surface `evalQuadraticForm` reduces to `I_e(λ ≠ μ) + G = μ⁻¹ qfiExponential + G`. -/
theorem exp_subcase_ne
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hne : lam ≠ mu)
    (hn : 0 < Module.finrank ℝ E) :
    let f : M → ℝ := fun x ↦ (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin C x
    let rho : M → ℝ := fun x ↦
      (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin (g.symmCovDerivOneForm L) x
    (∀ x, C x = f x • g x) ∧
      g.IsGradientConformalKillingTensor2With f C ∧
      (∀ x, g.symmCovDerivOneForm L x = rho x • g x) ∧
      g.IsConformalKillingFieldWith rho (fun x ↦ g.sharp x (L x)) ∧
      IsLocallyConstant (expResidualG g V E₀ mu C L K₀) ∧
      (∀ x u, L x u = -(1 / mu ^ 2) *
        mvfderiv I (fun y ↦ L y (lorentzGrad g V y) + 2 * (V y - E₀) * rho y) x u) ∧
      IsExponentialQFICondition g V E₀ mu L (fun x ↦ mvfderiv I rho x) ∧
      IsConstrainedQFI g V E₀ (qfiExponential g V mu L) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
        evalQuadraticForm (I := I) (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ t x v =
          Real.exp (mu * t) * (L x v + (1 / mu) * (L x (lorentzGrad g V x) +
            2 * (V x - E₀) * rho x)) + expResidualG g V E₀ mu C L K₀ x ∧
        Real.exp (mu * t) * (L x v + (1 / mu) * (L x (lorentzGrad g V x) +
            2 * (V x - E₀) * rho x)) = (1 / mu) * qfiExponential g V mu L t x v := by
  intro f rho
  have hC : ∀ x, C x = f x • g x := fun x ↦ by
    ext u v
    obtain ⟨_, hmu_eq, hlam_eq⟩ := eq_zero_of_exp_combo_eq_zero hlam hmu hne (a := 0)
      (b := g.symmCovDerivOneForm L x u v - rho x * g x u v)
      (c := lam * (C x u v - f x * g x u v)) fun t ↦ by
        have hs := exp_eq_symm_deriv h hn t x u v
        dsimp only [f, rho]; linarith
    have hc0 := (mul_eq_zero.mp hlam_eq).resolve_left hlam
    change _ = f x * g x u v; linarith
  have hL_sym : ∀ x, g.symmCovDerivOneForm L x = rho x • g x := fun x ↦ by
    ext u v
    obtain ⟨_, hmu_eq, _⟩ := eq_zero_of_exp_combo_eq_zero hlam hmu hne (a := 0)
      (b := g.symmCovDerivOneForm L x u v - rho x * g x u v)
      (c := lam * (C x u v - f x * g x u v)) fun t ↦ by
        have hs := exp_eq_symm_deriv h hn t x u v
        dsimp only [f, rho]; linarith
    change _ = rho x * g x u v; linarith
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f :=
    contMDiff_const.mul (g.contMDiff_traceBilin (exp_ckt_C h).contMDiff)
  have hrho_smooth : ContMDiff I 𝓘(ℝ) ∞ rho :=
    contMDiff_const.mul
      (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm (exp_contMDiff_L h)))
  have hgradC : g.IsGradientConformalKillingTensor2With f C := by
    have heq : C = fun x ↦ f x • g x := funext hC
    rw [heq]; exact g.isGradientConformalKillingTensor2With_smul_metric hf_smooth
  have hckv : g.IsConformalKillingFieldWith rho (fun x ↦ g.sharp x (L x)) :=
    (g.isConformalKillingFieldWith_sharp_iff (exp_contMDiff_L h) rho).2 hL_sym
  have hgrad_ext (x : M) (u : TangentSpace I x) :
      mvfderiv I (expResidualG g V E₀ mu C L K₀) x u = 0 ∧
      mvfderiv I (fun y ↦ L y (lorentzGrad g V y) + 2 * (V y - E₀) * rho y) x u +
        mu ^ 2 * L x u = 0 := by
    let a := mvfderiv I (expResidualG g V E₀ mu C L K₀) x u
    let b := (1 / mu) * (mvfderiv I (fun y ↦ L y (lorentzGrad g V y)) x u +
        (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
          mvfderiv I (g.traceBilin (g.symmCovDerivOneForm L)) x u +
        (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
          g.traceBilin (g.symmCovDerivOneForm L) x + mu ^ 2 * L x u)
    let c := 2 * ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
        mvfderiv I (g.traceBilin C) x u +
        (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * g.traceBilin C x -
        C x u (lorentzGrad g V x) - (V x - E₀) * g.cktAssociatedOneForm C x u)
    obtain ⟨ha0, hb0, _⟩ := eq_zero_of_exp_combo_eq_zero hlam hmu hne (a := a) (b := b) (c := c)
      fun t ↦ by
        have hg := exp_eq_grad_scalar h hV hmu hn t x u
        dsimp only [a, b, c]; linear_combination hg
    have hb_raw : mvfderiv I (fun y ↦ L y (lorentzGrad g V y)) x u +
        (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
          mvfderiv I (g.traceBilin (g.symmCovDerivOneForm L)) x u +
        (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
          g.traceBilin (g.symmCovDerivOneForm L) x + mu ^ 2 * L x u = 0 :=
      (mul_eq_zero.mp hb0).resolve_left (div_ne_zero one_ne_zero hmu)
    have hLV : MDiffAt (fun y ↦ L y (lorentzGrad g V y)) x :=
      (contMDiff_evalLorentzGrad hV (exp_contMDiff_L h) x).mdifferentiableAt (by simp)
    have htrL : MDiffAt (g.traceBilin (g.symmCovDerivOneForm L)) x :=
      (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm (exp_contMDiff_L h))
        x).mdifferentiableAt (by simp)
    have hrho_at : MDiffAt rho x := (hrho_smooth x).mdifferentiableAt (by simp)
    have h2V : MDiffAt (fun y ↦ 2 * (V y - E₀) * rho y) x :=
      ((mdifferentiableAt_const (c := (2 : ℝ))).mul (((hV x).mdifferentiableAt (by simp)).sub
        (mdifferentiableAt_const (c := E₀)))).mul hrho_at
    have hmrho : mvfderiv I rho x u = (1 / (Module.finrank ℝ E : ℝ)) *
        mvfderiv I (g.traceBilin (g.symmCovDerivOneForm L)) x u := by
      rw [show rho = fun y ↦ (1 / (Module.finrank ℝ E : ℝ)) *
          g.traceBilin (g.symmCovDerivOneForm L) y from rfl,
        mvfderiv_fun_const_mul_apply _ htrL u]
    refine ⟨ha0, ?_⟩
    rw [mvfderiv_fun_add_apply _ _ hLV h2V u, mvfderiv_scaledPot_mul_apply 2 E₀ hV hrho_at u, hmrho]
    dsimp only [rho]; linear_combination hb_raw
  have hG_loc : IsLocallyConstant (expResidualG g V E₀ mu C L K₀) :=
    isLocallyConstant_of_mvfderiv_zero (exp_contMDiff_residualG h hV) fun x u ↦ (hgrad_ext x u).1
  have hL_eq (x : M) (u : TangentSpace I x) :
      L x u = -(1 / mu ^ 2) *
        mvfderiv I (fun y ↦ L y (lorentzGrad g V y) + 2 * (V y - E₀) * rho y) x u := by
    have h2 := (hgrad_ext x u).2
    have hmu2 : mu ^ 2 ≠ 0 := pow_ne_zero 2 hmu
    field_simp [hmu2]; linarith
  have hExp : IsExponentialQFICondition g V E₀ mu L (fun x ↦ mvfderiv I rho x) :=
    { lam_ne := hmu
      smoothV := hV
      smoothL := exp_contMDiff_L h
      ckt_L := by
        rw [show g.symmCovDerivOneForm L = fun x ↦ rho x • g x from funext hL_sym]
        exact g.isConformalKillingTensor2With_smul_metric hrho_smooth
      cond_exp := fun x u ↦ by
        have h2 := (hgrad_ext x u).2
        have hLV : MDiffAt (fun y ↦ L y (lorentzGrad g V y)) x :=
          (contMDiff_evalLorentzGrad hV (exp_contMDiff_L h) x).mdifferentiableAt (by simp)
        have hrho_at : MDiffAt rho x := (hrho_smooth x).mdifferentiableAt (by simp)
        have h2V : MDiffAt (fun y ↦ 2 * (V y - E₀) * rho y) x :=
          ((mdifferentiableAt_const (c := (2 : ℝ))).mul (((hV x).mdifferentiableAt (by simp)).sub
            (mdifferentiableAt_const (c := E₀)))).mul hrho_at
        rw [mvfderiv_fun_add_apply _ _ hLV h2V u,
          mvfderiv_scaledPot_mul_apply 2 E₀ hV hrho_at u] at h2
        rw [hL_sym x, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
          g.apply_comm x u (lorentzGrad g V x), apply_lorentzGrad_apply]
        linear_combination h2 }
  refine ⟨hC, hgradC, hL_sym, hckv, hG_loc, hL_eq, hExp, hExp.isConstrainedQFI, fun t x v hcon ↦ ?_⟩
  have hgv : g x v v = -2 * (V x - E₀) := by rw [energyConstraintResidual_apply] at hcon; linarith
  have hK := exp_K₀_eq h hmu hn t x
  rw [evalQuadraticForm_apply, expK₂_apply, expK₁_apply, hK, hC x, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, hgv]
  have h1 : Real.exp (lam * t) * (f x * (-2 * (V x - E₀))) +
      (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin C x * Real.exp (lam * t) = 0 := by
    dsimp only [f]; ring
  have h2 : Real.exp (mu * t) / mu * (L x (lorentzGrad g V x) +
      (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin (g.symmCovDerivOneForm L) x) =
      Real.exp (mu * t) * ((1 / mu) * (L x (lorentzGrad g V x) + 2 * (V x - E₀) * rho x)) := by
    dsimp only [rho]; ring
  constructor
  · linear_combination h1 + h2
  · rw [qfiExponential_apply, hL_sym x, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, hgv]
    field_simp [hmu]; ring

/-- **Case III, Subcase 2 (`λ = μ`, `main.tex:1258-1279`)**:
`λ C = h_sc g - L_{(a;b)}` where `L_{(a;b)}` is a reducible CKT with associated 1-form
`Y = d(h_sc) - λ B`, `G` is locally constant, `(L, Y)` satisfies `IsExponentialQFICondition` at
rate `λ`, and on the constraint surface `λ (evalQuadraticForm - G) = qfiExponential`. -/
theorem exp_subcase_eq
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) lam L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hlam : lam ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    let h_sc : M → ℝ := fun x ↦ (1 / (Module.finrank ℝ E : ℝ)) *
      (lam * g.traceBilin C x + g.traceBilin (g.symmCovDerivOneForm L) x)
    let Y : (x : M) → TangentSpace I x →L[ℝ] ℝ :=
      fun x ↦ mvfderiv I h_sc x - lam • g.cktAssociatedOneForm C x
    (∀ x, lam • C x = h_sc x • g x - g.symmCovDerivOneForm L x) ∧
      g.IsConformalKillingTensor2With Y (g.symmCovDerivOneForm L) ∧
      IsLocallyConstant (expResidualG g V E₀ lam C L K₀) ∧
      IsExponentialQFICondition g V E₀ lam L Y ∧
      IsConstrainedQFI g V E₀ (qfiExponential g V lam L) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
        lam * (evalQuadraticForm (I := I) (expK₂ (I := I) lam C) (expK₁ (I := I) lam L) K₀ t x v -
            expResidualG g V E₀ lam C L K₀ x) =
          qfiExponential g V lam L t x v := by
  intro h_sc Y
  have hC_rel : ∀ x, lam • C x = h_sc x • g x - g.symmCovDerivOneForm L x := fun x ↦ by
    ext u v
    obtain ⟨_, hb⟩ := eq_zero_of_same_exp_combo_eq_zero hlam (a := (0 : ℝ))
      (b := lam * C x u v + g.symmCovDerivOneForm L x u v - h_sc x * g x u v) fun t ↦ by
        have hs := exp_eq_symm_deriv h hn t x u v
        dsimp only [h_sc]; linarith
    change lam * C x u v = h_sc x * g x u v - g.symmCovDerivOneForm L x u v; linarith
  have hh_smooth : ContMDiff I 𝓘(ℝ) ∞ h_sc :=
    contMDiff_const.mul ((contMDiff_const.mul (g.contMDiff_traceBilin (exp_ckt_C h).contMDiff)).add
      (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm (exp_contMDiff_L h))))
  have hckt_L : g.IsConformalKillingTensor2With Y (g.symmCovDerivOneForm L) := by
    have hf := g.isConformalKillingTensor2With_smul_metric hh_smooth
    have hsub := hf.sub ((exp_ckt_C h).const_smul lam)
    have heq : (fun x ↦ h_sc x • g x) - lam • C = g.symmCovDerivOneForm L := funext fun x ↦ by
      change h_sc x • g x - lam • C x = _
      rw [hC_rel x]; abel
    rw [heq] at hsub
    exact hsub.congr fun x ↦ rfl
  have hgrad_ext (x : M) (u : TangentSpace I x) :
      mvfderiv I (expResidualG g V E₀ lam C L K₀) x u = 0 ∧
      mvfderiv I (fun y ↦ L y (lorentzGrad g V y)) x u =
        -2 * g.symmCovDerivOneForm L x u (lorentzGrad g V x) -
          lam ^ 2 * L x u - 2 * (V x - E₀) * Y x u := by
    let a := mvfderiv I (expResidualG g V E₀ lam C L K₀) x u
    let b := (1 / lam) * (mvfderiv I (fun y ↦ L y (lorentzGrad g V y)) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
            mvfderiv I (g.traceBilin (g.symmCovDerivOneForm L)) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
            g.traceBilin (g.symmCovDerivOneForm L) x + lam ^ 2 * L x u) +
        2 * ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
            mvfderiv I (g.traceBilin C) x u +
          (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * g.traceBilin C x -
          C x u (lorentzGrad g V x) - (V x - E₀) * g.cktAssociatedOneForm C x u)
    obtain ⟨ha0, hb0⟩ := eq_zero_of_same_exp_combo_eq_zero hlam (a := a) (b := b) fun t ↦ by
      have hg := exp_eq_grad_scalar h hV hlam hn t x u
      dsimp only [a, b]; linear_combination hg
    have htrC : MDiffAt (g.traceBilin C) x :=
      (g.contMDiff_traceBilin (exp_ckt_C h).contMDiff x).mdifferentiableAt (by simp)
    have htrL : MDiffAt (g.traceBilin (g.symmCovDerivOneForm L)) x :=
      (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm (exp_contMDiff_L h))
        x).mdifferentiableAt (by simp)
    have hmh : mvfderiv I h_sc x u = (1 / (Module.finrank ℝ E : ℝ)) *
        (lam * mvfderiv I (g.traceBilin C) x u +
          mvfderiv I (g.traceBilin (g.symmCovDerivOneForm L)) x u) := by
      have hlamC : MDiffAt (fun y ↦ lam * g.traceBilin C y) x :=
        mdifferentiableAt_const.mul htrC
      have hsum : MDiffAt (fun y ↦ lam * g.traceBilin C y +
          g.traceBilin (g.symmCovDerivOneForm L) y) x := hlamC.add htrL
      rw [show h_sc = fun y ↦ (1 / (Module.finrank ℝ E : ℝ)) *
          (lam * g.traceBilin C y + g.traceBilin (g.symmCovDerivOneForm L) y) from rfl,
        mvfderiv_fun_const_mul_apply _ hsum u,
        mvfderiv_fun_add_apply _ _ hlamC htrL u,
        mvfderiv_fun_const_mul_apply lam htrC u]
    have hC_eval : lam * C x u (lorentzGrad g V x) =
        h_sc x * mvfderiv I V x u - g.symmCovDerivOneForm L x u (lorentzGrad g V x) := by
      have hcr := DFunLike.congr_fun (DFunLike.congr_fun (hC_rel x) u) (lorentzGrad g V x)
      simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
        g.apply_comm x u (lorentzGrad g V x), apply_lorentzGrad_apply] at hcr
      exact hcr
    have hB_eval : lam * g.cktAssociatedOneForm C x u = mvfderiv I h_sc x u - Y x u := by
      dsimp only [Y]; simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]; ring
    have hmul := congrArg (lam * ·) hb0
    rw [mul_zero] at hmul
    have hsimp : lam * b = mvfderiv I (fun y ↦ L y (lorentzGrad g V y)) x u +
        2 * g.symmCovDerivOneForm L x u (lorentzGrad g V x) +
        lam ^ 2 * L x u + 2 * (V x - E₀) * Y x u := by
      have h1 : lam * b = mvfderiv I (fun y ↦ L y (lorentzGrad g V y)) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
            mvfderiv I (g.traceBilin (g.symmCovDerivOneForm L)) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
            g.traceBilin (g.symmCovDerivOneForm L) x + lam ^ 2 * L x u +
          2 * ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
              (lam * mvfderiv I (g.traceBilin C) x u) +
            (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * (lam * g.traceBilin C x) -
            lam * C x u (lorentzGrad g V x) -
            (V x - E₀) * (lam * g.cktAssociatedOneForm C x u)) := by
        dsimp only [b]; field_simp [hlam]
      rw [h1, hC_eval, hB_eval, hmh]
      dsimp only [h_sc]; ring
    exact ⟨ha0, by linarith⟩
  have hG_loc : IsLocallyConstant (expResidualG g V E₀ lam C L K₀) :=
    isLocallyConstant_of_mvfderiv_zero (exp_contMDiff_residualG h hV) fun x u ↦ (hgrad_ext x u).1
  have hExp : IsExponentialQFICondition g V E₀ lam L Y :=
    { lam_ne := hlam, smoothV := hV, smoothL := exp_contMDiff_L h, ckt_L := hckt_L,
      cond_exp := fun x u ↦ (hgrad_ext x u).2 }
  refine ⟨hC_rel, hckt_L, hG_loc, hExp, hExp.isConstrainedQFI, fun t x v hcon ↦ ?_⟩
  have hgv : g x v v = -2 * (V x - E₀) := by rw [energyConstraintResidual_apply] at hcon; linarith
  have hK := exp_K₀_eq h hlam hn t x
  have hCvv : lam * C x v v = h_sc x * g x v v - g.symmCovDerivOneForm L x v v :=
    DFunLike.congr_fun (DFunLike.congr_fun (hC_rel x) v) v
  rw [evalQuadraticForm_apply, expK₂_apply, expK₁_apply, hK, qfiExponential_apply]
  have h1 : lam * (Real.exp (lam * t) * C x v v + Real.exp (lam * t) * L x v +
      (Real.exp (lam * t) / lam * (L x (lorentzGrad g V x) +
        (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin (g.symmCovDerivOneForm L) x) +
        (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * g.traceBilin C x * Real.exp (lam * t) +
        expResidualG g V E₀ lam C L K₀ x) - expResidualG g V E₀ lam C L K₀ x) =
      Real.exp (lam * t) * (lam * C x v v + lam * L x v + (L x (lorentzGrad g V x) +
        2 * (V x - E₀) * h_sc x)) := by
    dsimp only [h_sc]; field_simp [hlam]; ring
  rw [h1, hCvv, hgv]; ring

/-- **Theorem 1 Exponential Completeness (Case III, `main.tex:1220-1282`)**:
for any `λ, μ ≠ 0`, an exponential-ansatz `IsDirectQFISolution` reduces on the energy constraint
surface (modulo locally constant `G`) to `(1 / μ) qfiExponential` satisfying
`IsExponentialQFICondition`. -/
theorem theorem1_exponential_completeness {V : M → ℝ} {E₀ lam mu : ℝ}
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    ∃ Y : (x : M) → TangentSpace I x →L[ℝ] ℝ,
      IsLocallyConstant (expResidualG g V E₀ mu C L K₀) ∧
      IsExponentialQFICondition g V E₀ mu L Y ∧
      IsConstrainedQFI g V E₀ (qfiExponential g V mu L) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
        evalQuadraticForm (I := I) (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ t x v =
          (1 / mu) * qfiExponential g V mu L t x v + expResidualG g V E₀ mu C L K₀ x := by
  by_cases hne : lam = mu
  · subst hne
    obtain ⟨_, _, hG, hExp, hqfi, heq⟩ := exp_subcase_eq h hV hlam hn
    refine ⟨_, hG, hExp, hqfi, fun t x v hcon ↦ ?_⟩
    have h0 := heq t x v hcon
    have h1 := congrArg (fun z ↦ (1 / lam) * z) h0
    rw [← mul_assoc, one_div_mul_cancel hlam, one_mul] at h1
    linarith
  · obtain ⟨_, _, _, _, hG, _, hExp, hqfi, heq⟩ := exp_subcase_ne h hV hlam hmu hne hn
    refine ⟨_, hG, hExp, hqfi, fun t x v hcon ↦ ?_⟩
    obtain ⟨ha, hb⟩ := heq t x v hcon
    linarith

end ExpProofs
end CaseThree

/-! ### 2. Theorem 2 Exponential Geodesic Completeness (`V = 0`) -/

section GeodesicExponentialCompleteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Theorem 2 Exponential Completeness (`theorem.geodesics.constrained`, `V = 0`)**:
every exponential-ansatz `IsDirectQFISolution` at `V = 0` (`λ, μ ≠ 0`) reduces on `g(v, v) = 2 E₀`
(modulo locally constant `G`) to `(1 / μ) geodesicQfiExponential` satisfying
`IsGeodesicExponentialCondition`. -/
theorem theorem2_exponential_completeness {E₀ lam mu : ℝ}
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L)
      K₀ ψ X) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    ∃ Y : (x : M) → TangentSpace I x →L[ℝ] ℝ,
      IsLocallyConstant (expResidualG g (0 : M → ℝ) E₀ mu C L K₀) ∧
      IsGeodesicExponentialCondition g E₀ mu L Y ∧
      IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiExponential g mu L) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 2 * E₀ →
        evalQuadraticForm (I := I) (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ t x v =
          (1 / mu) * geodesicQfiExponential g mu L t x v +
            expResidualG g (0 : M → ℝ) E₀ mu C L K₀ x := by
  obtain ⟨Y, hG, hExp, _, heq⟩ :=
    theorem1_exponential_completeness h contMDiff_const hlam hmu hn
  have hGE :=
    (isGeodesicExponentialCondition_iff_isExponentialQFICondition (g := g) E₀ mu L Y).2 hExp
  refine ⟨Y, hG, hGE, hGE.isConstrainedQFI, fun t x v hgv ↦ ?_⟩
  have hcon : energyConstraintResidual g (0 : M → ℝ) E₀ x v = 0 := by
    rw [energyConstraintResidual_apply]; simp [hgv]
  have he := heq t x v hcon
  rwa [geodesicQfiExponential_eq_qfiExponential]

end GeodesicExponentialCompleteness

/-! ### 3. Mixed Case II (`m₁ ≠ m₂`, Infinite Branch): Polynomial–Exponential Completeness -/

section MixedCaseTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

private lemma hasDerivAt_poly_pow_div' (n : ℕ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ τ ^ (n + 1) / (n + 1 : ℝ)) (t ^ n) t := by
  refine ((hasDerivAt_pow (n + 1) t).div_const _).congr_deriv ?_
  have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]; push_cast; field_simp

/-- **Theorem 1 Mixed Case II Completeness (`m₁` finite, `m₂ = ∞`, `main.tex:1216-1218`)**:
if `K₂ = polyK₂ m₁ C` and `K₁ = expK₁ μ L` (`μ ≠ 0`), then `C_{(P)} = f_{(P)} g` (`P ≥ 1`) are
gradient CKTs, `L` is a CKV satisfying `IsExponentialQFICondition` at rate `μ`, `C_{(0)}` and the
integration residual `G` satisfy the `ℓ = 0` `IsTypeOneQFICondition`, and on the constraint surface
`evalQuadraticForm` splits as `qfiTypeOne (ℓ = 0) + (1 / μ) qfiExponential`. -/
theorem mixed_polyC_expL_completeness {V : M → ℝ} {E₀ mu : ℝ} {m₁ : ℕ}
    {C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (expK₁ (I := I) mu L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hmu : mu ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    let rho : M → ℝ := fun x ↦
      (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin (g.symmCovDerivOneForm L) x
    let G : M → ℝ := expResidualG g V E₀ mu 0 L K₀
    IsTypeOneQFICondition g V E₀ 0 (C 0) (g.cktAssociatedOneForm (C 0)) Fin.elim0 Fin.elim0 G ∧
      IsExponentialQFICondition g V E₀ mu L (fun x ↦ mvfderiv I rho x) ∧
      IsConstrainedQFI g V E₀ (qfiTypeOne g V 0 (C 0) Fin.elim0 G) ∧
      IsConstrainedQFI g V E₀ (qfiExponential g V mu L) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
        evalQuadraticForm (I := I) (polyK₂ (I := I) m₁ C) (expK₁ (I := I) mu L) K₀ t x v =
          qfiTypeOne g V 0 (C 0) Fin.elim0 G t x v +
            (1 / mu) * qfiExponential g V mu L t x v := by
  intro rho G
  have hC_ckt (P : Fin (m₁ + 1)) :
      g.IsConformalKillingTensor2With (g.cktAssociatedOneForm (C P)) (C P) :=
    ckt_C_of_polyK₂ h.smooth₂ h.smoothX h.eq_ckt P
  have hL_smooth :
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x)) := by
    simpa [expK₁_eval_zero] using h.smooth₁.contMDiff_at 0
  have hX_eq (t : ℝ) (x : M) :
      X t x = polyX (I := I) m₁ (fun P ↦ g.cktAssociatedOneForm (C P)) t x := by
    have hckt : g.IsConformalKillingTensor2With
        (polyX (I := I) m₁ (fun P ↦ g.cktAssociatedOneForm (C P)) t)
        (polyK₂ (I := I) m₁ C t) := by
      rw [show polyX (I := I) m₁ (fun P ↦ g.cktAssociatedOneForm (C P)) t =
          g.cktAssociatedOneForm (C 0) + fun y ↦ ∑ P : Fin m₁,
            ((t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • g.cktAssociatedOneForm (C P.succ)) y from
          funext fun y ↦ by ext u; simp [polyX_apply],
        show polyK₂ (I := I) m₁ C t = C 0 + fun y ↦ ∑ P : Fin m₁,
            ((t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • C P.succ) y from
          funext fun y ↦ by ext u v; simp [polyK₂_apply]]
      exact (hC_ckt 0).add (g.isConformalKillingTensor2With_finset_sum Finset.univ
        (u := fun P : Fin m₁ ↦
          (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • g.cktAssociatedOneForm (C P.succ))
        (U := fun P : Fin m₁ ↦ (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) • C P.succ)
        fun P _ ↦ (hC_ckt P.succ).const_smul _)
    exact congrFun ((h.eq_ckt t).associated_unique hckt) x
  have hpsi (t : ℝ) (x : M) : ψ t x = (1 / (Module.finrank ℝ E : ℝ)) *
      (Real.exp (mu * t) * g.traceBilin (g.symmCovDerivOneForm L) x +
        ∑ P : Fin m₁, t ^ P.1 * g.traceBilin (C P.succ) x) := by
    rw [h.psi_eq hn t x, show expK₁ (I := I) mu L t = Real.exp (mu * t) • L from rfl,
      show g.symmCovDerivOneForm (Real.exp (mu * t) • L) =
        fun y ↦ Real.exp (mu * t) • g.symmCovDerivOneForm L y from
        funext fun y ↦ g.symmCovDerivOneForm_const_smul _ L y,
      show timeDerivBilin (I := I) (polyK₂ (I := I) m₁ C) t =
        fun y ↦ ∑ P : Fin m₁, t ^ P.1 • C P.succ y from
        funext fun y ↦ timeDerivBilin_polyK₂ h.smooth₂ t y,
      traceBilin_const_smul, traceBilin_finset_sum]
  let f : Fin m₁ → M → ℝ := fun P x ↦ (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin (C P.succ) x
  have hsym_ext (x : M) (u v : TangentSpace I x) :
      g.symmCovDerivOneForm L x u v = rho x * g x u v ∧
        ∀ P : Fin m₁, C P.succ x u v = f P x * g x u v := by
    obtain ⟨hL0, hC0⟩ := eq_zero_of_exp_add_fin_poly_eq_zero (N := m₁) hmu
      (a := g.symmCovDerivOneForm L x u v - rho x * g x u v)
      (b := fun P ↦ C P.succ x u v - f P x * g x u v) fun t ↦ by
        have heq := h.eq_symm_deriv t x u v
        rw [hpsi t x, timeDerivBilin_polyK₂ h.smooth₂ t x,
          show expK₁ (I := I) mu L t = Real.exp (mu * t) • L from rfl,
          g.symmCovDerivOneForm_const_smul] at heq
        simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, mul_add, add_mul] at heq
        dsimp only [rho, f]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hsum : ∑ P : Fin m₁, t ^ P.1 * ((1 / (Module.finrank ℝ E : ℝ)) *
            g.traceBilin (C P.succ) x * g x u v) = ((1 / (Module.finrank ℝ E : ℝ)) *
            ∑ P : Fin m₁, t ^ P.1 * g.traceBilin (C P.succ) x) * g x u v := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; linear_combination heq
    exact ⟨by linarith, fun P ↦ by linarith [hC0 P]⟩
  have hL_sym (x : M) : g.symmCovDerivOneForm L x = rho x • g x := by
    ext u v; exact (hsym_ext x u v).1
  have hC_eq (P : Fin m₁) (x : M) : C P.succ x = f P x • g x := by
    ext u v; exact (hsym_ext x u v).2 P
  have hf_smooth (P : Fin m₁) : ContMDiff I 𝓘(ℝ) ∞ (f P) :=
    contMDiff_const.mul (g.contMDiff_traceBilin (hC_ckt P.succ).contMDiff)
  have hrho_smooth : ContMDiff I 𝓘(ℝ) ∞ rho :=
    contMDiff_const.mul (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm hL_smooth))
  have hG_eq : G = fun x ↦ K₀ 0 x -
      (1 / mu) * (L x (lorentzGrad g V x) + 2 * (V x - E₀) * rho x) := funext fun x ↦ by
    simp only [G, expResidualG_apply, g.traceBilin_zero, rho]; ring
  have hG_smooth : ContMDiff I 𝓘(ℝ) ∞ G := by
    rw [hG_eq]
    exact (h.smooth₀.contMDiff_at 0).sub (contMDiff_const.mul ((contMDiff_evalLorentzGrad hV
      hL_smooth).add ((contMDiff_const.mul (hV.sub contMDiff_const)).mul hrho_smooth)))
  have hK₀_eq (t : ℝ) (x : M) : K₀ t x = (Real.exp (mu * t) / mu) *
        (L x (lorentzGrad g V x) + 2 * (V x - E₀) * rho x) +
      ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * (2 * (V x - E₀) * f P x) + G x := by
    let A := L x (lorentzGrad g V x) + 2 * (V x - E₀) * rho x
    let S (τ : ℝ) := ∑ P : Fin m₁, (τ ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * (2 * (V x - E₀) * f P x)
    have hd (τ : ℝ) :
        HasDerivAt (fun r ↦ K₀ r x - ((Real.exp (mu * r) / mu) * A + S r + G x)) 0 τ := by
      have hE : HasDerivAt (fun r ↦ Real.exp (mu * r) / mu) (Real.exp (mu * τ)) τ := by
        refine ((((hasDerivAt_id' τ).const_mul mu).exp).div_const mu).congr_deriv ?_
        field_simp [hmu]
      have hS : HasDerivAt S (∑ P : Fin m₁, τ ^ P.1 * (2 * (V x - E₀) * f P x)) τ :=
        HasDerivAt.fun_sum (u := Finset.univ) fun P _ ↦
          (hasDerivAt_poly_pow_div' P.1 τ).mul_const _
      refine ((h.smooth₀.differentiableAt x τ).hasDerivAt.sub
        (((hE.mul_const A).add hS).add (hasDerivAt_const τ (G x)))).congr_deriv ?_
      have heq := h.eq_time_scalar τ x
      rw [hpsi τ x, expK₁_apply] at heq
      have h1 : 2 * (V x - E₀) * ((1 / (Module.finrank ℝ E : ℝ)) *
          (Real.exp (mu * τ) * g.traceBilin (g.symmCovDerivOneForm L) x +
            ∑ P : Fin m₁, τ ^ P.1 * g.traceBilin (C P.succ) x)) =
          Real.exp (mu * τ) * (2 * (V x - E₀) * rho x) +
            ∑ P : Fin m₁, τ ^ P.1 * (2 * (V x - E₀) * f P x) := by
        dsimp only [rho, f]; rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1; · ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv)
      t 0
    have h0 : K₀ 0 x - ((Real.exp (mu * 0) / mu) * A + S 0 + G x) = 0 := by
      simp [S, hG_eq, A]
    linarith [hc.trans h0]
  have hB_succ (P : Fin m₁) (x : M) (u : TangentSpace I x) :
      g.cktAssociatedOneForm (C P.succ) x u = mvfderiv I (f P) x u := by
    have hC' : C P.succ = fun y ↦ f P y • g y := funext (hC_eq P)
    have heq := (g.isConformalKillingTensor2With_smul_metric (hf_smooth P)).eq_cktAssociatedOneForm
    rw [← hC'] at heq
    exact congrArg (· u) (congrFun heq.symm x)
  have hCV_succ (P : Fin m₁) (x : M) (u : TangentSpace I x) :
      C P.succ x u (lorentzGrad g V x) = f P x * mvfderiv I V x u := by
    rw [hC_eq P x, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      g.apply_comm x u (lorentzGrad g V x), apply_lorentzGrad_apply]
  have hgrad_ext (x : M) (u : TangentSpace I x) :
      mvfderiv I G x u - 2 * C 0 x u (lorentzGrad g V x) -
          2 * (V x - E₀) * g.cktAssociatedOneForm (C 0) x u = 0 ∧
        mvfderiv I (fun y ↦ L y (lorentzGrad g V y) + 2 * (V y - E₀) * rho y) x u +
          mu ^ 2 * L x u = 0 := by
    let A (y : M) := L y (lorentzGrad g V y) + 2 * (V y - E₀) * rho y
    let bP (P : Fin m₁) (y : M) := 2 * (V y - E₀) * f P y
    have hLV : MDiffAt (fun y ↦ L y (lorentzGrad g V y)) x :=
      (contMDiff_evalLorentzGrad hV hL_smooth x).mdifferentiableAt (by simp)
    have hrho_at : MDiffAt rho x := (hrho_smooth x).mdifferentiableAt (by simp)
    have h2Vrho : MDiffAt (fun y ↦ 2 * (V y - E₀) * rho y) x :=
      ((mdifferentiableAt_const (c := (2 : ℝ))).mul (((hV x).mdifferentiableAt (by simp)).sub
        (mdifferentiableAt_const (c := E₀)))).mul hrho_at
    have hA : MDiffAt A x := hLV.add h2Vrho
    have hf_at (P : Fin m₁) : MDiffAt (f P) x := (hf_smooth P x).mdifferentiableAt (by simp)
    have hbP_at (P : Fin m₁) : MDiffAt (bP P) x :=
      ((mdifferentiableAt_const (c := (2 : ℝ))).mul (((hV x).mdifferentiableAt (by simp)).sub
        (mdifferentiableAt_const (c := E₀)))).mul (hf_at P)
    have hG_at : MDiffAt G x := (hG_smooth x).mdifferentiableAt (by simp)
    obtain ⟨ha0, hb0⟩ := eq_zero_of_same_exp_combo_eq_zero hmu
      (a := mvfderiv I G x u - 2 * C 0 x u (lorentzGrad g V x) -
        2 * (V x - E₀) * g.cktAssociatedOneForm (C 0) x u)
      (b := (1 / mu) * (mvfderiv I A x u + mu ^ 2 * L x u)) fun t ↦ by
        have hg := h.eq_grad_scalar t x u
        have hEA_at : MDiffAt (fun y ↦ (Real.exp (mu * t) / mu) * A y) x :=
          mdifferentiableAt_const.mul hA
        have hS_at : MDiffAt (fun y ↦ ∑ P : Fin m₁,
            (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * bP P y) x :=
          mdiffAt_finset_sum_const_mul Finset.univ _ fun P _ ↦ hbP_at P
        have hK_fun : K₀ t = fun y ↦ (Real.exp (mu * t) / mu) * A y +
            (∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * bP P y) + G y :=
          funext fun y ↦ hK₀_eq t y
        rw [hK_fun, hX_eq t x, timeDerivOneForm_expK₁ h.smooth₁ t x,
          mvfderiv_fun_add_apply (fun y ↦ (Real.exp (mu * t) / mu) * A y +
            ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * bP P y) G
            (hEA_at.add hS_at) hG_at u,
          mvfderiv_fun_add_apply (fun y ↦ (Real.exp (mu * t) / mu) * A y)
            (fun y ↦ ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * bP P y)
            hEA_at hS_at u,
          mvfderiv_fun_const_mul_apply (Real.exp (mu * t) / mu) hA u,
          mvfderiv_finset_sum_const_mul_apply Finset.univ _ (fun P _ ↦ hbP_at P) u] at hg
        simp only [polyK₂_apply, polyX_apply, _root_.smul_apply, smul_eq_mul, mul_add] at hg
        have hP_sum : ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * mvfderiv I (bP P) x u =
            2 * ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * C P.succ x u (lorentzGrad g V x) +
              2 * (V x - E₀) * ∑ P : Fin m₁,
                (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * g.cktAssociatedOneForm (C P.succ) x u := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          dsimp only [bP]
          rw [mvfderiv_scaledPot_mul_apply 2 E₀ hV (hf_at P) u, hB_succ, hCV_succ]; ring
        have hmu2 : (1 / mu) * (mvfderiv I A x u + mu ^ 2 * L x u) * Real.exp (mu * t) =
            Real.exp (mu * t) / mu * mvfderiv I A x u + mu * Real.exp (mu * t) * L x u := by
          field_simp [hmu]
        rw [hmu2]; linear_combination hg - hP_sum
    exact ⟨ha0, (mul_eq_zero.mp hb0).resolve_left (div_ne_zero one_ne_zero hmu)⟩
  have hT1 :
      IsTypeOneQFICondition g V E₀ 0 (C 0) (g.cktAssociatedOneForm (C 0)) Fin.elim0 Fin.elim0 G :=
    { smoothV := hV
      smoothL := fun k ↦ Fin.elim0 k
      smoothG := hG_smooth
      ckt₀ := hC_ckt 0
      ckt_L := fun k ↦ Fin.elim0 k
      cond_top := fun h0 ↦ absurd h0 (Nat.not_lt_zero 0)
      cond_rec := fun k ↦ Fin.elim0 k
      cond_G := fun x u ↦ by
        simp only [lt_self_iff_false, ↓reduceDIte, sub_zero]
        linarith [(hgrad_ext x u).1] }
  have hExp : IsExponentialQFICondition g V E₀ mu L (fun x ↦ mvfderiv I rho x) :=
    { lam_ne := hmu
      smoothV := hV
      smoothL := hL_smooth
      ckt_L := by
        rw [show g.symmCovDerivOneForm L = fun x ↦ rho x • g x from funext hL_sym]
        exact g.isConformalKillingTensor2With_smul_metric hrho_smooth
      cond_exp := fun x u ↦ by
        have h2 := (hgrad_ext x u).2
        have hLV : MDiffAt (fun y ↦ L y (lorentzGrad g V y)) x :=
          (contMDiff_evalLorentzGrad hV hL_smooth x).mdifferentiableAt (by simp)
        have hrho_at : MDiffAt rho x := (hrho_smooth x).mdifferentiableAt (by simp)
        have h2V : MDiffAt (fun y ↦ 2 * (V y - E₀) * rho y) x :=
          ((mdifferentiableAt_const (c := (2 : ℝ))).mul (((hV x).mdifferentiableAt (by simp)).sub
            (mdifferentiableAt_const (c := E₀)))).mul hrho_at
        rw [mvfderiv_fun_add_apply _ _ hLV h2V u,
          mvfderiv_scaledPot_mul_apply 2 E₀ hV hrho_at u] at h2
        rw [hL_sym x, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
          g.apply_comm x u (lorentzGrad g V x), apply_lorentzGrad_apply]
        linear_combination h2 }
  refine ⟨hT1, hExp, hT1.isConstrainedQFI, hExp.isConstrainedQFI, fun t x v hcon ↦ ?_⟩
  have hgv : g x v v = -2 * (V x - E₀) := by rw [energyConstraintResidual_apply] at hcon; linarith
  rw [evalQuadraticForm_apply, polyK₂_apply, expK₁_apply, hK₀_eq t x, qfiTypeOne_apply,
    qfiExponential_apply, hL_sym x, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, hgv]
  have hCsum : ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * C P.succ x v v +
      ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * (2 * (V x - E₀) * f P x) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun P _ ↦ ?_
    rw [hC_eq P x, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, hgv]; ring
  simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, zero_add, add_zero]
  have heq : (1 / mu) * (Real.exp (mu * t) * (-(rho x * (-2 * (V x - E₀))) + mu * L x v +
      L x (lorentzGrad g V x))) =
      Real.exp (mu * t) * L x v +
        Real.exp (mu * t) / mu * (L x (lorentzGrad g V x) + 2 * (V x - E₀) * rho x) := by
    field_simp [hmu]; ring
  rw [heq]; linear_combination hCsum

/-- **Theorem 1 Mixed Case II Completeness (`m₁ = ∞`, `m₂` finite, `main.tex:1216-1218`)**:
if `K₂ = expK₂ λ C` (`λ ≠ 0`) and `K₁ = polyK₁ m₂ L`, then `C = f g` is a gradient CKT, eliminating
`C` reduces `(K₂, K₁, K₀, ψ, X)` on the constraint surface to `(0, polyK₁ m₂ L, K₀', ψ', 0)`,
and the system decomposes as `qfiTypeOne + qfiTypeTwo` from Case I. -/
theorem mixed_expC_polyL_completeness {V : M → ℝ} {E₀ lam : ℝ} {m₂ : ℕ}
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ (expK₂ (I := I) lam C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hlam : lam ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    let f : M → ℝ := fun x ↦ (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin C x
    (∀ x, C x = f x • g x) ∧
      g.IsGradientConformalKillingTensor2With f C ∧
      ∃ (ℓ₁ ℓ₂ : ℕ)
        (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
        (L₁ Y₁ : Fin ℓ₁ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ)
        (L₂ Y₂ : Fin (ℓ₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ),
        IsTypeOneQFICondition g V E₀ ℓ₁ C₀ X₀ L₁ Y₁ G ∧
        IsTypeTwoQFICondition g V E₀ ℓ₂ L₂ Y₂ ∧
        IsConstrainedQFI g V E₀ (qfiTypeOne g V ℓ₁ C₀ L₁ G) ∧
        IsConstrainedQFI g V E₀ (qfiTypeTwo g V ℓ₂ L₂) ∧
        ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
          evalQuadraticForm (I := I) (expK₂ (I := I) lam C) (polyK₁ (I := I) m₂ L) K₀ t x v =
            qfiTypeOne g V ℓ₁ C₀ L₁ G t x v + qfiTypeTwo g V ℓ₂ L₂ t x v := by
  intro f
  have hC_ckt : g.IsConformalKillingTensor2With (g.cktAssociatedOneForm C) C := by
    have h0 := h.eq_ckt 0
    rw [show expK₂ (I := I) lam C 0 = C from funext (expK₂_eval_zero lam C)] at h0
    exact h0.congr (fun x ↦ congrFun h0.eq_cktAssociatedOneForm x)
  have hX_eq (t : ℝ) (x : M) : X t x = Real.exp (lam * t) • g.cktAssociatedOneForm C x :=
    congrFun ((h.eq_ckt t).associated_unique (hC_ckt.const_smul (Real.exp (lam * t)))) x
  have hL_smooth (J : Fin (m₂ + 1)) :
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L J x)) :=
    contMDiff_oneForm_of_polyK₁ h.smooth₁ J
  have hpsi (t : ℝ) (x : M) : ψ t x = (1 / (Module.finrank ℝ E : ℝ)) *
      (∑ J : Fin (m₂ + 1), t ^ J.1 * g.traceBilin (g.symmCovDerivOneForm (L J)) x +
        lam * Real.exp (lam * t) * g.traceBilin C x) := by
    have hL_sum : g.symmCovDerivOneForm (polyK₁ (I := I) m₂ L t) = fun y ↦ ∑ J : Fin (m₂ + 1),
        t ^ J.1 • g.symmCovDerivOneForm (L J) y := funext fun y ↦ by
      rw [polyK₁_def]
      exact symmCovDerivOneForm_finset_sum g Finset.univ _ (fun J _ ↦ hL_smooth J) y
    rw [h.psi_eq hn t x, show timeDerivBilin (I := I) (expK₂ (I := I) lam C) t =
        fun y ↦ (lam * Real.exp (lam * t)) • C y from
        funext fun y ↦ timeDerivBilin_expK₂ h.smooth₂ t y,
      hL_sum, traceBilin_finset_sum, traceBilin_const_smul]
  have hC_ext (x : M) (u v : TangentSpace I x) : C x u v = f x * g x u v := by
    obtain ⟨hC0, _⟩ := eq_zero_of_exp_add_fin_poly_eq_zero (N := m₂ + 1) hlam
      (a := lam * (C x u v - f x * g x u v)) (b := fun J ↦ g.symmCovDerivOneForm (L J) x u v -
        (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin (g.symmCovDerivOneForm (L J)) x * g x u v)
      fun t ↦ by
        have heq := h.eq_symm_deriv t x u v
        have hL_sum : g.symmCovDerivOneForm (polyK₁ (I := I) m₂ L t) x =
            ∑ J : Fin (m₂ + 1), t ^ J.1 • g.symmCovDerivOneForm (L J) x := by
          rw [polyK₁_def]
          exact symmCovDerivOneForm_finset_sum g Finset.univ _ (fun J _ ↦ hL_smooth J) x
        rw [hpsi t x, timeDerivBilin_expK₂ h.smooth₂ t x, hL_sum] at heq
        simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, mul_add, add_mul] at heq
        dsimp only [f]; simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hsum : ∑ J : Fin (m₂ + 1), t ^ J.1 * ((1 / (Module.finrank ℝ E : ℝ)) *
              g.traceBilin (g.symmCovDerivOneForm (L J)) x * g x u v) =
            (1 / (Module.finrank ℝ E : ℝ)) * (∑ J : Fin (m₂ + 1), t ^ J.1 *
              g.traceBilin (g.symmCovDerivOneForm (L J)) x) * g x u v := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; linear_combination heq
    have hc0 := (mul_eq_zero.mp hC0).resolve_left hlam
    linarith
  have hC_eq (x : M) : C x = f x • g x := by
    ext u v; exact hC_ext x u v
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f :=
    contMDiff_const.mul (g.contMDiff_traceBilin hC_ckt.contMDiff)
  have hgradC : g.IsGradientConformalKillingTensor2With f C := by
    rw [show C = fun x ↦ f x • g x from funext hC_eq]
    exact g.isGradientConformalKillingTensor2With_smul_metric hf_smooth
  have hB_eq (x : M) (u : TangentSpace I x) : g.cktAssociatedOneForm C x u = mvfderiv I f x u := by
    have heq := (g.isConformalKillingTensor2With_smul_metric hf_smooth).eq_cktAssociatedOneForm
    rw [← show C = fun y ↦ f y • g y from funext hC_eq] at heq
    exact congrArg (· u) (congrFun heq.symm x)
  let K₀' : ℝ → M → ℝ := fun t x ↦ K₀ t x - 2 * (V x - E₀) * f x * Real.exp (lam * t)
  let ψ' : ℝ → M → ℝ := fun t x ↦ ψ t x - (lam * Real.exp (lam * t)) * f x
  have h0_K₂ : polyK₂ (I := I) 0 (0 : Fin 1 → (x : M) →
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 :=
    funext fun _ ↦ funext fun _ ↦ by ext _ _; simp
  have hexp_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M ↦ Real.exp (lam * p.1)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst
  have hfV_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M ↦ 2 * (V p.2 - E₀) * f p.2) :=
    (contMDiff_const.mul ((hV.comp contMDiff_snd).sub contMDiff_const)).mul
      (hf_smooth.comp contMDiff_snd)
  have hsol' : IsDirectQFISolution g V E₀
      (polyK₂ (I := I) 0 (0 : Fin 1 → (x : M) →
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) (polyK₁ (I := I) m₂ L) K₀' ψ' 0 :=
    { smooth₂ := h0_K₂ ▸ IsSmoothTimeDepBilin.zero
      smooth₁ := h.smooth₁
      smooth₀ := h.smooth₀.sub ((isSmoothTimeDepScalar_iff _).2 (hfV_smooth.mul hexp_smooth))
      smoothψ := h.smoothψ.sub ((isSmoothTimeDepScalar_iff _).2
        ((contMDiff_const.mul hexp_smooth).mul (hf_smooth.comp contMDiff_snd)))
      smoothX := IsSmoothTimeDepOneForm.zero
      symm₂ := fun t x u v ↦ by simp
      eq_ckt := fun t ↦ by rw [h0_K₂]; exact g.isConformalKillingTensor2With_zero
      eq_symm_deriv := fun t x u v ↦ by
        have heq := h.eq_symm_deriv t x u v
        rw [h0_K₂, show timeDerivBilin (I := I) 0 t x = 0 from by
          ext _ _
          rw [show (0 : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
            fun _ _ ↦ 0 from rfl, IsSmoothTimeDepBilin.zero.timeDeriv_apply]
          simp]
        rw [timeDerivBilin_expK₂ h.smooth₂ t x, hC_eq x] at heq
        simp only [_root_.zero_apply, sub_zero, _root_.smul_apply, smul_eq_mul] at heq ⊢
        dsimp only [ψ']; linear_combination heq
      eq_grad_scalar := fun t x u ↦ by
        have hg := h.eq_grad_scalar t x u
        have hK₀_at : MDiffAt (K₀ t) x := (h.smooth₀.contMDiff_at t x).mdifferentiableAt (by simp)
        have hf_at : MDiffAt f x := (hf_smooth x).mdifferentiableAt (by simp)
        have hV'_at : MDiffAt (fun y ↦ (2 * Real.exp (lam * t)) * (V y - E₀) * f y) x :=
          (mdifferentiableAt_const.mul (((hV x).mdifferentiableAt (by simp)).sub
            mdifferentiableAt_const)).mul hf_at
        have heq_f : K₀' t = fun y ↦ K₀ t y - (2 * Real.exp (lam * t)) * (V y - E₀) * f y :=
          funext fun y ↦ by dsimp only [K₀']; ring
        rw [heq_f, show (fun y ↦ K₀ t y - (2 * Real.exp (lam * t)) * (V y - E₀) * f y) =
            K₀ t - fun y ↦ (2 * Real.exp (lam * t)) * (V y - E₀) * f y from rfl]
        rw [congrArg (· u) (mvfderiv_sub hK₀_at hV'_at), _root_.sub_apply,
          mvfderiv_scaledPot_mul_apply (2 * Real.exp (lam * t)) E₀ hV hf_at u]
        rw [hX_eq t x] at hg
        rw [h0_K₂]
        simp only [Pi.zero_apply, zero_apply, expK₂_apply, _root_.smul_apply, smul_eq_mul] at hg ⊢
        have hCV : C x u (lorentzGrad g V x) = f x * mvfderiv I V x u := by
          rw [hC_eq x, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
            g.apply_comm x u (lorentzGrad g V x), apply_lorentzGrad_apply]
        rw [hCV, hB_eq x u] at hg; linear_combination hg
      eq_time_scalar := fun t x ↦ by
        have ht := h.eq_time_scalar t x
        have hsub : HasDerivAt (fun τ ↦ K₀' τ x) (deriv (fun τ ↦ K₀ τ x) t -
            2 * (V x - E₀) * f x * (lam * Real.exp (lam * t))) t := by
          have hexp : HasDerivAt (fun τ ↦ Real.exp (lam * τ)) (lam * Real.exp (lam * t)) t := by
            convert ((hasDerivAt_id' t).const_mul lam).exp using 1; ring
          exact (h.smooth₀.differentiableAt x t).hasDerivAt.sub
            (hexp.const_mul (2 * (V x - E₀) * f x))
        rw [hsub.deriv, ht]; dsimp only [ψ']; ring }
  obtain ⟨ℓ₁, ℓ₂, C₀, X₀, L₁, Y₁, G, L₂, Y₂, hT1, hT2, hq1, hq2, heq⟩ :=
    theorem1_polynomial_completeness 0 m₂ hsol' hV hn
  refine ⟨hC_eq, hgradC, ℓ₁, ℓ₂, C₀, X₀, L₁, Y₁, G, L₂, Y₂, hT1, hT2, hq1, hq2, fun t x v hcon ↦ ?_⟩
  have hgv : g x v v = -2 * (V x - E₀) := by rw [energyConstraintResidual_apply] at hcon; linarith
  have he := heq t x v hcon
  rw [evalQuadraticForm_apply, h0_K₂] at he
  rw [evalQuadraticForm_apply, expK₂_apply, hC_eq x, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, hgv]
  dsimp only [K₀'] at he
  simp only [Pi.zero_apply, zero_apply, zero_add] at he
  linear_combination he

/-- **Theorem 2 Mixed Completeness (`V = 0`, `m₁` finite, `m₂ = ∞`)**: geodesic specialization of
`mixed_polyC_expL_completeness` on `g(v, v) = 2 E₀`. -/
theorem theorem2_mixed_polyC_expL_completeness {E₀ mu : ℝ} {m₁ : ℕ}
    {C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) E₀ (polyK₂ (I := I) m₁ C) (expK₁ (I := I) mu L)
      K₀ ψ X) (hmu : mu ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    let rho : M → ℝ := fun x ↦
      (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin (g.symmCovDerivOneForm L) x
    let G : M → ℝ := expResidualG g (0 : M → ℝ) E₀ mu 0 L K₀
    IsGeodesicTypeOneCondition g E₀ 0 (C 0) (g.cktAssociatedOneForm (C 0))
        Fin.elim0 Fin.elim0 G ∧
      IsGeodesicExponentialCondition g E₀ mu L (fun x ↦ mvfderiv I rho x) ∧
      IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeOne g 0 (C 0) Fin.elim0 G) ∧
      IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiExponential g mu L) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 2 * E₀ →
        evalQuadraticForm (I := I) (polyK₂ (I := I) m₁ C) (expK₁ (I := I) mu L) K₀ t x v =
          geodesicQfiTypeOne g 0 (C 0) Fin.elim0 G t x v +
            (1 / mu) * geodesicQfiExponential g mu L t x v := by
  intro rho G
  obtain ⟨hT1, hExp, _, _, heq⟩ := mixed_polyC_expL_completeness h contMDiff_const hmu hn
  have hG1 := (isGeodesicTypeOneCondition_iff_isTypeOneQFICondition
    (g := g) E₀ 0 (C 0) (g.cktAssociatedOneForm (C 0)) Fin.elim0 Fin.elim0 G).2 hT1
  have hGE := (isGeodesicExponentialCondition_iff_isExponentialQFICondition
    (g := g) E₀ mu L (fun x ↦ mvfderiv I rho x)).2 hExp
  refine ⟨hG1, hGE, hG1.isConstrainedQFI, hGE.isConstrainedQFI, fun t x v hgv ↦ ?_⟩
  have hcon : energyConstraintResidual g (0 : M → ℝ) E₀ x v = 0 := by
    rw [energyConstraintResidual_apply]; simp [hgv]
  have he := heq t x v hcon
  rwa [geodesicQfiTypeOne_eq_qfiTypeOne, geodesicQfiExponential_eq_qfiExponential]

/-- **Theorem 2 Mixed Completeness (`V = 0`, `m₁ = ∞`, `m₂` finite)**: geodesic specialization of
`mixed_expC_polyL_completeness` on `g(v, v) = 2 E₀`. -/
theorem theorem2_mixed_expC_polyL_completeness {E₀ lam : ℝ} {m₂ : ℕ}
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) E₀ (expK₂ (I := I) lam C) (polyK₁ (I := I) m₂ L)
      K₀ ψ X) (hlam : lam ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    let f : M → ℝ := fun x ↦ (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin C x
    (∀ x, C x = f x • g x) ∧
      g.IsGradientConformalKillingTensor2With f C ∧
      ∃ (ℓ₁ ℓ₂ : ℕ)
        (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
        (L₁ Y₁ : Fin ℓ₁ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ)
        (L₂ Y₂ : Fin (ℓ₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ),
        IsGeodesicTypeOneCondition g E₀ ℓ₁ C₀ X₀ L₁ Y₁ G ∧
        IsGeodesicTypeTwoCondition g E₀ ℓ₂ L₂ Y₂ ∧
        IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeOne g ℓ₁ C₀ L₁ G) ∧
        IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeTwo g ℓ₂ L₂) ∧
        ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 2 * E₀ →
          evalQuadraticForm (I := I) (expK₂ (I := I) lam C) (polyK₁ (I := I) m₂ L) K₀ t x v =
            geodesicQfiTypeOne g ℓ₁ C₀ L₁ G t x v + geodesicQfiTypeTwo g ℓ₂ L₂ t x v := by
  intro f
  obtain ⟨hC_eq, hgradC, ℓ₁, ℓ₂, C₀, X₀, L₁, Y₁, G, L₂, Y₂, hT1, hT2, _, _, heq⟩ :=
    mixed_expC_polyL_completeness h contMDiff_const hlam hn
  have hG1 := (isGeodesicTypeOneCondition_iff_isTypeOneQFICondition
    (g := g) E₀ ℓ₁ C₀ X₀ L₁ Y₁ G).2 hT1
  have hG2 := (isGeodesicTypeTwoCondition_iff_isTypeTwoQFICondition
    (g := g) E₀ ℓ₂ L₂ Y₂).2 hT2
  refine ⟨hC_eq, hgradC, ℓ₁, ℓ₂, C₀, X₀, L₁, Y₁, G, L₂, Y₂, hG1, hG2,
    hG1.isConstrainedQFI, hG2.isConstrainedQFI, fun t x v hgv ↦ ?_⟩
  have hcon : energyConstraintResidual g (0 : M → ℝ) E₀ x v = 0 := by
    rw [energyConstraintResidual_apply]; simp [hgv]
  have he := heq t x v hcon
  rwa [geodesicQfiTypeOne_eq_qfiTypeOne, geodesicQfiTypeTwo_eq_qfiTypeTwo]

end MixedCaseTwo

end Papers.arxiv_2209_04700
