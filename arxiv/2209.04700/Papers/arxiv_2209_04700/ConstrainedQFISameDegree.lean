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
public import Papers.arxiv_2209_04700.ConstrainedQFI
public import Papers.arxiv_2209_04700.ConstrainedQFICompleteness
public import Papers.arxiv_2209_04700.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Appendix Case I (`m₁ = m₂ = m`): Coefficient Extraction and Reducible CKTs

Formalizes the equal-degree polynomial Case I (`m₁ = m₂ = m`) from Appendix `sec.solution` of
Mitsopoulos and Tsamparlis (2022), `arXiv:2209.04700v1` (`Symmetry` 14(9), 1870,
`main.tex:1060-1115`), extracting the top conformal Killing vector `L_{(m)}`, the reducible
conformal Killing tensors `L_{(k-1)(a;b)}`, the differential recursion relations, and the reduced
quadratic first integral `I_{(m)}` under standard Lean axioms.

## Main declarations
- `polyTopFactor`, `polyGaugeScalar`, `polyReducibleAssoc`: conformal factor `ψ_{(m)}`, gauge
  scalars `f_{(k+1)}`, and associated 1-forms `Y_{(k)}` (`eq.cons13.1`).
- `poly_eq_symm_deriv_same_deg`, `poly_eq_grad_scalar_same_deg`: grouped equal-degree PDEs
  (`eq.cons12.1`--`eq.cons12.2`).
- `poly_last_symmCovDeriv_eq`, `poly_last_isCKV`, `poly_C_eq_gauge_sub_symm`,
  `poly_symmDeriv_isConformalKillingTensor2With`, `polyReducibleAssoc_eq_cktAssociatedOneForm`:
  top CKV and reducible CKT relations (`eq.cons13.1`).
- `poly_top_grad_eq_zero`, `poly_top_isLocallyConstant`, `poly_top_exists_const`, `poly_top_cond`,
  `poly_penult_cond`, `poly_rec_cond`, `poly_G_cond`: scalar and vector recursion PDEs
  (`eq.cons13.3`--`eq.cons13.6`).
- `poly_K₀_same_deg_eq`, `poly_evalQuadraticForm_eq_qfim`: reduced scalar `K` (`eq.cons13.2`) and
  reduced QFI `I_{(m)}` on the constraint surface (`eq.qfim`).

## Source correspondence
`main.tex` (`arXiv:2209.04700v1`, Appendix ,
lines 1060--1115): --.

## Formalization Notes
None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

section Helpers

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

private theorem exists_const_of_isLocallyConstant [PreconnectedSpace M] {F : M → ℝ}
    (hF : IsLocallyConstant F) : ∃ s : ℝ, ∀ x : M, F x = s := by
  rcases isEmpty_or_nonempty M with h_empty | h_ne
  · exact ⟨0, fun x ↦ False.elim (h_empty.false x)⟩
  · obtain ⟨x₀⟩ := h_ne
    exact ⟨F x₀, fun x ↦
      hF.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ x₀)⟩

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

end ManifoldHelpers
end Helpers

/-! ### Case I (`m₁ = m₂ = m`): Coefficient Extraction and Reducible CKTs (`eq.cons12`–`13`) -/

section CaseOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Conformal factor `ψ_{(m)} = (1 / n) L_{(m)}{}^a{}_{;a}` of the top CKV `L_{(m)}` in Case I. -/
def polyTopFactor (m : ℕ) (L : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) : ℝ :=
  (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin (g.symmCovDerivOneForm (L (Fin.last m))) x

theorem polyTopFactor_def (m : ℕ) (L : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    polyTopFactor g m L = fun x ↦ (1 / (Module.finrank ℝ E : ℝ)) *
      g.traceBilin (g.symmCovDerivOneForm (L (Fin.last m))) x := (rfl)

@[simp, grind =] theorem polyTopFactor_apply (m : ℕ)
    (L : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    polyTopFactor g m L x = (1 / (Module.finrank ℝ E : ℝ)) *
      g.traceBilin (g.symmCovDerivOneForm (L (Fin.last m))) x := (rfl)

/-- Gauge scalar `f_{(k+1)} = (1 / n)(C_{(k+1)}{}^c{}_c + L_{(k)}{}^c{}_{;c})` (`eq.cons13.1`). -/
def polyGaugeScalar (m : ℕ)
    (C : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (k : Fin m) (x : M) : ℝ :=
  (1 / (Module.finrank ℝ E : ℝ)) *
    (g.traceBilin (C k.succ) x + g.traceBilin (g.symmCovDerivOneForm (L k.castSucc)) x)

theorem polyGaugeScalar_def (m : ℕ)
    (C : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (k : Fin m) :
    polyGaugeScalar g m C L k = fun x ↦ (1 / (Module.finrank ℝ E : ℝ)) *
      (g.traceBilin (C k.succ) x + g.traceBilin (g.symmCovDerivOneForm (L k.castSucc)) x) := (rfl)

@[simp, grind =] theorem polyGaugeScalar_apply (m : ℕ)
    (C : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (k : Fin m) (x : M) :
    polyGaugeScalar g m C L k x = (1 / (Module.finrank ℝ E : ℝ)) *
      (g.traceBilin (C k.succ) x + g.traceBilin (g.symmCovDerivOneForm (L k.castSucc)) x) := (rfl)

/-- Associated 1-form `Y_{(k)a} = f_{(k+1),a} - X_{(k+1)a}` of the reducible CKT
`L_{(k)(a;b)}` (`main.tex:1079-1087`). -/
def polyReducibleAssoc (m : ℕ)
    (C : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (k : Fin m) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  mvfderiv I (polyGaugeScalar g m C L k) x - g.cktAssociatedOneForm (C k.succ) x

theorem polyReducibleAssoc_def (m : ℕ)
    (C : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (k : Fin m) :
    polyReducibleAssoc g m C L k = fun x ↦
      mvfderiv I (polyGaugeScalar g m C L k) x - g.cktAssociatedOneForm (C k.succ) x := (rfl)

@[simp, grind =] theorem polyReducibleAssoc_apply (m : ℕ)
    (C : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (k : Fin m)
    (x : M) (u : TangentSpace I x) :
    polyReducibleAssoc g m C L k x u =
      mvfderiv I (polyGaugeScalar g m C L k) x u - g.cktAssociatedOneForm (C k.succ) x u := (rfl)

variable {g} {V : M → ℝ} {E₀ : ℝ} {m : ℕ}
  {C : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {L : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}

/-- Grouped `eq.cons12.1` for Case I (`m₁ = m₂ = m`). -/
theorem poly_eq_symm_deriv_same_deg
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (t : ℝ) (x : M) (u v : TangentSpace I x) :
    ∑ k : Fin m, t ^ k.1 * (C k.succ x u v - polyGaugeScalar g m C L k x * g x u v +
        g.symmCovDerivOneForm (L k.castSucc) x u v) +
      t ^ m * (g.symmCovDerivOneForm (L (Fin.last m)) x u v -
        polyTopFactor g m L x * g x u v) = 0 := by
  have heq := poly_eq_symm_deriv h hn t x u v
  rw [Fin.sum_univ_castSucc] at heq
  simp only [Fin.val_last, Fin.val_castSucc] at heq
  rw [← add_assoc, ← Finset.sum_add_distrib] at heq
  have hsum : ∑ k : Fin m, t ^ k.1 * (C k.succ x u v - polyGaugeScalar g m C L k x * g x u v +
        g.symmCovDerivOneForm (L k.castSucc) x u v) =
      ∑ k : Fin m, (t ^ k.1 * (C k.succ x u v -
          (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin (C k.succ) x * g x u v) +
        t ^ k.1 * (g.symmCovDerivOneForm (L k.castSucc) x u v - (1 / (Module.finrank ℝ E : ℝ)) *
          g.traceBilin (g.symmCovDerivOneForm (L k.castSucc)) x * g x u v)) :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [polyGaugeScalar_apply]; ring
  rw [hsum]; simpa only [polyTopFactor_apply] using heq

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma poly_deriv_L_sum_split (t : ℝ) (x : M) (u : TangentSpace I x) :
    ∑ J : Fin m, ((J.1 + 1 : ℝ) * t ^ J.1) * L J.succ x u =
      (if hm : 0 < m then L ⟨1, by omega⟩ x u else 0) +
      ∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
        (if hk : k.1 + 1 < m then ((k.1 : ℝ) + 1) * ((k.1 : ℝ) + 2) * L ⟨k.1 + 2, by omega⟩ x u
          else 0) := by
  cases m with
  | zero => simp
  | succ m' =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Nat.succ_pos, ↓reduceDIte, Fin.val_zero, Nat.cast_zero, zero_add, pow_zero,
      one_mul, Fin.val_succ, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, mul_zero,
      add_zero]
    rw [show (0 : Fin (m' + 1)).succ = ⟨1, by omega⟩ from rfl]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 + 1 < m' + 1 := Nat.succ_lt_succ k.isLt
    have hpos : (k.1 + 1 : ℝ) ≠ 0 := by positivity
    have hL : L k.succ.succ = L ⟨k.1 + 2, by omega⟩ := congrArg L (Fin.ext (by simp))
    simp only [hk, ↓reduceDIte]
    simp only [hL]; push_cast; field_simp; ring

/-- Grouped `eq.cons12.2` for Case I (`m₁ = m₂ = m`). -/
theorem poly_eq_grad_scalar_same_deg
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E)
    (t : ℝ) (x : M) (u : TangentSpace I x) :
    (mvfderiv I (K₀ 0) x u - 2 * C 0 x u (lorentzGrad g V x) -
        2 * (V x - E₀) * g.cktAssociatedOneForm (C 0) x u +
        (if hm : 0 < m then L ⟨1, by omega⟩ x u else 0)) +
      ∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
        (mvfderiv I (fun y ↦ L k.castSucc y (lorentzGrad g V y)) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
            mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L k.castSucc))) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
            g.traceBilin (g.symmCovDerivOneForm (L k.castSucc)) x +
          (if hk : k.1 + 1 < m then ((k.1 : ℝ) + 1) * ((k.1 : ℝ) + 2) * L ⟨k.1 + 2, by omega⟩ x u
            else 0) +
          2 * ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
              mvfderiv I (g.traceBilin (C k.succ)) x u +
            (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * g.traceBilin (C k.succ) x -
            C k.succ x u (lorentzGrad g V x) -
            (V x - E₀) * g.cktAssociatedOneForm (C k.succ) x u)) +
      (t ^ (m + 1) / (m + 1 : ℝ)) *
        (mvfderiv I (fun y ↦ L (Fin.last m) y (lorentzGrad g V y)) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
            mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L (Fin.last m)))) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
            g.traceBilin (g.symmCovDerivOneForm (L (Fin.last m))) x) = 0 := by
  have heq := poly_eq_grad_scalar h hV hn t x u
  rw [poly_deriv_L_sum_split (L := L), Fin.sum_univ_castSucc] at heq
  simp only [Fin.val_castSucc, Fin.val_last] at heq
  refine Eq.trans ?_ heq
  have hsum : ∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
      (mvfderiv I (fun y ↦ L k.castSucc y (lorentzGrad g V y)) x u +
        (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
          mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L k.castSucc))) x u +
        (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
          g.traceBilin (g.symmCovDerivOneForm (L k.castSucc)) x +
        (if hk : k.1 + 1 < m then ((k.1 : ℝ) + 1) * ((k.1 : ℝ) + 2) * L ⟨k.1 + 2, by omega⟩ x u
          else 0) +
        2 * ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
            mvfderiv I (g.traceBilin (C k.succ)) x u +
          (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * g.traceBilin (C k.succ) x -
          C k.succ x u (lorentzGrad g V x) -
          (V x - E₀) * g.cktAssociatedOneForm (C k.succ) x u)) =
      ∑ k : Fin m, ((t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          (if hk : k.1 + 1 < m then ((k.1 : ℝ) + 1) * ((k.1 : ℝ) + 2) * L ⟨k.1 + 2, by omega⟩ x u
            else 0) +
        (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          (mvfderiv I (fun y ↦ L k.castSucc y (lorentzGrad g V y)) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
            mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L k.castSucc))) x u +
          (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
            g.traceBilin (g.symmCovDerivOneForm (L k.castSucc)) x) +
        2 * ((t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * mvfderiv I (g.traceBilin (C k.succ)) x u +
            (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * g.traceBilin (C k.succ) x -
            C k.succ x u (lorentzGrad g V x) -
            (V x - E₀) * g.cktAssociatedOneForm (C k.succ) x u))) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]; ring

/-- In Case I, `L_{(m)}` is a CKV 1-form with conformal factor `ψ_{(m)} = polyTopFactor`
(`main.tex:1071`). -/
theorem poly_last_symmCovDeriv_eq
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (x : M) :
    g.symmCovDerivOneForm (L (Fin.last m)) x = polyTopFactor g m L x • g x := by
  ext u v
  have hex := eq_zero_of_sum_pow_eq_zero (N := m + 1) (c := fun i ↦ if hi : i.1 < m then
      C (⟨i.1, hi⟩ : Fin m).succ x u v - polyGaugeScalar g m C L ⟨i.1, hi⟩ x * g x u v +
        g.symmCovDerivOneForm (L (⟨i.1, hi⟩ : Fin m).castSucc) x u v else
      g.symmCovDerivOneForm (L (Fin.last m)) x u v - polyTopFactor g m L x * g x u v)
    (fun t ↦ by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false,
        ↓reduceDIte]
      have hsub : ∑ i : Fin m, t ^ i.1 * (if hi : i.1 < m then
            C (⟨i.1, hi⟩ : Fin m).succ x u v - polyGaugeScalar g m C L ⟨i.1, hi⟩ x * g x u v +
              g.symmCovDerivOneForm (L (⟨i.1, hi⟩ : Fin m).castSucc) x u v else
            g.symmCovDerivOneForm (L (Fin.last m)) x u v - polyTopFactor g m L x * g x u v) =
          ∑ k : Fin m, t ^ k.1 * (C k.succ x u v - polyGaugeScalar g m C L k x * g x u v +
            g.symmCovDerivOneForm (L k.castSucc) x u v) :=
        Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt, Fin.eta]
      rw [hsub]; exact poly_eq_symm_deriv_same_deg h hn t x u v) (Fin.last m)
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hex
  change _ = polyTopFactor g m L x * g x u v; linarith

/-- The musical dual `L_{(m)}^♯` is a conformal Killing vector field with smooth conformal factor
`polyTopFactor g m L` (`main.tex:1071`). -/
theorem poly_last_isCKV
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) :
    g.IsConformalKillingFieldWith (polyTopFactor g m L)
      (fun x ↦ g.sharp x (L (Fin.last m) x)) :=
  (g.isConformalKillingFieldWith_sharp_iff (poly_contMDiff_L h (Fin.last m))
    (polyTopFactor g m L)).2 (poly_last_symmCovDeriv_eq h hn)

/-- Smoothness of `polyTopFactor g m L`. -/
theorem poly_contMDiff_topFactor
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X) :
    ContMDiff I 𝓘(ℝ) ∞ (polyTopFactor g m L) :=
  contMDiff_const.mul (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm
    (poly_contMDiff_L h (Fin.last m))))

/-- In Case I, `C_{(k+1)ab} = f_{(k+1)} γ_{ab} - L_{(k)(a;b)}` (`eq.cons13.1`). -/
theorem poly_C_eq_gauge_sub_symm
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (k : Fin m) (x : M) :
    C k.succ x = polyGaugeScalar g m C L k x • g x - g.symmCovDerivOneForm (L k.castSucc) x := by
  ext u v
  have hex := eq_zero_of_sum_pow_eq_zero (N := m + 1) (c := fun i ↦ if hi : i.1 < m then
      C (⟨i.1, hi⟩ : Fin m).succ x u v - polyGaugeScalar g m C L ⟨i.1, hi⟩ x * g x u v +
        g.symmCovDerivOneForm (L (⟨i.1, hi⟩ : Fin m).castSucc) x u v else
      g.symmCovDerivOneForm (L (Fin.last m)) x u v - polyTopFactor g m L x * g x u v)
    (fun t ↦ by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false,
        ↓reduceDIte]
      have hsub : ∑ i : Fin m, t ^ i.1 * (if hi : i.1 < m then
            C (⟨i.1, hi⟩ : Fin m).succ x u v - polyGaugeScalar g m C L ⟨i.1, hi⟩ x * g x u v +
              g.symmCovDerivOneForm (L (⟨i.1, hi⟩ : Fin m).castSucc) x u v else
            g.symmCovDerivOneForm (L (Fin.last m)) x u v - polyTopFactor g m L x * g x u v) =
          ∑ k : Fin m, t ^ k.1 * (C k.succ x u v - polyGaugeScalar g m C L k x * g x u v +
            g.symmCovDerivOneForm (L k.castSucc) x u v) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt, Fin.eta]
      rw [hsub]; exact poly_eq_symm_deriv_same_deg h hn t x u v) k.castSucc
  simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta] at hex
  change _ = polyGaugeScalar g m C L k x * g x u v - g.symmCovDerivOneForm (L k.castSucc) x u v
  linarith

/-- Smoothness of `polyGaugeScalar g m C L k`. -/
theorem poly_contMDiff_gaugeScalar
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (k : Fin m) : ContMDiff I 𝓘(ℝ) ∞ (polyGaugeScalar g m C L k) :=
  contMDiff_const.mul ((g.contMDiff_traceBilin (poly_ckt_C h k.succ).contMDiff).add
    (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm (poly_contMDiff_L h k.castSucc))))

/-- Reducible CKT property for `L_{(k)(a;b)}` with associated 1-form `Y_{(k)} = polyReducibleAssoc`
(`main.tex:1079-1087`). -/
theorem poly_symmDeriv_isConformalKillingTensor2With
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (k : Fin m) :
    g.IsConformalKillingTensor2With (polyReducibleAssoc g m C L k)
      (g.symmCovDerivOneForm (L k.castSucc)) := by
  have hf := g.isConformalKillingTensor2With_smul_metric (poly_contMDiff_gaugeScalar h k)
  have hsub := hf.sub (poly_ckt_C h k.succ)
  have heq : (fun x ↦ polyGaugeScalar g m C L k x • g x) - C k.succ =
      g.symmCovDerivOneForm (L k.castSucc) := funext fun x ↦ by
    change polyGaugeScalar g m C L k x • g x - C k.succ x = _
    rw [poly_C_eq_gauge_sub_symm h hn k x]; abel
  rw [heq] at hsub
  exact hsub.congr fun x ↦ rfl

/-- The reducible associated 1-form `f_{(k+1),a} - X_{(k+1)a}` equals the canonical CKT formula
`g.cktAssociatedOneForm (g.symmCovDerivOneForm (L k.castSucc))` (`main.tex:1082-1087`). -/
theorem polyReducibleAssoc_eq_cktAssociatedOneForm
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (k : Fin m) :
    polyReducibleAssoc g m C L k =
      g.cktAssociatedOneForm (g.symmCovDerivOneForm (L k.castSucc)) :=
  (poly_symmDeriv_isConformalKillingTensor2With h hn k).eq_cktAssociatedOneForm

private lemma poly_grad_scalar_extract_all
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E)
    (x : M) (u : TangentSpace I x) :
    (mvfderiv I (K₀ 0) x u - 2 * C 0 x u (lorentzGrad g V x) -
        2 * (V x - E₀) * g.cktAssociatedOneForm (C 0) x u +
        (if hm : 0 < m then L ⟨1, by omega⟩ x u else 0) = 0) ∧
      (∀ k : Fin m, mvfderiv I (fun y ↦ L k.castSucc y (lorentzGrad g V y)) x u +
        2 * g.symmCovDerivOneForm (L k.castSucc) x u (lorentzGrad g V x) +
        (if hk : k.1 + 1 < m then ((k.1 : ℝ) + 1) * ((k.1 : ℝ) + 2) * L ⟨k.1 + 2, by omega⟩ x u
          else 0) +
        2 * (V x - E₀) * polyReducibleAssoc g m C L k x u = 0) ∧
      (mvfderiv I (fun y ↦ L (Fin.last m) y (lorentzGrad g V y) +
        2 * (V y - E₀) * polyTopFactor g m L y) x u = 0) := by
  let a₀ := mvfderiv I (K₀ 0) x u - 2 * C 0 x u (lorentzGrad g V x) -
    2 * (V x - E₀) * g.cktAssociatedOneForm (C 0) x u +
    (if hm : 0 < m then L ⟨1, by omega⟩ x u else 0)
  let B (k : Fin m) : ℝ :=
    mvfderiv I (fun y ↦ L k.castSucc y (lorentzGrad g V y)) x u +
      (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
        mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L k.castSucc))) x u +
      (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
        g.traceBilin (g.symmCovDerivOneForm (L k.castSucc)) x +
      (if hk : k.1 + 1 < m then ((k.1 : ℝ) + 1) * ((k.1 : ℝ) + 2) * L ⟨k.1 + 2, by omega⟩ x u
        else 0) +
      2 * ((1 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) * mvfderiv I (g.traceBilin (C k.succ)) x u +
        (1 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u * g.traceBilin (C k.succ) x -
        C k.succ x u (lorentzGrad g V x) -
        (V x - E₀) * g.cktAssociatedOneForm (C k.succ) x u)
  let C_top : ℝ :=
    mvfderiv I (fun y ↦ L (Fin.last m) y (lorentzGrad g V y)) x u +
      (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
        mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L (Fin.last m)))) x u +
      (2 / (Module.finrank ℝ E : ℝ)) * mvfderiv I V x u *
        g.traceBilin (g.symmCovDerivOneForm (L (Fin.last m))) x
  let coeff : Fin (m + 2) → ℝ := Fin.cases a₀ (fun j : Fin (m + 1) ↦
    if hj : j.1 < m then B ⟨j.1, hj⟩ / (j.1 + 1 : ℝ) else C_top / (m + 1 : ℝ))
  have hvanish (t : ℝ) : ∑ i : Fin (m + 2), t ^ i.1 * coeff i = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [coeff, Fin.val_zero, pow_zero, one_mul, Fin.cases_zero, Fin.val_succ,
      Fin.cases_succ, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    have hsum : ∑ i : Fin m, t ^ (i.1 + 1) * (if hi : i.1 < m then
          B ⟨i.1, hi⟩ / (i.1 + 1 : ℝ) else C_top / (m + 1 : ℝ)) =
        ∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) * B k :=
      Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]; ring
    rw [hsum, show t ^ (m + 1) * (C_top / (m + 1 : ℝ)) = (t ^ (m + 1) / (m + 1 : ℝ)) * C_top by
      ring, ← add_assoc]
    exact poly_eq_grad_scalar_same_deg h hV hn t x u
  have ha₀ : a₀ = 0 := by simpa [coeff] using eq_zero_of_sum_pow_eq_zero hvanish 0
  have hB (k : Fin m) : B k = 0 := by
    have h0 := eq_zero_of_sum_pow_eq_zero hvanish k.castSucc.succ
    dsimp only [coeff] at h0
    simp only [Fin.cases_succ, Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta] at h0
    have hk0 : (k.1 + 1 : ℝ) ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp h0).resolve_right hk0
  have hCtop : C_top = 0 := by
    have h0 := eq_zero_of_sum_pow_eq_zero hvanish (Fin.last m).succ
    dsimp only [coeff] at h0
    simp only [Fin.cases_succ, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at h0
    have hm0 : (m + 1 : ℝ) ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp h0).resolve_right hm0
  refine ⟨ha₀, fun k ↦ ?_, ?_⟩
  · have hBk := hB k
    have htrC : MDiffAt (g.traceBilin (C k.succ)) x :=
      (g.contMDiff_traceBilin (poly_ckt_C h k.succ).contMDiff x).mdifferentiableAt (by simp)
    have htrL : MDiffAt (g.traceBilin (g.symmCovDerivOneForm (L k.castSucc))) x :=
      (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm
        (poly_contMDiff_L h k.castSucc)) x).mdifferentiableAt (by simp)
    have hmf_f : mvfderiv I (polyGaugeScalar g m C L k) x u = (1 / (Module.finrank ℝ E : ℝ)) *
        (mvfderiv I (g.traceBilin (C k.succ)) x u +
          mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L k.castSucc))) x u) := by
      rw [show polyGaugeScalar g m C L k = fun y ↦ (1 / (Module.finrank ℝ E : ℝ)) *
          (g.traceBilin (C k.succ) + g.traceBilin (g.symmCovDerivOneForm (L k.castSucc))) y
          from rfl, mvfderiv_fun_const_mul_apply _ (htrC.add htrL) u,
        congrArg (· u) (mvfderiv_add htrC htrL), _root_.add_apply]
    have hC_eval : C k.succ x u (lorentzGrad g V x) =
        polyGaugeScalar g m C L k x * mvfderiv I V x u -
          g.symmCovDerivOneForm (L k.castSucc) x u (lorentzGrad g V x) := by
      rw [poly_C_eq_gauge_sub_symm h hn k x, _root_.sub_apply, _root_.sub_apply,
        _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
        g.apply_comm x u (lorentzGrad g V x), apply_lorentzGrad_apply]
    have hX_eval : g.cktAssociatedOneForm (C k.succ) x u =
        mvfderiv I (polyGaugeScalar g m C L k) x u - polyReducibleAssoc g m C L k x u := by
      rw [polyReducibleAssoc_apply]; ring
    dsimp only [B] at hBk
    rw [hC_eval, hX_eval, hmf_f, polyGaugeScalar_apply] at hBk
    linear_combination hBk
  · have hLV : MDiffAt (fun y ↦ L (Fin.last m) y (lorentzGrad g V y)) x :=
      (contMDiff_evalLorentzGrad hV (poly_contMDiff_L h (Fin.last m)) x).mdifferentiableAt (by simp)
    have hψ : MDiffAt (polyTopFactor g m L) x :=
      ((poly_contMDiff_topFactor h) x).mdifferentiableAt (by simp)
    have h2V : MDiffAt (fun y ↦ 2 * (V y - E₀) * polyTopFactor g m L y) x :=
      ((mdifferentiableAt_const (c := (2 : ℝ))).mul (((hV x).mdifferentiableAt (by simp)).sub
        (mdifferentiableAt_const (c := E₀)))).mul hψ
    have htr : MDiffAt (g.traceBilin (g.symmCovDerivOneForm (L (Fin.last m)))) x :=
      (g.contMDiff_traceBilin (g.contMDiff_symmCovDerivOneForm
        (poly_contMDiff_L h (Fin.last m))) x).mdifferentiableAt (by simp)
    have hmψ : mvfderiv I (polyTopFactor g m L) x u = (1 / (Module.finrank ℝ E : ℝ)) *
        mvfderiv I (g.traceBilin (g.symmCovDerivOneForm (L (Fin.last m)))) x u := by
      rw [show polyTopFactor g m L = fun y ↦ (1 / (Module.finrank ℝ E : ℝ)) *
          g.traceBilin (g.symmCovDerivOneForm (L (Fin.last m))) y from rfl,
        mvfderiv_fun_const_mul_apply _ htr u]
    rw [mvfderiv_fun_add_apply _ _ hLV h2V u, mvfderiv_scaledPot_mul_apply 2 E₀ hV hψ u,
      hmψ, polyTopFactor_apply]
    dsimp only [C_top] at hCtop; linear_combination hCtop

/-- Top-degree ODE/PDE condition (`eq.cons13.3`):
`d(L_{(m)a} V^{,a} + 2(V - E₀) ψ_{(m)}) = 0`. -/
theorem poly_top_grad_eq_zero
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ L (Fin.last m) y (lorentzGrad g V y) +
      2 * (V y - E₀) * polyTopFactor g m L y) x u = 0 :=
  (poly_grad_scalar_extract_all h hV hn x u).2.2

/-- Local constancy of `L_{(m)a} V^{,a} + 2(V - E₀) ψ_{(m)}` (`eq.cons13.3`). -/
theorem poly_top_isLocallyConstant
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E) :
    IsLocallyConstant (fun y ↦ L (Fin.last m) y (lorentzGrad g V y) +
      2 * (V y - E₀) * polyTopFactor g m L y) :=
  isLocallyConstant_of_mvfderiv_zero
    ((contMDiff_evalLorentzGrad hV (poly_contMDiff_L h (Fin.last m))).add
      ((contMDiff_const.mul (hV.sub contMDiff_const)).mul (poly_contMDiff_topFactor h)))
    (poly_top_grad_eq_zero h hV hn)

/-- Under `[PreconnectedSpace M]`, `L_{(m)a} V^{,a} + 2(V - E₀) ψ_{(m)} = s` globally
(`eq.cons13.3`). -/
theorem poly_top_exists_const [PreconnectedSpace M]
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E) :
    ∃ s : ℝ, ∀ x : M, L (Fin.last m) x (lorentzGrad g V x) +
      2 * (V x - E₀) * polyTopFactor g m L x = s :=
  exists_const_of_isLocallyConstant (poly_top_isLocallyConstant h hV hn)

/-- Differentiated form of `eq.cons13.3` for the top CKV `L_{(m)}`. -/
theorem poly_top_cond
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ L (Fin.last m) y (lorentzGrad g V y)) x u =
      -2 * g.symmCovDerivOneForm (L (Fin.last m)) x u (lorentzGrad g V x) -
        2 * (V x - E₀) * mvfderiv I (polyTopFactor g m L) x u := by
  have hz := poly_top_grad_eq_zero h hV hn x u
  have hLV : MDiffAt (fun y ↦ L (Fin.last m) y (lorentzGrad g V y)) x :=
    (contMDiff_evalLorentzGrad hV (poly_contMDiff_L h (Fin.last m)) x).mdifferentiableAt (by simp)
  have hψ : MDiffAt (polyTopFactor g m L) x :=
    ((poly_contMDiff_topFactor h) x).mdifferentiableAt (by simp)
  have h2V : MDiffAt (fun y ↦ 2 * (V y - E₀) * polyTopFactor g m L y) x :=
    ((mdifferentiableAt_const (c := (2 : ℝ))).mul (((hV x).mdifferentiableAt (by simp)).sub
      (mdifferentiableAt_const (c := E₀)))).mul hψ
  rw [mvfderiv_fun_add_apply _ _ hLV h2V u, mvfderiv_scaledPot_mul_apply 2 E₀ hV hψ u] at hz
  have hsym : g.symmCovDerivOneForm (L (Fin.last m)) x u (lorentzGrad g V x) =
      polyTopFactor g m L x * mvfderiv I V x u := by
    rw [poly_last_symmCovDeriv_eq h hn x, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      g.apply_comm x u (lorentzGrad g V x), apply_lorentzGrad_apply]
  linarith

/-- Penultimate PDE condition (`eq.cons13.4`) for `L_{(m-1)}` when `m > 0`. -/
theorem poly_penult_cond
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E) (hm : 0 < m)
    (x : M) (u : TangentSpace I x) :
    let k : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    mvfderiv I (fun y ↦ L k.castSucc y (lorentzGrad g V y)) x u =
      -2 * g.symmCovDerivOneForm (L k.castSucc) x u (lorentzGrad g V x) -
        2 * (V x - E₀) * polyReducibleAssoc g m C L k x u := by
  intro k
  have hk := (poly_grad_scalar_extract_all h hV hn x u).2.1 k
  have hnot : ¬ k.1 + 1 < m := by dsimp [k]; omega
  simp only [hnot, ↓reduceDIte] at hk; linarith

/-- Recursive PDE condition (`eq.cons13.5`) for `L_{(k)}` when `k + 1 < m`. -/
theorem poly_rec_cond
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E)
    (k : Fin m) (hk : k.1 + 1 < m) (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ L k.castSucc y (lorentzGrad g V y)) x u =
      -2 * g.symmCovDerivOneForm (L k.castSucc) x u (lorentzGrad g V x) -
        ((k.1 : ℝ) + 1) * ((k.1 : ℝ) + 2) * L ⟨k.1 + 2, by omega⟩ x u -
        2 * (V x - E₀) * polyReducibleAssoc g m C L k x u := by
  have heq := (poly_grad_scalar_extract_all h hV hn x u).2.1 k
  simp only [hk, ↓reduceDIte] at heq; linarith

/-- Scalar gradient condition (`eq.cons13.6`) for `G(q) = K₀(0, q)`. -/
theorem poly_G_cond
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (K₀ 0) x u =
      2 * C 0 x u (lorentzGrad g V x) + 2 * (V x - E₀) * g.cktAssociatedOneForm (C 0) x u -
        (if hm : 0 < m then L ⟨1, by omega⟩ x u else 0) := by
  linarith [(poly_grad_scalar_extract_all h hV hn x u).1]

/-- Reduced form of `K(t, q)` in Case I (`eq.cons13.2`). -/
theorem poly_K₀_same_deg_eq
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (t : ℝ) (x : M) :
    K₀ t x = ∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
        (L k.castSucc x (lorentzGrad g V x) + 2 * (V x - E₀) * polyGaugeScalar g m C L k x) +
      (t ^ (m + 1) / (m + 1 : ℝ)) *
        (L (Fin.last m) x (lorentzGrad g V x) + 2 * (V x - E₀) * polyTopFactor g m L x) +
      K₀ 0 x := by
  rw [poly_K₀_eq h hn t x, polyK₀_apply, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, polyGaugeScalar_apply, polyTopFactor_apply]
  have hsum : ∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
      (L k.castSucc x (lorentzGrad g V x) + 2 * (V x - E₀) * ((1 / (Module.finrank ℝ E : ℝ)) *
        (g.traceBilin (C k.succ) x + g.traceBilin (g.symmCovDerivOneForm (L k.castSucc)) x))) =
      ∑ k : Fin m, ((2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
          ((t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) * g.traceBilin (C k.succ) x) +
        (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) * (L k.castSucc x (lorentzGrad g V x) +
          (2 / (Module.finrank ℝ E : ℝ)) * (V x - E₀) *
            g.traceBilin (g.symmCovDerivOneForm (L k.castSucc)) x)) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.mul_sum, hsum, Finset.sum_add_distrib]; ring

/-- **Reduced QFI `I_{(m)}` (`eq.qfim`, `main.tex:1105-1113`)** on the energy constraint surface. -/
theorem poly_evalQuadraticForm_eq_qfim
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) (t : ℝ) {x : M} {v : TangentSpace I x}
    (hcon : energyConstraintResidual g V E₀ x v = 0) :
    let s : ℝ := L (Fin.last m) x (lorentzGrad g V x) + 2 * (V x - E₀) * polyTopFactor g m L x
    evalQuadraticForm (I := I) (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ t x v =
      (-∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          g.symmCovDerivOneForm (L k.castSucc) x v v + C 0 x v v) +
        (∑ J : Fin (m + 1), t ^ J.1 * L J x v) +
        s * (t ^ (m + 1) / (m + 1 : ℝ)) +
        (∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) * L k.castSucc x (lorentzGrad g V x)) +
        K₀ 0 x := by
  intro s
  have hgv : g x v v = -2 * (V x - E₀) := by rw [energyConstraintResidual_apply] at hcon; linarith
  rw [evalQuadraticForm_apply, polyK₂_apply, polyK₁_apply, poly_K₀_same_deg_eq h hn t x]
  have hCsum : ∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) * C k.succ x v v =
      ∑ k : Fin m, ((t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          (-2 * (V x - E₀) * polyGaugeScalar g m C L k x) -
        (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) * g.symmCovDerivOneForm (L k.castSucc) x v v) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [poly_C_eq_gauge_sub_symm h hn k x, _root_.sub_apply, _root_.sub_apply, _root_.smul_apply,
        _root_.smul_apply, smul_eq_mul, hgv]; ring
  have hKsum : ∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
        (L k.castSucc x (lorentzGrad g V x) + 2 * (V x - E₀) * polyGaugeScalar g m C L k x) =
      ∑ k : Fin m, ((t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) * L k.castSucc x (lorentzGrad g V x) +
        (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) * (2 * (V x - E₀) * polyGaugeScalar g m C L k x)) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hCsum, hKsum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcancel : (∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
      (-2 * (V x - E₀) * polyGaugeScalar g m C L k x)) +
      (∑ k : Fin m, (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
        (2 * (V x - E₀) * polyGaugeScalar g m C L k x)) = 0 := by
    rw [← Finset.sum_add_distrib]; simp [Finset.sum_eq_zero]
  dsimp only [s]; linarith

end CaseOne

end Papers.arxiv_2209_04700
